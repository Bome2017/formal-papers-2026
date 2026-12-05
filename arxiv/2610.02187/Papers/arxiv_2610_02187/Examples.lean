module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Minimal
   Experiments for Robust Stabilization: Information, Spectral Geometry, and Duration",
   arXiv:2610.02187 (v1), https://arxiv.org/abs/2610.02187v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LeastSingularValue
public import PaperLib.Analysis.Matrix.RealSpectralSplitting
public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2610_02187.ExamplesSpectral
public import Papers.arxiv_2610_02187.InformationCriteria
public import Papers.arxiv_2610_02187.MeasuredEnclosure
public import Papers.arxiv_2610_02187.MinimumDuration
public import Papers.arxiv_2610_02187.Model
public import Papers.arxiv_2610_02187.RecordDuality
public import Papers.arxiv_2610_02187.RecordMargin
public import Papers.arxiv_2610_02187.SlowAttainment
public import Papers.arxiv_2610_02187.SlowDuration
public import Papers.arxiv_2610_02187.SlowObstruction
public import Papers.arxiv_2610_02187.SpectralBoundary
public import Papers.arxiv_2610_02187.StableComparison
public import Papers.arxiv_2610_02187.Tolerance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

import PaperLib.Optimization.Control.Controllability.Gramian
import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Section 5 Sharpness, Slow Actuation, and Joint-Hypothesis Witnesses

This module completes the remaining examples from `main.tex`
(`arXiv:2610.02187v1`) together with unconditional non-degenerate joint-hypothesis witnesses for
every headline theorem in the formalization. All proofs use only standard Lean axioms.

## Main declarations

- **Section 5 (Sharpness of `d - 1` in Corollary 1, `main.tex:58`)**: `sharpDiagG`, `sharpDiagB`,
  `isControllable_sharpDiag`, `controllabilityDepth_sharpDiag`, `minpoly_natDegree_sharpDiag_slow`,
  `realSpectralRadius_sharpDiag_slow`, `stable_gap_exponent_sharp`, and
  `stable_gap_exponent_sharp_nat`.
- **Section 6.1 (Slow actuation family, `main.tex:59–60`)**: `slowActB`,
  `isControllable_slowAct`, `controllabilityDepth_slowAct`, and
  `slowAct_noncompetitive_and_duration`.
- **Unconditional non-degenerate joint-hypothesis witnesses**: concrete `2 × 2` witness theorems
  inhabiting every joint hypothesis tuple of `exact_record_certifiable_iff_rank_eq`,
  `measured_record_certifiable_iff_rank_eq`, `theorem_minimal`, `lemma_margin`, `lemma_measured`,
  `theorem_competitive`, `corollary_stable`, and `theorem_duration`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.02187v1`):
- Section 5 (`main.tex` line 58): sharpness of the stable-gap exponent `d - 1` in
  `\eqref{eq:stable-ceiling}`.
- Section 6.1 (`main.tex` lines 59–60): slow-actuation family `A_h = diag(1 - h, 1 - 2 h)`,
  `B = [1; 1]`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02187

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### 1. Section 5: Sharpness of the Stable-Gap Exponent `d - 1` -/

section StableGapSharpness

/-- Diagonal generator `G = diag(-1, -2, ..., -n)` for the Section 5 sharpness family. -/
def sharpDiagG (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ -((i.1 : ℝ) + 1)

lemma sharpDiagG_def (n : ℕ) :
    sharpDiagG n = Matrix.diagonal fun i : Fin n ↦ -((i.1 : ℝ) + 1) := by rfl

@[simp] lemma sharpDiagG_apply (n : ℕ) (i j : Fin n) :
    sharpDiagG n i j = if i = j then -((i.1 : ℝ) + 1) else 0 := by
  simp [sharpDiagG_def, Matrix.diagonal]

/-- Single-input all-ones vector `B = [1; ...; 1]` for the Section 5 sharpness family. -/
def sharpDiagB (n : ℕ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

lemma sharpDiagB_def (n : ℕ) : sharpDiagB n = Matrix.of fun _ _ ↦ 1 := by rfl

@[simp] lemma sharpDiagB_apply (n : ℕ) (i : Fin n) (r : Fin 1) : sharpDiagB n i r = 1 := by rfl

private lemma sharpDiag_controllable_aux {n : ℕ} :
    (sharpDiagG n).IsControllable (sharpDiagB n) := by
  rw [Matrix.isControllable_real_iff_pbh]
  intro lam v hv heig hBv
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, v i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  have hv_zero : ∀ j : Fin n, j ≠ i₀ → v j = 0 := by
    intro j hj
    have heq_j : ((-((j.1 : ℝ) + 1) : ℝ) : ℂ) * v j = lam * v j := by
      have hj' := congrFun heig j
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
        sharpDiagG_apply, Complex.coe_algebraMap, Pi.smul_apply, smul_eq_mul] at hj'
      have hlhs : (∑ x : Fin n, (((if x = j then -((x.1 : ℝ) + 1) else 0) : ℝ) : ℂ) * v x) =
          ((-((j.1 : ℝ) + 1) : ℝ) : ℂ) * v j := by
        rw [Finset.sum_eq_single j (fun x _ hx ↦ by simp [hx])
          (fun h ↦ absurd (Finset.mem_univ j) h)]
        simp
      exact hlhs.symm.trans hj'
    have heq_i₀ : ((-((i₀.1 : ℝ) + 1) : ℝ) : ℂ) * v i₀ = lam * v i₀ := by
      have hi₀' := congrFun heig i₀
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
        sharpDiagG_apply, Complex.coe_algebraMap, Pi.smul_apply, smul_eq_mul] at hi₀'
      have hlhs : (∑ x : Fin n, (((if x = i₀ then -((x.1 : ℝ) + 1) else 0) : ℝ) : ℂ) * v x) =
          ((-((i₀.1 : ℝ) + 1) : ℝ) : ℂ) * v i₀ := by
        rw [Finset.sum_eq_single i₀ (fun x _ hx ↦ by simp [hx])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]
        simp
      exact hlhs.symm.trans hi₀'
    have hlam : lam = ((-((i₀.1 : ℝ) + 1) : ℝ) : ℂ) :=
      mul_right_cancel₀ hi₀ heq_i₀.symm
    rw [hlam] at heq_j
    by_contra hvj
    have hcoeff : ((-((j.1 : ℝ) + 1) : ℝ) : ℂ) = ((-((i₀.1 : ℝ) + 1) : ℝ) : ℂ) :=
      mul_right_cancel₀ hvj heq_j
    have hreal : (j.1 : ℝ) = (i₀.1 : ℝ) := by
      have hcast := Complex.ofReal_injective hcoeff
      linarith
    exact hj (Fin.ext (Nat.cast_injective hreal))
  have hB0 := congrFun hBv 0
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
    sharpDiagB_apply, Complex.coe_algebraMap, Complex.ofReal_one, one_mul, Pi.zero_apply] at hB0
  rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ hv_zero j hj)
    (fun h ↦ absurd (Finset.mem_univ i₀) h)] at hB0
  exact hi₀ hB0

/-- For `n ≥ 2`, the Section 5 diagonal pair `(sharpDiagG n, sharpDiagB n)` is controllable. -/
theorem isControllable_sharpDiag {n : ℕ} (_hn : 2 ≤ n) :
    (sharpDiagG n).IsControllable (sharpDiagB n) :=
  sharpDiag_controllable_aux

/-- For every `n ≥ 2`, the controllability depth of `(sharpDiagG n, sharpDiagB n)` equals `n`. -/
theorem controllabilityDepth_sharpDiag {n : ℕ} (hn : 2 ≤ n) :
    controllabilityDepth (sharpDiagG n) (sharpDiagB n) = n := by
  have : NeZero n := ⟨by omega⟩
  have hle : controllabilityDepth (sharpDiagG n) (sharpDiagB n) ≤ n :=
    controllabilityDepth_le_card (isControllable_sharpDiag hn)
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have hrank : (controllabilityBlock (sharpDiagG n) (sharpDiagB n)
      (controllabilityDepth (sharpDiagG n) (sharpDiagB n))).rank = n :=
    rank_controllabilityBlock_controllabilityDepth (isControllable_sharpDiag hn)
  have hw := (controllabilityBlock (sharpDiagG n) (sharpDiagB n)
    (controllabilityDepth (sharpDiagG n) (sharpDiagB n))).rank_le_card_width
  simp only [Fintype.card_prod, Fintype.card_fin, mul_one] at hw
  omega

private lemma aeval_diagonal_entry {n : ℕ} (d : Fin n → ℝ) (q : Polynomial ℝ) (i : Fin n) :
    Polynomial.aeval (Matrix.diagonal d) q i i = q.eval (d i) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range]
  have hpow : ∀ k : ℕ, (Matrix.diagonal d) ^ k = Matrix.diagonal (fun j ↦ d j ^ k) := by
    intro k
    induction k with
    | zero =>
      ext a b
      by_cases hab : a = b <;> simp [hab]
    | succ k ih =>
      rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
      ext a b
      by_cases hab : a = b <;> simp [hab, pow_succ]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hpow, Matrix.diagonal_apply_eq]

/-- For every `n ≥ 2` and `h > 0`, the minimal polynomial of `slowStateMatrix (sharpDiagG n) h` has
degree `n`. -/
theorem minpoly_natDegree_sharpDiag_slow {n : ℕ} (_hn : 2 ≤ n) {h : ℝ} (hh : 0 < h) :
    (minpoly ℝ (slowStateMatrix (sharpDiagG n) h)).natDegree = n := by
  let A_h := slowStateMatrix (sharpDiagG n) h
  have hle : (minpoly ℝ A_h).natDegree ≤ n := minpoly_natDegree_le_card A_h
  refine le_antisymm hle ?_
  let p := minpoly ℝ A_h
  have hInt : IsIntegral ℝ A_h :=
    ⟨A_h.charpoly, Matrix.charpoly_monic A_h, Matrix.aeval_self_charpoly A_h⟩
  have hp_ne : p ≠ 0 := (minpoly.monic hInt).ne_zero
  let lam : Fin n → ℝ := fun i ↦ 1 - h * ((i.1 : ℝ) + 1)
  have hA_diag : A_h = Matrix.diagonal lam := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [A_h, lam, slowStateMatrix_apply, sharpDiagG_apply, Matrix.diagonal]
      ring
    · simp [A_h, lam, slowStateMatrix_apply, sharpDiagG_apply, Matrix.diagonal, hij]
  have hlam_inj : Function.Injective lam := by
    intro i j hij
    dsimp [lam] at hij
    have hcast : (i.1 : ℝ) = (j.1 : ℝ) := by
      have : h * ((i.1 : ℝ) + 1) = h * ((j.1 : ℝ) + 1) := by linarith
      have := mul_left_cancel₀ hh.ne' this
      linarith
    exact Fin.ext (Nat.cast_injective hcast)
  have hroot : ∀ i : Fin n, p.IsRoot (lam i) := by
    intro i
    have haeval : Polynomial.aeval A_h p = 0 := minpoly.aeval ℝ A_h
    rw [hA_diag] at haeval
    have hii := congrFun (congrFun haeval i) i
    rw [aeval_diagonal_entry] at hii
    simpa [Polynomial.IsRoot.def] using hii
  let S : Finset ℝ := Finset.univ.image lam
  have hsub : S ⊆ p.roots.toFinset := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr (hroot i))
  have hcard : S.card = n := by
    rw [Finset.card_image_of_injective _ hlam_inj, Finset.card_fin]
  have hroots_le : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  have hS_le : S.card ≤ p.roots.card :=
    (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
  change n ≤ p.natDegree
  omega

private lemma slowStateMatrix_sharpDiag_mem_spectrum_iff {n : ℕ} (h : ℝ) (z : ℂ) :
    z ∈ spectrum ℂ ((slowStateMatrix (sharpDiagG n) h).map Complex.ofRealHom) ↔
      ∃ i : Fin n, z = ((1 - h * ((i.1 : ℝ) + 1) : ℝ) : ℂ) := by
  let lam : Fin n → ℂ := fun i ↦ ((1 - h * ((i.1 : ℝ) + 1) : ℝ) : ℂ)
  have hmap : (slowStateMatrix (sharpDiagG n) h).map Complex.ofRealHom = Matrix.diagonal lam := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [lam, slowStateMatrix_apply, sharpDiagG_apply, Matrix.diagonal, Complex.ofRealHom_eq_coe]
      ring
    · simp [lam, slowStateMatrix_apply, sharpDiagG_apply, Matrix.diagonal, Complex.ofRealHom_eq_coe,
        hij]
  rw [hmap, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]
  have hsub : z • (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.diagonal lam =
      Matrix.diagonal (fun i : Fin n ↦ z - lam i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
  rw [hsub, Matrix.det_diagonal, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero, lam]

/-- For `n ≥ 2` and `0 < h ≤ 1 / n`, the spectral radius of `slowStateMatrix (sharpDiagG n) h`
equals `1 - h`. -/
theorem realSpectralRadius_sharpDiag_slow {n : ℕ} (hn : 2 ≤ n) {h : ℝ}
    (hh0 : 0 < h) (hh1 : h ≤ 1 / (n : ℝ)) :
    (slowStateMatrix (sharpDiagG n) h).realSpectralRadius = 1 - h := by
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1h_nn : 0 ≤ 1 - h := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hhle1 : h ≤ 1 := hh1.trans ((div_le_one hn_pos).mpr hn1)
    linarith
  refine le_antisymm ?_ ?_
  · refine Matrix.realSpectralRadius_le_of_forall_mem_spectrum h1h_nn fun z hz ↦ ?_
    obtain ⟨i, rfl⟩ := (slowStateMatrix_sharpDiag_mem_spectrum_iff h z).mp hz
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hi_ge : (1 : ℝ) ≤ (i.1 : ℝ) + 1 := by
      have : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
      linarith
    have hi_le : (i.1 : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have hnn : 0 ≤ 1 - h * ((i.1 : ℝ) + 1) := by
      have hmul : h * ((i.1 : ℝ) + 1) ≤ h * n := mul_le_mul_of_nonneg_left hi_le hh0.le
      have hhn : h * n ≤ 1 := (le_div_iff₀ hn_pos).mp hh1
      linarith
    rw [abs_of_nonneg hnn]
    nlinarith
  · have hmem : ((1 - h : ℝ) : ℂ) ∈
        spectrum ℂ ((slowStateMatrix (sharpDiagG n) h).map Complex.ofRealHom) := by
      rw [slowStateMatrix_sharpDiag_mem_spectrum_iff]
      refine ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, ?_⟩
      simp
    have hle := Matrix.norm_le_realSpectralRadius_of_mem_spectrum hmem
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1h_nn] at hle

/-- Section 5 sharpness of the exponent `d - 1` in Corollary 1 (`\eqref{eq:stable-ceiling}`,
`main.tex:58`): for every `n ≥ 2`, real exponent `p < n - 1`, and constant `C : ℝ`, there does NOT
exist `h₀ > 0` such that the stable-disk ceiling with exponent `p` holds on `(0, h₀]`. -/
theorem stable_gap_exponent_sharp {n : ℕ} (hn : 2 ≤ n) (p C : ℝ) (hp : p < (n : ℝ) - 1) :
    ¬ ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
        let A_h := slowStateMatrix (sharpDiagG n) h
        let d := (minpoly ℝ A_h).natDegree
        oracleTolerance A_h (sharpDiagB n) ≤
          C * Matrix.leastSingularValue (controllabilityBlock A_h (sharpDiagB n) d) /
            (1 - A_h.realSpectralRadius) ^ p := by
  have : NeZero n := ⟨by omega⟩
  have hctrl : (sharpDiagG n).IsControllable (sharpDiagB n) := isControllable_sharpDiag hn
  have hν_eq : controllabilityDepth (sharpDiagG n) (sharpDiagB n) = n :=
    controllabilityDepth_sharpDiag hn
  have hν : 2 ≤ controllabilityDepth (sharpDiagG n) (sharpDiagB n) := by omega
  obtain ⟨c₁, C₁, c₂, C₂, c₃, C₃, c_att, C_Γ, β, h₀',
    hc₁, hC₁, hc₂, hC₂, hc₃, hC₃, hc_att, hC_Γ, hβ, hh₀', hdur⟩ :=
    theorem_duration hctrl hν le_rfl
  rintro ⟨h₀, hh₀, hbd⟩
  let δ : ℝ := (n : ℝ) - 1 - p
  have hδ : 0 < δ := sub_pos.mpr hp
  have hC_pos : 0 < |C| * C₁ + 1 := by positivity
  let r₀ : ℝ := min 1 (min h₀ (min h₀' (1 / (n : ℝ))))
  have hr₀_pos : 0 < r₀ := by
    have hn_pos : (0 : ℝ) < n := by positivity
    positivity
  obtain ⟨h, hh_pos, hh_r₀, hpow_lt⟩ :
      ∃ h : ℝ, 0 < h ∧ h ≤ r₀ ∧ h ^ δ < c_att / (|C| * C₁ + 1) := by
    have h_tendsto : Filter.Tendsto (fun x : ℝ ↦ x ^ δ) (nhds 0) (nhds (0 : ℝ)) := by
      simpa [Real.zero_rpow hδ.ne'] using (Real.continuous_rpow_const hδ.le).tendsto 0
    have hev : ∀ᶠ x in nhds (0 : ℝ), x ^ δ < c_att / (|C| * C₁ + 1) :=
      h_tendsto.eventually (Iio_mem_nhds (div_pos hc_att hC_pos))
    obtain ⟨ε, hε, hε_lt⟩ := Metric.eventually_nhds_iff.mp hev
    let h := min (ε / 2) r₀
    have hh_pos : 0 < h := lt_min (half_pos hε) hr₀_pos
    have hdist : dist h 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    exact ⟨h, hh_pos, min_le_right _ _, hε_lt hdist⟩
  have hh_h0 : h ∈ Set.Ioc (0 : ℝ) h₀ :=
    ⟨hh_pos, hh_r₀.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hh_h0' : h ∈ Set.Ioc (0 : ℝ) h₀' :=
    ⟨hh_pos, hh_r₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hh_n : h ≤ 1 / (n : ℝ) :=
    hh_r₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hdur_h := hdur h hh_h0'
  have hbd_h := hbd h hh_h0
  dsimp only at hdur_h hbd_h
  have hd_eq : (minpoly ℝ (slowStateMatrix (sharpDiagG n) h)).natDegree = n :=
    minpoly_natDegree_sharpDiag_slow hn hh_pos
  have hρ_eq : (slowStateMatrix (sharpDiagG n) h).realSpectralRadius = 1 - h :=
    realSpectralRadius_sharpDiag_slow hn hh_pos hh_n
  have hsmin_eq :
      Matrix.leastSingularValue
          (controllabilityBlock (slowStateMatrix (sharpDiagG n) h) (sharpDiagB n) n) =
        Matrix.leastSingularValue
          (Matrix.controllabilityMatrix (slowStateMatrix (sharpDiagG n) h) (sharpDiagB n)) :=
    (leastSingularValue_controllabilityMatrix_eq _ _).symm
  rw [hd_eq, hρ_eq, show (1 : ℝ) - (1 - h) = h by ring, hsmin_eq] at hbd_h
  have hΓ_ge : c_att ≤ oracleTolerance (slowStateMatrix (sharpDiagG n) h) (sharpDiagB n) :=
    hdur_h.2.2.2.1.1
  have hs_le : Matrix.leastSingularValue
      (Matrix.controllabilityMatrix (slowStateMatrix (sharpDiagG n) h) (sharpDiagB n)) ≤
      C₁ * h ^ (n - 1) := by
    simpa only [hν_eq] using hdur_h.1.2
  have hs_nn : 0 ≤ Matrix.leastSingularValue
      (Matrix.controllabilityMatrix (slowStateMatrix (sharpDiagG n) h) (sharpDiagB n)) :=
    Matrix.leastSingularValue_nonneg _
  have hpow_pos : 0 < h ^ p := Real.rpow_pos_of_pos hh_pos p
  have hpow_split : h ^ (n - 1) / h ^ p = h ^ δ := by
    rw [← Real.rpow_natCast h (n - 1), ← Real.rpow_sub hh_pos, Nat.cast_sub (by omega),
      Nat.cast_one]
  have hrhs_le :
      C * Matrix.leastSingularValue
          (Matrix.controllabilityMatrix (slowStateMatrix (sharpDiagG n) h) (sharpDiagB n)) /
          h ^ p ≤ (|C| * C₁ + 1) * h ^ δ := by
    have hmul_abs :
        C * Matrix.leastSingularValue
            (Matrix.controllabilityMatrix (slowStateMatrix (sharpDiagG n) h) (sharpDiagB n)) ≤
          |C| * Matrix.leastSingularValue
            (Matrix.controllabilityMatrix (slowStateMatrix (sharpDiagG n) h) (sharpDiagB n)) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hs_nn
    calc C * Matrix.leastSingularValue
            (Matrix.controllabilityMatrix (slowStateMatrix (sharpDiagG n) h) (sharpDiagB n)) /
            h ^ p
        ≤ |C| * Matrix.leastSingularValue
            (Matrix.controllabilityMatrix (slowStateMatrix (sharpDiagG n) h) (sharpDiagB n)) /
            h ^ p := div_le_div_of_nonneg_right hmul_abs hpow_pos.le
      _ ≤ |C| * (C₁ * h ^ (n - 1)) / h ^ p := by
          gcongr
      _ = (|C| * C₁) * (h ^ (n - 1) / h ^ p) := by ring
      _ = (|C| * C₁) * h ^ δ := by rw [hpow_split]
      _ ≤ (|C| * C₁ + 1) * h ^ δ := by
          gcongr
          linarith
  have hlt_cat : (|C| * C₁ + 1) * h ^ δ < c_att := by
    calc (|C| * C₁ + 1) * h ^ δ
        < (|C| * C₁ + 1) * (c_att / (|C| * C₁ + 1)) :=
          mul_lt_mul_of_pos_left hpow_lt hC_pos
      _ = c_att := mul_div_cancel₀ c_att hC_pos.ne'
  linarith

/-- Natural-number exponent specialization of `stable_gap_exponent_sharp` for `k < n - 1`. -/
theorem stable_gap_exponent_sharp_nat {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1) (C : ℝ) :
    ¬ ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
        let A_h := slowStateMatrix (sharpDiagG n) h
        let d := (minpoly ℝ A_h).natDegree
        oracleTolerance A_h (sharpDiagB n) ≤
          C * Matrix.leastSingularValue (controllabilityBlock A_h (sharpDiagB n) d) /
            (1 - A_h.realSpectralRadius) ^ k := by
  have hk_real : (k : ℝ) < (n : ℝ) - 1 := by
    have hk' : (k : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hk
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hk'
  have hreal := stable_gap_exponent_sharp hn (k : ℝ) C hk_real
  rintro ⟨h₀, hh₀, hbd⟩
  refine hreal ⟨h₀, hh₀, fun h hh ↦ ?_⟩
  simpa only [Real.rpow_natCast] using hbd h hh

end StableGapSharpness

/-! ### 2. Section 6.1: Slow Actuation Family (`A_h = diag(1 - h, 1 - 2h)`, `B = [1; 1]`) -/

section SlowActuation

/-- Single-input slow-actuation input matrix `B = !![1; 1]` (Section 6.1). -/
def slowActB : Matrix (Fin 2) (Fin 1) ℝ := !![(1 : ℝ); 1]

lemma slowActB_def : slowActB = !![(1 : ℝ); 1] := by rfl

@[simp] lemma slowActB_apply (i : Fin 2) (r : Fin 1) : slowActB i r = 1 := by
  fin_cases i <;> fin_cases r <;> rfl

/-- The slow-actuation generator `(slowActG, slowActB)` is controllable. -/
theorem isControllable_slowAct : slowActG.IsControllable slowActB := by
  rw [Matrix.isControllable_real_iff_pbh]
  intro lam v hv heig hBv
  have hv0 : ((-1 : ℂ)) * v 0 = lam * v 0 := by
    have h0 := congrFun heig 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, slowActG_def,
      Complex.coe_algebraMap] using h0
  have hv1 : ((-2 : ℂ)) * v 1 = lam * v 1 := by
    have h1 := congrFun heig 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, slowActG_def,
      Complex.coe_algebraMap] using h1
  have hsum : v 0 + v 1 = 0 := by
    have hb := congrFun hBv 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, slowActB_def,
      Complex.coe_algebraMap] using hb
  by_cases h0 : v 0 = 0
  · have h1 : v 1 = 0 := by simpa [h0] using hsum
    exact hv (funext fun i ↦ by fin_cases i <;> assumption)
  · have hlam : lam = -1 := mul_right_cancel₀ h0 hv0.symm
    rw [hlam] at hv1
    have h1 : v 1 = 0 := by
      by_contra h1ne
      have heq : (-2 : ℂ) = (-1 : ℂ) := mul_right_cancel₀ h1ne hv1
      norm_num at heq
    rw [h1, add_zero] at hsum
    exact h0 hsum

/-- The controllability depth of `(slowActG, slowActB)` equals `2`. -/
theorem controllabilityDepth_slowAct : controllabilityDepth slowActG slowActB = 2 := by
  have hle : controllabilityDepth slowActG slowActB ≤ 2 :=
    controllabilityDepth_le_card isControllable_slowAct
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have hrank : (controllabilityBlock slowActG slowActB
      (controllabilityDepth slowActG slowActB)).rank = 2 :=
    rank_controllabilityBlock_controllabilityDepth isControllable_slowAct
  have hw := (controllabilityBlock slowActG slowActB
    (controllabilityDepth slowActG slowActB)).rank_le_card_width
  simp only [Fintype.card_prod, Fintype.card_fin, mul_one] at hw
  omega

/-- Section 6.1 slow-actuation noncompetitiveness and `1/h` duration attainment (`main.tex:59–60`):
for every `κ ≥ 0`, as `h ↓ 0`, `E_meas^κ(A_h, B) ≍ h`, `Γ(A_h, B) ≍ 1`,
`E_meas^κ(A_h, B) / Γ(A_h, B) ≍ h`, every causal policy of duration `T` satisfies
`ε_T^κ(π; A_h, B) ≤ β min(1, h T)`, and the hold sequence of duration `N = ⌈1/h⌉` achieves
`c_Γ ≤ ε_N^κ(holdInput 1 N; A_h, B)` and competitive ratio `c_Γ / C_Γ`. -/
theorem slowAct_noncompetitive_and_duration {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ (c_m C_m c_Γ C_Γ c_r C_r β h₀ : ℝ),
      0 < c_m ∧ 0 < C_m ∧ 0 < c_Γ ∧ 0 < C_Γ ∧ 0 < c_r ∧ 0 < C_r ∧ 0 < β ∧ 0 < h₀ ∧
      ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
        let A_h := slowActA h
        let N := Nat.ceil (1 / h)
        (c_m * h ≤ measPulseTolerance κ A_h slowActB ∧
          measPulseTolerance κ A_h slowActB ≤ C_m * h) ∧
        (c_Γ ≤ oracleTolerance A_h slowActB ∧ oracleTolerance A_h slowActB ≤ C_Γ) ∧
        (c_r * h ≤ measPulseTolerance κ A_h slowActB / oracleTolerance A_h slowActB ∧
          measPulseTolerance κ A_h slowActB / oracleTolerance A_h slowActB ≤ C_r * h) ∧
        (∀ (T : ℕ) (_hT : 1 ≤ T)
            (π : Matrix (Fin 2) (Fin (T + 1)) ℝ → Matrix (Fin 1) (Fin T) ℝ),
            IsCausalPolicy π → tolerance κ T π A_h slowActB ≤ β * min 1 (h * T)) ∧
        c_Γ ≤ tolerance κ (1 * N) (predeterminedPolicy (holdInput 1 N)) A_h slowActB ∧
        c_Γ / C_Γ ≤
          tolerance κ (1 * N) (predeterminedPolicy (holdInput 1 N)) A_h slowActB /
            oracleTolerance A_h slowActB := by
  have hν : controllabilityDepth slowActG slowActB = 2 := controllabilityDepth_slowAct
  obtain ⟨_, _, _, _, c₃, C₃, c_att, C_Γ, β, h₀,
    _, _, _, _, hc₃, hC₃, hc_att, hC_Γ, hβ, hh₀, hdur⟩ :=
    theorem_duration isControllable_slowAct (by omega) hκ
  refine ⟨c₃, C₃, c_att, C_Γ, c₃ / C_Γ, C₃ / c_att, β, h₀,
    hc₃, hC₃, hc_att, hC_Γ, div_pos hc₃ hC_Γ, div_pos hC₃ hc_att, hβ, hh₀, fun h hh ↦ ?_⟩
  have hh0 : 0 < h := hh.1
  have hd := hdur h hh
  dsimp only at hd
  rw [hν, show (2 : ℕ) - 1 = 1 by decide, pow_one] at hd
  have hm_bd := hd.2.2.1
  have hΓ_bd := hd.2.2.2.1
  have hobs := hd.2.2.2.2.1
  have hatt := hd.2.2.2.2.2.1
  have hΓ_pos : 0 < oracleTolerance (slowStateMatrix slowActG h) slowActB :=
    lt_of_lt_of_le hc_att hΓ_bd.1
  have hr_lo : c₃ / C_Γ * h ≤
      measPulseTolerance κ (slowStateMatrix slowActG h) slowActB /
        oracleTolerance (slowStateMatrix slowActG h) slowActB := by
    rw [le_div_iff₀ hΓ_pos]
    calc c₃ / C_Γ * h * oracleTolerance (slowStateMatrix slowActG h) slowActB
        ≤ c₃ / C_Γ * h * C_Γ := by
          refine mul_le_mul_of_nonneg_left hΓ_bd.2 (by positivity)
      _ = c₃ * h := by field_simp [hC_Γ.ne']
      _ ≤ measPulseTolerance κ (slowStateMatrix slowActG h) slowActB := hm_bd.1
  have hr_hi :
      measPulseTolerance κ (slowStateMatrix slowActG h) slowActB /
          oracleTolerance (slowStateMatrix slowActG h) slowActB ≤ C₃ / c_att * h := by
    rw [div_le_iff₀ hΓ_pos]
    calc measPulseTolerance κ (slowStateMatrix slowActG h) slowActB
        ≤ C₃ * h := hm_bd.2
      _ = C₃ / c_att * h * c_att := by field_simp [hc_att.ne']
      _ ≤ C₃ / c_att * h * oracleTolerance (slowStateMatrix slowActG h) slowActB := by
          refine mul_le_mul_of_nonneg_left hΓ_bd.1 (by positivity)
  have hr_att : c_att / C_Γ ≤
      tolerance κ (1 * Nat.ceil (1 / h)) (predeterminedPolicy (holdInput 1 (Nat.ceil (1 / h))))
        (slowStateMatrix slowActG h) slowActB /
        oracleTolerance (slowStateMatrix slowActG h) slowActB := by
    rw [le_div_iff₀ hΓ_pos]
    calc c_att / C_Γ * oracleTolerance (slowStateMatrix slowActG h) slowActB
        ≤ c_att / C_Γ * C_Γ := by
          refine mul_le_mul_of_nonneg_left hΓ_bd.2 (by positivity)
      _ = c_att := div_mul_cancel₀ c_att hC_Γ.ne'
      _ ≤ tolerance κ (1 * Nat.ceil (1 / h))
            (predeterminedPolicy (holdInput 1 (Nat.ceil (1 / h))))
            (slowStateMatrix slowActG h) slowActB := hatt
  have hobs' : ∀ (T : ℕ) (_hT : 1 ≤ T)
      (π : Matrix (Fin 2) (Fin (T + 1)) ℝ → Matrix (Fin 1) (Fin T) ℝ),
      IsCausalPolicy π →
      tolerance κ T π (slowActA h) slowActB ≤ β * min 1 (h * (T : ℝ)) := fun T hT π hπ ↦ by
    rw [slowActA_def]
    simpa only [pow_one] using hobs T hT π hπ
  rw [← slowActA_def] at hm_bd hΓ_bd hr_lo hr_hi hatt hr_att
  exact ⟨hm_bd, hΓ_bd, ⟨hr_lo, hr_hi⟩, hobs', hatt, hr_att⟩

end SlowActuation

/-! ### 3. Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section JointHypothesisWitnesses

private lemma rank_fromCols_exact_weakLink :
    (prevBlock (stateTrajMat (weakLinkA (1 / 2)) weakLinkB (exactPulseInput 2 1) 0)).rank = 2 :=
  exactPulseInput_prevBlock_rank_eq (isControllable_weakLink (by norm_num))

private lemma rank_fromRows_meas_weakLink :
    (Matrix.fromRows
      (prevBlock (stateTrajMat (weakLinkA (1 / 2)) weakLinkB (measPulseInput 2 1) 0))
      (measPulseInput 2 1)).rank = 2 + (measPulseInput 2 1).rank :=
  measPulseInput_fromRows_rank_eq (isControllable_weakLink (by norm_num))

/-- Unconditional non-degenerate `2 × 2` witness for `exact_record_certifiable_iff_rank_eq` and
`measured_record_certifiable_iff_rank_eq` (Theorem 1) using `(weakLinkA (1/2), weakLinkB)`. -/
theorem witness_theorem_information :
    let A := weakLinkA (1 / 2)
    let B := weakLinkB
    let Ue := exactPulseInput 2 1
    let Um := measPulseInput 2 1
    A.IsControllable B ∧
    (∃ δw > 0, IsCertifiable (compatibilitySet δw 0 (stateTrajMat A B Ue 0) Ue)) ∧
    (∃ δw > 0, ∃ δv > 0, IsCertifiable (compatibilitySet δw δv (stateTrajMat A B Um 0) Um)) := by
  have hctrl : (weakLinkA (1 / 2)).IsControllable weakLinkB :=
    isControllable_weakLink (by norm_num)
  exact ⟨hctrl,
    (exact_record_certifiable_iff_rank_eq _ _ _).mpr rank_fromCols_exact_weakLink,
    (measured_record_certifiable_iff_rank_eq _ _ _).mpr rank_fromRows_meas_weakLink⟩

/-- Unconditional non-degenerate `2 × 2` witness for `theorem_minimal` (Theorem 2) at
`n = 2, m = 1`, with explicit disjoint intervals in `(0, 1)`. -/
theorem witness_theorem_minimal :
    let a : Fin 2 → ℝ := ![1 / 5, 3 / 5]
    let b : Fin 2 → ℝ := ![2 / 5, 4 / 5]
    IsUniversalPredetermined (n := 2) 0 (exactPulseInput 2 1) ∧
    IsUniversalPredetermined (n := 2) 1 (measPulseInput 2 1) ∧
    (∀ i, 0 < a i ∧ a i < b i ∧ b i < 1) ∧
    Pairwise (fun i j ↦ Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) := by
  refine ⟨(theorem_minimal 2 1).1, (theorem_minimal 2 1).2.1 1 zero_le_one, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num
  · intro i j hne
    rw [Set.disjoint_left]
    intro x hxi hxj
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith

/-- Unconditional non-degenerate `2 × 2` witness for `lemma_margin` (Lemma 3) on the error-free
pulse record of `(weakLinkA (1/2), weakLinkB)`. -/
theorem witness_lemma_margin :
    let A := weakLinkA (1 / 2)
    let B := weakLinkB
    let U := exactPulseInput 2 1
    let X := prevBlock (stateTrajMat A B U 0)
    let Y := nextBlock (stateTrajMat A B U 0)
    0 < recordMargin X Y ∧
    (algCompatibilitySet (recordMargin X Y / 2) X Y U).Nonempty ∧
    IsCertificate (algCompatibilitySet (recordMargin X Y / 2) X Y U)
      (exactRecordCertificate X Y U (recordMargin X Y / 2)).1
      (exactRecordCertificate X Y U (recordMargin X Y / 2)).2 ∧
    IsCertifiable (algCompatibilitySet (recordMargin X Y / 2) X Y U) := by
  let A := weakLinkA (1 / 2)
  let B := weakLinkB
  let U := exactPulseInput 2 1
  let X := prevBlock (stateTrajMat A B U 0)
  let Y := nextBlock (stateTrajMat A B U 0)
  have hfit : Y = A * X + B * U := by
    simpa only [X, Y, add_zero] using nextBlock_stateTrajMat A B U 0
  obtain ⟨δw, hδw, hcert⟩ := (exact_record_certifiable_iff_rank_eq A B U).mpr
    rank_fromCols_exact_weakLink
  have halg : IsCertifiable (algCompatibilitySet δw X Y U) := by
    refine hcert.mono_subset ⟨(A, B), ?_⟩ fun p hp ↦ ?_
    · rw [mem_algCompatibilitySet_iff, hfit, add_sub_cancel_left, sub_self, norm_zero]
      exact hδw.le
    · rw [compatibilitySet_zero_eq_algCompatibilitySet δw (stateTrajMat_zero A B U 0) U]
      exact hp
  have hmargin_pos : 0 < recordMargin X Y :=
    lt_trans hδw (((lemma_margin X Y U).2.1 hδw.le hfit).mp halg)
  have hne : (algCompatibilitySet (recordMargin X Y / 2) X Y U).Nonempty :=
    ⟨(A, B), by
      rw [mem_algCompatibilitySet_iff, hfit, add_sub_cancel_left, sub_self, norm_zero, ← hfit]
      exact (half_pos hmargin_pos).le⟩
  have hres := (lemma_margin X Y U).1 hne (half_pos hmargin_pos).le (half_lt_self hmargin_pos)
  exact ⟨hmargin_pos, hne, hres.1, hres.2⟩

/-- Unconditional non-degenerate `2 × 2` witness for `lemma_measured` (Lemma 4) on the
error-free measured pulse record of `(weakLinkA (1/2), weakLinkB)`. -/
theorem witness_lemma_measured :
    let A := weakLinkA (1 / 2)
    let B := weakLinkB
    let U := measPulseInput 2 1
    let x := stateTrajMat A B U 0
    let X := prevBlock x
    let Y := nextBlock x
    let Yhat := lsFitY X Y U
    let η := enclosureRadius 0 0 X Y U
    (compatibilitySet 0 0 x U).Nonempty ∧
    0 < sigmaPerp X U ∧
    η < recordMargin X Yhat ∧
    IsCertificate (compatibilitySet 0 0 x U)
      (exactRecordCertificate X Yhat U η).1
      (exactRecordCertificate X Yhat U η).2 ∧
    IsCertifiable (compatibilitySet 0 0 x U) := by
  let A := weakLinkA (1 / 2)
  let B := weakLinkB
  let U := measPulseInput 2 1
  let x := stateTrajMat A B U 0
  let X := prevBlock x
  let Y := nextBlock x
  have hσ : 0 < sigmaPerp X U := by
    rw [sigmaPerp_pos_iff_rank_eq]
    simpa only [regressorMat_def, x, X] using rank_fromRows_meas_weakLink
  have hne : (compatibilitySet 0 0 x U).Nonempty :=
    ⟨(A, B), mem_compatibilitySet_iff.mpr ⟨x, 0, 0, stateTrajMat_zero A B U 0,
      by simpa only [add_zero] using nextBlock_stateTrajMat A B U 0, (add_zero x).symm,
      by simp, by simp⟩⟩
  have hfit : Y = A * X + B * U := by
    simpa only [x, X, Y, add_zero] using nextBlock_stateTrajMat A B U 0
  obtain ⟨δw, hδw, δv, hδv, hcert⟩ := (measured_record_certifiable_iff_rank_eq A B U).mpr
    rank_fromRows_meas_weakLink
  have hcert0 : IsCertifiable (compatibilitySet 0 0 x U) :=
    hcert.mono_subset hne (compatibilitySet_mono hδw.le hδv.le x U)
  have halg0 : IsCertifiable (algCompatibilitySet 0 X Y U) := by
    refine hcert0.mono_subset ⟨(A, B), ?_⟩ fun p hp ↦ ?_
    · rw [mem_algCompatibilitySet_iff, hfit, add_sub_cancel_left, sub_self, norm_zero]
    · rw [compatibilitySet_zero_eq_algCompatibilitySet 0 (stateTrajMat_zero A B U 0) U]
      exact hp
  have hm0 : 0 < recordMargin X Y :=
    ((lemma_margin X Y U).2.1 le_rfl hfit).mp halg0
  have hη0 : enclosureRadius 0 0 X Y U = 0 := by
    rw [enclosureRadius_def]; simp
  have hlsY : lsFitY X Y U = Y := by
    rw [lsFitY_def, lsFitAB_def]
    let Z := regressorMat X U
    have hY_fit : Y = Matrix.fromCols A B * Z := by
      rw [hfit]
      simp [Z, regressorMat_def, Matrix.fromCols_mul_fromRows]
    calc (Y * Z.pinv) * Z = (Matrix.fromCols A B * Z * Z.pinv) * Z := by rw [hY_fit]
      _ = Matrix.fromCols A B * (Z * Z.pinv * Z) := by simp only [Matrix.mul_assoc]
      _ = Matrix.fromCols A B * Z := by rw [Matrix.mul_pinv_mul_self]
      _ = Y := hY_fit.symm
  have hη_lt : enclosureRadius 0 0 X Y U < recordMargin X (lsFitY X Y U) := by
    simpa only [hlsY, hη0] using hm0
  have hlm := (lemma_measured le_rfl le_rfl hne hσ).2.2.2 hη_lt
  exact ⟨hne, hσ, hη_lt, hlm.1, hlm.2⟩

/-- Unconditional non-degenerate `2 × 2` witness for `theorem_competitive` (Theorem 3) on both
`(weakLinkA (1/2), weakLinkB)` (`ρ = 0`, `b_∂ = 1`) and `(oscA 2, oscB)` (`ρ = 1`, `b_∂ = √2`). -/
theorem witness_theorem_competitive :
    ((weakLinkA (1 / 2)).IsControllable weakLinkB ∧
      (weakLinkA (1 / 2)).realSpectralRadius ≤ 1 ∧
      1 ≤ boundaryMargin (weakLinkA (1 / 2))) ∧
    ((oscA 2).IsControllable oscB ∧
      (oscA 2).realSpectralRadius ≤ 1 ∧
      1 ≤ boundaryMargin (oscA 2)) ∧
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      α * Matrix.leastSingularValue (Matrix.controllabilityMatrix (oscA 2) oscB) / 1 ≤
        measPulseTolerance 1 (oscA 2) oscB ∧
      measPulseTolerance 1 (oscA 2) oscB ≤ oracleTolerance (oscA 2) oscB ∧
      oracleTolerance (oscA 2) oscB ≤
        Real.sqrt 1 * β * Matrix.leastSingularValue (Matrix.controllabilityMatrix (oscA 2) oscB)
          := by
  have hw_ctrl : (weakLinkA (1 / 2)).IsControllable weakLinkB :=
    isControllable_weakLink (by norm_num)
  have hw_rho : (weakLinkA (1 / 2)).realSpectralRadius ≤ 1 := by
    rw [realSpectralRadius_weakLink]; exact zero_le_one
  have hw_bd : 1 ≤ boundaryMargin (weakLinkA (1 / 2)) := by
    rw [boundaryMargin_weakLink (by norm_num)]
  have ho_ctrl : (oscA 2).IsControllable oscB := isControllable_oscA (by norm_num)
  have ho_rho : (oscA 2).realSpectralRadius ≤ 1 := by
    rw [realSpectralRadius_oscA (by norm_num)]
  have ho_bd : 1 ≤ boundaryMargin (oscA 2) := by
    rw [boundaryMargin_oscA (by norm_num)]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  obtain ⟨α, hα, _, hcomp⟩ := theorem_competitive 2 1 (M := 1) zero_le_one
  obtain ⟨β, hβ, _, hchain⟩ := hcomp (b₀ := 1) zero_lt_one
  have hc := hchain (κ := 1) zero_le_one (oscA 2) oscB ho_ctrl ho_rho ho_bd
  refine ⟨⟨hw_ctrl, hw_rho, hw_bd⟩, ⟨ho_ctrl, ho_rho, ho_bd⟩, α, β, hα, hβ, ?_, hc.2.1, ?_⟩
  · simpa using hc.1
  · simpa using hc.2.2.2.1

/-- Unconditional non-degenerate `2 × 2` witness for `corollary_stable` (Corollary 1) on
`(slowActA (1/4), slowActB)` (`ρ = 3/4 < 1`). -/
theorem witness_corollary_stable :
    let A := slowActA (1 / 4)
    let B := slowActB
    A.IsControllable B ∧
    A.realSpectralRadius ≤ (3 / 4 : ℝ) ∧
    (3 / 4 : ℝ) < 1 ∧
    oracleTolerance A B ≤
      Real.sqrt (1 * (((2 * (minpoly ℝ A).natDegree - 2).choose
          ((minpoly ℝ A).natDegree - 1) : ℕ) : ℝ)) *
        Matrix.leastSingularValue (controllabilityBlock A B (minpoly ℝ A).natDegree) /
        (1 - (3 / 4 : ℝ)) ^ ((minpoly ℝ A).natDegree - 1) ∧
    0 < Matrix.leastSingularValue (controllabilityBlock A B (minpoly ℝ A).natDegree) := by
  have hctrl_A : (slowActA (1 / 4)).IsControllable slowActB := by
    rw [Matrix.isControllable_iff_posDef_controllabilityGramian_card, Fintype.card_fin,
      ← controllabilityMatrix_mul_transpose,
        ← Matrix.leastSingularValue_pos_iff_posDef_mul_transpose,
      leastSingularValue_controllabilityMatrix_eq,
      Matrix.leastSingularValue_pos_iff_rank_eq_card, Fintype.card_fin]
    have hcol : ∀ q : Fin 2 → ℝ,
        (controllabilityBlock (slowActA (1 / 4)) slowActB 2)ᵀ *ᵥ q = 0 → q = 0 := by
      intro q hq
      have h0 := congrFun hq (0, 0)
      have h1 := congrFun hq (1, 0)
      simp only [Matrix.mulVec_transpose, vecMul, dotProduct, Fin.sum_univ_two,
        controllabilityBlock_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
        Matrix.one_mul, slowActA_eq_of, slowActB_def, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
      have h0' : q 0 + q 1 = 0 := by linarith
      have h1' : (3 / 4 : ℝ) * q 0 + (1 / 2 : ℝ) * q 1 = 0 := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one] at h1
        linarith
      ext i
      fin_cases i <;> simp <;> linarith
    refine (Matrix.leastSingularValue_pos_iff_rank_eq_card _).mp ?_
    rw [Matrix.leastSingularValue_pos_iff_posDef_mul_transpose]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      ((Matrix.posSemidef_mul_transpose_self _).isHermitian) fun q hq ↦ ?_
    have hne : (controllabilityBlock (slowActA (1 / 4)) slowActB 2)ᵀ *ᵥ q ≠ 0 := mt (hcol q) hq
    have hnorm : 0 < ‖WithLp.toLp 2
        ((controllabilityBlock (slowActA (1 / 4)) slowActB 2)ᵀ *ᵥ q)‖ ^ 2 := by
      refine sq_pos_of_ne_zero (mt (fun h ↦ ?_) hne)
      rw [norm_eq_zero] at h
      exact congrArg WithLp.ofLp h
    have heq : q ⬝ᵥ (controllabilityBlock (slowActA (1 / 4)) slowActB 2 *
        (controllabilityBlock (slowActA (1 / 4)) slowActB 2)ᵀ) *ᵥ q =
        ‖WithLp.toLp 2 ((controllabilityBlock (slowActA (1 / 4)) slowActB 2)ᵀ *ᵥ q)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc q ⬝ᵥ (controllabilityBlock (slowActA (1 / 4)) slowActB 2 *
            (controllabilityBlock (slowActA (1 / 4)) slowActB 2)ᵀ) *ᵥ q
          = (q ᵥ* controllabilityBlock (slowActA (1 / 4)) slowActB 2) ⬝ᵥ
              ((controllabilityBlock (slowActA (1 / 4)) slowActB 2)ᵀ *ᵥ q) := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = ((controllabilityBlock (slowActA (1 / 4)) slowActB 2)ᵀ *ᵥ q) ⬝ᵥ
              ((controllabilityBlock (slowActA (1 / 4)) slowActB 2)ᵀ *ᵥ q) := by
            rw [← Matrix.mulVec_transpose]
        _ = ∑ p : Fin 2 × Fin 1,
              ‖WithLp.toLp 2
                ((controllabilityBlock (slowActA (1 / 4)) slowActB 2)ᵀ *ᵥ q) p‖ ^ 2 := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs, sq]
    simpa only [star_trivial, heq] using hnorm
  have hρ : (slowActA (1 / 4)).realSpectralRadius ≤ (3 / 4 : ℝ) := by
    rw [realSpectralRadius_slowAct (by norm_num) (by norm_num)]
    norm_num
  have hcor := corollary_stable (m := 1) hctrl_A hρ (by norm_num)
  refine ⟨hctrl_A, hρ, by norm_num, ?_, hcor.2⟩
  simpa only [Nat.cast_one] using hcor.1

/-- Unconditional non-degenerate `2 × 2` witness for `theorem_duration` (Theorem 4) on
`(slowActG, slowActB)` at `κ = 1`. -/
theorem witness_theorem_duration :
    slowActG.IsControllable slowActB ∧
    2 ≤ controllabilityDepth slowActG slowActB ∧
    (0 : ℝ) ≤ 1 ∧
    ∃ c_att h₀ : ℝ, 0 < c_att ∧ 0 < h₀ ∧
      ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
        c_att ≤ oracleTolerance (slowActA h) slowActB := by
  have hν : controllabilityDepth slowActG slowActB = 2 := controllabilityDepth_slowAct
  obtain ⟨_, _, _, _, _, _, c_att, _, _, h₀,
    _, _, _, _, _, _, hc_att, _, _, hh₀, hdur⟩ :=
    theorem_duration isControllable_slowAct (by omega) (zero_le_one : (0 : ℝ) ≤ 1)
  refine ⟨isControllable_slowAct, by omega, zero_le_one, c_att, h₀, hc_att, hh₀, fun h hh ↦ ?_⟩
  simpa only [slowActA_def] using (hdur h hh).2.2.2.1.1

end JointHypothesisWitnesses

end Papers.arxiv_2610_02187
