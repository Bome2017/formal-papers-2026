module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergi Burniol Clotet, Françoise Dal'Bo,
   Sergio Herrero Vila, "Bellis strong stable sets on infinite hyperbolic surfaces",
   arXiv:2604.02649, https://arxiv.org/abs/2604.02649. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02649.Defs
public import Papers.arxiv_2604_02649.NestedSequence

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint

/-!
# Concrete Schottky / Flute Ping-Pong Witness for Nested Sequences

Constructs an explicit infinite Schottky (flute) sequence `schottkyGen : ℕ → PSL(2, ℝ)`
witnessing the non-vacuity of `IsNestedSequence` and the hypotheses of Theorem :
* Lengths `schottkyLen n := 1 / 2 ^ (n + 2)` strictly decreasing to `0`, Ping-Pong ratio
  `schottkyK n ∈ (0, 1/4)`, centers `schottkyCenter n ≥ 2`, and `0 < r₀ < c₀ < R₀ < r₁ < ...`.
* Explicit generators `schottkySL n : SL(2, ℝ)` and `schottkyGen n : PSL(2, ℝ)` conjugated to
  `dilation (schottkyLen n)` by `axisMatrix` (`schottkySL_eq_conj`), proving hyperbolicity,
  fixed points `±schottkyCenter n`, translation length `schottkyLen n`, and `tildeU0` crossing.
* Ping-Pong dynamics on `OnePoint ℝ` proving `discreteTopology_closure_schottkyGen`,
  `isNestedSequence_schottkyGen`, and `pairwise_distinct_schottkyAxes`.

## Main declarations
`schottkyLen`, `schottkyK`, `schottkyCenter`, `schottkySL`, `schottkyGen`,
`isHyperbolic_schottkyGen`, `repellingFixedPoint_schottkyGen`, `attractingFixedPoint_schottkyGen`,
`translationLength_schottkyGen`, `discreteTopology_closure_schottkyGen`,
`isNestedSequence_schottkyGen`, `pairwise_distinct_schottkyAxes`.

## Source correspondence
Non-vacuity witness for Definition  (`STRONG_STABLE_SETS.tex:317-335`)
and Theorem  (`STRONG_STABLE_SETS.tex:147-153`).

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2604_02649

open Filter Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real
open Matrix.ProjectiveSpecialLinearGroup (mk_smul_infty_eq_coe_iff mk_smul_infty_eq_infty_iff
  mk_smul_zero_eq_coe_iff mk_smul_zero_eq_infty_iff)
open Matrix.SpecialLinearGroup (abs_le_dist_conj_dilation_smul coe_dilation dilation
  dist_conj_dilation_smul_smul_I)
open TauCeti.UpperHalfPlane (IsHyperbolic attractingFixedPoint
  attractingFixedPoint_eq_of_conj_dilation dist_smul_eq_translationLength_of_mem_axis geodesicLine
  geodesicLine_injective geodesicLine_one_apply geodesicLine_zero hyperbolicAxis
  hyperbolicAxis_smul_infty hyperbolicAxis_smul_zero isHyperbolic_def
  mem_range_geodesicLine_iff_sideForm_eq_zero repellingFixedPoint
  repellingFixedPoint_eq_of_conj_dilation sideForm sideForm_mk sideForm_one
  smul_attractingFixedPoint smul_range_geodesicLine smul_repellingFixedPoint translationLength
  translationLength_le_dist_smul)

/-! ### 1. Nested Parameters and Interval Bounds -/

/-- Translation lengths $\ell_n = 2^{-(n+2)}$ for the Schottky witness. -/
def schottkyLen (n : ℕ) : ℝ := 1 / (2 : ℝ) ^ (n + 2)
/-- Definitional unfolding of `schottkyLen`. -/
theorem schottkyLen_def : schottkyLen = fun n : ℕ ↦ 1 / (2 : ℝ) ^ (n + 2) := by rfl
/-- Pointwise formula for `schottkyLen`. -/
theorem schottkyLen_apply (n : ℕ) : schottkyLen n = 1 / (2 : ℝ) ^ (n + 2) := by rfl
theorem schottkyLen_pos (n : ℕ) : 0 < schottkyLen n := by rw [schottkyLen_apply]; positivity

theorem schottkyLen_lt_one (n : ℕ) : schottkyLen n < 1 := by
  rw [schottkyLen_apply, div_lt_one (by positivity)]
  exact one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)

theorem schottkyLen_strictAnti : StrictAnti schottkyLen := fun _ _ hmn ↦ by
  simp only [schottkyLen_apply]
  exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))

theorem tendsto_schottkyLen : Tendsto schottkyLen atTop (𝓝 0) := by
  have hmul : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  refine hmul.congr fun n ↦ ?_
  rw [schottkyLen_apply, pow_add, one_div, one_div, one_div, mul_inv, inv_pow]; norm_num; ring

/-- Ping-Pong ratio $k_n = \frac{\sinh(\ell_n/2)}{4\cosh(\ell_n/2)} \in (0, 1/4)$. -/
def schottkyK (n : ℕ) : ℝ :=
  Real.sinh (schottkyLen n / 2) / (4 * Real.cosh (schottkyLen n / 2))
/-- Definitional unfolding of `schottkyK`. -/
theorem schottkyK_def :
    schottkyK = fun n : ℕ ↦
      Real.sinh (schottkyLen n / 2) / (4 * Real.cosh (schottkyLen n / 2)) := by rfl
/-- Pointwise formula for `schottkyK`. -/
theorem schottkyK_apply (n : ℕ) :
    schottkyK n = Real.sinh (schottkyLen n / 2) / (4 * Real.cosh (schottkyLen n / 2)) := by rfl
theorem schottkyK_pos (n : ℕ) : 0 < schottkyK n := by
  rw [schottkyK_apply]
  exact div_pos (Real.sinh_pos_iff.mpr (half_pos (schottkyLen_pos n)))
    (mul_pos (by norm_num) (Real.cosh_pos _))

theorem schottkyK_lt_quarter (n : ℕ) : schottkyK n < 1 / 4 := by
  rw [schottkyK_apply, div_lt_div_iff₀ (mul_pos (by norm_num) (Real.cosh_pos _)) (by norm_num)]
  rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-(schottkyLen n / 2))]

theorem two_mul_schottkyK_div_lt (n : ℕ) :
    2 * schottkyK n / (1 + schottkyK n ^ 2) <
      Real.sinh (schottkyLen n / 2) / Real.cosh (schottkyLen n / 2) := by
  have hk : 0 < schottkyK n := schottkyK_pos n
  have ht : Real.sinh (schottkyLen n / 2) / Real.cosh (schottkyLen n / 2) = 4 * schottkyK n := by
    rw [schottkyK_apply]; field_simp [(Real.cosh_pos _).ne']
  rw [ht, div_lt_iff₀ (by positivity)]; nlinarith [sq_pos_of_pos hk]

/-- Centers $c_n > 0$ of the Schottky axes $(-c_n, c_n)$. -/
def schottkyCenter : ℕ → ℝ
  | 0 => 2
  | n + 1 => (schottkyCenter n / schottkyK n + 1) / schottkyK (n + 1)
@[simp] theorem schottkyCenter_zero : schottkyCenter 0 = 2 := by rfl
@[simp] theorem schottkyCenter_succ (n : ℕ) :
    schottkyCenter (n + 1) = (schottkyCenter n / schottkyK n + 1) / schottkyK (n + 1) := by rfl

/-- Inner Ping-Pong endpoint $r_n = c_n k_n$. -/
def schottkyInner (n : ℕ) : ℝ := schottkyCenter n * schottkyK n
/-- Pointwise formula for `schottkyInner`. -/
theorem schottkyInner_apply (n : ℕ) : schottkyInner n = schottkyCenter n * schottkyK n := by rfl

/-- Outer Ping-Pong endpoint $R_n = c_n / k_n$. -/
def schottkyOuter (n : ℕ) : ℝ := schottkyCenter n / schottkyK n
/-- Pointwise formula for `schottkyOuter`. -/
theorem schottkyOuter_apply (n : ℕ) : schottkyOuter n = schottkyCenter n / schottkyK n := by rfl

theorem two_le_schottkyCenter (n : ℕ) : 2 ≤ schottkyCenter n := by
  induction n with
  | zero => simp
  | succ n _ =>
    rw [schottkyCenter_succ, le_div_iff₀ (schottkyK_pos (n + 1))]
    have := schottkyK_pos n; have := schottkyK_lt_quarter (n + 1)
    nlinarith [div_pos (by positivity : 0 < schottkyCenter n) (schottkyK_pos n)]

theorem schottkyCenter_pos (n : ℕ) : 0 < schottkyCenter n :=
  lt_of_lt_of_le (by norm_num) (two_le_schottkyCenter n)
theorem log_schottkyCenter_pos (n : ℕ) : 0 < Real.log (schottkyCenter n) :=
  Real.log_pos (lt_of_lt_of_le (by norm_num) (two_le_schottkyCenter n))
theorem schottkyInner_pos (n : ℕ) : 0 < schottkyInner n :=
  mul_pos (schottkyCenter_pos n) (schottkyK_pos n)
theorem schottkyInner_lt_center (n : ℕ) : schottkyInner n < schottkyCenter n := by
  rw [schottkyInner_apply]; nlinarith [schottkyCenter_pos n, schottkyK_lt_quarter n]
theorem schottkyCenter_lt_outer (n : ℕ) : schottkyCenter n < schottkyOuter n := by
  rw [schottkyOuter_apply, lt_div_iff₀ (schottkyK_pos n)]
  nlinarith [schottkyCenter_pos n, schottkyK_lt_quarter n]
theorem schottkyInner_succ (n : ℕ) : schottkyInner (n + 1) = schottkyOuter n + 1 := by
  rw [schottkyInner_apply, schottkyCenter_succ, schottkyOuter_apply,
    div_mul_cancel₀ _ (schottkyK_pos (n + 1)).ne']
theorem schottkyOuter_lt_inner_succ (n : ℕ) : schottkyOuter n < schottkyInner (n + 1) := by
  rw [schottkyInner_succ]; linarith

theorem schottkyInner_strictMono : StrictMono schottkyInner :=
  strictMono_nat_of_lt_succ fun n ↦ (schottkyInner_lt_center n).trans
    ((schottkyCenter_lt_outer n).trans (schottkyOuter_lt_inner_succ n))
theorem schottkyOuter_strictMono : StrictMono schottkyOuter :=
  strictMono_nat_of_lt_succ fun n ↦ (schottkyOuter_lt_inner_succ n).trans
    ((schottkyInner_lt_center (n + 1)).trans (schottkyCenter_lt_outer (n + 1)))
theorem schottkyCenter_strictMono : StrictMono schottkyCenter :=
  strictMono_nat_of_lt_succ fun n ↦ (schottkyCenter_lt_outer n).trans
    ((schottkyOuter_lt_inner_succ n).trans (schottkyInner_lt_center (n + 1)))
theorem schottkyOuter_lt_inner_of_lt {m n : ℕ} (hmn : m < n) :
    schottkyOuter m < schottkyInner n :=
  (schottkyOuter_lt_inner_succ m).trans_le (schottkyInner_strictMono.monotone hmn)

/-! ### 2. Explicit Generators and Hyperbolic Normal Form -/

/-- Explicit `SL(2, ℝ)` generator with axis $(-c_n, c_n)$ and translation length $\ell_n$. -/
def schottkySL (n : ℕ) : SL(2, ℝ) :=
  let ch := Real.cosh (schottkyLen n / 2); let sh := Real.sinh (schottkyLen n / 2)
  let c := schottkyCenter n
  ⟨!![ch, c * sh; sh / c, ch], by
    have hc : c ≠ 0 := (schottkyCenter_pos n).ne'
    have hid := Real.cosh_sq_sub_sinh_sq (schottkyLen n / 2)
    simp only [Matrix.det_fin_two_of]; field_simp [hc]; linarith⟩

@[simp] theorem coe_schottkySL (n : ℕ) :
    (schottkySL n : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.cosh (schottkyLen n / 2), schottkyCenter n * Real.sinh (schottkyLen n / 2);
         Real.sinh (schottkyLen n / 2) / schottkyCenter n, Real.cosh (schottkyLen n / 2)] :=
  by rfl

/-- Explicit `PSL(2, ℝ)` generator $\gamma_n = [\mathrm{schottkySL}(n)]$. -/
def schottkyGen (n : ℕ) : PSL(2, ℝ) := (schottkySL n : PSL(2, ℝ))

/-- Definitional unfolding of `schottkyGen`. -/
theorem schottkyGen_def (n : ℕ) : schottkyGen n = (schottkySL n : PSL(2, ℝ)) := by rfl

private lemma neg_schottkyCenter_lt (n : ℕ) : -schottkyCenter n < schottkyCenter n :=
  by linarith [schottkyCenter_pos n]

theorem schottkySL_eq_conj (n : ℕ) (h_neg_pos : -schottkyCenter n < schottkyCenter n) :
    schottkyGen n =
      ((axisMatrix h_neg_pos : SL(2, ℝ)) : PSL(2, ℝ)) *
        ((dilation (schottkyLen n) : SL(2, ℝ)) : PSL(2, ℝ)) *
        ((axisMatrix h_neg_pos : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ := by
  rw [schottkyGen_def, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  congr 1; apply Subtype.ext
  have hc : schottkyCenter n ≠ 0 := (schottkyCenter_pos n).ne'
  have hc0 : 0 ≤ schottkyCenter n := (schottkyCenter_pos n).le
  have hsc : Real.sqrt (schottkyCenter n) ≠ 0 := (Real.sqrt_pos.mpr (schottkyCenter_pos n)).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_schottkySL, coe_axisMatrix, coe_dilation, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.adjugate_fin_two, Real.cosh_eq, Real.sinh_eq] <;>
    field_simp [hc, hsc, hs2] <;>
    rw [Real.sq_sqrt (mul_nonneg hc0 (by norm_num))] <;> ring

theorem isHyperbolic_schottkyGen : ∀ n : ℕ, IsHyperbolic (schottkyGen n) := fun n ↦
  (isHyperbolic_def _).2
    ⟨_, schottkyLen n, schottkyLen_pos n, schottkySL_eq_conj n (neg_schottkyCenter_lt n)⟩

theorem repellingFixedPoint_schottkyGen (n : ℕ) :
    repellingFixedPoint (isHyperbolic_schottkyGen n) = ((-schottkyCenter n : ℝ) : OnePoint ℝ) := by
  rw [repellingFixedPoint_eq_of_conj_dilation (schottkyLen_pos n)
    (schottkySL_eq_conj n (neg_schottkyCenter_lt n)) (isHyperbolic_schottkyGen n),
    mk_smul_zero_eq_coe_iff]
  have hs0 := (Real.sqrt_pos.mpr (sub_pos.mpr (neg_schottkyCenter_lt n))).ne'
  simp only [coe_axisMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  refine ⟨by positivity, ?_⟩; field_simp [hs0]

theorem attractingFixedPoint_schottkyGen (n : ℕ) :
    attractingFixedPoint (isHyperbolic_schottkyGen n) = (schottkyCenter n : OnePoint ℝ) := by
  rw [attractingFixedPoint_eq_of_conj_dilation (schottkyLen_pos n)
    (schottkySL_eq_conj n (neg_schottkyCenter_lt n)) (isHyperbolic_schottkyGen n),
    mk_smul_infty_eq_coe_iff]
  have hs0 := (Real.sqrt_pos.mpr (sub_pos.mpr (neg_schottkyCenter_lt n))).ne'
  simp only [coe_axisMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  refine ⟨by positivity, ?_⟩; field_simp [hs0]

theorem translationLength_schottkyGen (n : ℕ) :
    translationLength (isHyperbolic_schottkyGen n) = schottkyLen n := by
  set hg := isHyperbolic_schottkyGen n
  set σ : PSL(2, ℝ) := ((axisMatrix (neg_schottkyCenter_lt n) : SL(2, ℝ)) : PSL(2, ℝ))
  have hconj := schottkySL_eq_conj n (neg_schottkyCenter_lt n)
  have h1 : dist (schottkyGen n • (σ • UpperHalfPlane.I)) (σ • UpperHalfPlane.I) =
      schottkyLen n := by
    rw [hconj, dist_conj_dilation_smul_smul_I σ (schottkyLen n), abs_of_pos (schottkyLen_pos n)]
  have h2 := h1 ▸ translationLength_le_dist_smul hg (σ • UpperHalfPlane.I)
  have h3 : dist (schottkyGen n • (hyperbolicAxis hg • UpperHalfPlane.I))
      (hyperbolicAxis hg • UpperHalfPlane.I) = translationLength hg := by
    rw [← geodesicLine_zero]; exact dist_smul_eq_translationLength_of_mem_axis hg ⟨0, rfl⟩
  have h4 := abs_le_dist_conj_dilation_smul σ (schottkyLen n) (hyperbolicAxis hg • UpperHalfPlane.I)
  rw [← hconj, abs_of_pos (schottkyLen_pos n), h3] at h4; linarith

theorem crossing_schottkyGen (n : ℕ) :
    geodesicLine tildeU0 (Real.log (schottkyCenter n)) ∈
      Set.range (geodesicLine (hyperbolicAxis (isHyperbolic_schottkyGen n))) := by
  rw [mem_range_axis_iff_im_sq_eq (isHyperbolic_schottkyGen n) (neg_schottkyCenter_lt n)
    (repellingFixedPoint_schottkyGen n) (attractingFixedPoint_schottkyGen n),
    tildeU0_def, geodesicLine_one_apply, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im,
    Real.exp_log (schottkyCenter_pos n)]; ring

/-! ### 3. Ping-Pong Sets and Dynamics on `OnePoint ℝ` -/

private def ppSet (p : ℕ × Bool) : Set (OnePoint ℝ) :=
  if p.2 then ((↑) : ℝ → OnePoint ℝ) '' Set.Ioo (schottkyInner p.1) (schottkyOuter p.1)
  else ((↑) : ℝ → OnePoint ℝ) '' Set.Ioo (-schottkyOuter p.1) (-schottkyInner p.1)

private lemma mem_ppSet_true_iff (n : ℕ) (x : OnePoint ℝ) :
    x ∈ ppSet (n, true) ↔ ∃ y ∈ Set.Ioo (schottkyInner n) (schottkyOuter n), (y : OnePoint ℝ) = x :=
  Iff.rfl
private lemma mem_ppSet_false_iff (n : ℕ) (x : OnePoint ℝ) :
    x ∈ ppSet (n, false) ↔
      ∃ y ∈ Set.Ioo (-schottkyOuter n) (-schottkyInner n), (y : OnePoint ℝ) = x := Iff.rfl

private lemma ppSet_disjoint {p q : ℕ × Bool} (hpq : p ≠ q) : Disjoint (ppSet p) (ppSet q) := by
  rw [Set.disjoint_left]; rintro x hxp hxq
  rcases p with ⟨m, bp⟩; rcases q with ⟨n, bq⟩; cases bp <;> cases bq
  · obtain ⟨y, hy, rfl⟩ := (mem_ppSet_false_iff m _).1 hxp
    obtain ⟨z, hz, hz_eq⟩ := (mem_ppSet_false_iff n _).1 hxq
    obtain rfl := OnePoint.coe_injective hz_eq
    rcases lt_or_gt_of_ne (fun h ↦ hpq (by simp [h]) : m ≠ n) with h | h <;>
      linarith [hy.1, hy.2, hz.1, hz.2, schottkyOuter_lt_inner_of_lt h]
  · obtain ⟨y, hy, rfl⟩ := (mem_ppSet_false_iff m _).1 hxp
    obtain ⟨z, hz, hz_eq⟩ := (mem_ppSet_true_iff n _).1 hxq
    obtain rfl := OnePoint.coe_injective hz_eq
    linarith [hy.2, hz.1, schottkyInner_pos m, schottkyInner_pos n]
  · obtain ⟨y, hy, rfl⟩ := (mem_ppSet_true_iff m _).1 hxp
    obtain ⟨z, hz, hz_eq⟩ := (mem_ppSet_false_iff n _).1 hxq
    obtain rfl := OnePoint.coe_injective hz_eq
    linarith [hy.1, hz.2, schottkyInner_pos m, schottkyInner_pos n]
  · obtain ⟨y, hy, rfl⟩ := (mem_ppSet_true_iff m _).1 hxp
    obtain ⟨z, hz, hz_eq⟩ := (mem_ppSet_true_iff n _).1 hxq
    obtain rfl := OnePoint.coe_injective hz_eq
    rcases lt_or_gt_of_ne (fun h ↦ hpq (by simp [h]) : m ≠ n) with h | h <;>
      linarith [hy.1, hy.2, hz.1, hz.2, schottkyOuter_lt_inner_of_lt h]

private lemma coe_notMem_ppSet_of_abs_lt {x : ℝ} (hx : |x| < schottkyInner 0) (p : ℕ × Bool) :
    (x : OnePoint ℝ) ∉ ppSet p := by
  intro hp
  have hr0 := schottkyInner_strictMono.monotone (Nat.zero_le p.1)
  rcases abs_lt.1 hx with ⟨hx1, hx2⟩; rcases p with ⟨n, b⟩; cases b
  · obtain ⟨y, hy, hyx⟩ := (mem_ppSet_false_iff n _).1 hp
    obtain rfl := OnePoint.coe_injective hyx; linarith [hy.2]
  · obtain ⟨y, hy, hyx⟩ := (mem_ppSet_true_iff n _).1 hp
    obtain rfl := OnePoint.coe_injective hyx; linarith [hy.1]

private lemma zero_notMem_ppSet (p : ℕ × Bool) : ((0 : ℝ) : OnePoint ℝ) ∉ ppSet p :=
  coe_notMem_ppSet_of_abs_lt (by simpa using schottkyInner_pos 0) p
private lemma center_mem_ppSet (n : ℕ) : (schottkyCenter n : OnePoint ℝ) ∈ ppSet (n, true) :=
  ⟨schottkyCenter n, ⟨schottkyInner_lt_center n, schottkyCenter_lt_outer n⟩, rfl⟩
private lemma neg_center_mem_ppSet (n : ℕ) :
    ((-schottkyCenter n : ℝ) : OnePoint ℝ) ∈ ppSet (n, false) :=
  ⟨-schottkyCenter n,
    ⟨neg_lt_neg (schottkyCenter_lt_outer n), neg_lt_neg (schottkyInner_lt_center n)⟩, rfl⟩

private lemma schottky_real_frac_mem_Ioo (n : ℕ) {y : ℝ}
    (hy : y ∉ Set.Ioo (-schottkyOuter n) (-schottkyInner n)) :
    let ch := Real.cosh (schottkyLen n / 2); let sh := Real.sinh (schottkyLen n / 2)
    let c := schottkyCenter n
    (sh / c) * y + ch ≠ 0 ∧
      (ch * y + c * sh) / ((sh / c) * y + ch) ∈ Set.Ioo (schottkyInner n) (schottkyOuter n) := by
  intro ch sh c; set k := schottkyK n; set t := sh / ch; set u := y / c
  have hch : 0 < ch := Real.cosh_pos _; have hc : 0 < c := schottkyCenter_pos n
  have hk_pos : 0 < k := schottkyK_pos n; have hk_lt : k < 1 / 4 := schottkyK_lt_quarter n
  have ht_eq : t = 4 * k := by dsimp [t, k, sh, ch]; rw [schottkyK_apply]; field_simp [hch.ne']
  have hden_eq : (sh / c) * y + ch = ch * (t * u + 1) := by
    dsimp [t, u]; field_simp [hch.ne', hc.ne']
  have hval_eq : (ch * y + c * sh) / ((sh / c) * y + ch) = c * ((u + t) / (t * u + 1)) := by
    dsimp [t, u]; field_simp [hch.ne', hc.ne']
  have hcases : u ≤ -(1 / k) ∨ -k ≤ u := by
    simp only [Set.mem_Ioo, not_and, not_lt] at hy
    by_cases hle : y ≤ -schottkyOuter n
    · left; dsimp [u]; rw [div_le_iff₀ hc, schottkyOuter_apply] at *
      linarith [show -(1 / k) * c = -(c / k) by ring]
    · right; have hy_ge := hy (lt_of_not_ge hle)
      dsimp [u]; rw [le_div_iff₀ hc]; rw [schottkyInner_apply] at hy_ge; nlinarith
  have wrap (hl : k < (u + t) / (t * u + 1)) (hh : (u + t) / (t * u + 1) < 1 / k) :
      c * ((u + t) / (t * u + 1)) ∈ Set.Ioo (schottkyInner n) (schottkyOuter n) := by
    rw [schottkyInner_apply, schottkyOuter_apply]
    exact ⟨mul_lt_mul_of_pos_left hl hc, (mul_lt_mul_of_pos_left hh hc).trans_eq (by ring)⟩
  rcases hcases with hu_le | hu_ge
  · have hku : k * u ≤ -1 := by
      have := mul_le_mul_of_nonneg_left hu_le hk_pos.le
      rwa [mul_neg, mul_one_div_cancel hk_pos.ne'] at this
    have htu : t * u + 1 < 0 := by rw [ht_eq]; linarith
    refine ⟨by rw [hden_eq]; exact (mul_neg_of_pos_of_neg hch htu).ne, ?_⟩
    rw [hval_eq]; refine wrap ?_ ?_
    · rw [lt_div_iff_of_neg htu, ht_eq]
      have h1 : (u + 4 * k) - k * (4 * k * u + 1) =
          ((1 - 4 * k ^ 2) * (k * u) + 3 * k ^ 2) / k := by
        field_simp [hk_pos.ne']; ring
      have h2 : (1 - 4 * k ^ 2) * (k * u) ≤ -(1 - 4 * k ^ 2) :=
        (mul_le_mul_of_nonneg_left hku (by nlinarith)).trans_eq (by ring)
      linarith [div_neg_of_neg_of_pos
        (by nlinarith : (1 - 4 * k ^ 2) * (k * u) + 3 * k ^ 2 < 0) hk_pos]
    · rw [div_lt_iff_of_neg htu, ht_eq]
      have h1 : 1 / k * (4 * k * u + 1) - (u + 4 * k) = (3 * (k * u) + 1 - 4 * k ^ 2) / k := by
        field_simp [hk_pos.ne']; ring
      linarith [div_neg_of_neg_of_pos (by nlinarith : 3 * (k * u) + 1 - 4 * k ^ 2 < 0) hk_pos]
  · have htu : 0 < t * u + 1 := by rw [ht_eq]; nlinarith
    refine ⟨by rw [hden_eq]; exact (mul_pos hch htu).ne', ?_⟩
    rw [hval_eq]; refine wrap ?_ ?_
    · rw [lt_div_iff₀ htu, ht_eq]
      have h1 : 0 ≤ (1 - 4 * k ^ 2) * (u + k) := mul_nonneg (by nlinarith) (by linarith)
      nlinarith [mul_nonneg (sq_nonneg k) hk_pos.le]
    · rw [div_lt_iff₀ htu, ht_eq]
      have h1 : (u + 4 * k) - 1 / k * (4 * k * u + 1) = (-(3 * k) * u + 4 * k ^ 2 - 1) / k := by
        field_simp [hk_pos.ne']; ring
      linarith [div_neg_of_neg_of_pos (by nlinarith : -(3 * k) * u + 4 * k ^ 2 - 1 < 0) hk_pos]

private lemma schottkyGen_smul_infty_eq (n : ℕ) :
    schottkyGen n • (∞ : OnePoint ℝ) =
      ((schottkyCenter n * Real.cosh (schottkyLen n / 2) /
          Real.sinh (schottkyLen n / 2) : ℝ) : OnePoint ℝ) := by
  have hsh := (Real.sinh_pos_iff.mpr (half_pos (schottkyLen_pos n))).ne'
  have hc := (schottkyCenter_pos n).ne'
  rw [schottkyGen_def, mk_smul_infty_eq_coe_iff]
  simp only [coe_schottkySL, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  refine ⟨div_ne_zero hsh hc, ?_⟩; field_simp [hsh, hc]

private lemma schottkyGen_smul_infty_mem_ppSet (n : ℕ) :
    schottkyGen n • (∞ : OnePoint ℝ) ∈ ppSet (n, true) := by
  let ch := Real.cosh (schottkyLen n / 2); let sh := Real.sinh (schottkyLen n / 2)
  let c := schottkyCenter n
  have hch : 0 < ch := Real.cosh_pos _; have hc : 0 < c := schottkyCenter_pos n
  have hsh : 0 < sh := Real.sinh_pos_iff.mpr (half_pos (schottkyLen_pos n))
  rw [schottkyGen_smul_infty_eq, mem_ppSet_true_iff]; refine ⟨c * ch / sh, ⟨?_, ?_⟩, rfl⟩
  · rw [schottkyInner_apply, lt_div_iff₀ hsh]
    have hk_lt := schottkyK_lt_quarter n
    have hlt : sh < ch := by
      dsimp only [sh, ch]; rw [Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (-(schottkyLen n / 2))]
    exact (mul_lt_mul_of_pos_left (by nlinarith : schottkyK n * sh < ch) hc).trans_eq' (by ring)
  · rw [schottkyOuter_apply, div_lt_div_iff₀ hsh (schottkyK_pos n)]
    have hlt : sh = 4 * schottkyK n * ch := by
      rw [schottkyK_apply]; dsimp only [sh, ch]; field_simp [hch.ne']
    nlinarith [schottkyK_pos n]

private lemma schottkyGen_smul_mem_ppSet (n : ℕ) {x : OnePoint ℝ}
    (hx : x ∉ ppSet (n, false)) : schottkyGen n • x ∈ ppSet (n, true) := by
  induction x using OnePoint.rec with
  | infty => exact schottkyGen_smul_infty_mem_ppSet n
  | coe y =>
    obtain ⟨hden, hmem⟩ := schottky_real_frac_mem_Ioo n (fun h ↦ hx ⟨y, h, rfl⟩)
    rw [schottkyGen_def, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, coe_schottkySL, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, hden, ↓reduceIte]
    exact ⟨_, hmem, rfl⟩

private lemma schottkyGen_inv_smul_infty_mem_ppSet (n : ℕ) :
    (schottkyGen n)⁻¹ • (∞ : OnePoint ℝ) ∈ ppSet (n, false) := by
  have hsh := (Real.sinh_pos_iff.mpr (half_pos (schottkyLen_pos n))).ne'
  have hc := (schottkyCenter_pos n).ne'
  have hsmul : (schottkyGen n)⁻¹ • (∞ : OnePoint ℝ) =
      ((-(schottkyCenter n * Real.cosh (schottkyLen n / 2) /
          Real.sinh (schottkyLen n / 2)) : ℝ) : OnePoint ℝ) := by
    rw [schottkyGen_def, ← QuotientGroup.mk_inv, mk_smul_infty_eq_coe_iff]
    simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, coe_schottkySL,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    refine ⟨neg_ne_zero.mpr (div_ne_zero hsh hc), ?_⟩; field_simp [hsh, hc]
  have hinf := schottkyGen_smul_infty_mem_ppSet n
  rw [schottkyGen_smul_infty_eq, mem_ppSet_true_iff] at hinf
  obtain ⟨z, hz, hz_eq⟩ := hinf; rw [OnePoint.coe_injective hz_eq] at hz
  rw [hsmul, mem_ppSet_false_iff]; exact ⟨_, ⟨neg_lt_neg hz.2, neg_lt_neg hz.1⟩, rfl⟩

private lemma schottkyGen_inv_smul_mem_ppSet (n : ℕ) {x : OnePoint ℝ}
    (hx : x ∉ ppSet (n, true)) : (schottkyGen n)⁻¹ • x ∈ ppSet (n, false) := by
  induction x using OnePoint.rec with
  | infty => exact schottkyGen_inv_smul_infty_mem_ppSet n
  | coe y =>
    obtain ⟨hden, hmem⟩ := schottky_real_frac_mem_Ioo n (y := -y)
      (fun h ↦ hx ⟨y, ⟨by linarith [h.2], by linarith [h.1]⟩, rfl⟩)
    have hsmul : (schottkyGen n)⁻¹ • (y : OnePoint ℝ) =
        ((-( (Real.cosh (schottkyLen n / 2) * (-y) +
              schottkyCenter n * Real.sinh (schottkyLen n / 2)) /
            ((Real.sinh (schottkyLen n / 2) / schottkyCenter n) * (-y) +
              Real.cosh (schottkyLen n / 2))) : ℝ) : OnePoint ℝ) := by
      rw [schottkyGen_def, ← QuotientGroup.mk_inv, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
      simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, coe_schottkySL, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      split_ifs with hzero
      · exfalso; apply hden; linear_combination hzero
      · congr 1; conv_rhs => rw [← neg_div]
        rw [div_eq_div_iff hzero hden]; ring
    rw [hsmul, mem_ppSet_false_iff]; exact ⟨_, ⟨neg_lt_neg hmem.2, neg_lt_neg hmem.1⟩, rfl⟩

/-! ### 4. Reduced Words, `DiscreteTopology`, and `IsNestedSequence` -/

private def ppLetter (p : ℕ × Bool) : PSL(2, ℝ) :=
  if p.2 then schottkyGen p.1 else (schottkyGen p.1)⁻¹

private lemma ppLetter_smul_mem_ppSet (p : ℕ × Bool) {x : OnePoint ℝ}
    (hx : x ∉ ppSet (p.1, !p.2)) : ppLetter p • x ∈ ppSet p := by
  rcases p with ⟨n, b⟩; cases b
  · simpa [ppLetter] using schottkyGen_inv_smul_mem_ppSet n hx
  · simpa [ppLetter] using schottkyGen_smul_mem_ppSet n hx

private def ppEval (w : List (ℕ × Bool)) : PSL(2, ℝ) := (w.map ppLetter).prod
private lemma ppEval_nil : ppEval [] = 1 := by rfl
private lemma ppEval_cons (p : ℕ × Bool) (w : List (ℕ × Bool)) :
    ppEval (p :: w) = ppLetter p * ppEval w := by simp [ppEval]
private lemma ppEval_append (w₁ w₂ : List (ℕ × Bool)) :
    ppEval (w₁ ++ w₂) = ppEval w₁ * ppEval w₂ := by simp [ppEval]

private lemma ppEval_reverse_inv (w : List (ℕ × Bool)) :
    ppEval (w.reverse.map fun p ↦ (p.1, !p.2)) = (ppEval w)⁻¹ := by
  induction w with
  | nil => simp [ppEval]
  | cons p t ih =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton, ppEval_append,
      ppEval_cons, ppEval_nil, mul_one, mul_inv_rev, ih]
    rcases p with ⟨n, b⟩; cases b <;> simp [ppLetter]

private lemma exists_ppEval {g : PSL(2, ℝ)}
    (hg : g ∈ Subgroup.closure (Set.range schottkyGen)) :
    ∃ w : List (ℕ × Bool), ppEval w = g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => obtain ⟨n, rfl⟩ := hx; exact ⟨[(n, true)], by simp [ppEval, ppLetter]⟩
  | one => exact ⟨[], rfl⟩
  | mul _ _ _ _ ihx ihy =>
    obtain ⟨wx, rfl⟩ := ihx; obtain ⟨wy, rfl⟩ := ihy; exact ⟨_, ppEval_append wx wy⟩
  | inv _ _ ihx => obtain ⟨wx, rfl⟩ := ihx; exact ⟨_, ppEval_reverse_inv wx⟩

private def ppIsReduced : List (ℕ × Bool) → Prop
  | [] => True | [_] => True | p :: q :: w => p ≠ (q.1, !q.2) ∧ ppIsReduced (q :: w)

private lemma ppIsReduced_dropLast : ∀ w : List (ℕ × Bool), ppIsReduced w → ppIsReduced w.dropLast
  | [], _ => trivial | [_], _ => trivial | _ :: [_], _ => trivial
  | _ :: q :: r :: t, h => ⟨h.1, ppIsReduced_dropLast (q :: r :: t) h.2⟩

private def ppCons (p : ℕ × Bool) : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => [p] | q :: w => if p = (q.1, !q.2) then w else p :: q :: w

private lemma ppIsReduced_ppCons (p : ℕ × Bool) {w : List (ℕ × Bool)} (hw : ppIsReduced w) :
    ppIsReduced (ppCons p w) := by
  cases w with
  | nil => trivial
  | cons q t =>
    dsimp [ppCons]; split_ifs with h
    · cases t with | nil => trivial | cons _ _ => exact hw.2
    · exact ⟨h, hw⟩

private lemma ppEval_ppCons (p : ℕ × Bool) (w : List (ℕ × Bool)) :
    ppEval (ppCons p w) = ppLetter p * ppEval w := by
  cases w with
  | nil => simp [ppCons, ppEval]
  | cons q t =>
    dsimp [ppCons]; split_ifs with h
    · have h1 : ppLetter (q.1, !q.2) * ppLetter q = 1 := by
        rcases q with ⟨n, b⟩; cases b <;> simp [ppLetter]
      rw [h, ppEval_cons, ← mul_assoc, h1, one_mul]
    · rw [ppEval_cons]

private def ppReduce : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => [] | p :: w => ppCons p (ppReduce w)
private lemma ppIsReduced_ppReduce : ∀ w : List (ℕ × Bool), ppIsReduced (ppReduce w)
  | [] => trivial | p :: w => ppIsReduced_ppCons p (ppIsReduced_ppReduce w)
private lemma ppEval_ppReduce : ∀ w : List (ℕ × Bool), ppEval (ppReduce w) = ppEval w
  | [] => rfl | p :: w => by rw [ppReduce, ppEval_ppCons, ppEval_ppReduce w, ppEval_cons]

private lemma exists_reduced_ppEval {g : PSL(2, ℝ)}
    (hg : g ∈ Subgroup.closure (Set.range schottkyGen)) :
    ∃ w : List (ℕ × Bool), ppIsReduced w ∧ ppEval w = g := by
  obtain ⟨w, rfl⟩ := exists_ppEval hg
  exact ⟨ppReduce w, ppIsReduced_ppReduce w, ppEval_ppReduce w⟩

private lemma ppEval_smul_mem_ppSet :
    ∀ (w : List (ℕ × Bool)), ppIsReduced w → ∀ (hne : w ≠ []) {x : OnePoint ℝ},
      x ∉ ppSet ((w.getLast hne).1, !(w.getLast hne).2) → ppEval w • x ∈ ppSet (w.head hne)
  | [], _, hne, _, _ => absurd rfl hne
  | [q], _, _, x, hx => by simpa [ppEval] using ppLetter_smul_mem_ppSet q hx
  | p :: q :: t, hw, _, x, hx => by
    have hq_ne : q :: t ≠ [] := List.cons_ne_nil q t
    have hy := ppEval_smul_mem_ppSet (q :: t) hw.2 hq_ne
      (by simpa [List.getLast_cons hq_ne] using hx)
    have hpq : (p.1, !p.2) ≠ q := fun h ↦ hw.1 (by
      rcases p with ⟨np, bp⟩; rcases q with ⟨nq, bq⟩; cases bp <;> cases bq <;> simp_all)
    rw [ppEval_cons, mul_smul]
    exact ppLetter_smul_mem_ppSet p (Set.disjoint_right.1 (ppSet_disjoint hpq) hy)

private lemma mem_closure_ne_one_smul_zero {g : PSL(2, ℝ)}
    (hg : g ∈ Subgroup.closure (Set.range schottkyGen)) (hg1 : g ≠ 1) :
    ∃ p : ℕ × Bool, g • ((0 : ℝ) : OnePoint ℝ) ∈ ppSet p := by
  obtain ⟨w, hw, rfl⟩ := exists_reduced_ppEval hg
  have hne : w ≠ [] := by rintro rfl; exact hg1 ppEval_nil
  exact ⟨w.head hne, ppEval_smul_mem_ppSet w hw hne (zero_notMem_ppSet _)⟩

theorem discreteTopology_closure_schottkyGen :
    DiscreteTopology (Subgroup.closure (Set.range schottkyGen)) := by
  let Γ := Subgroup.closure (Set.range schottkyGen); let r₀ := schottkyInner 0
  let U : Set SL(2, ℝ) := {A : SL(2, ℝ) | |A 0 1| < r₀ / 2 ∧ 1 / 2 < |A 1 1|}
  have hcont (i j : Fin 2) : Continuous fun A : SL(2, ℝ) ↦ |A i j| :=
    continuous_abs.comp ((continuous_apply j).comp ((continuous_apply i).comp
      continuous_subtype_val))
  let V : Set PSL(2, ℝ) := QuotientGroup.mk '' U
  have hV_open : IsOpen V := QuotientGroup.isOpenQuotientMap_mk.isOpenMap U
    ((isOpen_lt (hcont 0 1) continuous_const).inter (isOpen_lt continuous_const (hcont 1 1)))
  have hpre : ((Subtype.val : Γ → PSL(2, ℝ)) ⁻¹' V) = {1} := by
    ext γ; simp only [Set.mem_preimage, Set.mem_singleton_iff]; constructor
    · rintro ⟨A, ⟨hA01, hA11⟩, hAg⟩
      have h11 : A 1 1 ≠ 0 := fun h ↦ by simp [h] at hA11; linarith
      have hsmul : (γ : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ) =
          ((A 0 1 / A 1 1 : ℝ) : OnePoint ℝ) := by
        rw [← hAg, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
        simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, mul_zero, zero_add, h11, ↓reduceIte]
      have habs : |A 0 1 / A 1 1| < r₀ := by
        rw [abs_div]
        linarith [div_le_div_of_nonneg_left (abs_nonneg (A 0 1)) (by norm_num) hA11.le]
      by_contra hne
      obtain ⟨p, hp⟩ := mem_closure_ne_one_smul_zero γ.2 (fun h ↦ hne (Subtype.ext h))
      exact coe_notMem_ppSet_of_abs_lt habs p (hsmul ▸ hp)
    · rintro rfl; exact ⟨1, ⟨by simpa using half_pos (schottkyInner_pos 0), by norm_num⟩, rfl⟩
  exact discreteTopology_of_isOpen_singleton_one (hpre ▸ hV_open.preimage continuous_subtype_val)

/-- The explicit Schottky sequence `schottkyGen` is a nested sequence (`IsNestedSequence`). -/
@[expose] def isNestedSequence_schottkyGen : IsNestedSequence schottkyGen where
  hyperbolic := isHyperbolic_schottkyGen
  discrete_closure := discreteTopology_closure_schottkyGen
  attractingReal := schottkyCenter
  attractingReal_pos := schottkyCenter_pos
  attractingFixedPoint_eq := attractingFixedPoint_schottkyGen
  attractingReal_strictMono := schottkyCenter_strictMono
  repellingReal := fun n ↦ -schottkyCenter n
  repellingReal_neg := fun n ↦ neg_lt_zero.mpr (schottkyCenter_pos n)
  repellingFixedPoint_eq := repellingFixedPoint_schottkyGen
  repellingReal_strictAnti := fun _ _ h ↦ neg_lt_neg (schottkyCenter_strictMono h)
  crossingTime := fun n ↦ Real.log (schottkyCenter n)
  crossingTime_pos := log_schottkyCenter_pos
  crossingTime_mem_axis := crossing_schottkyGen
  translationLength_strictAnti := fun _ _ hmn ↦ by
    simpa only [translationLength_schottkyGen] using schottkyLen_strictAnti hmn
  translationLength_tendsto := by
    simpa only [translationLength_schottkyGen] using tendsto_schottkyLen

@[simp] theorem isNestedSequence_schottkyGen_attractingReal (n : ℕ) :
    isNestedSequence_schottkyGen.attractingReal n = schottkyCenter n := by rfl
@[simp] theorem isNestedSequence_schottkyGen_repellingReal (n : ℕ) :
    isNestedSequence_schottkyGen.repellingReal n = -schottkyCenter n := by rfl
@[simp] theorem isNestedSequence_schottkyGen_crossingTime (n : ℕ) :
    isNestedSequence_schottkyGen.crossingTime n = Real.log (schottkyCenter n) := by rfl

/-! ### 5. Pairwise Distinctness of Quotient Axes -/

private lemma range_geodesicLine_eq_of_two_mem {g h : PSL(2, ℝ)} {z₁ z₂ : ℍ} (hne : z₁ ≠ z₂)
    (hz₁g : z₁ ∈ Set.range (geodesicLine g)) (hz₂g : z₂ ∈ Set.range (geodesicLine g))
    (hz₁h : z₁ ∈ Set.range (geodesicLine h)) (hz₂h : z₂ ∈ Set.range (geodesicLine h)) :
    Set.range (geodesicLine g) = Set.range (geodesicLine h) ∧
      ((h • ((0 : ℝ) : OnePoint ℝ) = g • ((0 : ℝ) : OnePoint ℝ) ∧
          h • (∞ : OnePoint ℝ) = g • (∞ : OnePoint ℝ)) ∨
        (h • ((0 : ℝ) : OnePoint ℝ) = g • (∞ : OnePoint ℝ) ∧
          h • (∞ : OnePoint ℝ) = g • ((0 : ℝ) : OnePoint ℝ))) := by
  set k := g⁻¹ * h; set w₁ := g⁻¹ • z₁; set w₂ := g⁻¹ • z₂
  have hw_ne : w₁ ≠ w₂ := fun heq ↦ hne (MulAction.injective g⁻¹ heq)
  have h1_mem (z : ℍ) (hz : z ∈ Set.range (geodesicLine g)) : (g⁻¹ • z).re = 0 := by
    have hm : g⁻¹ • z ∈ Set.range (geodesicLine (1 : PSL(2, ℝ))) := by
      rw [← inv_mul_cancel g, ← smul_range_geodesicLine]; exact Set.smul_mem_smul_set hz
    rwa [mem_range_geodesicLine_iff_sideForm_eq_zero, sideForm_one] at hm
  have hw_im_ne : w₁.im ≠ w₂.im := fun him ↦
    hw_ne (UpperHalfPlane.ext_re_im ((h1_mem z₁ hz₁g).trans (h1_mem z₂ hz₂g).symm) him)
  have hk_mem (z : ℍ) (hz : z ∈ Set.range (geodesicLine h)) :
      sideForm k ((g⁻¹ • z : ℍ) : ℂ) = 0 := by
    rw [← mem_range_geodesicLine_iff_sideForm_eq_zero, show k = g⁻¹ * h from rfl,
      ← smul_range_geodesicLine]; exact Set.smul_mem_smul_set hz
  have hs1 := hk_mem z₁ hz₁h; have hs2 := hk_mem z₂ hz₂h
  rw [← show g * k = h by dsimp [k]; group]
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective k; rw [← hA] at hs1 hs2 ⊢
  have hA_eq {w : ℍ} (hwg : w.re = 0) (hs : sideForm (A : PSL(2, ℝ)) (w : ℂ) = 0) :
      -(A 1 0 * A 1 1) * w.im ^ 2 - A 0 0 * A 0 1 = 0 := by
    rw [sideForm_mk, Complex.normSq_apply] at hs
    simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hwg] at hs; linear_combination hs
  have hA1 := hA_eq (h1_mem z₁ hz₁g) hs1; have hA2 := hA_eq (h1_mem z₂ hz₂g) hs2
  have him_prod : w₁.im ^ 2 - w₂.im ^ 2 ≠ 0 := by
    rw [show w₁.im ^ 2 - w₂.im ^ 2 = (w₁.im - w₂.im) * (w₁.im + w₂.im) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hw_im_ne) (add_pos w₁.im_pos w₂.im_pos).ne'
  have h1011 : A 1 0 * A 1 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hA2 - hA1 :
      (A 1 0 * A 1 1) * (w₁.im ^ 2 - w₂.im ^ 2) = 0)).resolve_right him_prod
  have h0001 : A 0 0 * A 0 1 = 0 := by linear_combination -hA1 - w₁.im ^ 2 * h1011
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact A.det_coe
  rcases mul_eq_zero.mp h1011 with h10 | h11
  · have h00_ne : A 0 0 ≠ 0 := fun h ↦ by simp [h, h10] at hdet
    have h11_ne : A 1 1 ≠ 0 := fun h ↦ by simp [h, h10] at hdet
    have h01 : A 0 1 = 0 := (mul_eq_zero.mp h0001).resolve_left h00_ne
    have hrange : Set.range (geodesicLine (A : PSL(2, ℝ))) =
        Set.range (geodesicLine (1 : PSL(2, ℝ))) := by
      ext z; simp only [mem_range_geodesicLine_iff_sideForm_eq_zero, sideForm_mk, sideForm_one,
        h10, h01, show A 0 0 * A 1 1 = 1 by linear_combination hdet + A 0 1 * h10]; simp
    exact ⟨by rw [← smul_range_geodesicLine, hrange, smul_range_geodesicLine, mul_one], Or.inl
      ⟨by rw [mul_smul, (mk_smul_zero_eq_coe_iff (A := A) (e := (0 : ℝ))).mpr
        ⟨h11_ne, by simp [h01]⟩], by rw [mul_smul, (mk_smul_infty_eq_infty_iff A).mpr h10]⟩⟩
  · have h01_ne : A 0 1 ≠ 0 := fun h ↦ by simp [h, h11] at hdet
    have h10_ne : A 1 0 ≠ 0 := fun h ↦ by simp [h, h11] at hdet
    have h00 : A 0 0 = 0 := (mul_eq_zero.mp h0001).resolve_right h01_ne
    have hrange : Set.range (geodesicLine (A : PSL(2, ℝ))) =
        Set.range (geodesicLine (1 : PSL(2, ℝ))) := by
      ext z; simp only [mem_range_geodesicLine_iff_sideForm_eq_zero, sideForm_mk, sideForm_one,
        h11, h00, show A 0 1 * A 1 0 = -1 by linear_combination -hdet + A 0 0 * h11]; simp
    exact ⟨by rw [← smul_range_geodesicLine, hrange, smul_range_geodesicLine, mul_one], Or.inr
      ⟨by rw [mul_smul, (mk_smul_zero_eq_infty_iff A).mpr h11], by
        rw [mul_smul, (mk_smul_infty_eq_coe_iff (A := A) (e := (0 : ℝ))).mpr
          ⟨h10_ne, by simp [h00]⟩]⟩⟩

private lemma exists_smul_axis_eq_of_quotient_image_eq {m n : ℕ}
    (heq : Quotient.mk (MulAction.orbitRel (Subgroup.closure (Set.range schottkyGen)) ℍ) ''
        Set.range (geodesicLine (hyperbolicAxis (isHyperbolic_schottkyGen m))) =
      Quotient.mk (MulAction.orbitRel (Subgroup.closure (Set.range schottkyGen)) ℍ) ''
        Set.range (geodesicLine (hyperbolicAxis (isHyperbolic_schottkyGen n)))) :
    ∃ γ ∈ Subgroup.closure (Set.range schottkyGen),
      γ • Set.range (geodesicLine (hyperbolicAxis (isHyperbolic_schottkyGen m))) =
        Set.range (geodesicLine (hyperbolicAxis (isHyperbolic_schottkyGen n))) := by
  let Γ := Subgroup.closure (Set.range schottkyGen)
  have hΓ_count : Countable Γ := Function.Injective.countable (f := fun γ : Γ ↦
      (exists_ppEval γ.2).choose) fun a b hab ↦ Subtype.ext <| by
    dsimp only at hab
    rw [← (exists_ppEval a.2).choose_spec, ← (exists_ppEval b.2).choose_spec, hab]
  by_contra hnone; push Not at hnone
  let σm := hyperbolicAxis (isHyperbolic_schottkyGen m)
  let σn := hyperbolicAxis (isHyperbolic_schottkyGen n)
  let S : Γ → Set ℝ := fun γ ↦
    {t : ℝ | (γ : PSL(2, ℝ)) • geodesicLine σm t ∈ Set.range (geodesicLine σn)}
  have hS_sub (γ : Γ) : (S γ).Subsingleton := fun t₁ ht₁ t₂ ht₂ ↦ by_contra fun hne ↦ by
    have hzne : (γ : PSL(2, ℝ)) • geodesicLine σm t₁ ≠ (γ : PSL(2, ℝ)) • geodesicLine σm t₂ :=
      fun h ↦ hne (geodesicLine_injective σm (MulAction.injective (γ : PSL(2, ℝ)) h))
    have hrange := (range_geodesicLine_eq_of_two_mem hzne
      (by rw [← smul_range_geodesicLine]; exact Set.smul_mem_smul_set ⟨t₁, rfl⟩)
      (by rw [← smul_range_geodesicLine]; exact Set.smul_mem_smul_set ⟨t₂, rfl⟩) ht₁ ht₂).1
    rw [← smul_range_geodesicLine] at hrange; exact hnone (γ : PSL(2, ℝ)) γ.2 hrange
  have hcov : (Set.univ : Set ℝ) ⊆ ⋃ γ : Γ, S γ := fun t _ ↦ by
    have hmem : Quotient.mk (MulAction.orbitRel Γ ℍ) (geodesicLine σm t) ∈
        Quotient.mk (MulAction.orbitRel Γ ℍ) '' Set.range (geodesicLine σn) := by
      rw [← heq]; exact ⟨geodesicLine σm t, ⟨t, rfl⟩, rfl⟩
    obtain ⟨w, hw, hq⟩ := hmem; obtain ⟨γ, hγ⟩ := Quotient.exact hq
    exact Set.mem_iUnion.mpr ⟨γ, by
      change (γ : PSL(2, ℝ)) • geodesicLine σm t ∈ Set.range (geodesicLine σn)
      rwa [show (γ : PSL(2, ℝ)) • geodesicLine σm t = w from hγ]⟩
  exact Cardinal.not_countable_real ((Set.countable_iUnion fun γ ↦ (hS_sub γ).countable).mono hcov)

private def schottkyEnds (n : ℕ) : Set (OnePoint ℝ) :=
  {((-schottkyCenter n : ℝ) : OnePoint ℝ), (schottkyCenter n : OnePoint ℝ)}

private lemma smul_center_pair_ne {m n : ℕ} (hmn : m ≠ n) :
    ∀ k : ℕ, ∀ w : List (ℕ × Bool), w.length = k → ppIsReduced w →
      ¬ (ppEval w • (schottkyCenter m : OnePoint ℝ) ∈ schottkyEnds n ∧
        ppEval w • ((-schottkyCenter m : ℝ) : OnePoint ℝ) ∈ schottkyEnds n) := by
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
    intro w hlen hw ⟨hpos, hneg⟩; dsimp only [schottkyEnds] at hpos hneg
    by_cases hnil : w = []
    · subst hnil; rw [ppEval_nil, one_smul] at hpos
      rcases hpos with h1 | h2
      · have h1' := OnePoint.coe_injective h1; linarith [schottkyCenter_pos m, schottkyCenter_pos n]
      · exact hmn (schottkyCenter_strictMono.injective (OnePoint.coe_injective h2))
    · let q := w.getLast hnil
      by_cases hqm : q.1 = m
      · have hfix (ξ : OnePoint ℝ) (h1 : schottkyGen m • ξ = ξ) : ppLetter q • ξ = ξ := by
          rcases q with ⟨qm, qb⟩; have : qm = m := hqm; subst this; cases qb
          · simp only [ppLetter, Bool.false_eq_true, ↓reduceIte]; exact inv_smul_eq_iff.mpr h1.symm
          · simpa [ppLetter] using h1
        have hdecomp : ppEval w = ppEval w.dropLast * ppLetter q := by
          conv_lhs => rw [← List.dropLast_append_getLast hnil]
          rw [ppEval_append]; simp [ppEval, q]
        rw [hdecomp, mul_smul, hfix _ (attractingFixedPoint_schottkyGen m ▸
            smul_attractingFixedPoint (isHyperbolic_schottkyGen m))] at hpos
        rw [hdecomp, mul_smul, hfix _ (repellingFixedPoint_schottkyGen m ▸
            smul_repellingFixedPoint (isHyperbolic_schottkyGen m))] at hneg
        have hlt : w.dropLast.length < k := by
          rw [← hlen, List.length_dropLast]
          exact Nat.sub_lt (List.length_pos_of_ne_nil hnil) Nat.one_pos
        exact ih w.dropLast.length hlt w.dropLast rfl (ppIsReduced_dropLast w hw) ⟨hpos, hneg⟩
      · have hm_pos := ppEval_smul_mem_ppSet w hw hnil (Set.disjoint_left.1
          (ppSet_disjoint (fun h ↦ hqm (congrArg Prod.fst h).symm)) (center_mem_ppSet m))
        have hm_neg := ppEval_smul_mem_ppSet w hw hnil (Set.disjoint_left.1
          (ppSet_disjoint (fun h ↦ hqm (congrArg Prod.fst h).symm)) (neg_center_mem_ppSet m))
        have hne_img : ppEval w • (schottkyCenter m : OnePoint ℝ) ≠
            ppEval w • ((-schottkyCenter m : ℝ) : OnePoint ℝ) := fun h ↦ by
          have h' := OnePoint.coe_injective (MulAction.injective (ppEval w) h)
          linarith [schottkyCenter_pos m]
        have hcn_both : (schottkyCenter n : OnePoint ℝ) ∈ ppSet (w.head hnil) ∧
            ((-schottkyCenter n : ℝ) : OnePoint ℝ) ∈ ppSet (w.head hnil) := by
          rcases hpos with hp1 | hp2 <;> rcases hneg with hn1 | hn2
          · exact absurd (hp1.trans hn1.symm) hne_img
          · exact ⟨hn2 ▸ hm_neg, hp1 ▸ hm_pos⟩
          · exact ⟨hp2 ▸ hm_pos, hn1 ▸ hm_neg⟩
          · exact absurd (hp2.trans hn2.symm) hne_img
        rcases hhead : w.head hnil with ⟨k₀, b₀⟩; rw [hhead] at hcn_both; cases b₀
        · obtain ⟨y, hy, hy_eq⟩ := (mem_ppSet_false_iff k₀ _).1 hcn_both.1
          obtain rfl := OnePoint.coe_injective hy_eq
          linarith [hy.2, schottkyInner_pos k₀, schottkyCenter_pos n]
        · obtain ⟨y, hy, hy_eq⟩ := (mem_ppSet_true_iff k₀ _).1 hcn_both.2
          obtain rfl := OnePoint.coe_injective hy_eq
          linarith [hy.1, schottkyInner_pos k₀, schottkyCenter_pos n]

/-- For distinct $m \ne n$, the closed geodesic axes of $\gamma_m$ and $\gamma_n$ project to
distinct subsets of the quotient surface $S = \Gamma \backslash \mathbb{H}^2$. -/
theorem pairwise_distinct_schottkyAxes {m n : ℕ} (hmn : m ≠ n) :
    Quotient.mk (MulAction.orbitRel (Subgroup.closure (Set.range schottkyGen)) ℍ) ''
        Set.range (geodesicLine (hyperbolicAxis (isHyperbolic_schottkyGen m))) ≠
      Quotient.mk (MulAction.orbitRel (Subgroup.closure (Set.range schottkyGen)) ℍ) ''
        Set.range (geodesicLine (hyperbolicAxis (isHyperbolic_schottkyGen n))) := by
  intro heq; obtain ⟨γ, hγ, hsmul⟩ := exists_smul_axis_eq_of_quotient_image_eq heq
  set σm := hyperbolicAxis (isHyperbolic_schottkyGen m)
  set σn := hyperbolicAxis (isHyperbolic_schottkyGen n)
  have hzne : geodesicLine σn 0 ≠ geodesicLine σn 1 :=
    fun h ↦ zero_ne_one (geodesicLine_injective σn h)
  have hg (t : ℝ) : geodesicLine σn t ∈ Set.range (geodesicLine (γ * σm)) := by
    rw [← smul_range_geodesicLine, hsmul]; exact ⟨t, rfl⟩
  have hend := (range_geodesicLine_eq_of_two_mem hzne (hg 0) (hg 1) ⟨0, rfl⟩ ⟨1, rfl⟩).2
  have hpair : γ • (schottkyCenter m : OnePoint ℝ) ∈ schottkyEnds n ∧
      γ • ((-schottkyCenter m : ℝ) : OnePoint ℝ) ∈ schottkyEnds n := by
    rcases hend with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> dsimp only [σm, σn] at h0 h1 <;>
      simp only [mul_smul, hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty,
        repellingFixedPoint_schottkyGen, attractingFixedPoint_schottkyGen] at h0 h1
    · exact ⟨Or.inr h1.symm, Or.inl h0.symm⟩
    · exact ⟨Or.inl h0.symm, Or.inr h1.symm⟩
  obtain ⟨w, hw, hwg⟩ := exists_reduced_ppEval hγ
  rw [← hwg] at hpair; exact smul_center_pair_ne hmn w.length w rfl hw hpair

/-- The map sending $n$ to the quotient image of the axis of $\gamma_n$ in
$\Gamma \backslash \mathbb{H}^2$ is injective. -/
theorem injective_quotient_axis_schottkyGen :
    Function.Injective fun n : ℕ ↦
      Quotient.mk (MulAction.orbitRel (Subgroup.closure (Set.range schottkyGen)) ℍ) ''
        Set.range (geodesicLine (hyperbolicAxis (isHyperbolic_schottkyGen n))) :=
  fun _ _ h ↦ by_contra fun hne ↦ pairwise_distinct_schottkyAxes hne h

end Papers.arxiv_2604_02649
