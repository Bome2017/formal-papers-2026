module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Schachermayer, Josef Teichmann,
   Valentin Tissot-Daguette, "An Elementary Proof of the Hambly-Lyons Uniqueness Theorem",
   arXiv:2609.12283, https://arxiv.org/abs/2609.12283. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12283.LevyAreaDiskIntegral

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Polygonal Planar Loops and Their Winding-Number Integral Representation

This module defines uniform dyadic grid points (`gridPt`) and piecewise linear polygonal loops
(`polyPath`), establishes grid splitting and affine Stieltjes integration formulas, and proves the
winding-number integral representation of Lévy area on closed polygonal planar loops
(`levyArea_polyPath_eq_integral_windingNumber`), working under standard Lean axioms.

## Main declarations

- `gridPt`, `gridPt_zero`, `gridPt_self`, `coe_gridPt`, `monotone_gridPt`: uniform grid points
  `k / N` in `unitInterval`.
- `polyPath`, `continuous_polyPath`, `polyPath_zero`, `polyPath_one`, `polyPath_on_seg`,
  `eVariationOn_polyPath_le`, `isContBV_polyPath`: piecewise linear polygonal interpolation of a
  vertex sequence in `EuclideanSpace ℝ (Fin 2)`.
- `stieltjesIntegral_split_grid`, `stieltjesIntegral_affine_right`: uniform-grid additivity and
  affine-integrator formula for Riemann–Stieltjes integrals.
- `levyArea_polyPath`, `levyArea_polyPath_eq_integral_windingNumber`: shoelace Lévy area formula and
  equality `levyArea (polyPath v m) = ∫ z₀ : ℂ, windingNumberTotal ... z₀` for closed polygonal
  loops.

## Source correspondence

Citing Walter Schachermayer, Josef Teichmann, and Valentin Tissot-Daguette, *An Elementary Proof of
the Hambly--Lyons Uniqueness Theorem* (`arXiv:2609.12283`,
`hambly_lyons_20260528.tex`):
- Section 2, Proposition `\label{prop:levyarea_winding}` and Equation
  `\label{eq:LevyvsWinding}` (polygonal step): `gridPt`, `polyPath`, `levyArea_polyPath`,
  `levyArea_polyPath_eq_integral_windingNumber`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2609_12283

/-! ### Uniform grid points and piecewise linear polygonal loops -/

/-- The `k`-th uniform grid point `min (k / N) 1` in `unitInterval`. -/
noncomputable def gridPt (N k : ℕ) : I :=
  ⟨min ((k : ℝ) / (N : ℝ)) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩

@[simp]
theorem gridPt_zero (N : ℕ) : gridPt N 0 = 0 := by ext; simp [gridPt]

@[simp]
theorem gridPt_self {N : ℕ} (hN : 1 ≤ N) : gridPt N N = 1 := by
  ext; simp [gridPt, div_self (Nat.cast_ne_zero.mpr (by omega) : (N : ℝ) ≠ 0)]

theorem coe_gridPt {N k : ℕ} (hk : k ≤ N) : (gridPt N k : ℝ) = (k : ℝ) / (N : ℝ) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [gridPt, Nat.le_zero.mp hk]
  · exact min_eq_left ((div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))).mpr
      (Nat.cast_le.mpr hk))

theorem monotone_gridPt (N : ℕ) : Monotone (gridPt N) := fun _ _ hij ↦
  Subtype.mk_le_mk.mpr (min_le_min_right 1 (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr hij) (Nat.cast_nonneg N)))

private lemma convex_combo_norm_lt {z w : ℂ} {R s : ℝ}
    (hz : ‖z‖ < R) (hw : ‖w‖ < R) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖((1 - s : ℝ) : ℂ) * z + (s : ℂ) * w‖ < R := by
  calc ‖((1 - s : ℝ) : ℂ) * z + (s : ℂ) * w‖
    ≤ (1 - s) * ‖z‖ + s * ‖w‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr hs1), Real.norm_of_nonneg hs0]
    _ < (1 - s) * R + s * R := by
        rcases eq_or_lt_of_le hs0 with rfl | hs0'
        · simpa using hz
        · linarith [mul_le_mul_of_nonneg_left hz.le (sub_nonneg.mpr hs1),
            mul_lt_mul_of_pos_left hw hs0']
    _ = R := by ring

/-- Basic positivity, `[0, 1]` containment, and ordering of `[k / m, (k + 1) / m]` for `k < m`. -/
theorem grid_sub_Icc {m k : ℕ} (hk : k < m) :
    (0 : ℝ) < (m : ℝ) ∧
    Set.Icc ((k : ℝ) / (m : ℝ)) (((k + 1 : ℕ) : ℝ) / (m : ℝ)) ⊆ Set.Icc 0 1 ∧
    (k : ℝ) / (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  exact ⟨hm_pos, Set.Icc_subset_Icc (by positivity) ((div_le_one hm_pos).mpr (Nat.cast_le.mpr hk)),
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hm_pos.le⟩

private noncomputable def segWeight (m k : ℕ) (t : ℝ) : ℝ :=
  max (0 : ℝ) (min 1 (t * (m : ℝ) - (k : ℝ)))

private lemma continuous_segWeight (m k : ℕ) : Continuous (segWeight m k) :=
  continuous_const.max
    (continuous_const.min ((continuous_id.mul continuous_const).sub continuous_const))

private lemma monotone_segWeight (m k : ℕ) : Monotone (segWeight m k) := fun _ _ hst ↦
  max_le_max le_rfl
    (min_le_min le_rfl (sub_le_sub_right (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg m)) _))

private lemma segWeight_of_le {m k : ℕ} {t : ℝ} (ht : t * (m : ℝ) ≤ (k : ℝ)) :
    segWeight m k t = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr ht))

private lemma segWeight_of_ge {m k : ℕ} {t : ℝ} (ht : ((k + 1 : ℕ) : ℝ) ≤ t * (m : ℝ)) :
    segWeight m k t = 1 := by
  dsimp [segWeight]; push_cast at ht; rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- Piecewise linear polygonal path on `unitInterval` interpolating vertices `v 0, …, v m` on
uniform subintervals `[k / m, (k + 1) / m]`. -/
noncomputable def polyPath (v : ℕ → EuclideanSpace ℝ (Fin 2)) (m : ℕ)
    (t : I) : EuclideanSpace ℝ (Fin 2) :=
  v 0 + ∑ k ∈ Finset.range m, segWeight m k t • (v (k + 1) - v k)

@[continuity, fun_prop]
theorem continuous_polyPath (v : ℕ → EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    Continuous (polyPath v m) := by
  have hsum : ∀ n : ℕ, Continuous fun t : I ↦
      ∑ k ∈ Finset.range n, segWeight m k t • (v (k + 1) - v k) := fun n ↦ by
    induction n with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
    | succ n ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add
          (((continuous_segWeight m n).comp continuous_subtype_val).smul continuous_const)
  exact continuous_const.add (hsum m)

@[simp]
theorem polyPath_zero (v : ℕ → EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    polyPath v m 0 = v 0 := by unfold polyPath; simp [segWeight_of_le]

@[simp]
theorem polyPath_one (v : ℕ → EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    polyPath v m 1 = v m := by
  unfold polyPath
  rw [Finset.sum_congr rfl fun k hk ↦ by
      rw [segWeight_of_ge (by simpa using (Nat.cast_le.mpr (Finset.mem_range.mp hk) :
        ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ))), one_smul],
    Finset.sum_range_sub v m, add_sub_cancel]

theorem polyPath_on_seg (v : ℕ → EuclideanSpace ℝ (Fin 2)) {m k : ℕ} (hk : k < m)
    {t : I} (ht1 : (k : ℝ) ≤ (t : ℝ) * (m : ℝ)) (ht2 : (t : ℝ) * (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) :
    polyPath v m t = v k + ((t : ℝ) * (m : ℝ) - (k : ℝ)) • (v (k + 1) - v k) := by
  unfold polyPath
  rw [← Finset.sum_range_add_sum_Ico _ hk.le, Finset.sum_eq_sum_Ico_succ_bot hk,
    Finset.sum_congr rfl fun j hj ↦ by
      have hj' : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hj)
      rw [segWeight_of_ge (by linarith), one_smul],
    Finset.sum_range_sub v k,
    Finset.sum_eq_zero fun j hj ↦ by
      rw [segWeight_of_le (ht2.trans (Nat.cast_le.mpr (Finset.mem_Ico.mp hj).1)), zero_smul],
    show segWeight m k t = (t : ℝ) * (m : ℝ) - (k : ℝ) by
      dsimp [segWeight]; push_cast at ht2
      rw [min_eq_right (by linarith), max_eq_right (by linarith)],
    add_zero]
  abel

private lemma polyPath_planarX_on_seg (v : ℕ → EuclideanSpace ℝ (Fin 2)) {m k : ℕ} (hk : k < m) :
    Set.EqOn (planarX (polyPath v m))
      (fun t ↦ (v k 0 - (k : ℝ) * (v (k + 1) 0 - v k 0)) +
        ((m : ℝ) * (v (k + 1) 0 - v k 0)) * t)
      (Set.Icc ((k : ℝ) / (m : ℝ)) (((k + 1 : ℕ) : ℝ) / (m : ℝ))) := by
  obtain ⟨hm_pos, hsub, _⟩ := grid_sub_Icc hk
  intro t ht; let u : I := ⟨t, hsub ht⟩
  change planarX (polyPath v m) u = _
  rw [planarX_apply, polyPath_on_seg v hk ((div_le_iff₀ hm_pos).mp ht.1)
    ((le_div_iff₀ hm_pos).mp ht.2), PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

private lemma polyPath_planarY_on_seg (v : ℕ → EuclideanSpace ℝ (Fin 2)) {m k : ℕ} (hk : k < m) :
    Set.EqOn (planarY (polyPath v m))
      (fun t ↦ (v k 1 - (k : ℝ) * (v (k + 1) 1 - v k 1)) +
        ((m : ℝ) * (v (k + 1) 1 - v k 1)) * t)
      (Set.Icc ((k : ℝ) / (m : ℝ)) (((k + 1 : ℕ) : ℝ) / (m : ℝ))) := by
  obtain ⟨hm_pos, hsub, _⟩ := grid_sub_Icc hk
  intro t ht; let u : I := ⟨t, hsub ht⟩
  change planarY (polyPath v m) u = _
  rw [planarY_apply, polyPath_on_seg v hk ((div_le_iff₀ hm_pos).mp ht.1)
    ((le_div_iff₀ hm_pos).mp ht.2), PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

theorem eVariationOn_polyPath_le (v : ℕ → EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    eVariationOn (polyPath v m) Set.univ ≤
      ∑ k ∈ Finset.range m, ENNReal.ofReal ‖v (k + 1) - v k‖ := by
  refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
  have hstep : ∀ i k : ℕ, 0 ≤ segWeight m k (u (i + 1)) - segWeight m k (u i) := fun i k ↦
    sub_nonneg.mpr (monotone_segWeight m k (Subtype.coe_le_coe.mpr (hu (Nat.le_succ i))))
  calc ∑ i ∈ Finset.range n, edist (polyPath v m (u (i + 1))) (polyPath v m (u i))
    ≤ ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range m,
        ENNReal.ofReal ((segWeight m k (u (i + 1)) - segWeight m k (u i)) *
          ‖v (k + 1) - v k‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [eDist_eq_eNorm_sub, ← ofReal_norm,
          ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hstep i k) (norm_nonneg _),
          show polyPath v m (u (i + 1)) - polyPath v m (u i) =
            ∑ k ∈ Finset.range m,
              (segWeight m k (u (i + 1)) - segWeight m k (u i)) • (v (k + 1) - v k) by
            unfold polyPath; rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ (sub_smul _ _ _).symm]
        refine ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
        rw [norm_smul, Real.norm_of_nonneg (hstep i k)]
    _ = ∑ k ∈ Finset.range m, ∑ i ∈ Finset.range n,
          ENNReal.ofReal ((segWeight m k (u (i + 1)) - segWeight m k (u i)) *
            ‖v (k + 1) - v k‖) := Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.range m, ENNReal.ofReal ‖v (k + 1) - v k‖ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hstep i k) (norm_nonneg _),
          ← Finset.sum_mul, Finset.sum_range_sub (fun i ↦ segWeight m k (u i)) n]
        refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) ?_)
        linarith [show (0 : ℝ) ≤ segWeight m k (u 0) from le_max_left _ _,
          show segWeight m k (u n) ≤ 1 from max_le zero_le_one (min_le_left _ _)]

theorem isContBV_polyPath (v : ℕ → EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    IsContBV (polyPath v m) :=
  (isContBV_iff (polyPath v m)).mpr ⟨continuous_polyPath v m,
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top)
      (eVariationOn_polyPath_le v m)⟩

private lemma norm_toComplex_polyPath_lt {v : ℕ → EuclideanSpace ℝ (Fin 2)} {m : ℕ}
    {R : ℝ} (hv : ∀ k ≤ m, ‖toComplex (v k)‖ < R) (t : I) :
    ‖toComplex (polyPath v m t)‖ < R := by
  rcases eq_or_ne m 0 with rfl | hm0
  · unfold polyPath; simpa using hv 0 le_rfl
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  let k : ℕ := min ⌊(t : ℝ) * (m : ℝ)⌋₊ (m - 1)
  have hk : k < m := Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
    (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.zero_lt_one)
  have ht1 : (k : ℝ) ≤ (t : ℝ) * (m : ℝ) :=
    (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans
      (Nat.floor_le (mul_nonneg t.2.1 (Nat.cast_nonneg m)))
  have ht2 : (t : ℝ) * (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    rcases le_or_gt ⌊(t : ℝ) * (m : ℝ)⌋₊ (m - 1) with hle | hgt
    · rw [show k = ⌊(t : ℝ) * (m : ℝ)⌋₊ from Nat.min_eq_left hle]; push_cast
      exact (Nat.lt_floor_add_one _).le
    · rw [show ((k + 1 : ℕ) : ℝ) = (m : ℝ) by
        rw [show k = m - 1 from Nat.min_eq_right hgt.le, Nat.sub_add_cancel (Nat.one_le_of_lt hk)]]
      exact mul_le_of_le_one_left hm_pos.le t.2.2
  rw [polyPath_on_seg v hk ht1 ht2]
  set s : ℝ := (t : ℝ) * (m : ℝ) - (k : ℝ)
  rw [show toComplex (v k + s • (v (k + 1) - v k)) =
      ((1 - s : ℝ) : ℂ) * toComplex (v k) + (s : ℂ) * toComplex (v (k + 1)) by
    rw [toComplex_add, toComplex_smul, toComplex_sub, Complex.real_smul]; push_cast; ring]
  exact convex_combo_norm_lt (hv k hk.le) (hv (k + 1) hk) (sub_nonneg.mpr ht1)
    (by push_cast at ht2; dsimp [s]; linarith)

/-- Splitting a Riemann–Stieltjes integral on `[0, 1]` across the `m` uniform subintervals
`[k / m, (k + 1) / m]`. -/
theorem stieltjesIntegral_split_grid {f g : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hf : ContinuousOn f (Set.Icc 0 1)) (hg : IsContBVOn g 0 1) :
    stieltjesIntegral f g 0 1 =
      ∑ k ∈ Finset.range m,
        stieltjesIntegral f g ((k : ℝ) / (m : ℝ)) (((k + 1 : ℕ) : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  let s : ℕ → ℝ := fun k ↦ (k : ℝ) / (m : ℝ)
  have hs_mem : ∀ k ≤ m, s k ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦
    ⟨by positivity, (div_le_one hm_pos).mpr (Nat.cast_le.mpr hk)⟩
  have htel : ∀ k ≤ m, stieltjesIntegral f g 0 (s k) =
      ∑ j ∈ Finset.range k, stieltjesIntegral f g (s j) (s (j + 1)) := by
    intro k hk; induction k with
    | zero => simp [s]
    | succ k ih =>
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk)]
        exact (stieltjesIntegral_add_adjacent (hs_mem k (Nat.lt_of_succ_le hk).le).1
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hm_pos.le)
          (hf.mono (Set.Icc_subset_Icc le_rfl (hs_mem (k + 1) hk).2))
          (hg.mono le_rfl (hs_mem (k + 1) hk).2)).symm
  simpa [s, div_self hm_pos.ne'] using htel m le_rfl

/-- Evaluation of the Riemann–Stieltjes integral `∫_a^b f(t) d(c₀ + c₁ t)` against an affine
integrator. -/
theorem stieltjesIntegral_affine_right {f : ℝ → ℝ} {a b c₀ c₁ : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    stieltjesIntegral f (fun t ↦ c₀ + c₁ * t) a b = (∫ t in a..b, f t) * c₁ := by
  have hg : IsContBVOn (fun t ↦ c₀ + c₁ * t) a b :=
    (IsContBVOn.const c₀ a b).add ((IsContBVOn.const c₁ a b).mul
      (IsContBVOn.of_lipschitzOnWith LipschitzWith.id.lipschitzOnWith))
  have hriemann : Tendsto
      (fun n : ℕ ↦ ∑ k ∈ Finset.range n,
        f (a + (k : ℝ) * (b - a) / (n : ℝ)) * ((b - a) / (n : ℝ)))
      Filter.atTop (𝓝 (∫ t in a..b, f t)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let δ₀ : ℝ := ε / (b - a + 1)
    have hδ₀ : 0 < δ₀ := div_pos hε (by linarith)
    obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hf) δ₀ hδ₀
    filter_upwards [Filter.eventually_ge_atTop 1,
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ (b - a) / (n : ℝ)) Filter.atTop (𝓝 0)).eventually
        (gt_mem_nhds hδ)] with n hn hmesh
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    let τ : ℕ → ℝ := fun k ↦ a + (k : ℝ) * (b - a) / (n : ℝ)
    have hτ_mem : ∀ k ≤ n, τ k ∈ Set.Icc a b := fun k hk ↦ ⟨by
      dsimp [τ]
      have : 0 ≤ (k : ℝ) * (b - a) / (n : ℝ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hab)) hn_pos.le
      linarith, by
      dsimp [τ]; have : (k : ℝ) * (b - a) / (n : ℝ) ≤ b - a := by
        rw [div_le_iff₀ hn_pos]; nlinarith [sub_nonneg.mpr hab, (Nat.cast_le.mpr hk : (k : ℝ) ≤ n)]
      linarith⟩
    have hτ_mono : ∀ k < n, τ k ≤ τ (k + 1) := fun k _ ↦ by
      dsimp [τ]; push_cast
      linarith [show ((k : ℝ) + 1) * (b - a) / (n : ℝ) - (k : ℝ) * (b - a) / (n : ℝ) =
        (b - a) / (n : ℝ) by ring, div_nonneg (sub_nonneg.mpr hab) hn_pos.le]
    have hpart : ∫ t in a..b, f t = ∑ k ∈ Finset.range n, ∫ t in τ k..τ (k + 1), f t := by
      rw [← show τ 0 = a by simp [τ],
        ← show τ n = b by dsimp [τ]; field_simp [hn_pos.ne']; ring]
      exact (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
        (hf.mono (Set.Icc_subset_Icc (hτ_mem k hk.le).1
          (hτ_mem (k + 1) hk).2)).intervalIntegrable_of_Icc (hτ_mono k hk)).symm
    rw [Real.dist_eq, hpart, ← Finset.sum_sub_distrib]
    have hcell : ∀ k ∈ Finset.range n,
        |f (τ k) * ((b - a) / (n : ℝ)) - ∫ t in τ k..τ (k + 1), f t| ≤
          δ₀ * ((b - a) / (n : ℝ)) := by
      intro k hk; have hk' : k < n := Finset.mem_range.mp hk
      have hlen : τ (k + 1) - τ k = (b - a) / (n : ℝ) := by dsimp [τ]; push_cast; ring
      have hint_f : IntervalIntegrable f volume (τ k) (τ (k + 1)) :=
        (hf.mono (Set.Icc_subset_Icc (hτ_mem k hk'.le).1
          (hτ_mem (k + 1) hk').2)).intervalIntegrable_of_Icc (hτ_mono k hk')
      rw [← show ∫ _ in τ k..τ (k + 1), f (τ k) = f (τ k) * ((b - a) / (n : ℝ)) by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen, mul_comm],
        ← intervalIntegral.integral_sub continuousOn_const.intervalIntegrable hint_f]
      refine (intervalIntegral.abs_integral_le_integral_abs (hτ_mono k hk')).trans
        ((intervalIntegral.integral_mono_on (g := fun _ : ℝ ↦ δ₀) (hτ_mono k hk')
          (continuousOn_const.intervalIntegrable.sub hint_f).norm
          continuousOn_const.intervalIntegrable fun t ht ↦ ?_).trans
          (by rw [intervalIntegral.integral_const, smul_eq_mul, hlen, mul_comm]))
      have hdist_t : dist (τ k) t < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.1), neg_sub]
        linarith [ht.2, hlen, hmesh]
      exact (hunif (τ k) (hτ_mem k hk'.le) t
        ⟨(hτ_mem k hk'.le).1.trans ht.1, ht.2.trans (hτ_mem (k + 1) hk').2⟩ hdist_t).le
    calc |∑ k ∈ Finset.range n, (f (τ k) * ((b - a) / (n : ℝ)) - ∫ t in τ k..τ (k + 1), f t)|
      ≤ ∑ _ ∈ Finset.range n, δ₀ * ((b - a) / (n : ℝ)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcell)
      _ = δ₀ * (b - a) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hn_pos.ne']
      _ < ε := by dsimp [δ₀]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  refine tendsto_nhds_unique ((tendsto_stieltjesSum_uniform hab hf hg).congr' ?_)
    (hriemann.mul_const c₁)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast; field_simp [hn_ne]; ring

/-- Shoelace formula for the Lévy area of a piecewise linear polygonal path `polyPath v m`. -/
theorem levyArea_polyPath (v : ℕ → EuclideanSpace ℝ (Fin 2)) {m : ℕ} (hm : 1 ≤ m) :
    levyArea (polyPath v m) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range m, (v k 0 * v (k + 1) 1 - v k 1 * v (k + 1) 0) := by
  have hpoly_bv := isContBV_polyPath v m
  rw [levyArea_def,
    stieltjesIntegral_split_grid hm hpoly_bv.isContBVOn_planarX.continuousOn
      hpoly_bv.isContBVOn_planarY,
    stieltjesIntegral_split_grid hm hpoly_bv.isContBVOn_planarY.continuousOn
      hpoly_bv.isContBVOn_planarX,
    ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < m := Finset.mem_range.mp hk
  obtain ⟨hm_pos, hsub, ha⟩ := grid_sub_Icc hk'
  have hx := polyPath_planarX_on_seg v hk'
  have hy := polyPath_planarY_on_seg v hk'
  rw [stieltjesIntegral_congr_right hy,
    stieltjesIntegral_affine_right ha (hpoly_bv.isContBVOn_planarX.continuousOn.mono hsub),
    stieltjesIntegral_congr_right hx,
    stieltjesIntegral_affine_right ha (hpoly_bv.isContBVOn_planarY.continuousOn.mono hsub),
    intervalIntegral.integral_congr (fun t ht ↦ hx (Set.uIcc_of_le ha ▸ ht)),
    intervalIntegral.integral_congr (fun t ht ↦ hy (Set.uIcc_of_le ha ▸ ht))]
  have hint_lin : ∀ a₀ a₁ : ℝ,
      ∫ t in ((k : ℝ) / (m : ℝ))..(((k + 1 : ℕ) : ℝ) / (m : ℝ)), (a₀ + a₁ * t) =
        a₀ * (((k + 1 : ℕ) : ℝ) / (m : ℝ) - (k : ℝ) / (m : ℝ)) +
          a₁ * ((((k + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2 - ((k : ℝ) / (m : ℝ)) ^ 2) / 2 := fun a₀ a₁ ↦ by
    rw [intervalIntegral.integral_add (g := fun t : ℝ ↦ a₁ * t)
        (continuous_const.intervalIntegrable _ _)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, mul_comm,
      intervalIntegral.integral_const_mul, integral_id]; ring
  rw [hint_lin, hint_lin]; push_cast; field_simp [hm_pos.ne']; ring

private lemma integral_ball_segment_angularForm {R : ℝ} (hR : 0 < R)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : ‖toComplex p‖ < R) (hq : ‖toComplex q‖ < R) :
    IntegrableOn (fun z₀ : ℂ ↦ ∫ t in (0 : ℝ)..1,
        (((p + t • (q - p)) 0 - z₀.re) * (q 1 - p 1) -
          ((p + t • (q - p)) 1 - z₀.im) * (q 0 - p 0)) /
        ‖toComplex (p + t • (q - p)) - z₀‖ ^ 2)
      (Metric.ball (0 : ℂ) R) volume ∧
    ∫ z₀ in Metric.ball (0 : ℂ) R,
        ∫ t in (0 : ℝ)..1,
          (((p + t • (q - p)) 0 - z₀.re) * (q 1 - p 1) -
            ((p + t • (q - p)) 1 - z₀.im) * (q 0 - p 0)) /
          ‖toComplex (p + t • (q - p)) - z₀‖ ^ 2 =
      Real.pi * (p 0 * q 1 - p 1 * q 0) := by
  let seg : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ p + t • (q - p)
  let d : ℂ := toComplex (q - p)
  have htoC : Measurable toComplex := by
    rw [show toComplex = fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0 : ℂ) + (w 1 : ℂ) * Complex.I by
      ext w; apply Complex.ext <;> simp [toComplex_re, toComplex_im]]
    fun_prop
  have hseg_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖toComplex (seg t)‖ < R := fun t ht ↦ by
    rw [show toComplex (seg t) = ((1 - t : ℝ) : ℂ) * toComplex p + (t : ℂ) * toComplex q by
      dsimp [seg]; rw [toComplex_add, toComplex_smul, toComplex_sub, Complex.real_smul]
      push_cast; ring]
    exact convex_combo_norm_lt hp hq ht.1 ht.2
  have hsub : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Metric.ball (0 : ℂ) R ⊆ Metric.ball (toComplex (seg t)) (2 * R) := fun t ht z₀ hz₀ ↦ by
    simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at hz₀ ⊢
    linarith [norm_sub_le z₀ (toComplex (seg t)), hseg_ball t ht]
  let Φ : ℂ × ℝ → ℝ := fun u ↦
    (((seg u.2) 0 - u.1.re) * (q 1 - p 1) - ((seg u.2) 1 - u.1.im) * (q 0 - p 0)) /
      ‖toComplex (seg u.2) - u.1‖ ^ 2
  have hΦ_eq_im : ∀ z₀ : ℂ, ∀ t : ℝ,
      Φ (z₀, t) =
        ((starRingEnd ℂ (toComplex (seg t) - z₀) / (‖toComplex (seg t) - z₀‖ ^ 2 : ℂ)) * d).im := by
    intro z₀ t; dsimp [Φ, d]
    rw [div_mul_eq_mul_div, ← Complex.ofReal_pow, Complex.div_ofReal_im, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, toComplex_re, toComplex_im,
      toComplex_re, toComplex_im, PiLp.sub_apply, PiLp.sub_apply]; ring
  have hΦ_int : IntegrableOn Φ (Metric.ball (0 : ℂ) R ×ˢ Set.Icc (0 : ℝ) 1)
      (volume.prod volume) := by
    have hmeas : Measurable Φ := by unfold Φ seg; fun_prop
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm, ← Measure.prod_restrict,
      MeasureTheory.lintegral_prod_symm _ hmeas.norm.ennreal_ofReal.aemeasurable]
    refine (setLIntegral_mono' (g := fun _ : ℝ ↦ ENNReal.ofReal (2 * Real.pi * (2 * R) * ‖q - p‖))
      measurableSet_Icc fun t ht ↦ ?_).trans_lt (by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    obtain ⟨hint_ball, hbound_ball⟩ :=
      integrableOn_ball_inv_norm (toComplex (seg t)) (by positivity : 0 < 2 * R)
    calc (∫⁻ z₀ in Metric.ball (0 : ℂ) R, ENNReal.ofReal ‖Φ (z₀, t)‖)
      ≤ ∫⁻ z₀ in Metric.ball (toComplex (seg t)) (2 * R),
          ENNReal.ofReal (‖toComplex (seg t) - z₀‖⁻¹ * ‖q - p‖) :=
        (lintegral_mono fun z₀ ↦ ENNReal.ofReal_le_ofReal (by
          rw [Real.norm_eq_abs, hΦ_eq_im, ← norm_toComplex (q - p)]
          exact (Complex.abs_im_le_norm _).trans
            (norm_conj_div_norm_sq_mul_le (toComplex (seg t) - z₀) d))).trans
          (lintegral_mono_set (hsub t ht))
      _ = ENNReal.ofReal ((∫ z₀ in Metric.ball (toComplex (seg t)) (2 * R),
            ‖toComplex (seg t) - z₀‖⁻¹) * ‖q - p‖) := by
          rw [← integral_mul_const, ofReal_integral_eq_lintegral_ofReal (hint_ball.mul_const _)
            (Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
              (norm_nonneg _))]
      _ ≤ ENNReal.ofReal (2 * Real.pi * (2 * R) * ‖q - p‖) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hbound_ball (norm_nonneg _))
  have hinner_t : ∀ z₀ : ℂ,
      (∫ t in Set.Icc (0 : ℝ) 1, Φ (z₀, t)) = ∫ t in (0 : ℝ)..1, Φ (z₀, t) := fun z₀ ↦ by
    rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1))]
  have hΦ_int' : Integrable Φ ((volume.restrict (Metric.ball (0 : ℂ) R)).prod
      (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    rwa [IntegrableOn, ← Measure.prod_restrict] at hΦ_int
  refine ⟨by have h := hΦ_int'.integral_prod_left; simp only [hinner_t] at h; exact h, ?_⟩
  have hinner_z : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∫ z₀ in Metric.ball (0 : ℂ) R, Φ (z₀, t)) = Real.pi * (p 0 * q 1 - p 1 * q 0) := by
    intro t ht; simp_rw [hΦ_eq_im]
    have hint_c : IntegrableOn
        (fun z₀ : ℂ ↦ (starRingEnd ℂ (toComplex (seg t) - z₀) /
          (‖toComplex (seg t) - z₀‖ ^ 2 : ℂ)) * d)
        (Metric.ball (0 : ℂ) R) volume :=
      (((integrableOn_ball_inv_norm (toComplex (seg t)) (by positivity : 0 < 2 * R)
        ).1.mono_set (hsub t ht)).mul_const ‖d‖).mono'
        (by fun_prop : Measurable _).aestronglyMeasurable
        (Eventually.of_forall fun z₀ ↦ norm_conj_div_norm_sq_mul_le (toComplex (seg t) - z₀) d)
    change ∫ z₀ in Metric.ball (0 : ℂ) R,
      RCLike.im ((starRingEnd ℂ (toComplex (seg t) - z₀) /
        (‖toComplex (seg t) - z₀‖ ^ 2 : ℂ)) * d) = _
    rw [integral_im hint_c, integral_mul_const,
      integral_ball_sub_div_norm_sq hR (by simpa [Metric.mem_ball] using hseg_ball t ht)]
    dsimp [seg, d]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, toComplex_re, toComplex_im,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  calc (∫ z₀ in Metric.ball (0 : ℂ) R, ∫ t in (0 : ℝ)..1, Φ (z₀, t))
    = ∫ z₀ in Metric.ball (0 : ℂ) R, ∫ t in Set.Icc (0 : ℝ) 1, Φ (z₀, t) := by simp_rw [hinner_t]
    _ = ∫ t in Set.Icc (0 : ℝ) 1, ∫ z₀ in Metric.ball (0 : ℂ) R, Φ (z₀, t) :=
        MeasureTheory.integral_integral_swap hΦ_int'
    _ = ∫ _ in Set.Icc (0 : ℝ) 1, Real.pi * (p 0 * q 1 - p 1 * q 0) :=
        setIntegral_congr_fun measurableSet_Icc hinner_z
    _ = Real.pi * (p 0 * q 1 - p 1 * q 0) := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Icc]; simp

/-- Winding-number integral representation of Lévy area on closed polygonal planar loops. -/
theorem levyArea_polyPath_eq_integral_windingNumber {v : ℕ → EuclideanSpace ℝ (Fin 2)}
    {m : ℕ} (hm : 1 ≤ m) (hclosed : v 0 = v m) :
    levyArea (polyPath v m) =
      ∫ z₀ : ℂ, (windingNumberTotal (polyPath v m) (continuous_polyPath v m)
        (by rw [polyPath_zero, polyPath_one, hclosed]) z₀ : ℝ) := by
  let P := polyPath v m
  have hP : IsContBV P := isContBV_polyPath v m
  have hP_closed : P 0 = P 1 := by simp [P, polyPath_zero, polyPath_one, hclosed]
  let R : ℝ := (∑ k ∈ Finset.range (m + 1), ‖toComplex (v k)‖) + 1
  have hR : 0 < R := lt_of_le_of_lt (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (lt_add_one _)
  have hv : ∀ k ≤ m, ‖toComplex (v k)‖ < R := fun k hk ↦
    lt_of_le_of_lt (Finset.single_le_sum (f := fun j ↦ ‖toComplex (v j)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) (lt_add_one _)
  have hint_supp : ∫ z₀ : ℂ, (windingNumberTotal P hP.continuous hP_closed z₀ : ℝ) =
      ∫ z₀ in Metric.ball (0 : ℂ) R, (windingNumberTotal P hP.continuous hP_closed z₀ : ℝ) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z₀ hz₀ ↦ ?_).symm
    simp only [Metric.mem_ball, dist_zero_right, not_lt] at hz₀
    rw [windingNumberTotal_eq_zero_of_outside_ball hP.continuous hP_closed fun t ↦
      (norm_toComplex_polyPath_lt (v := v) hv t).trans_le hz₀, Int.cast_zero]
  let ψ : ℕ → ℂ → ℝ := fun k z₀ ↦ ∫ t in (0 : ℝ)..1,
    (((v k + t • (v (k + 1) - v k)) 0 - z₀.re) * (v (k + 1) 1 - v k 1) -
      ((v k + t • (v (k + 1) - v k)) 1 - z₀.im) * (v (k + 1) 0 - v k 0)) /
    ‖toComplex (v k + t • (v (k + 1) - v k)) - z₀‖ ^ 2
  have hden_pos_off : ∀ z₀ ∉ Set.range (toComplex ∘ P), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < (planarX P t - z₀.re) ^ 2 + (planarY P t - z₀.im) ^ 2 := fun z₀ hz₀ t ht ↦ by
    let s : I := ⟨t, ht⟩
    have hnorm : ‖toComplex (P s) - z₀‖ ^ 2 =
        (planarX P t - z₀.re) ^ 2 + (planarY P t - z₀.im) ^ 2 := by
      rw [planarX_apply P s, planarY_apply P s, Complex.sq_norm, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, toComplex_re, toComplex_im]
      ring
    rw [← hnorm]; exact sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hz₀ ⟨s, sub_eq_zero.mp h⟩)
  have hae_sum : ∀ᵐ z₀ ∂(volume.restrict (Metric.ball (0 : ℂ) R)),
      (2 * Real.pi) * (windingNumberTotal P hP.continuous hP_closed z₀ : ℝ) =
        ∑ k ∈ Finset.range m, ψ k z₀ := by
    filter_upwards [ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr
      (volume_range_toComplex_eq_zero hP))] with z₀ hz₀
    rw [windingNumberTotal_of_notMem_range hP.continuous hP_closed hz₀,
      two_pi_mul_windingNumberBV_eq_stieltjesIntegral hP hP_closed z₀ hz₀]
    let fx : ℝ → ℝ := fun t ↦ (planarX P t - z₀.re) /
      ((planarX P t - z₀.re) ^ 2 + (planarY P t - z₀.im) ^ 2)
    let fy : ℝ → ℝ := fun t ↦ (planarY P t - z₀.im) /
      ((planarX P t - z₀.re) ^ 2 + (planarY P t - z₀.im) ^ 2)
    have hden : ContinuousOn (fun t ↦
        (planarX P t - z₀.re) ^ 2 + (planarY P t - z₀.im) ^ 2) (Set.Icc 0 1) :=
      (((continuous_planarX hP.continuous).continuousOn.sub continuousOn_const).pow 2).add
        (((continuous_planarY hP.continuous).continuousOn.sub continuousOn_const).pow 2)
    have hfx_cont : ContinuousOn fx (Set.Icc 0 1) :=
      ((continuous_planarX hP.continuous).continuousOn.sub continuousOn_const).div hden
        fun t ht ↦ (hden_pos_off z₀ hz₀ t ht).ne'
    have hfy_cont : ContinuousOn fy (Set.Icc 0 1) :=
      ((continuous_planarY hP.continuous).continuousOn.sub continuousOn_const).div hden
        fun t ht ↦ (hden_pos_off z₀ hz₀ t ht).ne'
    rw [stieltjesIntegral_split_grid hm hfx_cont hP.isContBVOn_planarY,
      stieltjesIntegral_split_grid hm hfy_cont hP.isContBVOn_planarX, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < m := Finset.mem_range.mp hk
    obtain ⟨hm_pos, hsub_Icc, ha⟩ := grid_sub_Icc hk'
    rw [stieltjesIntegral_congr_right (polyPath_planarY_on_seg v hk'),
      stieltjesIntegral_affine_right ha (hfx_cont.mono hsub_Icc),
      stieltjesIntegral_congr_right (polyPath_planarX_on_seg v hk'),
      stieltjesIntegral_affine_right ha (hfy_cont.mono hsub_Icc)]
    have hchange : ∀ g : ℝ → ℝ,
        (∫ t in ((k : ℝ) / (m : ℝ))..(((k + 1 : ℕ) : ℝ) / (m : ℝ)), g t) * (m : ℝ) =
          ∫ s in (0 : ℝ)..1, g ((1 / (m : ℝ)) * s + (k : ℝ) / (m : ℝ)) := fun g ↦ by
      have hcomp := intervalIntegral.integral_comp_mul_add (f := g) (a := (0 : ℝ)) (b := 1)
        (c := 1 / (m : ℝ)) (d := (k : ℝ) / (m : ℝ)) (one_div_ne_zero hm_pos.ne')
      rw [show (1 / (m : ℝ)) * 0 + (k : ℝ) / (m : ℝ) = (k : ℝ) / (m : ℝ) by ring,
        show (1 / (m : ℝ)) * 1 + (k : ℝ) / (m : ℝ) = ((k + 1 : ℕ) : ℝ) / (m : ℝ) by
          push_cast; ring, smul_eq_mul, inv_div, div_one] at hcomp
      rw [mul_comm _ (m : ℝ), ← hcomp]
    have hmap_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 / (m : ℝ)) * s + (k : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s hs ↦ by
      refine hsub_Icc ⟨le_add_of_nonneg_left
        (mul_nonneg (div_nonneg zero_le_one hm_pos.le) hs.1), ?_⟩
      push_cast; rw [div_mul_eq_mul_div, one_mul, ← add_div, div_le_div_iff_of_pos_right hm_pos]
      linarith [hs.2]
    have hseg_int : ∀ (g : ℝ → ℝ) (c : ℝ), ContinuousOn g (Set.Icc 0 1) →
        IntervalIntegrable (fun s : ℝ ↦ g ((1 / (m : ℝ)) * s + (k : ℝ) / (m : ℝ)) * c)
          volume 0 1 := fun g c hg ↦
      ((hg.comp (by fun_prop : ContinuousOn
          (fun s : ℝ ↦ (1 / (m : ℝ)) * s + (k : ℝ) / (m : ℝ)) (Set.Icc 0 1))
        hmap_mem).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
    rw [← mul_assoc, hchange fx, ← intervalIntegral.integral_mul_const,
      ← mul_assoc, hchange fy, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub (hseg_int fx _ hfx_cont) (hseg_int fy _ hfy_cont)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    let u : I := ⟨(1 / (m : ℝ)) * s + (k : ℝ) / (m : ℝ), hmap_mem s hs⟩
    have hu_seg : P u = v k + s • (v (k + 1) - v k) := by
      have hm1 : (k : ℝ) ≤ (u : ℝ) * (m : ℝ) := by
        dsimp [u]; field_simp [hm_pos.ne']; linarith [hs.1]
      have hm2 : (u : ℝ) * (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        dsimp [u]; push_cast; field_simp [hm_pos.ne']; linarith [hs.2]
      dsimp [P]; rw [polyPath_on_seg v hk' hm1 hm2]; congr 1; congr 1
      dsimp [u]; field_simp [hm_pos.ne']; ring
    have hX_u : planarX P ((1 / (m : ℝ)) * s + (k : ℝ) / (m : ℝ)) =
        (v k + s • (v (k + 1) - v k)) 0 := by change planarX P u = _; rw [planarX_apply, hu_seg]
    have hY_u : planarY P ((1 / (m : ℝ)) * s + (k : ℝ) / (m : ℝ)) =
        (v k + s • (v (k + 1) - v k)) 1 := by change planarY P u = _; rw [planarY_apply, hu_seg]
    have hnorm_u : (planarX P ((1 / (m : ℝ)) * s + (k : ℝ) / (m : ℝ)) - z₀.re) ^ 2 +
        (planarY P ((1 / (m : ℝ)) * s + (k : ℝ) / (m : ℝ)) - z₀.im) ^ 2 =
        ‖toComplex (v k + s • (v (k + 1) - v k)) - z₀‖ ^ 2 := by
      rw [hX_u, hY_u, Complex.sq_norm, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, toComplex_re, toComplex_im]
      ring
    dsimp [fx, fy]; rw [hnorm_u, hX_u, hY_u, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_sub_div_same]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have hint_sum : ∀ n : ℕ, n ≤ m →
      IntegrableOn (fun z₀ : ℂ ↦ ∑ k ∈ Finset.range n, ψ k z₀)
        (Metric.ball (0 : ℂ) R) volume ∧
      (∫ z₀ in Metric.ball (0 : ℂ) R, ∑ k ∈ Finset.range n, ψ k z₀) =
        ∑ k ∈ Finset.range n, ∫ z₀ in Metric.ball (0 : ℂ) R, ψ k z₀ := fun n hn ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
        obtain ⟨hi1, hi2⟩ := ih (Nat.le_of_succ_le hn)
        have hψn := (integral_ball_segment_angularForm hR
          (hv n (Nat.lt_of_succ_le hn).le) (hv (n + 1) (Nat.lt_of_succ_le hn))).1
        simp_rw [Finset.sum_range_succ]
        exact ⟨hi1.add hψn, by rw [integral_add hi1 hψn, hi2]⟩
  have htot : (2 * Real.pi) *
      ∫ z₀ in Metric.ball (0 : ℂ) R, (windingNumberTotal P hP.continuous hP_closed z₀ : ℝ) =
      (2 * Real.pi) * levyArea P := by
    rw [← integral_const_mul,
      setIntegral_congr_ae measurableSet_ball (ae_imp_of_ae_restrict hae_sum),
      (hint_sum m le_rfl).2,
      Finset.sum_congr rfl fun k hk ↦ (integral_ball_segment_angularForm hR
        (hv k (Finset.mem_range.mp hk).le) (hv (k + 1) (Finset.mem_range.mp hk))).2,
      levyArea_polyPath v hm, ← Finset.mul_sum]; ring
  rw [hint_supp]; exact mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) htot.symm

end Papers.arxiv_2609_12283
