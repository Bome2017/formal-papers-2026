module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximiliano Vazquez, "Default-Distance
   Entropy and Metric Dimension in Finite Geometries", arXiv:2608.27788,
   https://arxiv.org/abs/2608.27788. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BilinearFormsGraph
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2608_27788.EntropyCodes

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basis
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Metric Dimension of Bilinear Forms Graphs

This module formalizes the default-distance entropy analysis of bilinear forms graphs over finite
fields from Maximiliano Vazquez, *Default-Distance Entropy and Metric Dimension in Finite
Geometries* (`arXiv:2608.27788`), under standard Lean axioms:

1. **Uniform matrix rank entropy**: `bilinearFormsGraphFin` and `uniformMatrixRankEntropy`,
   bijection and landmark translation invariance, transpose symmetry, `r = 0` vanishing,
   strict positivity (`1 ≤ n`, `1 ≤ d`), and the exact `r = 1` binary-entropy formula + limit.
2. **Full-column-rank and rank-defect probabilities**: `uniformMatrixRankProb`, `rankDefectProb`,
   exact product formulas `prob_rank_eq_full` and `prob_rank_lt_full`, geometric upper bounds,
   and `tendsto_rankDefectProb_mul_pow` (`p_n q^n → (q^d - 1) / (q - 1)`).
3. **Rank-defect Fano entropy bounds**: `uniformMatrixRankEntropy_le_explicit`, uniform
   `1 ≤ r ≤ m` bounds `exists_uniformMatrixRankEntropy_le_of_le`, and fixed-`d` asymptotics.
4. **Metric dimension of bilinear forms graphs**: `bilinear_metricDim_lower_asymptotic`,
   `bilinear_metricDim_le_of_le`, `bilinear_metricDim_isTheta`, and `thm_bilinear`.

## Source correspondence

* `default_distance.tex`:
  `bilinearFormsGraphFin`, `uniformMatrixRankEntropy`, `prob_rank_eq_full`, `prob_rank_lt_full`,
  `exists_uniformMatrixRankEntropy_le_of_le`, and `thm_bilinear`.
-/

public section

namespace Papers.arxiv_2608_27788

open scoped BigOperators
open MeasureTheory ProbabilityTheory Asymptotics

/-! ### 1. Finite Bilinear Forms Graph and Uniform Matrix Rank Entropy -/

section RankEntropy

/-- Finite-dimensional bilinear forms graph `H_F(n, d)` on `Matrix (Fin n) (Fin d) F`, where two
matrices `A` and `B` are adjacent iff `(A - B).rank = 1`. -/
abbrev bilinearFormsGraphFin (F : Type*) [Field F] (n d : ℕ) :
    SimpleGraph (Matrix (Fin n) (Fin d) F) :=
  SimpleGraph.bilinearFormsGraph F (Fin n) (Fin d)

/-- Definitional expansion of `bilinearFormsGraphFin`. -/
theorem bilinearFormsGraphFin_def (F : Type*) [Field F] (n d : ℕ) :
    bilinearFormsGraphFin F n d = SimpleGraph.bilinearFormsGraph F (Fin n) (Fin d) := by rfl

private lemma card_matrix_fin_eq (F : Type*) [Fintype F] (l r : ℕ) :
    Fintype.card (Matrix (Fin l) (Fin r) F) = Fintype.card F ^ (l * r) := by
  change Fintype.card (Fin l → Fin r → F) = _
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
    Nat.mul_comm]

private lemma card_field_ge_two (F : Type*) [Field F] [Fintype F] : 2 ≤ Fintype.card F :=
  Nat.succ_le_of_lt Fintype.one_lt_card

private lemma cast_card_field_gt_one (F : Type*) [Field F] [Fintype F] :
    (1 : ℝ) < (Fintype.card F : ℝ) := by
  have h2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast card_field_ge_two F
  linarith

private lemma logb_two_card_field_pos (F : Type*) [Field F] [Fintype F] :
    0 < Real.logb 2 (Fintype.card F) :=
  Real.logb_pos one_lt_two (cast_card_field_gt_one F)

/-- Base-2 discrete Shannon entropy `H(rank X)` of the rank of a uniformly chosen `l × r` matrix
over a finite field `F`. -/
noncomputable def uniformMatrixRankEntropy (F : Type*) [Field F] [Fintype F] (l r : ℕ) : ℝ :=
  @shannonEntropyBaseTwo (Matrix (Fin l) (Fin r) F) ℕ ⊤ _
    (fun M : Matrix (Fin l) (Fin r) F ↦ M.rank)
    (@uniformMeasure (Matrix (Fin l) (Fin r) F) _ inferInstance ⊤)

/-- Definitional expansion of `uniformMatrixRankEntropy` on the discrete measurable space `⊤`. -/
theorem uniformMatrixRankEntropy_def (F : Type*) [Field F] [Fintype F] (l r : ℕ) :
    uniformMatrixRankEntropy F l r =
      @shannonEntropyBaseTwo (Matrix (Fin l) (Fin r) F) ℕ ⊤ _
        (fun M : Matrix (Fin l) (Fin r) F ↦ M.rank)
        (@uniformMeasure (Matrix (Fin l) (Fin r) F) _ inferInstance ⊤) := by rfl

/-- For any finite nonempty discrete measurable space `Ω` and bijection
`e : Ω ≃ Matrix (Fin l) (Fin r) F`, the base-2 Shannon entropy of `ω ↦ (e ω).rank` under
`uniformMeasure Ω` equals `uniformMatrixRankEntropy F l r`. -/
theorem shannonEntropyBaseTwo_rank_of_equiv_uniformMeasure {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {F : Type*} [Field F] [Fintype F]
    {l r : ℕ} (e : Ω ≃ Matrix (Fin l) (Fin r) F) :
    shannonEntropyBaseTwo (fun ω : Ω ↦ (e ω).rank) (uniformMeasure Ω) =
      uniformMatrixRankEntropy F l r := by
  let _ : MeasurableSpace (Matrix (Fin l) (Fin r) F) := ⊤
  have hem : Measurable (e : Ω → Matrix (Fin l) (Fin r) F) := Measurable.of_discrete
  have hrm : Measurable (fun M : Matrix (Fin l) (Fin r) F ↦ M.rank) := Measurable.of_discrete
  rw [uniformMatrixRankEntropy_def]
  refine shannonEntropyBaseTwo_congr_map ?_
  rw [show (fun ω : Ω ↦ (e ω).rank) = (fun M : Matrix (Fin l) (Fin r) F ↦ M.rank) ∘ e from rfl,
    ← Measure.map_map hrm hem, map_equiv_uniformMeasure_of_equiv e]

/-- On any discrete measurable space structure on `Matrix (Fin l) (Fin r) F`, the rank entropy
under `uniformMeasure` coincides with `uniformMatrixRankEntropy F l r`. -/
@[simp]
theorem shannonEntropyBaseTwo_rank_uniformMeasure (F : Type*) [Field F] [Fintype F] (l r : ℕ)
    [MeasurableSpace (Matrix (Fin l) (Fin r) F)]
    [DiscreteMeasurableSpace (Matrix (Fin l) (Fin r) F)] :
    shannonEntropyBaseTwo (fun M : Matrix (Fin l) (Fin r) F ↦ M.rank)
      (uniformMeasure (Matrix (Fin l) (Fin r) F)) = uniformMatrixRankEntropy F l r :=
  shannonEntropyBaseTwo_rank_of_equiv_uniformMeasure (Equiv.refl _)

/-- Landmark translation invariance on any discrete measurable space structure on
`Matrix (Fin n) (Fin d) F`. -/
theorem dist_entropy_bilinearFormsGraphFin_uniformMeasure (F : Type*) [Field F] [Fintype F]
    (n d : ℕ) [MeasurableSpace (Matrix (Fin n) (Fin d) F)]
    [DiscreteMeasurableSpace (Matrix (Fin n) (Fin d) F)] (A : Matrix (Fin n) (Fin d) F) :
    shannonEntropyBaseTwo
      (fun X : Matrix (Fin n) (Fin d) F ↦ (bilinearFormsGraphFin F n d).dist A X)
      (uniformMeasure (Matrix (Fin n) (Fin d) F)) = uniformMatrixRankEntropy F n d := by
  have heq : (fun X : Matrix (Fin n) (Fin d) F ↦ (bilinearFormsGraphFin F n d).dist A X) =
      fun X ↦ (Equiv.subRight A X).rank := by
    funext X
    rw [SimpleGraph.dist_bilinearFormsGraph, Equiv.subRight_apply, ← neg_sub X A, Matrix.rank_neg]
  rw [heq]; exact shannonEntropyBaseTwo_rank_of_equiv_uniformMeasure (Equiv.subRight A)

/-- **Landmark translation invariance**: for any fixed matrix `A : Matrix (Fin n) (Fin d) F`, the
distance `X ↦ (bilinearFormsGraphFin F n d).dist A X` of a uniform matrix `X` has base-2 Shannon
entropy `uniformMatrixRankEntropy F n d`, independent of `A`. -/
theorem dist_entropy_bilinearFormsGraphFin_eq (F : Type*) [Field F] [Fintype F] (n d : ℕ)
    (A : Matrix (Fin n) (Fin d) F) :
    @shannonEntropyBaseTwo (Matrix (Fin n) (Fin d) F) ℕ ⊤ _
      (fun X : Matrix (Fin n) (Fin d) F ↦ (bilinearFormsGraphFin F n d).dist A X)
      (@uniformMeasure (Matrix (Fin n) (Fin d) F) _ inferInstance ⊤) =
      uniformMatrixRankEntropy F n d :=
  @dist_entropy_bilinearFormsGraphFin_uniformMeasure F _ _ n d ⊤ inferInstance A

/-- `uniformMatrixRankEntropy F l r` is always nonnegative. -/
theorem uniformMatrixRankEntropy_nonneg (F : Type*) [Field F] [Fintype F] (l r : ℕ) :
    0 ≤ uniformMatrixRankEntropy F l r := by
  let _ : MeasurableSpace (Matrix (Fin l) (Fin r) F) := ⊤
  rw [uniformMatrixRankEntropy_def]; exact shannonEntropyBaseTwo_nonneg _ _

/-- Transpose symmetry: `uniformMatrixRankEntropy F l r = uniformMatrixRankEntropy F r l`. -/
theorem uniformMatrixRankEntropy_comm (F : Type*) [Field F] [Fintype F] (l r : ℕ) :
    uniformMatrixRankEntropy F l r = uniformMatrixRankEntropy F r l := by
  let _ : MeasurableSpace (Matrix (Fin l) (Fin r) F) := ⊤
  let e : Matrix (Fin l) (Fin r) F ≃ Matrix (Fin r) (Fin l) F :=
    ⟨Matrix.transpose, Matrix.transpose, Matrix.transpose_transpose, Matrix.transpose_transpose⟩
  have h := shannonEntropyBaseTwo_rank_of_equiv_uniformMeasure e
  rwa [show (fun M : Matrix (Fin l) (Fin r) F ↦ (e M).rank) = fun M ↦ M.rank from
    funext Matrix.rank_transpose, shannonEntropyBaseTwo_rank_uniformMeasure] at h

/-- When `r = 0`, every `l × 0` matrix has rank `0`, so `uniformMatrixRankEntropy F l 0 = 0`. -/
@[simp, grind =]
theorem uniformMatrixRankEntropy_zero_right (F : Type*) [Field F] [Fintype F] (l : ℕ) :
    uniformMatrixRankEntropy F l 0 = 0 := by
  let _ : MeasurableSpace (Matrix (Fin l) (Fin 0) F) := ⊤
  rw [uniformMatrixRankEntropy_def, show (fun M : Matrix (Fin l) (Fin 0) F ↦ M.rank) =
    fun _ ↦ 0 by funext M; rw [Subsingleton.elim M 0, Matrix.rank_zero],
    shannonEntropyBaseTwo_const]

/-- When `l = 0`, every `0 × r` matrix has rank `0`, so `uniformMatrixRankEntropy F 0 r = 0`. -/
@[simp, grind =]
theorem uniformMatrixRankEntropy_zero_left (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    uniformMatrixRankEntropy F 0 r = 0 := by
  rw [uniformMatrixRankEntropy_comm, uniformMatrixRankEntropy_zero_right]

private lemma rank_eq_zero_iff_eq_zero_fin {F : Type*} [Field F] {l r : ℕ}
    {M : Matrix (Fin l) (Fin r) F} : M.rank = 0 ↔ M = 0 := by
  rw [← Nat.le_zero, Matrix.rank_le_iff_exists_eq_mul M 0]
  exact ⟨fun ⟨_, _, h⟩ ↦ by ext i j; simp [h], fun h ↦ ⟨0, 0, by simp [h]⟩⟩

/-- For `1 ≤ n` and `1 ≤ d`, `uniformMatrixRankEntropy F n d` is strictly positive because the
zero matrix has rank `0` while a nonzero matrix entry produces positive rank. -/
theorem uniformMatrixRankEntropy_pos (F : Type*) [Field F] [Fintype F] {n d : ℕ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) : 0 < uniformMatrixRankEntropy F n d := by
  classical
  let _ : MeasurableSpace (Matrix (Fin n) (Fin d) F) := ⊤
  let P : Measure (Matrix (Fin n) (Fin d) F) := uniformMeasure (Matrix (Fin n) (Fin d) F)
  let R' : Matrix (Fin n) (Fin d) F → Fin (d + 1) :=
    fun M ↦ ⟨M.rank, Nat.lt_succ_of_le (M.rank_le_card_width.trans_eq (Fintype.card_fin d))⟩
  have hR'm : Measurable R' := Measurable.of_discrete
  rw [uniformMatrixRankEntropy_def,
    shannonEntropyBaseTwo_comp_inj (P := P) (X := R') (f := Fin.val) Fin.val_injective hR'm,
    shannonEntropyBaseTwo_eq_shannonEntropyRVReal_div_log_two,
    InformationTheory.shannonEntropyRVReal_def]
  refine div_pos (lt_of_le_of_ne (InformationTheory.shannonEntropyReal_nonneg (P.map R'))
    fun h0 ↦ ?_) (Real.log_pos one_lt_two)
  obtain ⟨a, ha⟩ := (InformationTheory.shannonEntropyReal_eq_zero_iff (P.map R')).mp h0.symm
  let M₁ : Matrix (Fin n) (Fin d) F := Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1
  have hM₁_ne : M₁ ≠ 0 := fun h ↦ by
    simpa [M₁, Matrix.single] using congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
  have hR'_ne : R' (0 : Matrix (Fin n) (Fin d) F) ≠ R' M₁ := fun heq ↦
    mt rank_eq_zero_iff_eq_zero_fin.mp hM₁_ne (by simpa [R'] using (congrArg Fin.val heq).symm)
  have hpos_eval : ∀ M : Matrix (Fin n) (Fin d) F, R' M = a := fun M ↦ by
    by_contra hne
    have hsub : ({M} : Set (Matrix (Fin n) (Fin d) F)) ⊆ R' ⁻¹' {R' M} := by simp
    have hpos_c : 0 < (Fintype.card (Matrix (Fin n) (Fin d) F) : ℝ) := by positivity
    have hp : 0 < (P.map R').real {R' M} := by
      rw [Measure.real, Measure.map_apply hR'm (measurableSet_singleton (R' M)), ← Measure.real]
      exact (inv_pos.mpr hpos_c).trans_le
        (uniformMeasure_real_singleton M (V := Matrix (Fin n) (Fin d) F) ▸ measureReal_mono hsub)
    rw [ha, Measure.real, Measure.dirac_apply' a (measurableSet_singleton (R' M))] at hp
    simp [hne] at hp
  exact hR'_ne ((hpos_eval 0).trans (hpos_eval M₁).symm)

end RankEntropy

/-! ### 2. Exact Rank-One Entropy Formula and Asymptotics -/

section RankOneEntropy

/-- **Exact rank-one matrix entropy**: a uniform `l × 1` matrix over `F` has rank `0` with
probability `|F| ^ (-l)` and rank `1` otherwise, so its rank entropy equals
`binEntropyBaseTwo ((Fintype.card F : ℝ) ^ (-(l : ℤ)))`. -/
theorem uniformMatrixRankEntropy_one_right (F : Type*) [Field F] [Fintype F] (l : ℕ) :
    uniformMatrixRankEntropy F l 1 =
      binEntropyBaseTwo ((Fintype.card F : ℝ) ^ (-(l : ℤ))) := by
  classical
  rcases eq_or_ne l 0 with rfl | hl
  · simp
  · let _ : MeasurableSpace (Matrix (Fin l) (Fin 1) F) := ⊤
    let P : Measure (Matrix (Fin l) (Fin 1) F) := uniformMeasure (Matrix (Fin l) (Fin 1) F)
    let b : Matrix (Fin l) (Fin 1) F → Bool := fun M ↦ decide (M = 0)
    have hbm : Measurable b := Measurable.of_discrete
    have hrk_eq : (fun M : Matrix (Fin l) (Fin 1) F ↦ M.rank) = fun M ↦ cond (b M) 0 1 := by
      funext M; by_cases hM : M = 0
      · simp [b, hM]
      · have hle : M.rank ≤ 1 := M.rank_le_card_width.trans_eq (Fintype.card_fin 1)
        have hpos := Nat.pos_of_ne_zero (mt rank_eq_zero_iff_eq_zero_fin.mp hM)
        simp [b, hM, show M.rank = 1 by omega]
    have hinj : Function.Injective (fun x : Bool ↦ (cond x 0 1 : ℕ)) := by
      intro x₁ x₂ h; cases x₁ <;> cases x₂ <;> simp at h ⊢
    rw [uniformMatrixRankEntropy_def, hrk_eq, shannonEntropyBaseTwo_comp_inj (P := P) hinj hbm,
      shannonEntropyBaseTwo_eq_shannonEntropyRVReal_div_log_two,
      InformationTheory.shannonEntropyRVReal_def, binEntropyBaseTwo_def]
    congr 1
    let p₀ : ℝ := (Fintype.card F : ℝ) ^ (-(l : ℤ))
    have hcard : (Fintype.card (Matrix (Fin l) (Fin 1) F) : ℝ)⁻¹ = p₀ := by
      dsimp [p₀]; rw [card_matrix_fin_eq, Nat.mul_one, Nat.cast_pow, zpow_neg, zpow_natCast]
    have htrue : (P.map b).real {true} = p₀ := by
      rw [Measure.real, Measure.map_apply hbm (measurableSet_singleton true), ← Measure.real,
        show b ⁻¹' {true} = ({0} : Set (Matrix (Fin l) (Fin 1) F)) by ext M; simp [b],
        uniformMeasure_real_singleton, hcard]
    have hfalse : (P.map b).real {false} = 1 - p₀ := by
      rw [Measure.real, Measure.map_apply hbm (measurableSet_singleton false), ← Measure.real,
        show b ⁻¹' {false} = {M : Matrix (Fin l) (Fin 1) F | M ≠ 0} by ext M; simp [b],
        uniformMeasure_real_set]
      have hfilt : (Finset.univ.filter (· ∈ {M : Matrix (Fin l) (Fin 1) F | M ≠ 0})).card =
          Fintype.card (Matrix (Fin l) (Fin 1) F) - 1 := by
        rw [show Finset.univ.filter (· ∈ {M : Matrix (Fin l) (Fin 1) F | M ≠ 0}) =
          Finset.univ.erase 0 by ext M; simp,
          Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
      have hne0 : (Fintype.card (Matrix (Fin l) (Fin 1) F) : ℝ) ≠ 0 := by positivity
      rw [hfilt, Nat.cast_sub Fintype.card_pos, Nat.cast_one, sub_div, div_self hne0, one_div,
        hcard]
    rw [InformationTheory.shannonEntropyReal_def, Fintype.sum_bool, htrue, hfalse,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- Transpose companion for `1 × r` matrices: `uniformMatrixRankEntropy F 1 r` equals
`binEntropyBaseTwo ((Fintype.card F : ℝ) ^ (-(r : ℤ)))`. -/
theorem uniformMatrixRankEntropy_one_left (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    uniformMatrixRankEntropy F 1 r = binEntropyBaseTwo ((Fintype.card F : ℝ) ^ (-(r : ℤ))) := by
  rw [uniformMatrixRankEntropy_comm, uniformMatrixRankEntropy_one_right]

/-- Normalized limit of the rank-one matrix entropy:
`uniformMatrixRankEntropy F l 1 / (l * |F|^(-l) * log₂ |F|) → 1` as `l → ∞`. -/
theorem tendsto_uniformMatrixRankEntropy_one_right_div (F : Type*) [Field F] [Fintype F] :
    Filter.Tendsto (fun l : ℕ ↦ uniformMatrixRankEntropy F l 1 /
        ((l : ℝ) * (Fintype.card F : ℝ) ^ (-(l : ℤ)) * Real.logb 2 (Fintype.card F)))
      Filter.atTop (nhds 1) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq1 : 1 < q := cast_card_field_gt_one F
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.logb 2 q := logb_two_card_field_pos F
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let g : ℕ → ℝ := fun _ ↦ 1
  let h : ℕ → ℝ := fun l ↦ 1 + (1 / (Real.log 2 * Real.logb 2 q)) / (l : ℝ)
  have hh : Filter.Tendsto h Filter.atTop (nhds 1) := by
    simpa [h, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := 1 / (Real.log 2 * Real.logb 2 q))).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Filter.eventually_atTop.mpr ⟨1, fun l hl ↦ ?_⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun l hl ↦ ?_⟩)
  · let p : ℝ := q ^ (-(l : ℤ))
    have hp_inv : p = (q ^ l)⁻¹ := by dsimp [p]; rw [zpow_neg, zpow_natCast]
    have hp_pos : 0 < p := zpow_pos hq0 _
    have hp_lt : p < 1 := hp_inv ▸ inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq1 (by omega))
    have hlog_nonpos : Real.logb 2 (1 - p) ≤ 0 :=
      Real.logb_nonpos one_lt_two (sub_pos.mpr hp_lt).le (by linarith)
    have hrem_nonneg : 0 ≤ -(1 - p) * Real.logb 2 (1 - p) := by nlinarith
    have hlogp : -p * Real.logb 2 p = (l : ℝ) * p * Real.logb 2 q := by
      have hlp : Real.logb 2 p = -(l : ℝ) * Real.logb 2 q := by
        rw [hp_inv, Real.logb_inv, Real.logb_pow]; ring
      rw [hlp]; ring
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
    have hden_pos : 0 < (l : ℝ) * p * Real.logb 2 q := mul_pos (mul_pos hl_pos hp_pos) hlogq
    change 1 ≤ uniformMatrixRankEntropy F l 1 / ((l : ℝ) * p * Real.logb 2 q)
    rw [uniformMatrixRankEntropy_one_right, show (Fintype.card F : ℝ) ^ (-(l : ℤ)) = p from rfl,
      binEntropyBaseTwo_eq_logb, show -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p) =
        (-p * Real.logb 2 p) + (-(1 - p) * Real.logb 2 (1 - p)) by ring,
      hlogp, add_div, div_self hden_pos.ne']
    linarith [div_nonneg hrem_nonneg hden_pos.le]
  · let p : ℝ := q ^ (-(l : ℤ))
    have hp_inv : p = (q ^ l)⁻¹ := by dsimp [p]; rw [zpow_neg, zpow_natCast]
    have hp_pos : 0 < p := zpow_pos hq0 _
    have hp_lt : p < 1 := hp_inv ▸ inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq1 (by omega))
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
    have hden_pos : 0 < (l : ℝ) * p * Real.logb 2 q := mul_pos (mul_pos hl_pos hp_pos) hlogq
    have hbin := binEntropyBaseTwo_le_mul_logb_inv_add hp_pos.le hp_lt.le
    rw [show 1 / p = q ^ l by rw [hp_inv, one_div, inv_inv], Real.logb_pow] at hbin
    change uniformMatrixRankEntropy F l 1 / ((l : ℝ) * p * Real.logb 2 q) ≤ h l
    rw [uniformMatrixRankEntropy_one_right, show (Fintype.card F : ℝ) ^ (-(l : ℤ)) = p from rfl]
    refine (div_le_div_of_nonneg_right hbin hden_pos.le).trans_eq ?_
    dsimp [h]
    have hp_ne : p ≠ 0 := hp_pos.ne'
    have hl_ne : (l : ℝ) ≠ 0 := hl_pos.ne'
    have hlogq_ne : Real.logb 2 q ≠ 0 := hlogq.ne'
    have hlog2_ne : Real.log 2 ≠ 0 := hlog2.ne'
    field_simp

/-- Multiplicative `(1 + o(1))` asymptotic expansion of `uniformMatrixRankEntropy F l 1`. -/
theorem uniformMatrixRankEntropy_one_right_asymptotic (F : Type*) [Field F] [Fintype F] :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧ ∀ᶠ l in Filter.atTop,
      uniformMatrixRankEntropy F l 1 = (1 + o l) * (l : ℝ) *
        (Fintype.card F : ℝ) ^ (-(l : ℤ)) * Real.logb 2 (Fintype.card F) := by
  let o : ℕ → ℝ := fun l ↦ uniformMatrixRankEntropy F l 1 /
    ((l : ℝ) * (Fintype.card F : ℝ) ^ (-(l : ℤ)) * Real.logb 2 (Fintype.card F)) - 1
  refine ⟨o, ?_, Filter.eventually_atTop.mpr ⟨1, fun l hl ↦ ?_⟩⟩
  · simpa [o, sub_self] using
      (tendsto_uniformMatrixRankEntropy_one_right_div F).sub (tendsto_const_nhds (x := (1 : ℝ)))
  · have hl_ne : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
    have hq_ne : (Fintype.card F : ℝ) ^ (-(l : ℤ)) ≠ 0 :=
      (zpow_pos (by linarith [cast_card_field_gt_one F]) _).ne'
    have hlog_ne : Real.logb 2 (Fintype.card F) ≠ 0 := (logb_two_card_field_pos F).ne'
    dsimp [o]; field_simp; ring

end RankOneEntropy

/-! ### 3. Full-Column-Rank and Rank-Defect Probabilities -/

section RankDefectProbability

/-- Probability `P(rank X = r)` that a uniformly chosen `n × d` matrix over `F` has rank `r`. -/
noncomputable def uniformMatrixRankProb (F : Type*) [Field F] [Fintype F] (n d r : ℕ) : ℝ :=
  (@uniformMeasure (Matrix (Fin n) (Fin d) F) _ inferInstance ⊤).real
    {X : Matrix (Fin n) (Fin d) F | X.rank = r}

/-- Definitional expansion of `uniformMatrixRankProb`. -/
theorem uniformMatrixRankProb_def (F : Type*) [Field F] [Fintype F] (n d r : ℕ) :
    uniformMatrixRankProb F n d r =
      (@uniformMeasure (Matrix (Fin n) (Fin d) F) _ inferInstance ⊤).real
        {X : Matrix (Fin n) (Fin d) F | X.rank = r} := by rfl

/-- Rank-defect probability `p_n := P(rank X < d)` that a uniformly chosen `n × d` matrix over `F`
has rank strictly less than `d`. -/
noncomputable def rankDefectProb (F : Type*) [Field F] [Fintype F] (n d : ℕ) : ℝ :=
  (@uniformMeasure (Matrix (Fin n) (Fin d) F) _ inferInstance ⊤).real
    {X : Matrix (Fin n) (Fin d) F | X.rank < d}

/-- Definitional expansion of `rankDefectProb`. -/
theorem rankDefectProb_def (F : Type*) [Field F] [Fintype F] (n d : ℕ) :
    rankDefectProb F n d =
      (@uniformMeasure (Matrix (Fin n) (Fin d) F) _ inferInstance ⊤).real
        {X : Matrix (Fin n) (Fin d) F | X.rank < d} := by rfl

/-- At `d = 0`, `rankDefectProb F n 0 = 0`. -/
@[simp, grind =]
theorem rankDefectProb_zero_right (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    rankDefectProb F n 0 = 0 := by
  let _ : MeasurableSpace (Matrix (Fin n) (Fin 0) F) := ⊤
  rw [rankDefectProb_def, show {X : Matrix (Fin n) (Fin 0) F | X.rank < 0} = ∅ by ext X; simp,
    measureReal_empty]

/-- `rankDefectProb F n d` is always nonnegative. -/
theorem rankDefectProb_nonneg (F : Type*) [Field F] [Fintype F] (n d : ℕ) :
    0 ≤ rankDefectProb F n d := by
  let _ : MeasurableSpace (Matrix (Fin n) (Fin d) F) := ⊤
  rw [rankDefectProb_def]; exact measureReal_nonneg

/-- `rankDefectProb F n d` equals `(uniformMeasure _).real {X | X.rank ≠ d}` because every `n × d`
matrix has rank at most `d`. -/
theorem rankDefectProb_eq_ne_full (F : Type*) [Field F] [Fintype F] (n d : ℕ) :
    rankDefectProb F n d =
      (@uniformMeasure (Matrix (Fin n) (Fin d) F) _ inferInstance ⊤).real
        {X : Matrix (Fin n) (Fin d) F | X.rank ≠ d} := by
  have hs : {X : Matrix (Fin n) (Fin d) F | X.rank < d} =
      {X : Matrix (Fin n) (Fin d) F | X.rank ≠ d} := by
    ext X
    have hle : X.rank ≤ d := X.rank_le_card_width.trans_eq (Fintype.card_fin d)
    change X.rank < d ↔ X.rank ≠ d; omega
  rw [rankDefectProb_def, hs]

/-- Complement relation `rankDefectProb F n d = 1 - uniformMatrixRankProb F n d d`. -/
theorem rankDefectProb_eq_one_sub (F : Type*) [Field F] [Fintype F] (n d : ℕ) :
    rankDefectProb F n d = 1 - uniformMatrixRankProb F n d d := by
  classical
  let _ : MeasurableSpace (Matrix (Fin n) (Fin d) F) := ⊤
  rw [rankDefectProb_eq_ne_full, uniformMatrixRankProb_def, uniformMeasure_real_set,
    uniformMeasure_real_set]
  have hsum :
      (Finset.univ.filter (fun X : Matrix (Fin n) (Fin d) F ↦ X.rank = d)).card +
        (Finset.univ.filter (fun X : Matrix (Fin n) (Fin d) F ↦ X.rank ≠ d)).card =
        Fintype.card (Matrix (Fin n) (Fin d) F) := by
    simpa using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Matrix (Fin n) (Fin d) F))) (fun X ↦ X.rank = d)
  have hne0 : (Fintype.card (Matrix (Fin n) (Fin d) F) : ℝ) ≠ 0 := by positivity
  have hc : ((Finset.univ.filter (fun X : Matrix (Fin n) (Fin d) F ↦ X.rank = d)).card : ℝ) +
      ((Finset.univ.filter (fun X : Matrix (Fin n) (Fin d) F ↦ X.rank ≠ d)).card : ℝ) =
      (Fintype.card (Matrix (Fin n) (Fin d) F) : ℝ) := by exact_mod_cast hsum
  change ((Finset.univ.filter (fun X : Matrix (Fin n) (Fin d) F ↦ X.rank ≠ d)).card : ℝ) / _ =
    1 - ((Finset.univ.filter (fun X : Matrix (Fin n) (Fin d) F ↦ X.rank = d)).card : ℝ) / _
  rw [show ((Finset.univ.filter (fun X : Matrix (Fin n) (Fin d) F ↦ X.rank ≠ d)).card : ℝ) =
    (Fintype.card (Matrix (Fin n) (Fin d) F) : ℝ) -
      ((Finset.univ.filter (fun X : Matrix (Fin n) (Fin d) F ↦ X.rank = d)).card : ℝ) by linarith,
    sub_div, div_self hne0]

/-- **Exact full-column-rank probability**: for `d ≤ n`, a uniformly chosen `n × d` matrix over
`F` has rank `d` with probability `∏ i ∈ Finset.range d, (1 - |F| ^ (i - n))`. -/
theorem prob_rank_eq_full (F : Type*) [Field F] [Fintype F] {n d : ℕ} (hdn : d ≤ n) :
    uniformMatrixRankProb F n d d =
      ∏ i ∈ Finset.range d, (1 - (Fintype.card F : ℝ) ^ ((i : ℤ) - (n : ℤ))) := by
  classical
  let _ : MeasurableSpace (Matrix (Fin n) (Fin d) F) := ⊤
  rw [uniformMatrixRankProb_def, uniformMeasure_real_set]
  have hcard_sphere :
      (Finset.univ.filter (· ∈ {X : Matrix (Fin n) (Fin d) F | X.rank = d})).card =
        ∏ i ∈ Finset.range d, (Fintype.card F ^ n - Fintype.card F ^ i) := by
    let e : {X : Matrix (Fin n) (Fin d) F // X ∈ Finset.univ.filter
        (· ∈ {X : Matrix (Fin n) (Fin d) F | X.rank = d})} ≃
        {B : Matrix (Fin n) (Fin d) F //
          (SimpleGraph.bilinearFormsGraph F (Fin n) (Fin d)).dist 0 B = Fintype.card (Fin d)} :=
      { toFun := fun ⟨X, hX⟩ ↦ ⟨X, by
          rw [SimpleGraph.dist_bilinearFormsGraph, zero_sub, Matrix.rank_neg, Fintype.card_fin,
            (Finset.mem_filter.mp hX).2]⟩
        invFun := fun ⟨B, hB⟩ ↦ ⟨B, by
          rw [SimpleGraph.dist_bilinearFormsGraph, zero_sub, Matrix.rank_neg,
            Fintype.card_fin] at hB
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ B, hB⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hc := Nat.card_congr e
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
    rw [hc, SimpleGraph.natCard_maxRank_bilinearFormsGraph_of_le 0 (by simpa using hdn),
      Fintype.card_fin, Fintype.card_fin]
  have hq_pos : 0 < (Fintype.card F : ℝ) := by linarith [cast_card_field_gt_one F]
  have hqn_ne : (Fintype.card F : ℝ) ^ n ≠ 0 := pow_ne_zero n hq_pos.ne'
  rw [hcard_sphere, card_matrix_fin_eq, pow_mul, Nat.cast_prod, Nat.cast_pow, Nat.cast_pow,
    show ((Fintype.card F : ℝ) ^ n) ^ d = ∏ _i ∈ Finset.range d, (Fintype.card F : ℝ) ^ n by
      rw [Finset.prod_const, Finset.card_range], ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hpow_le : Fintype.card F ^ i ≤ Fintype.card F ^ n :=
    Nat.pow_le_pow_right Fintype.card_pos ((Finset.mem_range.mp hi).le.trans hdn)
  rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow, sub_div, div_self hqn_ne,
    zpow_sub₀ hq_pos.ne', zpow_natCast, zpow_natCast]

/-- **Exact rank-defect probability**: for `d ≤ n`,
`rankDefectProb F n d = 1 - ∏ i ∈ Finset.range d, (1 - |F| ^ (i - n))`. -/
theorem prob_rank_lt_full (F : Type*) [Field F] [Fintype F] {n d : ℕ} (hdn : d ≤ n) :
    rankDefectProb F n d =
      1 - ∏ i ∈ Finset.range d, (1 - (Fintype.card F : ℝ) ^ ((i : ℤ) - (n : ℤ))) := by
  rw [rankDefectProb_eq_one_sub, prob_rank_eq_full F hdn]

private lemma one_sub_prod_bounds {d : ℕ} {a : ℕ → ℝ}
    (ha : ∀ i ∈ Finset.range d, 0 ≤ a i ∧ a i ≤ 1) :
    0 ≤ ∏ i ∈ Finset.range d, (1 - a i) ∧ (∏ i ∈ Finset.range d, (1 - a i)) ≤ 1 ∧
      1 - (∏ i ∈ Finset.range d, (1 - a i)) ≤ ∑ i ∈ Finset.range d, a i ∧
      (∑ i ∈ Finset.range d, a i) - (∑ i ∈ Finset.range d, a i) ^ 2 ≤
        1 - (∏ i ∈ Finset.range d, (1 - a i)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ha_d : 0 ≤ a d ∧ a d ≤ 1 := ha d (Finset.mem_range.mpr (Nat.lt_succ_self d))
    have ha' : ∀ i ∈ Finset.range d, 0 ≤ a i ∧ a i ≤ 1 := fun i hi ↦
      ha i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    obtain ⟨hP0, hP1, hub, hlb⟩ := ih ha'
    have hS0 : 0 ≤ ∑ i ∈ Finset.range d, a i := Finset.sum_nonneg fun i hi ↦ (ha' i hi).1
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    exact ⟨mul_nonneg hP0 (by linarith), by nlinarith, by nlinarith, by nlinarith⟩

private lemma sum_zpow_sub_eq_geom (F : Type*) [Field F] [Fintype F] (n d : ℕ) :
    (∑ i ∈ Finset.range d, (Fintype.card F : ℝ) ^ ((i : ℤ) - (n : ℤ))) =
      (((Fintype.card F : ℝ) ^ d - 1) / ((Fintype.card F : ℝ) - 1)) *
        (Fintype.card F : ℝ) ^ (-(n : ℤ)) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq1 : 1 < q := cast_card_field_gt_one F
  have hterm : ∀ i ∈ Finset.range d, q ^ ((i : ℤ) - (n : ℤ)) = q ^ i * q ^ (-(n : ℤ)) :=
    fun i _ ↦ by rw [sub_eq_add_neg, zpow_add₀ (by linarith : q ≠ 0), zpow_natCast]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, geom_sum_eq hq1.ne' d]

/-- Union-bound estimate on rank defect: for `d ≤ n`,
`rankDefectProb F n d ≤ ∑ i ∈ Finset.range d, |F| ^ (i - n)`. -/
theorem rankDefectProb_le_sum (F : Type*) [Field F] [Fintype F] {n d : ℕ} (hdn : d ≤ n) :
    rankDefectProb F n d ≤
      ∑ i ∈ Finset.range d, (Fintype.card F : ℝ) ^ ((i : ℤ) - (n : ℤ)) := by
  have hq1 : 1 < (Fintype.card F : ℝ) := cast_card_field_gt_one F
  have ha : ∀ i ∈ Finset.range d,
      0 ≤ (Fintype.card F : ℝ) ^ ((i : ℤ) - (n : ℤ)) ∧
        (Fintype.card F : ℝ) ^ ((i : ℤ) - (n : ℤ)) ≤ 1 := fun i hi ↦
    ⟨zpow_nonneg (by linarith) _,
      zpow_le_one_of_nonpos₀ hq1.le (by have := Finset.mem_range.mp hi; omega)⟩
  rw [prob_rank_lt_full F hdn]
  exact (one_sub_prod_bounds ha).2.2.1

/-- Closed-form geometric upper bound on rank defect: for `d ≤ n`,
`rankDefectProb F n d ≤ ((|F| ^ d - 1) / (|F| - 1)) * |F| ^ (-n)`. -/
theorem rankDefectProb_le_geom (F : Type*) [Field F] [Fintype F] {n d : ℕ} (hdn : d ≤ n) :
    rankDefectProb F n d ≤
      (((Fintype.card F : ℝ) ^ d - 1) / ((Fintype.card F : ℝ) - 1)) *
        (Fintype.card F : ℝ) ^ (-(n : ℤ)) :=
  (rankDefectProb_le_sum F hdn).trans_eq (sum_zpow_sub_eq_geom F n d)

private lemma defect_geom_le_half (F : Type*) [Field F] [Fintype F] {n d : ℕ} (hdn : d + 1 ≤ n) :
    (((Fintype.card F : ℝ) ^ d - 1) / ((Fintype.card F : ℝ) - 1)) *
      (Fintype.card F : ℝ) ^ (-(n : ℤ)) ≤ 1 / 2 := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := Nat.cast_le.mpr (card_field_ge_two F)
  have hq1 : 0 < q - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hpow_le : q ^ (-(n : ℤ)) ≤ q ^ (-((d + 1 : ℕ) : ℤ)) :=
    zpow_le_zpow_right₀ (by linarith) (by omega)
  have hC_nonneg : 0 ≤ (q ^ d - 1) / (q - 1) :=
    div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by linarith))) hq1.le
  refine (mul_le_mul_of_nonneg_left hpow_le hC_nonneg).trans ?_
  rw [show q ^ (-((d + 1 : ℕ) : ℤ)) = (q ^ (d + 1))⁻¹ by rw [zpow_neg, zpow_natCast],
    ← div_eq_mul_inv, div_le_iff₀ (pow_pos hq0 (d + 1)), div_le_iff₀ hq1]
  have hqd_pos : 0 < q ^ d := pow_pos hq0 d
  have hmul : (2 : ℝ) * q ^ d ≤ q * (q - 1) * q ^ d :=
    mul_le_mul_of_nonneg_right (by nlinarith) hqd_pos.le
  have hpow_succ : 1 / 2 * q ^ (d + 1) * (q - 1) = (1 / 2) * (q * (q - 1) * q ^ d) := by
    rw [pow_succ]; ring
  linarith

/-- For all `n ≥ d + 1`, the rank-defect probability satisfies `rankDefectProb F n d ≤ 1 / 2`. -/
theorem rankDefectProb_le_half (F : Type*) [Field F] [Fintype F] {n d : ℕ} (hdn : d + 1 ≤ n) :
    rankDefectProb F n d ≤ 1 / 2 :=
  (rankDefectProb_le_geom F (by omega : d ≤ n)).trans (defect_geom_le_half F hdn)

/-- **Asymptotic limit of scaled rank-defect probability**:
`rankDefectProb F n d * |F| ^ n → (|F| ^ d - 1) / (|F| - 1)` as `n → ∞`. -/
theorem tendsto_rankDefectProb_mul_pow (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ rankDefectProb F n d * (Fintype.card F : ℝ) ^ n) Filter.atTop
      (nhds (((Fintype.card F : ℝ) ^ d - 1) / ((Fintype.card F : ℝ) - 1))) := by
  let q : ℝ := (Fintype.card F : ℝ)
  let C : ℝ := (q ^ d - 1) / (q - 1)
  have hq1 : 1 < q := cast_card_field_gt_one F
  have hq0 : 0 < q := by linarith
  let g : ℕ → ℝ := fun n ↦ C - C ^ 2 * (q⁻¹) ^ n
  have hg : Filter.Tendsto g Filter.atTop (nhds C) := by
    have hinv := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq0.le)
      (inv_lt_one_of_one_lt₀ hq1)
    simpa [g, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := C)).sub ((tendsto_const_nhds (x := C ^ 2)).mul hinv)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_const_nhds
    (Filter.eventually_atTop.mpr ⟨d, fun n hn ↦ ?_⟩)
    (Filter.eventually_atTop.mpr ⟨d, fun n hn ↦ ?_⟩)
  · have ha : ∀ i ∈ Finset.range d, 0 ≤ q ^ ((i : ℤ) - (n : ℤ)) ∧ q ^ ((i : ℤ) - (n : ℤ)) ≤ 1 :=
      fun i hi ↦ ⟨zpow_nonneg hq0.le _,
        zpow_le_one_of_nonpos₀ hq1.le (by have := Finset.mem_range.mp hi; omega)⟩
    have hlb := (one_sub_prod_bounds ha).2.2.2
    rw [← prob_rank_lt_full F hn, sum_zpow_sub_eq_geom] at hlb
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right hlb (pow_nonneg hq0.le n))
    have hqn_ne : q ^ n ≠ 0 := pow_ne_zero n hq0.ne'
    change C - C ^ 2 * (q⁻¹) ^ n = (C * q ^ (-(n : ℤ)) - (C * q ^ (-(n : ℤ))) ^ 2) * q ^ n
    rw [show q ^ (-(n : ℤ)) = (q ^ n)⁻¹ by rw [zpow_neg, zpow_natCast], inv_pow]
    field_simp
  · refine (mul_le_mul_of_nonneg_right (rankDefectProb_le_geom F hn)
      (pow_nonneg hq0.le n)).trans_eq ?_
    change C * q ^ (-(n : ℤ)) * q ^ n = C
    rw [zpow_neg, zpow_natCast, mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hq0.ne'), mul_one]

/-- Additive `o(1)` representation of `rankDefectProb F n d`:
`rankDefectProb F n d = ((|F| ^ d - 1) / (|F| - 1) + o(n)) * |F| ^ (-n)`. -/
theorem rankDefectProb_asymptotic (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧ ∀ n : ℕ,
      rankDefectProb F n d = (((Fintype.card F : ℝ) ^ d - 1) / ((Fintype.card F : ℝ) - 1) + o n) *
        (Fintype.card F : ℝ) ^ (-(n : ℤ)) := by
  let q : ℝ := (Fintype.card F : ℝ)
  let C : ℝ := (q ^ d - 1) / (q - 1)
  let o : ℕ → ℝ := fun n ↦ rankDefectProb F n d * q ^ n - C
  refine ⟨o, ?_, fun n ↦ ?_⟩
  · simpa [o, C, q, sub_self] using
      (tendsto_rankDefectProb_mul_pow F d).sub (tendsto_const_nhds (x := C))
  · have hqn_ne : q ^ n ≠ 0 := pow_ne_zero n (by linarith [cast_card_field_gt_one F])
    change rankDefectProb F n d = (C + (rankDefectProb F n d * q ^ n - C)) * q ^ (-(n : ℤ))
    rw [zpow_neg, zpow_natCast]; field_simp; ring

end RankDefectProbability

/-! ### 4. Rank-Defect Entropy Upper Bounds -/

section EntropyBounds

/-- **Explicit non-asymptotic upper bound on `uniformMatrixRankEntropy`**: for all `1 ≤ d` and
`d + 1 ≤ n`, with `C = (|F| ^ d - 1) / (|F| - 1)`,
`uniformMatrixRankEntropy F n d ≤ (C * n * log₂ |F| + (1 / ln 2 + log₂ d) * C) * |F| ^ (-n)`. -/
theorem uniformMatrixRankEntropy_le_explicit (F : Type*) [Field F] [Fintype F] {n d : ℕ}
    (hd : 1 ≤ d) (hdn : d + 1 ≤ n) :
    uniformMatrixRankEntropy F n d ≤
      ((((Fintype.card F : ℝ) ^ d - 1) / ((Fintype.card F : ℝ) - 1)) *
          (n : ℝ) * Real.logb 2 (Fintype.card F) +
        (1 / Real.log 2 + Real.logb 2 d) *
          (((Fintype.card F : ℝ) ^ d - 1) / ((Fintype.card F : ℝ) - 1))) *
        (Fintype.card F : ℝ) ^ (-(n : ℤ)) := by
  let _ : MeasurableSpace (Matrix (Fin n) (Fin d) F) := ⊤
  let P : Measure (Matrix (Fin n) (Fin d) F) := uniformMeasure (Matrix (Fin n) (Fin d) F)
  let q : ℝ := (Fintype.card F : ℝ)
  let C : ℝ := (q ^ d - 1) / (q - 1)
  let δ : ℝ := C * q ^ (-(n : ℤ))
  have hq2 : (2 : ℝ) ≤ q := Nat.cast_le.mpr (card_field_ge_two F)
  have hq1 : 0 < q - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hC_ge1 : 1 ≤ C := by
    dsimp [C]; rw [le_div_iff₀ hq1, one_mul]
    have hpow := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ q) hd
    rw [pow_one] at hpow; linarith
  have hδ_pos : 0 < δ := mul_pos (by linarith) (zpow_pos hq0 _)
  have herr_le : P.real {X : Matrix (Fin n) (Fin d) F | X.rank ≠ d} ≤ δ :=
    (rankDefectProb_eq_ne_full F n d).symm ▸ rankDefectProb_le_geom F (by omega : d ≤ n)
  have hfano := default_value_entropy_le_explicit_nat_le P hd
    (R := fun X : Matrix (Fin n) (Fin d) F ↦ X.rank) Measurable.of_discrete
    (fun X ↦ X.rank_le_card_width.trans_eq (Fintype.card_fin d)) le_rfl herr_le
    (defect_geom_le_half F hdn)
  rw [← uniformMatrixRankEntropy_def] at hfano
  have hinv_le : 1 / δ ≤ q ^ n := by
    have hinv_eq : 1 / δ = q ^ n / C := by
      dsimp [δ]; rw [zpow_neg, zpow_natCast]
      have hC_ne : C ≠ 0 := by linarith
      have hqn_ne : q ^ n ≠ 0 := pow_ne_zero n hq0.ne'
      field_simp
    rw [hinv_eq]; exact div_le_self (pow_nonneg hq0.le n) hC_ge1
  have hlog_le : Real.logb 2 (1 / δ) ≤ (n : ℝ) * Real.logb 2 q :=
    Real.logb_pow 2 q n ▸ Real.logb_le_logb_of_le one_lt_two (one_div_pos.mpr hδ_pos) hinv_le
  have hmul_log := mul_le_mul_of_nonneg_left hlog_le hδ_pos.le
  refine hfano.trans ((by linarith : δ * Real.logb 2 (1 / δ) +
      (1 / Real.log 2 + Real.logb 2 d) * δ ≤
      δ * ((n : ℝ) * Real.logb 2 q) + (1 / Real.log 2 + Real.logb 2 d) * δ).trans_eq ?_)
  dsimp [δ]; ring

/-- **Uniform rank-entropy upper bound for bounded dimensions `1 ≤ r ≤ m`**: for any finite field
`F` and fixed `m : ℕ`, there exist `C > 0` and `L₀ : ℕ` such that for all `l ≥ L₀` and all
`1 ≤ r ≤ m`, `uniformMatrixRankEntropy F l r ≤ C * l * |F| ^ (-l) * log₂ |F|`. -/
theorem exists_uniformMatrixRankEntropy_le_of_le (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ,
      ∀ l : ℕ, L₀ ≤ l → ∀ r : ℕ, 1 ≤ r → r ≤ m →
        uniformMatrixRankEntropy F l r ≤
          C * (l : ℝ) * (Fintype.card F : ℝ) ^ (-(l : ℤ)) * Real.logb 2 (Fintype.card F) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · exact ⟨1, zero_lt_one, 0, fun _ _ _ hr1 hrm ↦ by omega⟩
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    let q : ℝ := (Fintype.card F : ℝ)
    have hq1 : 1 < q := cast_card_field_gt_one F
    have hq_sub : 0 < q - 1 := by linarith
    have hlogq : 0 < Real.logb 2 q := logb_two_card_field_pos F
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    let Cm : ℝ := (q ^ m - 1) / (q - 1)
    have hCm_pos : 0 < Cm := div_pos (sub_pos.mpr (one_lt_pow₀ hq1 hm0)) hq_sub
    have hlogm_nonneg : 0 ≤ Real.logb 2 m := Real.logb_nonneg one_lt_two (by exact_mod_cast hm)
    let K : ℝ := (1 / Real.log 2 + Real.logb 2 m) * Cm / Real.logb 2 q
    have hK_nonneg : 0 ≤ K := div_nonneg (mul_nonneg (by positivity) hCm_pos.le) hlogq.le
    refine ⟨Cm + K, by linarith, m + 1, fun l hl r hr hrm ↦ ?_⟩
    have hexp := uniformMatrixRankEntropy_le_explicit F hr (by omega : r + 1 ≤ l)
    let Cr : ℝ := (q ^ r - 1) / (q - 1)
    have hCr_pos : 0 < Cr := div_pos (sub_pos.mpr (one_lt_pow₀ hq1 (by omega))) hq_sub
    have hCr_le : Cr ≤ Cm :=
      div_le_div_of_nonneg_right (sub_le_sub_right (pow_le_pow_right₀ hq1.le hrm) 1) hq_sub.le
    have hlogr_le : Real.logb 2 r ≤ Real.logb 2 m :=
      Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hr) (by exact_mod_cast hrm)
    have hsecond_le : (1 / Real.log 2 + Real.logb 2 r) * Cr ≤ K * (l : ℝ) * Real.logb 2 q := by
      have h1 := mul_le_mul (by linarith : 1 / Real.log 2 + Real.logb 2 r ≤
        1 / Real.log 2 + Real.logb 2 m) hCr_le hCr_pos.le (by positivity)
      have h2 : (1 / Real.log 2 + Real.logb 2 m) * Cm = K * Real.logb 2 q :=
        (div_mul_cancel₀ _ hlogq.ne').symm
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
      have h3 : K * Real.logb 2 q ≤ K * (l : ℝ) * Real.logb 2 q := by
        simpa [mul_one] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl1 hK_nonneg) hlogq.le
      linarith
    have hfirst_le : Cr * (l : ℝ) * Real.logb 2 q ≤ Cm * (l : ℝ) * Real.logb 2 q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCr_le (Nat.cast_nonneg l)) hlogq.le
    have hsum_le : Cr * (l : ℝ) * Real.logb 2 q + (1 / Real.log 2 + Real.logb 2 r) * Cr ≤
        (Cm + K) * (l : ℝ) * Real.logb 2 q := by linarith
    exact hexp.trans
      ((mul_le_mul_of_nonneg_right hsum_le (zpow_nonneg (by linarith) _)).trans_eq (by ring))

/-- Uniform rank-entropy upper bound covering all `0 ≤ r ≤ m` (including `r = 0`). -/
theorem exists_uniformMatrixRankEntropy_le_of_le_zero (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ,
      ∀ l : ℕ, L₀ ≤ l → ∀ r : ℕ, r ≤ m →
        uniformMatrixRankEntropy F l r ≤
          C * (l : ℝ) * (Fintype.card F : ℝ) ^ (-(l : ℤ)) * Real.logb 2 (Fintype.card F) := by
  obtain ⟨C, hC, L₀, hbound⟩ := exists_uniformMatrixRankEntropy_le_of_le F m
  refine ⟨C, hC, L₀, fun l hl r hrm ↦ ?_⟩
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [uniformMatrixRankEntropy_zero_right]
    have hq0 : 0 ≤ (Fintype.card F : ℝ) ^ (-(l : ℤ)) :=
      zpow_nonneg (by linarith [cast_card_field_gt_one F]) _
    have hlog0 : 0 ≤ Real.logb 2 (Fintype.card F) := (logb_two_card_field_pos F).le
    positivity
  · exact hbound l hl r (Nat.pos_of_ne_zero hr0) hrm

private lemma uniformMatrixRankEntropy_le_div_form (F : Type*) [Field F] [Fintype F] {n d : ℕ}
    (hd : 1 ≤ d) (hn : d + 1 ≤ n) :
    let q : ℝ := (Fintype.card F : ℝ)
    let C : ℝ := (q ^ d - 1) / (q - 1)
    let B : ℝ := (1 / Real.log 2 + Real.logb 2 d) * C / Real.logb 2 q
    uniformMatrixRankEntropy F n d ≤
      (C + B / (n : ℝ)) * (n : ℝ) * q ^ (-(n : ℤ)) * Real.logb 2 q := by
  intro q C B
  refine (uniformMatrixRankEntropy_le_explicit F hd hn).trans_eq ?_
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hlogq_ne : Real.logb 2 q ≠ 0 := (logb_two_card_field_pos F).ne'
  change (C * (n : ℝ) * Real.logb 2 q + (1 / Real.log 2 + Real.logb 2 d) * C) * q ^ (-(n : ℤ)) =
    (C + B / (n : ℝ)) * (n : ℝ) * q ^ (-(n : ℤ)) * Real.logb 2 q
  dsimp only [B]; field_simp

/-- **Sharp fixed-`d` asymptotic upper bound on `uniformMatrixRankEntropy`**: for `1 ≤ d`,
`uniformMatrixRankEntropy F n d ≤ ((|F| ^ d - 1) / (|F| - 1) + o(n)) * n * |F| ^ (-n) * log₂ |F|`.
-/
theorem uniformMatrixRankEntropy_upper_asymptotic (F : Type*) [Field F] [Fintype F] {d : ℕ}
    (hd : 1 ≤ d) :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        uniformMatrixRankEntropy F n d ≤
          (((Fintype.card F : ℝ) ^ d - 1) / ((Fintype.card F : ℝ) - 1) + o n) *
            (n : ℝ) * (Fintype.card F : ℝ) ^ (-(n : ℤ)) * Real.logb 2 (Fintype.card F) := by
  let q : ℝ := (Fintype.card F : ℝ)
  let C : ℝ := (q ^ d - 1) / (q - 1)
  let B : ℝ := (1 / Real.log 2 + Real.logb 2 d) * C / Real.logb 2 q
  exact ⟨fun n ↦ B / (n : ℝ),
    (tendsto_const_nhds (x := B)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)),
    Filter.eventually_atTop.mpr ⟨d + 1, fun _ hn ↦ uniformMatrixRankEntropy_le_div_form F hd hn⟩⟩

end EntropyBounds

/-! ### 5. Metric Dimension of Bilinear Forms Graphs -/

section BilinearMetricDimension

/-- **Asymptotic entropy lower bound on the metric dimension of bilinear forms graphs**: for any
finite field `F` of order `q = |F|` and any `d ≥ 1`,
`μ(H_q(n, d)) ≥ (d (q - 1) / (q ^ d - 1) + o(1)) q ^ n` as `n → ∞`. -/
theorem bilinear_metricDim_lower_asymptotic (F : Type*) [Field F] [Fintype F] (d : ℕ)
    (hd : 1 ≤ d) :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        ((d : ℝ) * ((Fintype.card F : ℝ) - 1) / ((Fintype.card F : ℝ) ^ d - 1) + o n) *
          (Fintype.card F : ℝ) ^ n ≤
          ((bilinearFormsGraphFin F n d).metricDim : ℝ) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq1 : 1 < q := cast_card_field_gt_one F
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.logb 2 q := logb_two_card_field_pos F
  let C : ℝ := (q ^ d - 1) / (q - 1)
  have hC_pos : 0 < C := div_pos (sub_pos.mpr (one_lt_pow₀ hq1 (by omega))) (by linarith)
  let B : ℝ := (1 / Real.log 2 + Real.logb 2 d) * C / Real.logb 2 q
  have hB_nonneg : 0 ≤ B := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogd : 0 ≤ Real.logb 2 d := Real.logb_nonneg one_lt_two (by exact_mod_cast hd)
    exact div_nonneg (mul_nonneg (by positivity) hC_pos.le) hlogq.le
  let o₁ : ℕ → ℝ := fun n ↦ B / (n : ℝ)
  have ho₁ : Filter.Tendsto o₁ Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := B)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  let o : ℕ → ℝ := fun n ↦ (d : ℝ) / (C + o₁ n) - (d : ℝ) * (q - 1) / (q ^ d - 1)
  refine ⟨o, ?_, Filter.eventually_atTop.mpr ⟨d + 1, fun n hn ↦ ?_⟩⟩
  · have hden_lim : Filter.Tendsto (fun n ↦ C + o₁ n) Filter.atTop (nhds C) := by
      simpa [add_zero] using (tendsto_const_nhds (x := C)).add ho₁
    have hdiv_lim := (tendsto_const_nhds (x := (d : ℝ))).div hden_lim hC_pos.ne'
    have hC_eq : (d : ℝ) / C = (d : ℝ) * (q - 1) / (q ^ d - 1) := by
      dsimp only [C]; rw [div_div_eq_mul_div]
    simpa [o, hC_eq, sub_self] using
      hdiv_lim.sub (tendsto_const_nhds (x := (d : ℝ) * (q - 1) / (q ^ d - 1)))
  · let _ : MeasurableSpace (Matrix (Fin n) (Fin d) F) := ⊤
    have hpos_ent : 0 < uniformMatrixRankEntropy F n d :=
      uniformMatrixRankEntropy_pos F (by omega) hd
    have hpos_dist : 0 < shannonEntropyBaseTwo
        (fun X : Matrix (Fin n) (Fin d) F ↦ (bilinearFormsGraphFin F n d).dist 0 X)
        (uniformMeasure (Matrix (Fin n) (Fin d) F)) := by
      rwa [dist_entropy_bilinearFormsGraphFin_uniformMeasure]
    have hvt_bound := vt_entropy_metricDim_ge (bilinearFormsGraphFin F n d)
      (SimpleGraph.connected_bilinearFormsGraph F (Fin n) (Fin d))
      (SimpleGraph.isVertexTransitive_bilinearFormsGraph F (Fin n) (Fin d)) 0 hpos_dist
    rw [dist_entropy_bilinearFormsGraphFin_uniformMeasure, card_matrix_fin_eq, Nat.cast_pow,
      Real.logb_pow, Nat.cast_mul] at hvt_bound
    have hent_le : uniformMatrixRankEntropy F n d ≤
        (C + o₁ n) * (n : ℝ) * q ^ (-(n : ℤ)) * Real.logb 2 q :=
      uniformMatrixRankEntropy_le_div_form F hd hn
    have ho₁_nonneg : 0 ≤ o₁ n := div_nonneg hB_nonneg (Nat.cast_nonneg n)
    have hdiv_le := div_le_div_of_nonneg_left
      (by positivity : 0 ≤ (n : ℝ) * (d : ℝ) * Real.logb 2 q) hpos_ent hent_le
    refine (le_of_eq ?_).trans (hdiv_le.trans hvt_bound)
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hlogq_ne : Real.logb 2 q ≠ 0 := hlogq.ne'
    have hCo_ne : C + o₁ n ≠ 0 := by linarith
    have hqn_ne : q ^ n ≠ 0 := pow_ne_zero n hq0.ne'
    change ((d : ℝ) * (q - 1) / (q ^ d - 1) + o n) * q ^ n =
      ((n : ℝ) * (d : ℝ) * Real.logb 2 q) /
        ((C + o₁ n) * (n : ℝ) * q ^ (-(n : ℤ)) * Real.logb 2 q)
    dsimp only [o]; rw [zpow_neg, zpow_natCast]; field_simp; ring

/-- **Upper bound on the metric dimension of bilinear forms graphs for `d ≤ n`**: for any finite
field `F` and `1 ≤ d ≤ n`, `(bilinearFormsGraphFin F n d).metricDim ≤ |F| ^ (n + d - 1)`. -/
theorem bilinear_metricDim_le_of_le (F : Type*) [Field F] [Fintype F] {d : ℕ} (hd : 1 ≤ d)
    {n : ℕ} (hn : d ≤ n) :
    (bilinearFormsGraphFin F n d).metricDim ≤ Fintype.card F ^ (n + d - 1) :=
  SimpleGraph.metricDim_bilinearFormsGraph_le (hd.trans hn) hd

/-- **Tight asymptotic order of growth of the metric dimension of bilinear forms graphs**: for any
finite field `F` and fixed `d ≥ 1`, `μ(H_q(n, d)) = Θ_{q, d}(q ^ n)` as `n → ∞`. -/
theorem bilinear_metricDim_isTheta (F : Type*) [Field F] [Fintype F] (d : ℕ) (hd : 1 ≤ d) :
    (fun n : ℕ ↦ ((bilinearFormsGraphFin F n d).metricDim : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (Fintype.card F : ℝ) ^ n) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq1 : 1 < q := cast_card_field_gt_one F
  have hq0 : 0 < q := by linarith
  constructor
  · refine IsBigO.of_bound (q ^ (d - 1)) (Filter.eventually_atTop.mpr ⟨d, fun n hn ↦ ?_⟩)
    have hcast : ((bilinearFormsGraphFin F n d).metricDim : ℝ) ≤ q ^ (n + d - 1) := by
      simpa [q] using (Nat.cast_le (α := ℝ)).mpr (bilinear_metricDim_le_of_le F hd hn)
    rw [show n + d - 1 = (d - 1) + n by omega, pow_add] at hcast
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (pow_nonneg hq0.le n)]
  · let c : ℝ := (d : ℝ) * (q - 1) / (q ^ d - 1)
    have hc_pos : 0 < c := div_pos (mul_pos (by exact_mod_cast hd) (by linarith))
      (sub_pos.mpr (one_lt_pow₀ hq1 (by omega)))
    obtain ⟨o, ho, hev⟩ := bilinear_metricDim_lower_asymptotic F d hd
    refine IsBigO.of_bound (2 / c) ?_
    filter_upwards [hev, ho.eventually (Ioi_mem_nhds (by linarith : -(c / 2) < 0))] with
      n hlb ho_n
    have hqn_pos : 0 < q ^ n := pow_pos hq0 n
    have hc_half : (c / 2) * q ^ n ≤ ((bilinearFormsGraphFin F n d).metricDim : ℝ) :=
      (mul_le_mul_of_nonneg_right (by linarith) hqn_pos.le).trans hlb
    rw [Real.norm_of_nonneg hqn_pos.le, Real.norm_of_nonneg (Nat.cast_nonneg _),
      div_mul_eq_mul_div, le_div_iff₀ hc_pos]
    linarith

/-- **Metric dimension of bilinear forms graphs**: for any finite field `F` of order `q = |F|` and
fixed `d ≥ 1`,
1. `μ(H_q(n, d)) ≥ (d (q - 1) / (q ^ d - 1) + o(1)) q ^ n` as `n → ∞`,
2. `μ(H_q(n, d)) ≤ q ^ (n + d - 1)` for all `n ≥ d`, and
3. `μ(H_q(n, d)) = Θ_{q, d}(q ^ n)` as `n → ∞`. -/
theorem thm_bilinear (F : Type*) [Field F] [Fintype F] (d : ℕ) (hd : 1 ≤ d) :
    (∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        ((d : ℝ) * ((Fintype.card F : ℝ) - 1) / ((Fintype.card F : ℝ) ^ d - 1) + o n) *
          (Fintype.card F : ℝ) ^ n ≤
          ((bilinearFormsGraphFin F n d).metricDim : ℝ)) ∧
    (∀ n : ℕ, d ≤ n →
      (bilinearFormsGraphFin F n d).metricDim ≤ Fintype.card F ^ (n + d - 1)) ∧
    ((fun n : ℕ ↦ ((bilinearFormsGraphFin F n d).metricDim : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (Fintype.card F : ℝ) ^ n)) :=
  ⟨bilinear_metricDim_lower_asymptotic F d hd,
   fun _ hn ↦ bilinear_metricDim_le_of_le F hd hn,
   bilinear_metricDim_isTheta F d hd⟩

end BilinearMetricDimension

/-! ### 6. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete intended-domain non-vacuity check on `F = ZMod 2` and `d = 2`: verifies exact
rank-defect probability `5 / 8` at `n = 2`, strict positivity of `uniformMatrixRankEntropy`, the
exact `r = 1` binary-entropy identity, and simultaneous satisfaction of all conclusions of
`thm_bilinear` over `𝔽₂`. -/
theorem exists_bilinear_metricDim_witness_zmod_two :
    rankDefectProb (ZMod 2) 2 2 = 5 / 8 ∧
      0 < uniformMatrixRankEntropy (ZMod 2) 2 2 ∧
      uniformMatrixRankEntropy (ZMod 2) 2 1 = binEntropyBaseTwo (1 / 4) ∧
      (bilinearFormsGraphFin (ZMod 2) 2 2).metricDim ≤ 8 ∧
      ((fun n : ℕ ↦ ((bilinearFormsGraphFin (ZMod 2) n 2).metricDim : ℝ)) =Θ[Filter.atTop]
        (fun n : ℕ ↦ (2 : ℝ) ^ n)) := by
  have hcard : (Fintype.card (ZMod 2) : ℝ) = 2 := by rw [ZMod.card 2]; norm_num
  refine ⟨?_, uniformMatrixRankEntropy_pos (ZMod 2) (by decide) (by decide), ?_, ?_, ?_⟩
  · rw [prob_rank_lt_full (ZMod 2) (le_refl 2), Finset.prod_range_succ, Finset.prod_range_one,
      hcard]
    norm_num
  · rw [uniformMatrixRankEntropy_one_right, hcard]; norm_num
  · simpa [ZMod.card 2] using
      bilinear_metricDim_le_of_le (ZMod 2) (d := 2) (by decide) (le_refl 2)
  · simpa [hcard] using (thm_bilinear (ZMod 2) 2 (by decide)).2.2

end NonVacuityWitnesses

end Papers.arxiv_2608_27788
