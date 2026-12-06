module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Azadi, "Joint q-Numerical Ranges of
   Continuous Operator-Valued Functions", arXiv:2610.32504, https://arxiv.org/abs/2610.32504.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.QNumericalRange
public import PaperLib.Analysis.NormedSpace.BanachIntegral
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Basic Theory of Joint $q$-Numerical Ranges and Radii

This module formalizes Section 2 (Definitions 2.1, Remarks 2.2--2.3, Proposition 2.4, Remark 2.5,
and Proposition 2.6) of `q-JNR.tex` (`arXiv:2610.32504`):

1. **Definition 2.1**: `Papers.arxiv_2610_32504.jointQNumericalRangeFun` and
   `Papers.arxiv_2610_32504.jointQNumericalRadiusFun` for arbitrary operator-valued functions
   `F : Ω → H →L[ℂ] H`, together with `Papers.arxiv_2610_32504.jointQNumericalRange` and
   `Papers.arxiv_2610_32504.jointQNumericalRadius` for `F : C(Ω, H →L[ℂ] H)`.
2. **Remarks 2.2--2.3**: reduction at `q = 1` to the joint numerical range
   (`jointQNumericalRange_one`) and exact identification with the joint $q$-numerical range of
   an $n$-tuple `T : Fin n → H →L[ℂ] H` (`tupleQNumericalRange`).
3. **Proposition 2.4 (1)--(8) and Remark 2.5**: rotation invariance, adjoint conjugation,
   continuous-scalar multiplication, sharp scalar-function characterization (requiring `q ≠ 0`),
   subadditivity, scalar shift covariance, unitary conjugation invariance, complex Radon
   vector-measure intertwining, and pointwise specialization `W_q(F(s)) = {f(s) | f ∈ W_q(F)}`.
4. **Proposition 2.6 (1)--(4)**: supremum formula for the joint $q$-numerical radius, seminorm
   bundle `jointQNumericalRadiusSeminorm` and norm equivalence criterion, definiteness for
   `0 < ‖q‖ ≤ 1`, and two-sided uniform norm bounds `‖q‖ / 2 * ‖F‖ ≤ ω_q(F) ≤ ‖F‖`.

## Main declarations

- `Papers.arxiv_2610_32504.jointQNumericalRangeFun`,
  `Papers.arxiv_2610_32504.jointQNumericalRadiusFun`
- `Papers.arxiv_2610_32504.jointCoeff`,
  `Papers.arxiv_2610_32504.jointQNumericalRange`,
  `Papers.arxiv_2610_32504.jointQNumericalRadius`
- `Papers.arxiv_2610_32504.tupleQNumericalRange`,
  `Papers.arxiv_2610_32504.tupleToContinuousMap`,
  `Papers.arxiv_2610_32504.tupleToContinuousMap_jointQNumericalRange`
- `Papers.arxiv_2610_32504.jointQNumericalRange_exp_mul`,
  `Papers.arxiv_2610_32504.jointQNumericalRange_adjoint`,
  `Papers.arxiv_2610_32504.jointQNumericalRange_smul_continuousMap`,
  `Papers.arxiv_2610_32504.jointQNumericalRange_eq_singleton_iff`,
  `Papers.arxiv_2610_32504.jointQNumericalRange_add_subset`,
  `Papers.arxiv_2610_32504.jointQNumericalRange_smul_one_add`,
  `Papers.arxiv_2610_32504.jointQNumericalRange_unitaryConj`,
  `Papers.arxiv_2610_32504.jointQNumericalRange_complexMeasureIntegral`,
  `Papers.arxiv_2610_32504.qNumericalRange_apply_eq_image_eval`
- `Papers.arxiv_2610_32504.jointQNumericalRadius_eq_iSup`,
  `Papers.arxiv_2610_32504.jointQNumericalRadiusSeminorm`,
  `Papers.arxiv_2610_32504.jointQNumericalRadius_eq_zero_iff_op`,
  `Papers.arxiv_2610_32504.jointQNumericalRadius_eq_zero_iff`,
  `Papers.arxiv_2610_32504.half_norm_mul_opNorm_le_jointQNumericalRadius`

## Formalization Notes

- Proposition 2.4(4) (`q-JNR.tex:196`) omits `q ≠ 0`: at `q = 0`,
  `jointQNumericalRange F 0 = {0}` holds for `F = 1` and `f = 0` even though `F ≠ f • 1`
  (`jointQNumericalRange_zero_singleton_ne_smul_one`).
- Proposition 2.4(8) (`q-JNR.tex:200`) uses `TauCeti`'s canonical complex Radon measure carrier
  `VectorMeasure.regularSubmodule Ω ℂ`, which carries `[MeasurableSpace Ω] [BorelSpace Ω]`
  for the Borel σ-algebra on the compact Hausdorff space `Ω`.
-/

public section

namespace Papers.arxiv_2610_32504

open scoped InnerProductSpace ComplexConjugate Pointwise
open InnerProductSpace MeasureTheory ContinuousMap ContinuousLinearMap

section ArbitrarySet

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Definition 2.1 (arbitrary domain): the joint $q$-numerical range of `F : Ω → H →L[ℂ] H`,
defined as `{fun s ↦ ⟪y, F s x⟫_ℂ | (x, y) ∈ qPairs H q}`. -/
@[expose] noncomputable def jointQNumericalRangeFun (F : Ω → H →L[ℂ] H) (q : ℂ) : Set (Ω → ℂ) :=
  (fun p : H × H ↦ fun s ↦ ⟪p.2, F s p.1⟫_ℂ) '' qPairs H q

lemma jointQNumericalRangeFun_def (F : Ω → H →L[ℂ] H) (q : ℂ) :
    jointQNumericalRangeFun F q =
      (fun p : H × H ↦ fun s ↦ ⟪p.2, F s p.1⟫_ℂ) '' qPairs H q := rfl

@[simp, grind =]
lemma mem_jointQNumericalRangeFun_iff {F : Ω → H →L[ℂ] H} {q : ℂ} {f : Ω → ℂ} :
    f ∈ jointQNumericalRangeFun F q ↔
      ∃ x y : H, (x, y) ∈ qPairs H q ∧ (fun s ↦ ⟪y, F s x⟫_ℂ) = f := by
  simp only [jointQNumericalRangeFun_def, Set.mem_image, Prod.exists]

/-- Definition 2.1 (arbitrary domain): the joint $q$-numerical radius of `F : Ω → H →L[ℂ] H`,
defined as `sSup {sSup (Set.range fun s ↦ ‖f s‖) | f ∈ jointQNumericalRangeFun F q}`. -/
@[expose] noncomputable def jointQNumericalRadiusFun (F : Ω → H →L[ℂ] H) (q : ℂ) : ℝ :=
  sSup ((fun f : Ω → ℂ ↦ sSup (Set.range fun s ↦ ‖f s‖)) '' jointQNumericalRangeFun F q)

lemma jointQNumericalRadiusFun_def (F : Ω → H →L[ℂ] H) (q : ℂ) :
    jointQNumericalRadiusFun F q =
      sSup ((fun f : Ω → ℂ ↦ sSup (Set.range fun s ↦ ‖f s‖)) ''
        jointQNumericalRangeFun F q) := rfl

end ArbitrarySet

section TupleRange

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The joint $q$-numerical range of an operator $n$-tuple `T : Fin n → H →L[ℂ] H` in `ℂ^n`. -/
@[expose] noncomputable def tupleQNumericalRange {n : ℕ} (T : Fin n → H →L[ℂ] H) (q : ℂ) :
    Set (Fin n → ℂ) :=
  (fun p : H × H ↦ fun i ↦ ⟪p.2, T i p.1⟫_ℂ) '' qPairs H q

lemma tupleQNumericalRange_def {n : ℕ} (T : Fin n → H →L[ℂ] H) (q : ℂ) :
    tupleQNumericalRange T q =
      (fun p : H × H ↦ fun i ↦ ⟪p.2, T i p.1⟫_ℂ) '' qPairs H q := rfl

@[simp, grind =]
lemma mem_tupleQNumericalRange_iff {n : ℕ} {T : Fin n → H →L[ℂ] H} {q : ℂ}
    {v : Fin n → ℂ} :
    v ∈ tupleQNumericalRange T q ↔
      ∃ x y : H, (x, y) ∈ qPairs H q ∧ (fun i ↦ ⟪y, T i x⟫_ℂ) = v := by
  simp only [tupleQNumericalRange_def, Set.mem_image, Prod.exists]

/-- Viewing an $n$-tuple `T : Fin n → H →L[ℂ] H` as a continuous function on the discrete
finite space `Fin n`. -/
@[expose] def tupleToContinuousMap {n : ℕ} (T : Fin n → H →L[ℂ] H) : C(Fin n, H →L[ℂ] H) :=
  ⟨T, continuous_of_discreteTopology⟩

@[simp, grind =]
lemma tupleToContinuousMap_apply {n : ℕ} (T : Fin n → H →L[ℂ] H) (i : Fin n) :
    tupleToContinuousMap T i = T i := rfl

/-- When `n = 1`, `tupleQNumericalRange` recovers the single-operator $q$-numerical range via
evaluation at `0 : Fin 1`. -/
theorem tupleQNumericalRange_finOne {T : Fin 1 → H →L[ℂ] H} (q : ℂ) :
    (fun v : Fin 1 → ℂ ↦ v 0) '' tupleQNumericalRange T q = (T 0).qNumericalRange q := by
  ext z
  simp only [Set.mem_image, mem_tupleQNumericalRange_iff, mem_qNumericalRange_iff]
  constructor
  · rintro ⟨v, ⟨x, y, hxy, rfl⟩, rfl⟩
    exact ⟨x, y, hxy, rfl⟩
  · rintro ⟨x, y, hxy, hz⟩
    exact ⟨fun i ↦ ⟪y, T i x⟫_ℂ, ⟨x, y, hxy, rfl⟩, hz⟩

end TupleRange

section CoreDefs

variable {Ω H : Type*} [TopologicalSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The continuous scalar coefficient function `s ↦ ⟪y, F s x⟫_ℂ` associated with
`F : C(Ω, H →L[ℂ] H)` and `x, y : H`. -/
@[expose] noncomputable def jointCoeff (F : C(Ω, H →L[ℂ] H)) (x y : H) : C(Ω, ℂ) :=
  ⟨fun s ↦ ⟪y, F s x⟫_ℂ,
    Continuous.inner continuous_const (F.continuous.clm_apply continuous_const)⟩

@[simp, grind =]
lemma jointCoeff_apply (F : C(Ω, H →L[ℂ] H)) (x y : H) (s : Ω) :
    jointCoeff F x y s = ⟪y, F s x⟫_ℂ := rfl

/-- Definition 2.1: the joint $q$-numerical range of `F : C(Ω, H →L[ℂ] H)` in `C(Ω, ℂ)`,
defined as `{jointCoeff F x y | (x, y) ∈ qPairs H q}`. -/
@[expose] noncomputable def jointQNumericalRange (F : C(Ω, H →L[ℂ] H)) (q : ℂ) : Set C(Ω, ℂ) :=
  (fun p : H × H ↦ jointCoeff F p.1 p.2) '' qPairs H q

lemma jointQNumericalRange_def (F : C(Ω, H →L[ℂ] H)) (q : ℂ) :
    jointQNumericalRange F q = (fun p : H × H ↦ jointCoeff F p.1 p.2) '' qPairs H q := rfl

@[simp, grind =]
lemma mem_jointQNumericalRange_iff {F : C(Ω, H →L[ℂ] H)} {q : ℂ} {f : C(Ω, ℂ)} :
    f ∈ jointQNumericalRange F q ↔ ∃ x y : H, (x, y) ∈ qPairs H q ∧ jointCoeff F x y = f := by
  simp only [jointQNumericalRange_def, Set.mem_image, Prod.exists]

/-- Under coercion `C(Ω, ℂ) → (Ω → ℂ)`, `jointQNumericalRange F q` agrees with
`jointQNumericalRangeFun (fun s ↦ F s) q`. -/
theorem coe_image_jointQNumericalRange (F : C(Ω, H →L[ℂ] H)) (q : ℂ) :
    ((↑) : C(Ω, ℂ) → (Ω → ℂ)) '' jointQNumericalRange F q =
      jointQNumericalRangeFun (fun s ↦ F s) q := by
  ext f
  simp only [Set.mem_image, mem_jointQNumericalRange_iff, mem_jointQNumericalRangeFun_iff]
  constructor
  · rintro ⟨g, ⟨x, y, hxy, rfl⟩, rfl⟩
    exact ⟨x, y, hxy, rfl⟩
  · rintro ⟨x, y, hxy, rfl⟩
    exact ⟨jointCoeff F x y, ⟨x, y, hxy, rfl⟩, rfl⟩

/-- Remark 2.2: when `q = 1`, `jointQNumericalRange F 1` consists of the diagonal quadratic
coefficients `s ↦ ⟪x, F s x⟫_ℂ` for unit vectors `‖x‖ = 1`. -/
theorem jointQNumericalRange_one (F : C(Ω, H →L[ℂ] H)) :
    jointQNumericalRange F 1 =
      (fun x : H ↦ jointCoeff F x x) '' Metric.sphere (0 : H) 1 := by
  rw [jointQNumericalRange_def, qPairs_one_eq_diag, Set.image_image]

end CoreDefs

section TupleIdentification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Remark 2.3: viewing an $n$-tuple `T : Fin n → H →L[ℂ] H` as a continuous map on `Fin n`
identifies `jointQNumericalRange (tupleToContinuousMap T) q` with `tupleQNumericalRange T q`. -/
theorem tupleToContinuousMap_jointQNumericalRange {n : ℕ} (T : Fin n → H →L[ℂ] H) (q : ℂ) :
    ((↑) : C(Fin n, ℂ) → (Fin n → ℂ)) ''
        jointQNumericalRange (tupleToContinuousMap T) q =
      tupleQNumericalRange T q := by
  rw [coe_image_jointQNumericalRange]
  rfl

end TupleIdentification

section BasicProperties

variable {Ω H : Type*} [TopologicalSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every element of `jointQNumericalRange F q` satisfies `‖f s‖ ≤ ‖F s‖` pointwise. -/
lemma norm_apply_le_of_mem_jointQNumericalRange {F : C(Ω, H →L[ℂ] H)} {q : ℂ} {f : C(Ω, ℂ)}
    (hf : f ∈ jointQNumericalRange F q) (s : Ω) : ‖f s‖ ≤ ‖F s‖ := by
  obtain ⟨x, y, hxy, rfl⟩ := mem_jointQNumericalRange_iff.mp hf
  rw [jointCoeff_apply]
  rw [mem_qPairs_iff] at hxy
  calc ‖⟪y, F s x⟫_ℂ‖ ≤ ‖y‖ * ‖F s x‖ := norm_inner_le_norm y (F s x)
    _ ≤ ‖y‖ * (‖F s‖ * ‖x‖) := mul_le_mul_of_nonneg_left ((F s).le_opNorm x) (norm_nonneg y)
    _ = ‖F s‖ := by rw [hxy.1, hxy.2.1, one_mul, mul_one]

/-- When `1 < ‖q‖`, `jointQNumericalRange F q = ∅`. -/
theorem jointQNumericalRange_eq_empty_of_one_lt_norm (F : C(Ω, H →L[ℂ] H)) {q : ℂ}
    (hq : 1 < ‖q‖) : jointQNumericalRange F q = ∅ := by
  simp [jointQNumericalRange_def, qPairs_eq_empty_of_one_lt_norm hq]

/-- When `2 ≤ Module.rank ℂ H` and `‖q‖ ≤ 1`, `jointQNumericalRange F q` is nonempty. -/
theorem jointQNumericalRange_nonempty (hH : (2 : Cardinal) ≤ Module.rank ℂ H)
    {q : ℂ} (hq : ‖q‖ ≤ 1) (F : C(Ω, H →L[ℂ] H)) :
    (jointQNumericalRange F q).Nonempty := by
  obtain ⟨⟨x, y⟩, hxy⟩ := qPairs_nonempty hH hq
  exact ⟨jointCoeff F x y, mem_jointQNumericalRange_iff.mpr ⟨x, y, hxy, rfl⟩⟩

/-- Scaling `q` by a unimodular complex number `u` (`‖u‖ = 1`) scales `jointQNumericalRange F q`.
-/
theorem jointQNumericalRange_smul_q_of_norm_eq_one (F : C(Ω, H →L[ℂ] H)) {u : ℂ}
    (hu : ‖u‖ = 1) (q : ℂ) :
    jointQNumericalRange F (u * q) = (u • ·) '' jointQNumericalRange F q := by
  ext f
  simp only [mem_jointQNumericalRange_iff, Set.mem_image]
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    have hinv : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu, inv_one]
    have hmem : (u⁻¹ • x, y) ∈ qPairs H q := by
      have h := (smul_fst_mem_qPairs_iff hinv (x := x) (y := y) (q := u * q)).mpr hxy
      simpa [inv_mul_cancel_left₀ hu0] using h
    refine ⟨jointCoeff F (u⁻¹ • x) y, ⟨u⁻¹ • x, y, hmem, rfl⟩, ?_⟩
    ext s
    simp only [ContinuousMap.smul_apply, jointCoeff_apply, smul_eq_mul, map_smul,
      inner_smul_right]
    rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
  · rintro ⟨_, ⟨x, y, hxy, rfl⟩, rfl⟩
    refine ⟨u • x, y, (smul_fst_mem_qPairs_iff hu).mpr hxy, ?_⟩
    ext s
    simp only [jointCoeff_apply, ContinuousMap.smul_apply, smul_eq_mul, map_smul,
      inner_smul_right]

/-- Proposition 2.4(1): `W_{e^{iθ} q}(F) = e^{iθ} W_q(F)` for all `θ : ℝ`. -/
theorem jointQNumericalRange_exp_mul (F : C(Ω, H →L[ℂ] H)) (θ : ℝ) (q : ℂ) :
    jointQNumericalRange F (Complex.exp (θ * Complex.I) * q) =
      (Complex.exp (θ * Complex.I) • ·) '' jointQNumericalRange F q :=
  jointQNumericalRange_smul_q_of_norm_eq_one F (Complex.norm_exp_ofReal_mul_I θ) q

/-- Proposition 2.4(3): `W_q(f • F) = {f * g | g ∈ W_q(F)}` for `f : C(Ω, ℂ)`. -/
theorem jointQNumericalRange_smul_continuousMap (f : C(Ω, ℂ)) (F : C(Ω, H →L[ℂ] H)) (q : ℂ) :
    jointQNumericalRange (f • F) q = (f * ·) '' jointQNumericalRange F q := by
  ext h
  simp only [mem_jointQNumericalRange_iff, Set.mem_image]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    refine ⟨jointCoeff F x y, ⟨x, y, hxy, rfl⟩, ?_⟩
    ext s
    simp [jointCoeff_apply, smul_apply', inner_smul_right]
  · rintro ⟨_, ⟨x, y, hxy, rfl⟩, rfl⟩
    refine ⟨x, y, hxy, ?_⟩
    ext s
    simp [jointCoeff_apply, smul_apply', inner_smul_right]

/-- Proposition 2.4(5): `W_q(F + G) ⊆ W_q(F) + W_q(G)`. -/
theorem jointQNumericalRange_add_subset (F G : C(Ω, H →L[ℂ] H)) (q : ℂ) :
    jointQNumericalRange (F + G) q ⊆ jointQNumericalRange F q + jointQNumericalRange G q := by
  rintro h hh
  obtain ⟨x, y, hxy, rfl⟩ := mem_jointQNumericalRange_iff.mp hh
  refine Set.mem_add.mpr ⟨jointCoeff F x y, mem_jointQNumericalRange_iff.mpr ⟨x, y, hxy, rfl⟩,
    jointCoeff G x y, mem_jointQNumericalRange_iff.mpr ⟨x, y, hxy, rfl⟩, ?_⟩
  ext s
  simp [jointCoeff_apply, inner_add_right]

/-- Proposition 2.4(6): `W_q(f • 1 + G) = {q • f + g | g ∈ W_q(G)}`. -/
theorem jointQNumericalRange_smul_one_add (f : C(Ω, ℂ)) (G : C(Ω, H →L[ℂ] H)) (q : ℂ) :
    jointQNumericalRange (f • (1 : C(Ω, H →L[ℂ] H)) + G) q =
      (fun g : C(Ω, ℂ) ↦ q • f + g) '' jointQNumericalRange G q := by
  ext h
  simp only [mem_jointQNumericalRange_iff, Set.mem_image]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    have hq : ⟪y, x⟫_ℂ = q := (mem_qPairs_iff.mp hxy).2.2
    refine ⟨jointCoeff G x y, ⟨x, y, hxy, rfl⟩, ?_⟩
    ext s
    simp [jointCoeff_apply, smul_apply', ContinuousMap.one_apply, inner_add_right,
      inner_smul_right, hq, mul_comm q (f s)]
  · rintro ⟨_, ⟨x, y, hxy, rfl⟩, rfl⟩
    have hq : ⟪y, x⟫_ℂ = q := (mem_qPairs_iff.mp hxy).2.2
    refine ⟨x, y, hxy, ?_⟩
    ext s
    simp [jointCoeff_apply, smul_apply', ContinuousMap.one_apply, inner_add_right,
      inner_smul_right, hq, mul_comm q (f s)]

/-- Proposition 2.4(4), scalar-function forward direction: for every `q` with `qPairs H q`
nonempty, `jointQNumericalRange (f • 1) q = {q • f}`. -/
theorem jointQNumericalRange_smul_one {q : ℂ} (hq : (qPairs H q).Nonempty) (f : C(Ω, ℂ)) :
    jointQNumericalRange (f • (1 : C(Ω, H →L[ℂ] H))) q = {q • f} := by
  have hzero : jointQNumericalRange (0 : C(Ω, H →L[ℂ] H)) q = {0} := by
    refine Set.eq_singleton_iff_nonempty_unique_mem.mpr ?_
    refine ⟨let ⟨⟨x, y⟩, hxy⟩ := hq; ⟨0, mem_jointQNumericalRange_iff.mpr ⟨x, y, hxy, by
      ext s; simp⟩⟩, fun g hg ↦ ?_⟩
    obtain ⟨x, y, -, rfl⟩ := mem_jointQNumericalRange_iff.mp hg
    ext s; simp
  simpa [hzero] using jointQNumericalRange_smul_one_add f (0 : C(Ω, H →L[ℂ] H)) q

/-- Proposition 2.4(4) (sharp repaired form): when `2 ≤ Module.rank ℂ H`, `q ≠ 0`, and
`‖q‖ ≤ 1`, `jointQNumericalRange F q = {q • f}` if and only if `F = f • 1`. -/
theorem jointQNumericalRange_eq_singleton_iff
    (hH : (2 : Cardinal) ≤ Module.rank ℂ H) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ ≤ 1)
    (F : C(Ω, H →L[ℂ] H)) (f : C(Ω, ℂ)) :
    jointQNumericalRange F q = {q • f} ↔ F = f • (1 : C(Ω, H →L[ℂ] H)) := by
  constructor
  · intro hrange
    refine DFunLike.ext F _ fun s ↦ ?_
    have hs : (F s).qNumericalRange q = {q * f s} := by
      refine Set.eq_singleton_iff_nonempty_unique_mem.mpr ?_
      refine ⟨(F s).qNumericalRange_nonempty hH hq, fun z hz ↦ ?_⟩
      obtain ⟨x, y, hxy, rfl⟩ := mem_qNumericalRange_iff.mp hz
      have hmem : jointCoeff F x y ∈ jointQNumericalRange F q :=
        mem_jointQNumericalRange_iff.mpr ⟨x, y, hxy, rfl⟩
      rw [hrange, Set.mem_singleton_iff] at hmem
      have hs_eq := congr_arg (fun g : C(Ω, ℂ) ↦ g s) hmem
      simpa [jointCoeff_apply] using hs_eq
    have hFs := ((F s).qNumericalRange_eq_singleton_iff hH hq0 hq (f s)).mp hs
    rw [smul_apply', ContinuousMap.one_apply]
    exact hFs
  · rintro rfl
    exact jointQNumericalRange_smul_one (qPairs_nonempty hH hq) f

/-- Sharpness witness / counterexample for Proposition 2.4(4) at `q = 0`: on `Ω = [0, 1]` and
`H = EuclideanSpace ℂ (Fin 2)` (so `2 ≤ Module.rank ℂ H` and `‖(0 : ℂ)‖ ≤ 1`), the constant
identity function `F = 1` satisfies `jointQNumericalRange F 0 = {0 • 0}` while `F ≠ 0 • 1`. -/
theorem jointQNumericalRange_zero_singleton_ne_smul_one :
    let Ω := Set.Icc (0 : ℝ) 1
    let H := EuclideanSpace ℂ (Fin 2)
    let F : C(Ω, H →L[ℂ] H) := 1
    let f : C(Ω, ℂ) := 0
    (2 : Cardinal) ≤ Module.rank ℂ H ∧
      jointQNumericalRange F 0 = {(0 : ℂ) • f} ∧
      F ≠ f • (1 : C(Ω, H →L[ℂ] H)) := by
  intro Ω H F f
  have hrank : (2 : Cardinal) ≤ Module.rank ℂ H := by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis]
    simp
  have hq0 : (qPairs H (0 : ℂ)).Nonempty :=
    qPairs_nonempty hrank (by norm_num)
  have hF1 : F = ((1 : C(Ω, ℂ)) • (1 : C(Ω, H →L[ℂ] H))) := by
    ext s; simp [F]
  refine ⟨hrank, ?_, ?_⟩
  · rw [hF1, jointQNumericalRange_smul_one hq0]
    simp [f]
  · intro heq
    have h1 := DFunLike.congr_fun heq ⟨0, le_rfl, zero_le_one⟩
    simp [F, f] at h1

section HilbertComplete

variable [CompleteSpace H]

/-- Proposition 2.4(2): taking pointwise Hilbert-space adjoints conjugates both `q` and the
joint $q$-numerical range:
`jointQNumericalRange (star F) (conj q) = star '' jointQNumericalRange F q`. -/
theorem jointQNumericalRange_adjoint (F : C(Ω, H →L[ℂ] H)) (q : ℂ) :
    jointQNumericalRange (star F) (conj q) = star '' jointQNumericalRange F q := by
  ext f
  simp only [mem_jointQNumericalRange_iff, Set.mem_image]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    rw [← RCLike.star_def] at hxy
    refine ⟨jointCoeff F y x, ⟨y, x, swap_mem_qPairs_iff.mp hxy, rfl⟩, ?_⟩
    ext s
    simp only [star_apply, ContinuousLinearMap.star_eq_adjoint, jointCoeff_apply,
      RCLike.star_def, _root_.inner_conj_symm, adjoint_inner_right]
  · rintro ⟨_, ⟨x, y, hxy, rfl⟩, rfl⟩
    refine ⟨y, x, ?_, ?_⟩
    · rw [← RCLike.star_def]
      exact swap_mem_qPairs_iff.mpr hxy
    · ext s
      simp only [star_apply, ContinuousLinearMap.star_eq_adjoint, jointCoeff_apply,
        RCLike.star_def, _root_.inner_conj_symm, adjoint_inner_right]

/-- Conjugating a continuous operator-valued function `F` by a unitary operator `U` on `H`. -/
@[expose] noncomputable def unitaryConj (U : unitary (H →L[ℂ] H)) (F : C(Ω, H →L[ℂ] H)) :
    C(Ω, H →L[ℂ] H) :=
  ⟨fun s ↦ (star U : H →L[ℂ] H) ∘L F s ∘L (U : H →L[ℂ] H),
    Continuous.comp (compL ℂ H H H (star U : H →L[ℂ] H)).continuous
      ((compL ℂ H H H).flip (U : H →L[ℂ] H) |>.continuous.comp F.continuous)⟩

@[simp, grind =]
lemma unitaryConj_apply (U : unitary (H →L[ℂ] H)) (F : C(Ω, H →L[ℂ] H)) (s : Ω) :
    unitaryConj U F s = (star U : H →L[ℂ] H) ∘L F s ∘L (U : H →L[ℂ] H) := rfl

/-- Proposition 2.4(7): unitary conjugation invariance `W_q(U^* F U) = W_q(F)`. -/
theorem jointQNumericalRange_unitaryConj (U : unitary (H →L[ℂ] H)) (F : C(Ω, H →L[ℂ] H))
    (q : ℂ) : jointQNumericalRange (unitaryConj U F) q = jointQNumericalRange F q := by
  ext f
  simp only [mem_jointQNumericalRange_iff]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    refine ⟨(U : H →L[ℂ] H) x, (U : H →L[ℂ] H) y, ?_, ?_⟩
    · simp only [mem_qPairs_iff, Unitary.norm_map, Unitary.inner_map_map]
      exact hxy
    · ext s
      simp only [jointCoeff_apply, unitaryConj_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.star_eq_adjoint, adjoint_inner_right]
  · rintro ⟨x, y, hxy, rfl⟩
    obtain ⟨hx, hy, hyx⟩ := mem_qPairs_iff.mp hxy
    have hstarU : (star U : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) := (star U).2
    refine ⟨(star U : H →L[ℂ] H) x, (star U : H →L[ℂ] H) y, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · exact (Unitary.norm_map (star U) x).trans hx
      · exact (Unitary.norm_map (star U) y).trans hy
      · exact (Unitary.inner_map_map (star U) y x).trans hyx
    · ext s
      have hUs : (U : H →L[ℂ] H) ((star U : H →L[ℂ] H) x) = x := by
        change ((U : H →L[ℂ] H) * star (U : H →L[ℂ] H)) x = x
        rw [Unitary.mul_star_self_of_mem U.2, one_apply_eq_self]
      rw [jointCoeff_apply, jointCoeff_apply, unitaryConj_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hUs,
        inner_map_map_of_mem_unitary hstarU]

end HilbertComplete

section ComplexRadonMeasure

variable [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω] [CompleteSpace H]

/-- Proposition 2.4(8): for any complex Radon measure `μ : VectorMeasure.regularSubmodule Ω ℂ`,
`W_q(∫_Ω F dμ) = {μ(f) | f ∈ W_q(F)}`. -/
theorem jointQNumericalRange_complexMeasureIntegral
    (μ : VectorMeasure.regularSubmodule Ω ℂ) (F : C(Ω, H →L[ℂ] H)) (q : ℂ) :
    (complexMeasureIntegral (μ : ComplexMeasure Ω) F).qNumericalRange q =
      (VectorMeasure.regularSubmodule.toDual Ω ℂ μ) '' jointQNumericalRange F q := by
  ext z
  simp only [mem_qNumericalRange_iff, Set.mem_image, mem_jointQNumericalRange_iff]
  constructor
  · rintro ⟨x, y, hxy, hz⟩
    let φ : StrongDual ℂ (H →L[ℂ] H) :=
      { toFun := fun T ↦ ⟪y, T x⟫_ℂ
        map_add' := fun S T ↦ by simp [inner_add_right]
        map_smul' := fun c T ↦ by simp [inner_smul_right]
        cont := Continuous.inner continuous_const ((apply ℂ H x).continuous) }
    have hcomp : ((⟨φ, φ.continuous⟩ : C(H →L[ℂ] H, ℂ)).comp F) = jointCoeff F x y := by
      ext s; rfl
    have hint := toDual_comp_eq_complexMeasureIntegral μ F φ
    rw [hcomp] at hint
    refine ⟨jointCoeff F x y, ⟨x, y, hxy, rfl⟩, ?_⟩
    simpa [φ] using hint.trans hz
  · rintro ⟨_, ⟨x, y, hxy, rfl⟩, rfl⟩
    let φ : StrongDual ℂ (H →L[ℂ] H) :=
      { toFun := fun T ↦ ⟪y, T x⟫_ℂ
        map_add' := fun S T ↦ by simp [inner_add_right]
        map_smul' := fun c T ↦ by simp [inner_smul_right]
        cont := Continuous.inner continuous_const ((apply ℂ H x).continuous) }
    have hcomp : ((⟨φ, φ.continuous⟩ : C(H →L[ℂ] H, ℂ)).comp F) = jointCoeff F x y := by
      ext s; rfl
    have hint := toDual_comp_eq_complexMeasureIntegral μ F φ
    rw [hcomp] at hint
    refine ⟨x, y, hxy, ?_⟩
    simpa [φ] using hint.symm

end ComplexRadonMeasure

/-- Remark 2.5: pointwise specialization `W_q(F(s)) = {f(s) | f ∈ W_q(F)}` at `s : Ω`. -/
theorem qNumericalRange_apply_eq_image_eval
    (F : C(Ω, H →L[ℂ] H)) (q : ℂ) (s : Ω) :
    (F s).qNumericalRange q = (fun f : C(Ω, ℂ) ↦ f s) '' jointQNumericalRange F q := by
  ext z
  simp only [mem_qNumericalRange_iff, Set.mem_image, mem_jointQNumericalRange_iff]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    exact ⟨jointCoeff F x y, ⟨x, y, hxy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, y, hxy, rfl⟩, rfl⟩
    exact ⟨x, y, hxy, rfl⟩

end BasicProperties

section JointRadius

variable {Ω H : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Definition 2.1: the joint $q$-numerical radius of `F : C(Ω, H →L[ℂ] H)` on a compact space `Ω`,
defined as `sSup (norm '' jointQNumericalRange F q)`. -/
@[expose] noncomputable def jointQNumericalRadius (F : C(Ω, H →L[ℂ] H)) (q : ℂ) : ℝ :=
  sSup (norm '' jointQNumericalRange F q)

lemma jointQNumericalRadius_def (F : C(Ω, H →L[ℂ] H)) (q : ℂ) :
    jointQNumericalRadius F q = sSup (norm '' jointQNumericalRange F q) := rfl

/-- The joint $q$-numerical radius is nonnegative. -/
theorem jointQNumericalRadius_nonneg (F : C(Ω, H →L[ℂ] H)) (q : ℂ) :
    0 ≤ jointQNumericalRadius F q :=
  Real.sSup_nonneg (by rintro _ ⟨f, -, rfl⟩; exact norm_nonneg f)

/-- `norm '' jointQNumericalRange F q` is bounded above by `‖F‖`. -/
lemma bddAbove_norm_image_jointQNumericalRange (F : C(Ω, H →L[ℂ] H)) (q : ℂ) :
    BddAbove (norm '' jointQNumericalRange F q) := by
  refine ⟨‖F‖, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact (ContinuousMap.norm_le _ (norm_nonneg F)).mpr fun s ↦
    (norm_apply_le_of_mem_jointQNumericalRange hf s).trans (F.norm_coe_le_norm s)

/-- `jointQNumericalRadius F q ≤ ‖F‖`. -/
theorem jointQNumericalRadius_le_opNorm (F : C(Ω, H →L[ℂ] H)) (q : ℂ) :
    jointQNumericalRadius F q ≤ ‖F‖ :=
  Real.sSup_le
    (fun _ ⟨_, hf, heq⟩ ↦ heq ▸ (ContinuousMap.norm_le _ (norm_nonneg F)).mpr fun s ↦
      (norm_apply_le_of_mem_jointQNumericalRange hf s).trans (F.norm_coe_le_norm s))
    (norm_nonneg F)

/-- On a compact space `Ω`, `jointQNumericalRadius F q` agrees with
`jointQNumericalRadiusFun (fun s ↦ F s) q`. -/
theorem jointQNumericalRadius_eq_fun (F : C(Ω, H →L[ℂ] H)) (q : ℂ) :
    jointQNumericalRadius F q =
      jointQNumericalRadiusFun (fun s ↦ F s) q := by
  rw [jointQNumericalRadius_def, jointQNumericalRadiusFun_def,
    ← coe_image_jointQNumericalRange, Set.image_image]
  congr 1
  ext r
  simp only [Set.mem_image, mem_jointQNumericalRange_iff]
  constructor
  · rintro ⟨f, ⟨x, y, hxy, rfl⟩, rfl⟩
    refine ⟨jointCoeff F x y, ⟨x, y, hxy, rfl⟩, ?_⟩
    rw [norm_eq_iSup_norm]
    simp [iSup]
  · rintro ⟨f, ⟨x, y, hxy, rfl⟩, rfl⟩
    refine ⟨jointCoeff F x y, ⟨x, y, hxy, rfl⟩, ?_⟩
    rw [norm_eq_iSup_norm]
    simp [iSup]

/-- For `0 ≤ c`, `jointQNumericalRadius F q ≤ c` iff `‖jointCoeff F x y‖ ≤ c` for all
`(x, y) ∈ qPairs H q`. -/
theorem jointQNumericalRadius_le_iff {F : C(Ω, H →L[ℂ] H)} {q : ℂ} {c : ℝ} (hc : 0 ≤ c) :
    jointQNumericalRadius F q ≤ c ↔ ∀ x y : H, (x, y) ∈ qPairs H q → ‖jointCoeff F x y‖ ≤ c := by
  refine ⟨fun h x y hxy ↦ ?_, fun h ↦ Real.sSup_le ?_ hc⟩
  · exact (le_csSup (bddAbove_norm_image_jointQNumericalRange F q)
      ⟨jointCoeff F x y, mem_jointQNumericalRange_iff.mpr ⟨x, y, hxy, rfl⟩, rfl⟩).trans h
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨x, y, hxy, rfl⟩ := mem_jointQNumericalRange_iff.mp hf
    exact h x y hxy

/-- Proposition 2.6(1): `ω_q(F) = ⨆ s : Ω, w_q(F(s))`. -/
theorem jointQNumericalRadius_eq_iSup (F : C(Ω, H →L[ℂ] H)) (q : ℂ) :
    jointQNumericalRadius F q = ⨆ s : Ω, (F s).qNumericalRadius q := by
  have hbdd_s : BddAbove (Set.range fun s : Ω ↦ (F s).qNumericalRadius q) :=
    ⟨‖F‖, fun _ ⟨s, hs⟩ ↦ hs ▸ ((F s).qNumericalRadius_le_opNorm q).trans
      (F.norm_coe_le_norm s)⟩
  have hsup_nonneg : 0 ≤ ⨆ s : Ω, (F s).qNumericalRadius q := by
    by_cases hΩ : Nonempty Ω
    · obtain ⟨s⟩ := hΩ
      exact ((F s).qNumericalRadius_nonneg q).trans (le_ciSup hbdd_s s)
    · rw [not_nonempty_iff] at hΩ
      simp
  refine le_antisymm ?_ ?_
  · rw [jointQNumericalRadius_le_iff hsup_nonneg]
    intro x y hxy
    refine (ContinuousMap.norm_le _ hsup_nonneg).mpr fun s ↦ ?_
    have hmem : ⟪y, F s x⟫_ℂ ∈ (F s).qNumericalRange q :=
      mem_qNumericalRange_iff.mpr ⟨x, y, hxy, rfl⟩
    have hle_s : ‖⟪y, F s x⟫_ℂ‖ ≤ (F s).qNumericalRadius q :=
      le_csSup ((F s).bddAbove_norm_image_qNumericalRange q) ⟨_, hmem, rfl⟩
    exact hle_s.trans (le_ciSup hbdd_s s)
  · refine Real.iSup_le (fun s ↦ ?_) (jointQNumericalRadius_nonneg F q)
    rw [qNumericalRadius_le_iff (jointQNumericalRadius_nonneg F q)]
    intro x y hxy
    have hmem : jointCoeff F x y ∈ jointQNumericalRange F q :=
      mem_jointQNumericalRange_iff.mpr ⟨x, y, hxy, rfl⟩
    have hle_F : ‖jointCoeff F x y‖ ≤ jointQNumericalRadius F q :=
      le_csSup (bddAbove_norm_image_jointQNumericalRange F q) ⟨_, hmem, rfl⟩
    exact (norm_coe_le_norm (jointCoeff F x y) s).trans hle_F

/-- Absolute homogeneity: `jointQNumericalRadius (c • F) q = ‖c‖ * jointQNumericalRadius F q`. -/
theorem jointQNumericalRadius_smul (c : ℂ) (F : C(Ω, H →L[ℂ] H)) (q : ℂ) :
    jointQNumericalRadius (c • F) q = ‖c‖ * jointQNumericalRadius F q := by
  have hle : ∀ (a : ℂ) (G : C(Ω, H →L[ℂ] H)),
      jointQNumericalRadius (a • G) q ≤ ‖a‖ * jointQNumericalRadius G q := by
    intro a G
    rw [jointQNumericalRadius_le_iff
      (mul_nonneg (norm_nonneg a) (jointQNumericalRadius_nonneg G q))]
    intro x y hxy
    have hcoeff : jointCoeff (a • G) x y = a • jointCoeff G x y := by
      ext s; simp [jointCoeff_apply, inner_smul_right]
    rw [hcoeff, norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((jointQNumericalRadius_le_iff (jointQNumericalRadius_nonneg G q)).mp le_rfl x y hxy)
      (norm_nonneg a)
  refine le_antisymm (hle c F) ?_
  by_cases hc : c = 0
  · simp [hc, jointQNumericalRadius_nonneg]
  · have hinv := hle c⁻¹ (c • F)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hinv

/-- Subadditivity of the joint $q$-numerical radius. -/
theorem jointQNumericalRadius_add_le (F G : C(Ω, H →L[ℂ] H)) (q : ℂ) :
    jointQNumericalRadius (F + G) q ≤ jointQNumericalRadius F q + jointQNumericalRadius G q := by
  rw [jointQNumericalRadius_le_iff
    (add_nonneg (jointQNumericalRadius_nonneg F q) (jointQNumericalRadius_nonneg G q))]
  intro x y hxy
  have hcoeff : jointCoeff (F + G) x y = jointCoeff F x y + jointCoeff G x y := by
    ext s; simp [jointCoeff_apply, inner_add_right]
  rw [hcoeff]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (jointQNumericalRadius_le_iff (jointQNumericalRadius_nonneg F q)).mp le_rfl x y hxy
  · exact (jointQNumericalRadius_le_iff (jointQNumericalRadius_nonneg G q)).mp le_rfl x y hxy

variable (Ω H) in
/-- Proposition 2.6(2a): the joint $q$-numerical radius bundled as a `Seminorm` on
`C(Ω, H →L[ℂ] H)`. -/
@[expose] noncomputable def jointQNumericalRadiusSeminorm (q : ℂ) : Seminorm ℂ C(Ω, H →L[ℂ] H) :=
  Seminorm.of (fun F : C(Ω, H →L[ℂ] H) ↦ jointQNumericalRadius F q)
    (fun F G ↦ jointQNumericalRadius_add_le F G q)
    (fun c F ↦ jointQNumericalRadius_smul c F q)

lemma jointQNumericalRadiusSeminorm_def (q : ℂ) :
    (jointQNumericalRadiusSeminorm Ω H q : C(Ω, H →L[ℂ] H) → ℝ) =
      fun F ↦ jointQNumericalRadius F q := rfl

@[simp, grind =]
lemma jointQNumericalRadiusSeminorm_apply (q : ℂ) (F : C(Ω, H →L[ℂ] H)) :
    jointQNumericalRadiusSeminorm Ω H q F = jointQNumericalRadius F q := rfl

/-- Proposition 2.6(2b): for nonempty compact `Ω`, `jointQNumericalRadius` is a norm on
`C(Ω, H →L[ℂ] H)` iff `qNumericalRadius` is a norm on `H →L[ℂ] H`. -/
theorem jointQNumericalRadius_eq_zero_iff_op [Nonempty Ω] (q : ℂ) :
    (∀ F : C(Ω, H →L[ℂ] H), jointQNumericalRadius F q = 0 → F = 0) ↔
      (∀ T : H →L[ℂ] H, T.qNumericalRadius q = 0 → T = 0) := by
  constructor
  · intro hF T hT
    let F : C(Ω, H →L[ℂ] H) := ContinuousMap.const Ω T
    have hF0 : jointQNumericalRadius F q = 0 := by
      rw [jointQNumericalRadius_eq_iSup]
      simp [F, hT]
    have hFz : F = 0 := hF F hF0
    obtain ⟨s₀⟩ := ‹Nonempty Ω›
    exact DFunLike.congr_fun hFz s₀
  · intro hT F hF
    rw [jointQNumericalRadius_eq_iSup] at hF
    have hbdd : BddAbove (Set.range fun s : Ω ↦ (F s).qNumericalRadius q) :=
      ⟨‖F‖, fun _ ⟨s, hs⟩ ↦ hs ▸ ((F s).qNumericalRadius_le_opNorm q).trans
        (F.norm_coe_le_norm s)⟩
    refine DFunLike.ext F _ fun s ↦ ?_
    have hs0 : (F s).qNumericalRadius q = 0 :=
      le_antisymm (hF ▸ le_ciSup hbdd s) ((F s).qNumericalRadius_nonneg q)
    exact hT (F s) hs0

/-- Proposition 2.6(3): when `2 ≤ Module.rank ℂ H`, `q ≠ 0`, and `‖q‖ ≤ 1`,
`jointQNumericalRadius F q = 0` iff `F = 0`. -/
theorem jointQNumericalRadius_eq_zero_iff
    (hH : (2 : Cardinal) ≤ Module.rank ℂ H) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ ≤ 1)
    (F : C(Ω, H →L[ℂ] H)) :
    jointQNumericalRadius F q = 0 ↔ F = 0 := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · have hF0 : F = 0 := Subsingleton.elim F 0
    subst hF0
    have h0 : jointQNumericalRadius (0 : C(Ω, H →L[ℂ] H)) q = 0 :=
      le_antisymm ((jointQNumericalRadius_le_opNorm (0 : C(Ω, H →L[ℂ] H)) q).trans_eq norm_zero)
        (jointQNumericalRadius_nonneg (0 : C(Ω, H →L[ℂ] H)) q)
    simp [h0]
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact (jointQNumericalRadius_eq_zero_iff_op (Ω := Ω) (H := H) q).mpr
        (fun T hT ↦ (T.qNumericalRadius_eq_zero_iff hH hq0 hq).mp hT) F h
    · rw [h, ← zero_smul ℂ (0 : C(Ω, H →L[ℂ] H)), jointQNumericalRadius_smul,
        norm_zero, zero_mul]

/-- Proposition 2.6(4), complex parameter form: for `2 ≤ Module.rank ℂ H` and `‖q‖ ≤ 1`,
`‖q‖ / 2 * ‖F‖ ≤ jointQNumericalRadius F q`. -/
theorem half_norm_mul_opNorm_le_jointQNumericalRadius
    (hH : (2 : Cardinal) ≤ Module.rank ℂ H) {q : ℂ} (hq : ‖q‖ ≤ 1)
    (F : C(Ω, H →L[ℂ] H)) :
    ‖q‖ / 2 * ‖F‖ ≤ jointQNumericalRadius F q := by
  by_cases hΩ : Nonempty Ω
  · have hbdd : BddAbove (Set.range fun s : Ω ↦ (F s).qNumericalRadius q) :=
      ⟨‖F‖, fun _ ⟨s, hs⟩ ↦ hs ▸ ((F s).qNumericalRadius_le_opNorm q).trans
        (F.norm_coe_le_norm s)⟩
    have hle_s : ∀ s : Ω, ‖q‖ / 2 * ‖F s‖ ≤ jointQNumericalRadius F q := fun s ↦ by
      rw [jointQNumericalRadius_eq_iSup]
      exact ((F s).half_norm_mul_opNorm_le_qNumericalRadius hH hq).trans (le_ciSup hbdd s)
    by_cases hq0 : q = 0
    · simp [hq0, jointQNumericalRadius_nonneg]
    · have hpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
      have hnorm_le : ‖F‖ ≤ 2 / ‖q‖ * jointQNumericalRadius F q := by
        refine (ContinuousMap.norm_le _
          (mul_nonneg (by positivity) (jointQNumericalRadius_nonneg F q))).mpr
          fun s ↦ ?_
        calc ‖F s‖ = (2 / ‖q‖) * (‖q‖ / 2 * ‖F s‖) := by field_simp [hpos.ne']
          _ ≤ (2 / ‖q‖) * jointQNumericalRadius F q :=
            mul_le_mul_of_nonneg_left (hle_s s) (by positivity)
      calc ‖q‖ / 2 * ‖F‖ ≤ ‖q‖ / 2 * (2 / ‖q‖ * jointQNumericalRadius F q) :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity)
        _ = jointQNumericalRadius F q := by field_simp [hpos.ne']
  · rw [not_nonempty_iff] at hΩ
    have hF0 : ‖F‖ = 0 := by simp [norm_eq_iSup_norm]
    simp [hF0, jointQNumericalRadius_nonneg F q]

/-- Proposition 2.6(4), real interval `q ∈ (0, 1)` form:
`q / 2 * ‖F‖ ≤ jointQNumericalRadius F q ∧ jointQNumericalRadius F q ≤ ‖F‖`. -/
theorem half_real_mul_opNorm_le_jointQNumericalRadius
    (hH : (2 : Cardinal) ≤ Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioo 0 1)
    (F : C(Ω, H →L[ℂ] H)) :
    q / 2 * ‖F‖ ≤ jointQNumericalRadius F (q : ℂ) ∧ jointQNumericalRadius F (q : ℂ) ≤ ‖F‖ := by
  have hnorm : ‖(q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq.1.le]
    exact hq.2.le
  have hlow := half_norm_mul_opNorm_le_jointQNumericalRadius hH hnorm F
  rw [Complex.norm_real, Real.norm_of_nonneg hq.1.le] at hlow
  exact ⟨hlow, jointQNumericalRadius_le_opNorm F (q : ℂ)⟩

end JointRadius

end Papers.arxiv_2610_32504
