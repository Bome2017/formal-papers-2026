module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Moujaes, Dmitri Kuzmin, and
   Christian Bäumer, "Realizability-preserving finite element discretizations of the M_1 model
   for dose calculation in proton therapy", arXiv:2603.10632,
   https://arxiv.org/abs/2603.10632. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The $M_1$ Moment Model, Levermore Closure, and Realizable Cone

State space `ℝ × EuclideanSpace ℝ (Fin d)` of zeroth and first angular moments, the convex
realizable cone `\mathcal{R}_1`, Levermore maximum-entropy Eddington factor `χ(f)` and Eddington
tensor `\mathbf{D}(\mathbf{v})`, the nonlinear $M_1$ flux operator `\mathbf{f}(u)`, proof of the
hyperbolic wave-speed realizability property `u ± \mathbf{f}(u) \cdot \mathbf{n} \in \mathcal{R}_1`,
and the double-beam moment-merging theorem.

## Main declarations

* States & realizable cone: `M1State`, `IsRealizable`, `isRealizable_iff`,
  `isRealizable_iff_sq`, `isRealizable_smul`, `isRealizable_smul_iff`, `isRealizable_add`,
  `isRealizable_convexCombo`, `isRealizable_finsetSum`.
* Levermore closure & flux: `eddingtonFactor`, `eddingtonFactor_eq_sub_sqrt`,
  `sq_le_eddingtonFactor`, `eddingtonFactor_le_one`, `one_third_le_eddingtonFactor`,
  `eddingtonTensor`, `eddingtonTensor_transpose`, `m1SecondMoment`, `m1FluxVec`,
  `m1FluxVec_zero_right`, `m1FluxVec_smul_of_pos`.
* Hyperbolic realizability & double-beam limitation: `m1State_add_flux_mem_realizable`,
  `m1State_sub_flux_mem_realizable`, `m1State_add_scaled_flux_mem_realizable`,
  `m1State_sub_scaled_flux_mem_realizable`, `doubleBeam_moment_merging`.

## Source correspondence

* `M1Dose_MCL.tex` (`\label{sec:momentmodel}`, and `\label{sec:doublebeam}`, lines 273–349 and
  896–914 of
  `arXiv:2603.10632`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Real Set
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2603_10632

/-! ### 1. $M_1$ State Space and Realizable Cone `\mathcal{R}_1` -/

/-- State vector `u = (ψ^{(0)}, \boldsymbol{ψ}^{(1)}) ∈ ℝ × EuclideanSpace ℝ (Fin d)` of the
$M_1$ angular moment model. -/
abbrev M1State (d : ℕ) : Type := ℝ × EuclideanSpace ℝ (Fin d)

/-- Physical realizability predicate `u ∈ \mathcal{R}_1`: strictly positive zeroth moment
`0 < u.1` and strictly subluminal first-moment norm `‖u.2‖ < u.1`. -/
def IsRealizable {d : ℕ} (u : M1State d) : Prop :=
  0 < u.1 ∧ ‖u.2‖ < u.1

theorem isRealizable_def {d : ℕ} (u : M1State d) :
    IsRealizable u ↔ 0 < u.1 ∧ ‖u.2‖ < u.1 := by rfl

@[simp, grind =]
theorem isRealizable_iff {d : ℕ} (u : M1State d) :
    IsRealizable u ↔ 0 < u.1 ∧ ‖u.2‖ < u.1 := by rfl

/-- Equivalent quadratic characterization of `\mathcal{R}_1`:
`0 < u.1` and `‖u.2‖ ^ 2 < u.1 ^ 2`. -/
theorem isRealizable_iff_sq {d : ℕ} (u : M1State d) :
    IsRealizable u ↔ 0 < u.1 ∧ ‖u.2‖ ^ 2 < u.1 ^ 2 := by
  rw [isRealizable_iff]
  refine and_congr_right fun h0 ↦ ?_
  constructor
  · intro hlt
    exact sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos h0])
  · intro hsq
    have habs := sq_lt_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos h0] at habs

/-- Positive scalar invariance of `\mathcal{R}_1`: if `0 < c` and `u ∈ \mathcal{R}_1`, then
`c • u ∈ \mathcal{R}_1`. -/
theorem isRealizable_smul {d : ℕ} {c : ℝ} (hc : 0 < c) {u : M1State d} (hu : IsRealizable u) :
    IsRealizable (c • u) := by
  rcases hu with ⟨h0, h1⟩
  refine ⟨mul_pos hc h0, ?_⟩
  change ‖c • u.2‖ < c * u.1
  rw [norm_smul, Real.norm_of_nonneg hc.le]
  exact mul_lt_mul_of_pos_left h1 hc

/-- Positive scalar scaling equivalence `(S u) ∈ \mathcal{R}_1 ↔ u ∈ \mathcal{R}_1` for `0 < S`. -/
theorem isRealizable_smul_iff {d : ℕ} {S : ℝ} (hS : 0 < S) (u : M1State d) :
    IsRealizable (S • u) ↔ IsRealizable u := by
  refine ⟨fun hSu ↦ ?_, isRealizable_smul hS⟩
  have h := isRealizable_smul (inv_pos.mpr hS) hSu
  rwa [inv_smul_smul₀ hS.ne'] at h

/-- Cone additivity of `\mathcal{R}_1`: the sum of two realizable states is realizable. -/
theorem isRealizable_add {d : ℕ} {u v : M1State d} (hu : IsRealizable u) (hv : IsRealizable v) :
    IsRealizable (u + v) := by
  refine ⟨add_pos hu.1 hv.1, ?_⟩
  calc ‖(u + v).2‖ = ‖u.2 + v.2‖ := rfl
    _ ≤ ‖u.2‖ + ‖v.2‖ := norm_add_le _ _
    _ < u.1 + v.1 := add_lt_add hu.2 hv.2
    _ = (u + v).1 := rfl

/-- Convexity of `\mathcal{R}_1`: any convex combination `(1 - θ) • u + θ • v` with `0 ≤ θ ≤ 1`
of realizable states is realizable. -/
theorem isRealizable_convexCombo {d : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {u v : M1State d} (hu : IsRealizable u) (hv : IsRealizable v) :
    IsRealizable ((1 - θ) • u + θ • v) := by
  rcases eq_or_lt_of_le hθ0 with rfl | hpos
  · simpa using hu
  · rcases eq_or_lt_of_le hθ1 with rfl | hlt1
    · simpa using hv
    · exact isRealizable_add (isRealizable_smul (sub_pos.mpr hlt1) hu) (isRealizable_smul hpos hv)

/-- Finite conical combinations `∑ j ∈ s, w j • u j` with nonnegative weights `w j ≥ 0` and at
least one strictly positive weight `w j₀ > 0` preserve `\mathcal{R}_1`. -/
theorem isRealizable_finsetSum {ι d : ℕ} {s : Finset (Fin ι)} {w : Fin ι → ℝ}
    {u : Fin ι → M1State d} (hw_nonneg : ∀ j ∈ s, 0 ≤ w j)
    (hw_pos : ∃ j ∈ s, 0 < w j) (hu : ∀ j ∈ s, IsRealizable (u j)) :
    IsRealizable (∑ j ∈ s, w j • u j) := by
  obtain ⟨j₀, hj₀, hwj₀⟩ := hw_pos
  have hfst : 0 < (∑ j ∈ s, w j • u j).1 := by
    rw [Prod.fst_sum]
    exact Finset.sum_pos' (fun j hj ↦ mul_nonneg (hw_nonneg j hj) (hu j hj).1.le)
      ⟨j₀, hj₀, mul_pos hwj₀ (hu j₀ hj₀).1⟩
  refine ⟨hfst, ?_⟩
  rw [Prod.snd_sum, Prod.fst_sum]
  calc ‖∑ j ∈ s, (w j • u j).2‖
      ≤ ∑ j ∈ s, ‖(w j • u j).2‖ := norm_sum_le _ _
    _ = ∑ j ∈ s, w j * ‖(u j).2‖ :=
        Finset.sum_congr rfl fun j hj ↦ by
          change ‖w j • (u j).2‖ = w j * ‖(u j).2‖
          rw [norm_smul, Real.norm_of_nonneg (hw_nonneg j hj)]
    _ < ∑ j ∈ s, w j * (u j).1 :=
        Finset.sum_lt_sum (fun j hj ↦ mul_le_mul_of_nonneg_left (hu j hj).2.le (hw_nonneg j hj))
          ⟨j₀, hj₀, mul_lt_mul_of_pos_left (hu j₀ hj₀).2 hwj₀⟩

/-! ### 2. Levermore Eddington Factor, Eddington Tensor, and $M_1$ Flux -/

/-- Levermore Eddington factor `χ(f) = (3 + 4 f^2) / (5 + 2 √(4 - 3 f^2))`. -/
def eddingtonFactor (f : ℝ) : ℝ :=
  (3 + 4 * f ^ 2) / (5 + 2 * Real.sqrt (4 - 3 * f ^ 2))

theorem eddingtonFactor_def (f : ℝ) :
    eddingtonFactor f = (3 + 4 * f ^ 2) / (5 + 2 * Real.sqrt (4 - 3 * f ^ 2)) := by rfl

/-- Exact algebraic simplification `χ(f) = (5 - 2 √(4 - 3 f^2)) / 3` valid whenever
`4 - 3 f^2 ≥ 0`. -/
theorem eddingtonFactor_eq_sub_sqrt {f : ℝ} (hf : 4 - 3 * f ^ 2 ≥ 0) :
    eddingtonFactor f = (5 - 2 * Real.sqrt (4 - 3 * f ^ 2)) / 3 := by
  rw [eddingtonFactor_def]
  have hs_nn : 0 ≤ Real.sqrt (4 - 3 * f ^ 2) := Real.sqrt_nonneg _
  have hden1 : 5 + 2 * Real.sqrt (4 - 3 * f ^ 2) ≠ 0 := by linarith
  have hsq : Real.sqrt (4 - 3 * f ^ 2) ^ 2 = 4 - 3 * f ^ 2 := Real.sq_sqrt hf
  rw [div_eq_div_iff hden1 (by norm_num : (3 : ℝ) ≠ 0)]
  nlinarith

/-- Lower bound `f^2 ≤ χ(f)` for all `f ∈ [-1, 1]`. -/
theorem sq_le_eddingtonFactor {f : ℝ} (hf : f ^ 2 ≤ 1) :
    f ^ 2 ≤ eddingtonFactor f := by
  have h4 : 0 ≤ 4 - 3 * f ^ 2 := by linarith
  rw [eddingtonFactor_eq_sub_sqrt h4]
  have hs_sq : Real.sqrt (4 - 3 * f ^ 2) ^ 2 = 4 - 3 * f ^ 2 := Real.sq_sqrt h4
  have hs_le : Real.sqrt (4 - 3 * f ^ 2) ≤ 2 := by
    nlinarith [Real.sqrt_nonneg (4 - 3 * f ^ 2)]
  nlinarith [Real.sqrt_nonneg (4 - 3 * f ^ 2)]

/-- Isotropic lower bound `1 / 3 ≤ χ(f)` for all `f ∈ [-1, 1]`. -/
theorem one_third_le_eddingtonFactor {f : ℝ} (hf : f ^ 2 ≤ 1) :
    1 / 3 ≤ eddingtonFactor f := by
  have h4 : 0 ≤ 4 - 3 * f ^ 2 := by linarith
  rw [eddingtonFactor_eq_sub_sqrt h4]
  have hs_sq : Real.sqrt (4 - 3 * f ^ 2) ^ 2 = 4 - 3 * f ^ 2 := Real.sq_sqrt h4
  have hs_le : Real.sqrt (4 - 3 * f ^ 2) ≤ 2 := by
    nlinarith [Real.sqrt_nonneg (4 - 3 * f ^ 2)]
  linarith

/-- Upper bound `χ(f) ≤ 1` for all `f ∈ [-1, 1]`. -/
theorem eddingtonFactor_le_one {f : ℝ} (hf : f ^ 2 ≤ 1) :
    eddingtonFactor f ≤ 1 := by
  have h4 : 1 ≤ 4 - 3 * f ^ 2 := by linarith
  rw [eddingtonFactor_eq_sub_sqrt (by linarith)]
  have hs_sq : Real.sqrt (4 - 3 * f ^ 2) ^ 2 = 4 - 3 * f ^ 2 := Real.sq_sqrt (by linarith)
  have hs_ge : 1 ≤ Real.sqrt (4 - 3 * f ^ 2) := by
    nlinarith [Real.sqrt_nonneg (4 - 3 * f ^ 2)]
  linarith

/-- Eddington tensor `\mathbf{D}(\mathbf{v}) = ((1 - χ(|v|)) / 2) I_d +
((3 χ(|v|) - 1) / (2 |v|^2)) (v ⊗ v)`, continuously extended at `v = 0` by `(1 / 3) I_d`. -/
def eddingtonTensor {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  if v = 0 then
    ((1 / 3 : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)
  else
    let χ := eddingtonFactor ‖v‖
    ((1 - χ) / 2) • (1 : Matrix (Fin d) (Fin d) ℝ) +
      ((3 * χ - 1) / (2 * ‖v‖ ^ 2)) • Matrix.of fun i j ↦ v i * v j

theorem eddingtonTensor_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    eddingtonTensor v =
      if v = 0 then
        ((1 / 3 : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)
      else
        let χ := eddingtonFactor ‖v‖
        ((1 - χ) / 2) • (1 : Matrix (Fin d) (Fin d) ℝ) +
          ((3 * χ - 1) / (2 * ‖v‖ ^ 2)) • Matrix.of fun i j ↦ v i * v j := by rfl

/-- Symmetry of the Eddington tensor `\mathbf{D}(\mathbf{v})ᵀ = \mathbf{D}(\mathbf{v})`. -/
theorem eddingtonTensor_transpose {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (eddingtonTensor v)ᵀ = eddingtonTensor v := by
  rw [eddingtonTensor_def]
  split_ifs with hv
  · simp [Matrix.transpose_smul]
  · ext i j
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, eq_comm, mul_comm]

/-- Reconstructed second angular moment `\boldsymbol{ψ}^{(2)}(u) = \mathbf{D}(\mathbf{v}) ψ^{(0)}`
with reduced velocity `\mathbf{v} = \boldsymbol{ψ}^{(1)} / ψ^{(0)}` (`0` when `ψ^{(0)} = 0`). -/
def m1SecondMoment {d : ℕ} (u : M1State d) : Matrix (Fin d) (Fin d) ℝ :=
  if u.1 = 0 then 0 else u.1 • eddingtonTensor ((1 / u.1) • u.2)

theorem m1SecondMoment_def {d : ℕ} (u : M1State d) :
    m1SecondMoment u =
      if u.1 = 0 then 0 else u.1 • eddingtonTensor ((1 / u.1) • u.2) := by rfl

/-- Directional $M_1$ flux contraction `\mathbf{f}(u) \cdot \mathbf{c} =
(\boldsymbol{ψ}^{(1)} \cdot \mathbf{c}, \boldsymbol{ψ}^{(2)}(u) \mathbf{c}) ∈ M1State d`. -/
def m1FluxVec {d : ℕ} (u : M1State d) (c : EuclideanSpace ℝ (Fin d)) : M1State d :=
  (⟪u.2, c⟫_ℝ, WithLp.toLp 2 fun i ↦ ∑ j : Fin d, m1SecondMoment u i j * c j)

theorem m1FluxVec_def {d : ℕ} (u : M1State d) (c : EuclideanSpace ℝ (Fin d)) :
    m1FluxVec u c =
      (⟪u.2, c⟫_ℝ, WithLp.toLp 2 fun i ↦ ∑ j : Fin d, m1SecondMoment u i j * c j) := by rfl

/-- Zero flux property `\mathbf{f}(u) \cdot 0 = 0`. -/
@[simp, grind =]
theorem m1FluxVec_zero_right {d : ℕ} (u : M1State d) : m1FluxVec u 0 = 0 := by
  ext <;> simp [m1FluxVec_def]

/-- Positive homogeneity `\mathbf{f}(λ u) \cdot \mathbf{c} = λ (\mathbf{f}(u) \cdot \mathbf{c})`
for `0 < λ`. -/
theorem m1FluxVec_smul_of_pos {d : ℕ} {lam : ℝ} (hlam : 0 < lam) (u : M1State d)
    (c : EuclideanSpace ℝ (Fin d)) :
    m1FluxVec (lam • u) c = lam • m1FluxVec u c := by
  ext
  · change ⟪lam • u.2, c⟫_ℝ = lam * ⟪u.2, c⟫_ℝ
    rw [inner_smul_left, starRingEnd_apply, star_trivial]
  · next i =>
    change (∑ j : Fin d, m1SecondMoment (lam • u) i j * c j) =
      lam * (∑ j : Fin d, m1SecondMoment u i j * c j)
    by_cases hu0 : u.1 = 0
    · simp [m1SecondMoment_def, hu0]
    · have hlu0 : lam * u.1 ≠ 0 := mul_ne_zero hlam.ne' hu0
      have hv : (1 / (lam * u.1)) • (lam • u.2) = (1 / u.1) • u.2 := by
        rw [smul_smul]; congr 1; field_simp [hlam.ne', hu0]
      simp only [m1SecondMoment_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [ite_eq_right hlu0, ite_eq_right hu0, hv]
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### 3. Hyperbolic Wave-Speed Realizability of the $M_1$ Flux -/

private lemma eddington_directional_identity {d : ℕ} (v n : EuclideanSpace ℝ (Fin d)) :
    let χ := if v = 0 then (1 / 3 : ℝ) else eddingtonFactor ‖v‖
    (WithLp.toLp 2 fun i ↦ ∑ j : Fin d, eddingtonTensor v i j * n j) =
      ((1 - χ) / 2) • n + ((3 * χ - 1) / 2) • (⟪v, n⟫_ℝ / (if v = 0 then 1 else ‖v‖ ^ 2)) • v := by
  intro χ
  by_cases hv : v = 0
  · subst hv
    ext i
    simp only [χ, ↓reduceIte, eddingtonTensor_def, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    have hsum : (∑ j : Fin d, (1 / 3 * if i = j then 1 else 0) * n j) = (1 / 3 : ℝ) * n i := by
      rw [Finset.sum_eq_single i (fun j _ hne ↦ by simp [hne.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp
    rw [hsum]; ring
  · ext i
    simp only [χ, hv, ↓reduceIte, eddingtonTensor_def, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    have h1 : (∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * n j) = n i := by simp
    have h2 : (∑ j : Fin d, v i * (v j * n j)) = v i * ∑ j : Fin d, n j * v j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [add_mul, mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
    ring

private lemma eddington_norm_sq_bound {d : ℕ} {v n : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ < 1) (hn : ‖n‖ ≤ 1) :
    ‖v + WithLp.toLp 2 (fun i ↦ ∑ j : Fin d, eddingtonTensor v i j * n j)‖ ^ 2 <
      (1 + ⟪v, n⟫_ℝ) ^ 2 := by
  by_cases hv0 : v = 0
  · subst hv0
    have hdir : (WithLp.toLp 2 fun i ↦
        ∑ j : Fin d, eddingtonTensor (0 : EuclideanSpace ℝ (Fin d)) i j * n j) =
        (1 / 3 : ℝ) • n := by
      ext i; simp [eddingtonTensor_def, Matrix.smul_apply, Matrix.one_apply]
    rw [zero_add, hdir, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3),
      inner_zero_left, add_zero, one_pow]
    nlinarith [norm_nonneg n]
  · set χ := eddingtonFactor ‖v‖
    have hdir : (WithLp.toLp 2 fun i ↦ ∑ j : Fin d, eddingtonTensor v i j * n j) =
        ((1 - χ) / 2) • n + ((3 * χ - 1) / 2 * (⟪v, n⟫_ℝ / ‖v‖ ^ 2)) • v := by
      have h0 := eddington_directional_identity v n
      simp only [hv0, ↓reduceIte] at h0
      rw [h0, smul_smul]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
    set c : ℝ := ⟪v, n⟫_ℝ / ‖v‖ ^ 2
    set w : EuclideanSpace ℝ (Fin d) := n - c • v
    have hw_orth : ⟪v, w⟫_ℝ = 0 := by
      simp only [w, c, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hv_sq_pos.ne']; ring
    have hw_orth' : ⟪w, v⟫_ℝ = 0 := by rwa [real_inner_comm]
    have hn_decomp : n = w + c • v := by simp [w]
    have hn_sq : ‖n‖ ^ 2 = ‖w‖ ^ 2 + c ^ 2 * ‖v‖ ^ 2 := by
      rw [hn_decomp, norm_add_sq_real, inner_smul_right, hw_orth', norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hw_sq_le : ‖w‖ ^ 2 ≤ 1 - c ^ 2 * ‖v‖ ^ 2 := by nlinarith [norm_nonneg n]
    have hdecomp : v + WithLp.toLp 2 (fun i ↦ ∑ j : Fin d, eddingtonTensor v i j * n j) =
        (1 + ((3 * χ - 1) / 2 + (1 - χ) / 2) * c) • v + ((1 - χ) / 2) • w := by
      rw [hdir, hn_decomp]; module
    have hcoeff_v : 1 + ((3 * χ - 1) / 2 + (1 - χ) / 2) * c = 1 + χ * c := by ring
    rw [hdecomp, hcoeff_v, norm_add_sq_real, inner_smul_left, inner_smul_right, hw_orth]
    simp only [starRingEnd_apply, star_trivial, mul_zero, add_zero, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    have h4 : 1 < 4 - 3 * ‖v‖ ^ 2 := by nlinarith
    set s : ℝ := Real.sqrt (4 - 3 * ‖v‖ ^ 2)
    have hs_sq : s ^ 2 = 4 - 3 * ‖v‖ ^ 2 := Real.sq_sqrt (by linarith)
    have hs_gt1 : 1 < s := by nlinarith [Real.sqrt_nonneg (4 - 3 * ‖v‖ ^ 2)]
    have hs_lt2 : s < 2 := by nlinarith [Real.sqrt_nonneg (4 - 3 * ‖v‖ ^ 2)]
    have hχ_eq : χ = (5 - 2 * s) / 3 := eddingtonFactor_eq_sub_sqrt (by linarith)
    have h1χ_sq : 0 ≤ ((1 - χ) / 2) ^ 2 := sq_nonneg _
    have hstep1 :
        (1 + χ * c) ^ 2 * ‖v‖ ^ 2 + ((1 - χ) / 2) ^ 2 * ‖w‖ ^ 2 ≤
          (1 + χ * c) ^ 2 * ‖v‖ ^ 2 + ((1 - χ) / 2) ^ 2 * (1 - c ^ 2 * ‖v‖ ^ 2) := by
      nlinarith
    have hinner_eq : ⟪v, n⟫_ℝ = c * ‖v‖ ^ 2 := by
      simp only [c]; field_simp [hv_sq_pos.ne']
    rw [hinner_eq]
    have hc_bound : |c * ‖v‖| ≤ 1 := by
      have habs := abs_real_inner_le_norm v n
      rw [hinner_eq, abs_mul, abs_of_pos hv_sq_pos] at habs
      have hmul : |c| * ‖v‖ * ‖v‖ ≤ 1 * ‖v‖ := by
        calc |c| * ‖v‖ * ‖v‖ = |c| * ‖v‖ ^ 2 := by ring
          _ ≤ ‖v‖ * ‖n‖ := habs
          _ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left hn hv_pos.le
          _ = 1 * ‖v‖ := by ring
      rw [abs_mul, abs_of_pos hv_pos]
      exact le_of_mul_le_mul_right hmul hv_pos
    have hdiff_id :
        (1 + c * ‖v‖ ^ 2) ^ 2 -
          ((1 + χ * c) ^ 2 * ‖v‖ ^ 2 + ((1 - χ) / 2) ^ 2 * (1 - c ^ 2 * ‖v‖ ^ 2)) =
        (2 * (s - 1) / (9 * (s + 2))) * (3 * (c * ‖v‖) * ‖v‖ + (s + 2)) ^ 2 := by
      rw [hχ_eq]
      have hv_eq : ‖v‖ ^ 2 = (4 - s ^ 2) / 3 := by linarith
      have hs2_ne : s + 2 ≠ 0 := by linarith
      have hpoly :
          ((1 + c * ((4 - s ^ 2) / 3)) ^ 2 -
            ((1 + ((5 - 2 * s) / 3) * c) ^ 2 * ((4 - s ^ 2) / 3) +
              ((1 - (5 - 2 * s) / 3) / 2) ^ 2 * (1 - c ^ 2 * ((4 - s ^ 2) / 3)))) *
            (9 * (s + 2)) =
          2 * (s - 1) * (3 * c * ((4 - s ^ 2) / 3) + (s + 2)) ^ 2 := by
        ring
      calc (1 + c * ‖v‖ ^ 2) ^ 2 -
            ((1 + (5 - 2 * s) / 3 * c) ^ 2 * ‖v‖ ^ 2 +
              ((1 - (5 - 2 * s) / 3) / 2) ^ 2 * (1 - c ^ 2 * ‖v‖ ^ 2))
          = (1 + c * ((4 - s ^ 2) / 3)) ^ 2 -
              ((1 + ((5 - 2 * s) / 3) * c) ^ 2 * ((4 - s ^ 2) / 3) +
                ((1 - (5 - 2 * s) / 3) / 2) ^ 2 * (1 - c ^ 2 * ((4 - s ^ 2) / 3))) := by
              rw [hv_eq]
        _ = (2 * (s - 1) * (3 * c * ((4 - s ^ 2) / 3) + (s + 2)) ^ 2) / (9 * (s + 2)) := by
              rw [eq_div_iff (by positivity)]
              exact hpoly
        _ = (2 * (s - 1) / (9 * (s + 2))) * (3 * (c * ‖v‖) * ‖v‖ + (s + 2)) ^ 2 := by
              rw [← hv_eq]; ring
    have hfactor_ne : 3 * (c * ‖v‖) * ‖v‖ + (s + 2) > 0 := by
      have hcv_ge : -1 ≤ c * ‖v‖ := (abs_le.mp hc_bound).1
      nlinarith
    have hdiff_pos :
        0 < (2 * (s - 1) / (9 * (s + 2))) * (3 * (c * ‖v‖) * ‖v‖ + (s + 2)) ^ 2 :=
      mul_pos (div_pos (by linarith) (by linarith)) (sq_pos_of_pos hfactor_ne)
    linarith

/-- Hyperbolic wave-speed realizability of the $M_1$ flux: for every realizable state
`u ∈ \mathcal{R}_1` and every direction vector `n` with `‖n‖ ≤ 1`, the forward characteristic
perturbation `u + \mathbf{f}(u) \cdot n` remains in `\mathcal{R}_1`. -/
theorem m1State_add_flux_mem_realizable {d : ℕ} {u : M1State d} (hu : IsRealizable u)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ ≤ 1) :
    IsRealizable (u + m1FluxVec u n) := by
  rcases hu with ⟨hu0, hu1⟩
  let v : EuclideanSpace ℝ (Fin d) := (1 / u.1) • u.2
  have hv_norm : ‖v‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_pos.mpr hu0).le, one_div_mul_eq_div, div_lt_one hu0]
    exact hu1
  have hfst_pos : 0 < (u + m1FluxVec u n).1 := by
    simp only [Prod.fst_add, m1FluxVec_def]
    have habs : |⟪u.2, n⟫_ℝ| ≤ ‖u.2‖ * ‖n‖ := abs_real_inner_le_norm u.2 n
    have hle : |⟪u.2, n⟫_ℝ| ≤ ‖u.2‖ := habs.trans (mul_le_of_le_one_right (norm_nonneg _) hn)
    linarith [(abs_le.mp hle).1]
  rw [isRealizable_iff_sq]
  refine ⟨hfst_pos, ?_⟩
  have h1 : (u + m1FluxVec u n).1 = u.1 * (1 + ⟪v, n⟫_ℝ) := by
    simp only [Prod.fst_add, m1FluxVec_def, v, inner_smul_left, starRingEnd_apply, star_trivial]
    field_simp [hu0.ne']
  have h2 : (u + m1FluxVec u n).2 =
      u.1 • (v + WithLp.toLp 2 fun i ↦ ∑ j : Fin d, eddingtonTensor v i j * n j) := by
    ext i
    simp only [Prod.snd_add, m1FluxVec_def, m1SecondMoment_def, hu0.ne', ↓reduceIte, PiLp.add_apply,
      PiLp.smul_apply, v, Matrix.smul_apply, smul_eq_mul]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    field_simp [hu0.ne']
  rw [h1, h2, norm_smul, Real.norm_of_nonneg hu0.le, mul_pow, mul_pow]
  exact mul_lt_mul_of_pos_left (eddington_norm_sq_bound hv_norm hn) (sq_pos_of_pos hu0)

/-- Backward characteristic perturbation `u - \mathbf{f}(u) \cdot n` remains in `\mathcal{R}_1`
for every `u ∈ \mathcal{R}_1` and `‖n‖ ≤ 1`. -/
theorem m1State_sub_flux_mem_realizable {d : ℕ} {u : M1State d} (hu : IsRealizable u)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ ≤ 1) :
    IsRealizable (u - m1FluxVec u n) := by
  have hneg : ‖-n‖ ≤ 1 := by simpa using hn
  have h := m1State_add_flux_mem_realizable hu hneg
  have heq : u - m1FluxVec u n = u + m1FluxVec u (-n) := by
    ext
    · simp [m1FluxVec_def, sub_eq_add_neg]
    · simp [m1FluxVec_def, sub_eq_add_neg]
  rwa [heq]

/-- Scaled forward characteristic perturbation
`u + (1 / d_{ij}) (\mathbf{f}(u) \cdot \mathbf{c})` remains in `\mathcal{R}_1` whenever
`u ∈ \mathcal{R}_1`, `0 < d_{ij}`, and `‖\mathbf{c}‖ ≤ d_{ij}`. -/
theorem m1State_add_scaled_flux_mem_realizable {d : ℕ} {u : M1State d} (hu : IsRealizable u)
    {d_ij : ℝ} (hd : 0 < d_ij) {c : EuclideanSpace ℝ (Fin d)} (hc : ‖c‖ ≤ d_ij) :
    IsRealizable (u + (1 / d_ij) • m1FluxVec u c) := by
  let n : EuclideanSpace ℝ (Fin d) := (1 / d_ij) • c
  have hn : ‖n‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_pos.mpr hd).le, one_div_mul_eq_div, div_le_one hd]
    exact hc
  have heq : (1 / d_ij) • m1FluxVec u c = m1FluxVec u n := by
    ext
    · simp [m1FluxVec_def, n, inner_smul_right]
    · simp [m1FluxVec_def, n, Finset.mul_sum, mul_left_comm]
  rw [heq]
  exact m1State_add_flux_mem_realizable hu hn

/-- Scaled backward characteristic perturbation
`u - (1 / d_{ij}) (\mathbf{f}(u) \cdot \mathbf{c})` remains in `\mathcal{R}_1` whenever
`u ∈ \mathcal{R}_1`, `0 < d_{ij}`, and `‖\mathbf{c}‖ ≤ d_{ij}`. -/
theorem m1State_sub_scaled_flux_mem_realizable {d : ℕ} {u : M1State d} (hu : IsRealizable u)
    {d_ij : ℝ} (hd : 0 < d_ij) {c : EuclideanSpace ℝ (Fin d)} (hc : ‖c‖ ≤ d_ij) :
    IsRealizable (u - (1 / d_ij) • m1FluxVec u c) := by
  have hcneg : ‖-c‖ ≤ d_ij := by simpa using hc
  have h := m1State_add_scaled_flux_mem_realizable hu hd hcneg
  have heq : u - (1 / d_ij) • m1FluxVec u c = u + (1 / d_ij) • m1FluxVec u (-c) := by
    ext
    · simp [m1FluxVec_def, sub_eq_add_neg]
    · simp [m1FluxVec_def, sub_eq_add_neg]
  rwa [heq]

/-! ### 4. Double-Beam Moment Merging Phenomenon (Section 4.3) -/

/-- Double-beam moment merging theorem: the superposition of two orthogonal beams of equal
intensity `ψ_0 > 0` propagating along orthonormal directions `e_1, e_2` (`‖e_1‖ = ‖e_2‖ = 1`,
`⟪e_1, e_2⟫ = 0`) has zeroth and first moments `(2 ψ_0, ψ_0 (e_1 + e_2))` identical to a single
realizable state propagating in the diagonal direction `(1 / √2) (e_1 + e_2)` with effective
speed `1 / √2 < 1`. -/
theorem doubleBeam_moment_merging {d : ℕ} {ψ₀ : ℝ} (hψ : 0 < ψ₀)
    {e₁ e₂ : EuclideanSpace ℝ (Fin d)} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫_ℝ = 0) :
    let u₁ : M1State d := (ψ₀, ψ₀ • e₁)
    let u₂ : M1State d := (ψ₀, ψ₀ • e₂)
    let eDiag : EuclideanSpace ℝ (Fin d) := (1 / Real.sqrt 2) • (e₁ + e₂)
    ‖eDiag‖ = 1 ∧
      u₁ + u₂ = (2 * ψ₀, (2 * ψ₀) • ((1 / Real.sqrt 2) • eDiag)) ∧
      IsRealizable (u₁ + u₂) := by
  intro u₁ u₂ eDiag
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hnorm_sum : ‖e₁ + e₂‖ = Real.sqrt 2 := by
    have hsq : ‖e₁ + e₂‖ ^ 2 = 2 := by
      rw [norm_add_sq_real, he₁, he₂, horth]
      norm_num
    nlinarith [norm_nonneg (e₁ + e₂), Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have heDiag_norm : ‖eDiag‖ = 1 := by
    dsimp [eDiag]
    rw [norm_smul, Real.norm_of_nonneg (one_div_pos.mpr hsqrt2_pos).le, hnorm_sum,
      one_div_mul_cancel hsqrt2_pos.ne']
  have hmerge : u₁ + u₂ = (2 * ψ₀, (2 * ψ₀) • ((1 / Real.sqrt 2) • eDiag)) := by
    ext
    · dsimp [u₁, u₂]; ring
    · next i =>
      dsimp [u₁, u₂, eDiag]
      field_simp [hsqrt2_pos.ne']
      rw [Real.sq_sqrt (by norm_num)]
  refine ⟨heDiag_norm, hmerge, ?_⟩
  rw [hmerge, isRealizable_iff]
  refine ⟨by linarith, ?_⟩
  change ‖(2 * ψ₀) • ((1 / Real.sqrt 2) • eDiag)‖ < 2 * ψ₀
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg (one_div_pos.mpr hsqrt2_pos).le, heDiag_norm, mul_one]
  have h1lt : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hdiv_lt : 1 / Real.sqrt 2 < 1 := (div_lt_one hsqrt2_pos).mpr h1lt
  nlinarith

end Papers.arxiv_2603_10632
