module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoming Li, Shangyu Zhang, Junwei Pan,
   Wentao Ning, Jin Chen, Gengsheng Xue, Chao Zhou, Shudong Huang, Haijie Gu, Menglin Yang,
   "Expand More, Shrink Less: Shaping Effective-Rank Dynamics for Dense Scaling in
   Recommendation", arXiv:2605.23191 (v1), https://arxiv.org/abs/2605.23191, DOI:
   https://doi.org/10.1145/3770855.3818049. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23191.Defs

import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import PaperLib.Probability.Concentration.HansonWright.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Refutation of Unconditional GLU Effective-Rank Recovery (`arXiv:2605.23191v1`)

This module formalizes deterministic structural bounds and complete counterexamples refuting
Theorem `thm:geglu_recovery` (`sections/method.tex:76-98`, `sections/appendix.tex:416-580`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), all inside
`Papers.arxiv_2605_23191`.

## Main results

* **Deterministic rank barriers**: `rank_glu_branch_le_min` and `rank_distinct_rows_le` show
  the Hadamard gate `(X * A).map φ ⊙ (X * C)` has rank at most `min T m` and any `X` with at
  most `k` distinct rows forces both the gate and `gluFFN φ X A C B Wr` to have rank at most `k`.
* **Counterexample 1 (`repeatedEyeMatrix`, `effectiveRank_repeatedEyeMatrix`,
  `geglu_repeated_rows_det_refutation`, `geglu_repeated_rows_prob_refutation`)**: for any
  `q ≥ 1`, `k ≥ 2`, `k < D`, and width `m`, `repeatedEyeMatrix q k D hkD` has `effectiveRank = k`
  and only `k` distinct rows, refuting both Parts 1 and 2 of `thm:geglu_recovery`.
* **Counterexample 2 (`geglu_width_threshold_refutation`)**: for any `C > 0`, choosing `k ≥ 2`,
  `D = k ^ 2`, and `m = Nat.ceil (C * k * Real.log D)` satisfies `m ≥ C * k * Real.log D` and
  `k / D ≤ 1 / 2`, yet `m < min D (k * (k + 1) / 2)`, refuting Part 1.
* **Counterexample 3 (`geglu_scale_invariance_refutation`)**: for
  `X₀ = Matrix.diagonal ![4, 1, 1, 1]` (`effectiveRank X₀ = 19 / 16`, `erank / 4 ≤ 1 / 2`) with
  `φ = Real.gelu` and `Wr = 1`, for any `m` and `δ > 0` there is `ε > 0` keeping
  `effectiveRank (gluFFN ...)` below `effectiveRank (ε • X₀) + δ` uniformly in `ω`.
* **Positive non-vacuity witness (`geglu_erank_increase_witness`)**: concrete order-`1` witness
  on `Fin 2 × Fin 4` where `effectiveRank X = 1 < effectiveRank (gluFFN Real.gelu X A C B 1)`.
-/

public section

namespace Papers.arxiv_2605_23191

open scoped Matrix Matrix.Norms.Frobenius NNReal ENNReal

private theorem frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

private theorem prob_empty_lt_one_sub_exp {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {S : Set Ω} (hS : S = ∅) {c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    μ.real S = 0 ∧ μ.real S < 1 - Real.exp (-c * k) := by
  have hreal0 : μ.real S = 0 := by rw [hS, MeasureTheory.measureReal_empty]
  have hexp : Real.exp (-c * k) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  exact ⟨hreal0, by linarith⟩

/-! ### 1. Deterministic Structural Upper Bounds on `gluFFN` Rank -/

section DeterministicRankBounds

private theorem rank_le_rows_min_cols {T m : ℕ} (M : Matrix (Fin T) (Fin m) ℝ) :
    M.rank ≤ min T m :=
  le_min ((Matrix.rank_le_iff_exists_eq_mul M T).mpr ⟨1, M, (Matrix.one_mul M).symm⟩)
    ((Matrix.rank_le_iff_exists_eq_mul M m).mpr ⟨M, 1, (Matrix.mul_one M).symm⟩)

/-- For any input `X`, activation `φ`, and lift matrices `A, C`, the GLU Hadamard gate matrix
`(X * A).map φ ⊙ (X * C)` has algebraic rank at most `min T m`. -/
theorem rank_glu_branch_le_min {T D m : ℕ} (φ : ℝ → ℝ) (X : Matrix (Fin T) (Fin D) ℝ)
    (A C : Matrix (Fin D) (Fin m) ℝ) :
    ((X * A).map φ ⊙ (X * C)).rank ≤ min T m :=
  rank_le_rows_min_cols ((X * A).map φ ⊙ (X * C))

/-- If every row of `X : Matrix (Fin T) (Fin D) ℝ` belongs to a `k`-element dictionary `f`, then
both the GLU Hadamard gate matrix `(X * A).map φ ⊙ (X * C)` and `gluFFN φ X A C B Wr` have
algebraic rank at most `k`, for arbitrary `φ, A, C, B, Wr`. -/
theorem rank_distinct_rows_le {T D m k : ℕ} (φ : ℝ → ℝ) (X : Matrix (Fin T) (Fin D) ℝ)
    (f : Fin k → Fin D → ℝ) (idx : Fin T → Fin k) (hrows : ∀ t, X t = f (idx t))
    (A C : Matrix (Fin D) (Fin m) ℝ) (B : Matrix (Fin m) (Fin D) ℝ)
    (Wr : Matrix (Fin D) (Fin D) ℝ) :
    ((X * A).map φ ⊙ (X * C)).rank ≤ k ∧ (gluFFN φ X A C B Wr).rank ≤ k := by
  let P : Matrix (Fin T) (Fin k) ℝ := Matrix.of fun t i ↦ if idx t = i then 1 else 0
  let M : Matrix (Fin k) (Fin m) ℝ :=
    Matrix.of fun i j ↦ φ (∑ r : Fin D, f i r * A r j) * (∑ r : Fin D, f i r * C r j)
  let G : Matrix (Fin k) (Fin D) ℝ :=
    Matrix.of fun i d ↦ (∑ j : Fin m, M i j * B j d) + ∑ r : Fin D, f i r * Wr r d
  have hrow : ∀ t r, X t r = f (idx t) r := fun t r ↦ congrFun (hrows t) r
  have hbranch : (X * A).map φ ⊙ (X * C) = P * M := by
    ext t j
    simp only [Matrix.hadamard_apply, Matrix.map_apply, Matrix.mul_apply, P, M, Matrix.of_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hrow t]
  have hglu : gluFFN φ X A C B Wr = P * G := by
    ext t d
    simp only [gluFFN_apply, Matrix.mul_apply, P, G, M, Matrix.of_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hrow t]
  refine ⟨?_, ?_⟩
  · rw [Matrix.rank_le_iff_exists_eq_mul]; exact ⟨P, M, hbranch⟩
  · rw [Matrix.rank_le_iff_exists_eq_mul]; exact ⟨P, G, hglu⟩

/-- Corollary of `rank_distinct_rows_le`: if `X` has at most `k` distinct rows, then
`effectiveRank (gluFFN φ X A C B Wr) ≤ k` for arbitrary `φ, A, C, B, Wr`. -/
theorem effectiveRank_gluFFN_distinct_rows_le {T D m k : ℕ} (φ : ℝ → ℝ)
    (X : Matrix (Fin T) (Fin D) ℝ) (f : Fin k → Fin D → ℝ) (idx : Fin T → Fin k)
    (hrows : ∀ t, X t = f (idx t)) (A C : Matrix (Fin D) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin D) ℝ) (Wr : Matrix (Fin D) (Fin D) ℝ) :
    effectiveRank (gluFFN φ X A C B Wr) ≤ (k : ℝ) := by
  rw [effectiveRank_eq_stableRank]
  exact (Matrix.stableRank_le_rank _).trans
    (by exact_mod_cast (rank_distinct_rows_le φ X f idx hrows A C B Wr).2)

end DeterministicRankBounds

/-! ### 2. Shared Joint Product Rademacher Probability Space -/

section RademacherMatrixSpace

private abbrev RadIdx (D m : ℕ) : Type :=
  (Fin D × Fin m) ⊕ (Fin D × Fin m) ⊕ (Fin m × Fin D)

private abbrev RadSample (D m : ℕ) : Type := RadIdx D m → ℝ

private noncomputable def radProductMeasure (D m : ℕ) : MeasureTheory.Measure (RadSample D m) :=
  MeasureTheory.Measure.pi (fun _ : RadIdx D m ↦ TauCeti.Probability.rademacherMeasure)

private instance instIsProbabilityMeasureRadProductMeasure (D m : ℕ) :
    MeasureTheory.IsProbabilityMeasure (radProductMeasure D m) := by
  dsimp [radProductMeasure]; infer_instance

private noncomputable def radEntry (D : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 / Real.sqrt D else -(1 / Real.sqrt D)

private theorem measurable_radEntry (D : ℕ) : Measurable (radEntry D) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

private theorem abs_radEntry (D : ℕ) (x : ℝ) : |radEntry D x| = 1 / Real.sqrt D := by
  by_cases hx : 0 ≤ x <;> simp [radEntry, hx]

private theorem radEntry_mem_Icc (D : ℕ) (x : ℝ) :
    radEntry D x ∈ Set.Icc (-(1 / Real.sqrt D)) (1 / Real.sqrt D) :=
  abs_le.mp (le_of_eq (abs_radEntry D x))

private theorem integral_radEntry (D : ℕ) :
    ∫ x, radEntry D x ∂TauCeti.Probability.rademacherMeasure = 0 := by
  rw [TauCeti.Probability.integral_rademacherMeasure]
  norm_num [radEntry]

private theorem integral_radEntry_sq (D : ℕ) :
    ∫ x, radEntry D x ^ 2 ∂TauCeti.Probability.rademacherMeasure = 1 / (D : ℝ) := by
  rw [TauCeti.Probability.integral_rademacherMeasure]
  norm_num [radEntry]; ring

private theorem hasSubgaussianMGF_radEntry (D : ℕ) :
    ProbabilityTheory.HasSubgaussianMGF (radEntry D) (1 / (D : ℝ≥0))
      TauCeti.Probability.rademacherMeasure := by
  have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_radEntry D).aemeasurable (Filter.Eventually.of_forall (radEntry_mem_Icc D))
    (integral_radEntry D)
  have hparam : (‖(1 / Real.sqrt D) - (-(1 / Real.sqrt D))‖₊ / 2) ^ 2 = (1 / (D : ℝ≥0)) := by
    ext
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs,
      NNReal.coe_one, NNReal.coe_natCast]
    rw [show (1 / Real.sqrt D) - (-(1 / Real.sqrt D)) = 2 * (1 / Real.sqrt D) by ring,
      abs_of_nonneg (by positivity), mul_div_cancel_left₀ _ (by norm_num), div_pow, one_pow,
      Real.sq_sqrt (Nat.cast_nonneg D)]
  simpa only [hparam] using hsg

private noncomputable def radA (D m : ℕ) (ω : RadSample D m) : Matrix (Fin D) (Fin m) ℝ :=
  Matrix.of fun i j ↦ radEntry D (ω (Sum.inl (i, j)))

private noncomputable def radC (D m : ℕ) (ω : RadSample D m) : Matrix (Fin D) (Fin m) ℝ :=
  Matrix.of fun i j ↦ radEntry D (ω (Sum.inr (Sum.inl (i, j))))

private noncomputable def radB (D m : ℕ) (ω : RadSample D m) : Matrix (Fin m) (Fin D) ℝ :=
  Matrix.of fun i j ↦ radEntry D (ω (Sum.inr (Sum.inr (i, j))))

private theorem identDistrib_radCoord {D m : ℕ} (idx : RadIdx D m) :
    ProbabilityTheory.IdentDistrib (fun ω ↦ radEntry D (ω idx)) (radEntry D)
      (radProductMeasure D m) TauCeti.Probability.rademacherMeasure := by
  have hmp := MeasureTheory.measurePreserving_eval
    (fun _ : RadIdx D m ↦ TauCeti.Probability.rademacherMeasure) idx
  exact (⟨(measurable_pi_apply idx).aemeasurable, measurable_id.aemeasurable, by
    rw [radProductMeasure, hmp.map_eq, MeasureTheory.Measure.map_id]⟩ :
    ProbabilityTheory.IdentDistrib (Function.eval idx) id (radProductMeasure D m)
      TauCeti.Probability.rademacherMeasure).comp (measurable_radEntry D)

private theorem rad_iIndepFun_base (D m : ℕ) :
    ProbabilityTheory.iIndepFun (fun idx : RadIdx D m ↦ fun ω ↦ radEntry D (ω idx))
      (radProductMeasure D m) := by
  simpa [radProductMeasure] using ProbabilityTheory.iIndepFun_pi
    (μ := fun _ : RadIdx D m ↦ TauCeti.Probability.rademacherMeasure)
    (X := fun _ x ↦ radEntry D x) (fun _ ↦ (measurable_radEntry D).aemeasurable)

private theorem rad_joint_iIndepFun (D m : ℕ) :
    ProbabilityTheory.iIndepFun
      (Sum.elim (fun (p : Fin D × Fin m) ω ↦ radA D m ω p.1 p.2)
        (Sum.elim (fun (p : Fin D × Fin m) ω ↦ radC D m ω p.1 p.2)
          (fun (p : Fin m × Fin D) ω ↦ radB D m ω p.1 p.2)))
      (radProductMeasure D m) := by
  convert rad_iIndepFun_base D m using 1
  ext idx ω; rcases idx with p | (p | p) <;> rfl

private theorem radMatrix_isIID {D m p q : ℕ}
    (inj : Fin p × Fin q → RadIdx D m) (hinj : Function.Injective inj) :
    IsIIDMeanZeroVarSubgaussianMatrix (radProductMeasure D m)
      (fun ω ↦ Matrix.of fun i j ↦ radEntry D (ω (inj (i, j))))
      (1 / (D : ℝ≥0)) (1 / (D : ℝ≥0)) := by
  rw [isIIDMeanZeroVarSubgaussianMatrix_iff]
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Matrix.of_apply] using (rad_iIndepFun_base D m).precomp hinj
  · intro i₁ j₁ i₂ j₂
    simpa [Matrix.of_apply] using
      (identDistrib_radCoord (inj (i₁, j₁))).trans (identDistrib_radCoord (inj (i₂, j₂))).symm
  · intro i j
    simpa [Matrix.of_apply] using
      ((identDistrib_radCoord (inj (i, j))).integral_eq).trans (integral_radEntry D)
  · intro i j
    have hsq := (identDistrib_radCoord (inj (i, j))).pow (n := 2) |>.integral_eq
    simpa [Matrix.of_apply] using hsq.trans (integral_radEntry_sq D)
  · intro i j
    simpa [Matrix.of_apply] using
      (hasSubgaussianMGF_radEntry D).congr_identDistrib (identDistrib_radCoord (inj (i, j))).symm

end RademacherMatrixSpace

/-! ### 3. Counterexample 1 — Repeated-Rows Refutation of Parts 1 & 2 -/

section RepeatedRowsRefutation

/-- `repeatedEyeMatrix q k D hkD` stacks `q` copies of the first `k` standard basis row vectors in
`ℝ ^ D`, giving a `((q * k) × D)` matrix with `effectiveRank = k` and only `k` distinct rows. -/
@[nolint defsWithUnderscore]
def repeatedEyeMatrix (q k D : ℕ) (hkD : k ≤ D) : Matrix (Fin (q * k)) (Fin D) ℝ :=
  Matrix.of fun t d ↦
    if (⟨(t : ℕ) % k, (Nat.mod_lt _ (Nat.pos_of_mul_pos_left t.pos)).trans_le hkD⟩ : Fin D) = d
    then 1 else 0

/-- Definitional expansion of `repeatedEyeMatrix`. -/
theorem repeatedEyeMatrix_def (q k D : ℕ) (hkD : k ≤ D) :
    repeatedEyeMatrix q k D hkD =
      Matrix.of fun (t : Fin (q * k)) (d : Fin D) ↦
        if (t : ℕ) % k = (d : ℕ) then 1 else 0 := by
  ext t d; simp [repeatedEyeMatrix, Fin.ext_iff]

/-- Entrywise evaluation of `repeatedEyeMatrix`. -/
@[simp, grind =]
theorem repeatedEyeMatrix_apply (q k D : ℕ) (hkD : k ≤ D) (t : Fin (q * k)) (d : Fin D) :
    repeatedEyeMatrix q k D hkD t d = if (t : ℕ) % k = (d : ℕ) then 1 else 0 := by
  rw [repeatedEyeMatrix_def]; rfl

private def qkEquiv (q k : ℕ) (hk : 0 < k) : Fin q × Fin k ≃ Fin (q * k) where
  toFun p := ⟨(p.1 : ℕ) * k + (p.2 : ℕ), by
    calc (p.1 : ℕ) * k + (p.2 : ℕ)
        < (p.1 : ℕ) * k + k := Nat.add_lt_add_left p.2.isLt _
      _ = ((p.1 : ℕ) + 1) * k := by ring
      _ ≤ q * k := Nat.mul_le_mul_right k p.1.isLt⟩
  invFun t :=
    (⟨(t : ℕ) / k, Nat.div_lt_of_lt_mul (Nat.mul_comm q k ▸ t.isLt)⟩,
      ⟨(t : ℕ) % k, Nat.mod_lt _ hk⟩)
  left_inv p := by
    ext
    · dsimp; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt p.2.isLt, zero_add]
    · dsimp; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
  right_inv t := by ext; simp [Nat.div_add_mod']

private theorem qkEquiv_apply_mod (q k : ℕ) (hk : 0 < k) (p : Fin q × Fin k) :
    ((qkEquiv q k hk p : Fin (q * k)) : ℕ) % k = (p.2 : ℕ) := by
  change ((p.1 : ℕ) * k + (p.2 : ℕ)) % k = (p.2 : ℕ)
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]

private theorem repeatedEyeMatrix_mulVec (q k D : ℕ) (hk : 0 < k) (hkD : k ≤ D)
    (t : Fin (q * k)) (x : Fin D → ℝ) :
    (repeatedEyeMatrix q k D hkD *ᵥ x) t =
      x ⟨(t : ℕ) % k, (Nat.mod_lt _ hk).trans_le hkD⟩ := by
  rw [Matrix.mulVec, dotProduct,
    Finset.sum_eq_single ⟨(t : ℕ) % k, (Nat.mod_lt _ hk).trans_le hkD⟩]
  · simp
  · intro d _ hd; have hne : (t : ℕ) % k ≠ (d : ℕ) := fun h ↦ hd (Fin.ext h.symm); simp [hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- For `q ≥ 1`, `k ≥ 1`, and `k ≤ D`, `repeatedEyeMatrix q k D hkD` has exact effective rank `k`.
-/
theorem effectiveRank_repeatedEyeMatrix {q k D : ℕ} (hq : 0 < q) (hk : 0 < k) (hkD : k ≤ D) :
    effectiveRank (repeatedEyeMatrix q k D hkD) = (k : ℝ) := by
  let X := repeatedEyeMatrix q k D hkD
  have hfrob : ‖X‖ ^ 2 = (q : ℝ) * (k : ℝ) := by
    rw [frobenius_norm_sq_eq_sum_sq]
    have hrow : ∀ t : Fin (q * k), ∑ d : Fin D, X t d ^ 2 = 1 := fun t ↦ by
      rw [Finset.sum_eq_single ⟨(t : ℕ) % k, (Nat.mod_lt _ hk).trans_le hkD⟩]
      · simp [X]
      · intro d _ hd
        have hne : (t : ℕ) % k ≠ (d : ℕ) := fun h ↦ hd (Fin.ext h.symm); simp [X, hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    simp_rw [hrow]; simp [Nat.cast_mul]
  have hsp_le : Matrix.spectralNorm X ≤ Real.sqrt q := by
    refine (Matrix.spectralNorm_le_iff (Real.sqrt_nonneg q)).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    have hsum_eq : (∑ t : Fin (q * k), ‖(X.toEuclideanLin x).ofLp t‖ ^ 2) =
        (q : ℝ) * ∑ b : Fin k, x.ofLp (Fin.castLE hkD b) ^ 2 := by
      have hterm : ∀ t : Fin (q * k), ‖(X.toEuclideanLin x).ofLp t‖ ^ 2 =
          x.ofLp (Fin.castLE hkD ⟨(t : ℕ) % k, Nat.mod_lt _ hk⟩) ^ 2 := fun t ↦ by
        change ‖(X *ᵥ x.ofLp) t‖ ^ 2 = _
        rw [repeatedEyeMatrix_mulVec q k D hk hkD t x.ofLp, Real.norm_eq_abs, sq_abs]; rfl
      have hmod : ∀ p : Fin q × Fin k,
          (⟨((qkEquiv q k hk p : Fin (q * k)) : ℕ) % k, Nat.mod_lt _ hk⟩ : Fin k) = p.2 :=
        fun p ↦ Fin.ext (qkEquiv_apply_mod q k hk p)
      simp_rw [hterm]
      rw [← Equiv.sum_comp (qkEquiv q k hk), Fintype.sum_prod_type]
      simp_rw [hmod]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_eq]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q)
    change ∑ b : Fin k, x.ofLp (Fin.castLEEmb hkD b) ^ 2 ≤ _
    rw [← Finset.sum_map Finset.univ (Fin.castLEEmb hkD) (fun d ↦ x.ofLp d ^ 2),
      show (∑ d : Fin D, ‖x.ofLp d‖ ^ 2) = ∑ d : Fin D, x.ofLp d ^ 2 by
        simp [Real.norm_eq_abs, sq_abs]]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hsp_ge : Real.sqrt q ≤ Matrix.spectralNorm X := by
    let e0 : EuclideanSpace ℝ (Fin D) :=
      WithLp.toLp 2 (Pi.single (⟨0, hk.trans_le hkD⟩ : Fin D) (1 : ℝ))
    have he0 : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e0, Pi.single_apply]
    have hXe0 : ‖X.toEuclideanLin e0‖ = Real.sqrt q := by
      rw [EuclideanSpace.norm_eq]
      have hterm : ∀ t : Fin (q * k), ‖(X.toEuclideanLin e0).ofLp t‖ ^ 2 =
          if (t : ℕ) % k = 0 then (1 : ℝ) else 0 := fun t ↦ by
        change ‖(X *ᵥ e0.ofLp) t‖ ^ 2 = _
        rw [repeatedEyeMatrix_mulVec q k D hk hkD t e0.ofLp]
        simp [e0, Pi.single_apply, Fin.ext_iff, eq_comm]
      simp_rw [hterm]
      rw [← Equiv.sum_comp (qkEquiv q k hk), Fintype.sum_prod_type]
      simp_rw [qkEquiv_apply_mod]
      have hinner : ∑ b : Fin k, (if (b : ℕ) = 0 then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨0, hk⟩]
        · simp
        · intro b _ hb; have hne : (b : ℕ) ≠ 0 := fun h ↦ hb (Fin.ext h); simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      simp [hinner]
    have hbd := Matrix.norm_toEuclideanLin_le_spectralNorm X e0
    rwa [hXe0, he0, mul_one] at hbd
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [effectiveRank_def, hfrob, le_antisymm hsp_le hsp_ge, Real.sq_sqrt hqpos.le,
    mul_div_cancel_left₀ _ hqpos.ne']

private theorem repeatedEyeMatrix_rows {q k D : ℕ} (hk : 0 < k) (hkD : k ≤ D)
    (t : Fin (q * k)) :
    repeatedEyeMatrix q k D hkD t =
      (fun i : Fin k ↦ fun d : Fin D ↦ if (i : ℕ) = (d : ℕ) then (1 : ℝ) else 0)
        ⟨(t : ℕ) % k, Nat.mod_lt _ hk⟩ := by
  ext d; simp [repeatedEyeMatrix_apply]

private theorem lt_min_self_quad {k D : ℕ} (hk : 2 ≤ k) (hkD : k < D) :
    k < min D (k * (k + 1) / 2) := by
  refine lt_min hkD ?_
  have heven : 2 ∣ k * (k + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self k)
  have h2k : 2 * k < 2 * (k * (k + 1) / 2) := by rw [Nat.mul_div_cancel' heven]; nlinarith
  omega

/-- **Counterexample 1 (Deterministic Repeated-Rows Refutation of `thm:geglu_recovery`)**:
For any `q ≥ 1`, `k ≥ 2`, `k < D`, and arbitrary width `m`, activation `φ`, and weights
`A, C, B, Wr`, `X = repeatedEyeMatrix q k D hkD.le` has `effectiveRank X = k`, yet both the
algebraic lifting rank bound and the effective-rank increase bound fail deterministically. -/
theorem geglu_repeated_rows_det_refutation {q k D m : ℕ} (hq : 0 < q) (hk : 2 ≤ k)
    (hkD : k < D) (φ : ℝ → ℝ) (A C : Matrix (Fin D) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin D) ℝ) (Wr : Matrix (Fin D) (Fin D) ℝ) :
    let X := repeatedEyeMatrix q k D hkD.le
    effectiveRank X = (k : ℝ) ∧
    ((X * A).map φ ⊙ (X * C)).rank ≤ k ∧
    k < min D (k * (k + 1) / 2) ∧
    ((X * A).map φ ⊙ (X * C)).rank < min D (k * (k + 1) / 2) ∧
    (gluFFN φ X A C B Wr).rank ≤ k ∧
    effectiveRank (gluFFN φ X A C B Wr) ≤ (k : ℝ) ∧
    ∀ δ : ℝ, 0 < δ → effectiveRank (gluFFN φ X A C B Wr) < effectiveRank X + δ := by
  intro X
  have hkpos : 0 < k := lt_of_lt_of_le (by norm_num) hk
  let f : Fin k → Fin D → ℝ := fun i d ↦ if (i : ℕ) = (d : ℕ) then 1 else 0
  let idx : Fin (q * k) → Fin k := fun t ↦ ⟨(t : ℕ) % k, Nat.mod_lt _ hkpos⟩
  have hrows : ∀ t, X t = f (idx t) := fun t ↦ repeatedEyeMatrix_rows hkpos hkD.le t
  have hrank := rank_distinct_rows_le φ X f idx hrows A C B Wr
  have hlt := lt_min_self_quad hk hkD
  have herankX := effectiveRank_repeatedEyeMatrix hq hkpos hkD.le
  have herankG := effectiveRank_gluFFN_distinct_rows_le φ X f idx hrows A C B Wr
  exact ⟨herankX, hrank.1, hlt, lt_of_le_of_lt hrank.1 hlt, hrank.2, herankG,
    fun _ hδ ↦ by linarith⟩

/-- **Counterexample 1 (Probabilistic Repeated-Rows Refutation of `thm:geglu_recovery`)**:
On the joint product Rademacher space `(Ω, μ)` with `A, C, B` having jointly independent i.i.d.
mean-zero, variance-`1/D`, sub-Gaussian entries, for any `q ≥ 1`, `k ≥ 2`, `k < D`, width `m`,
activation `φ`, and residual `Wr`, BOTH Part 1 (algebraic lifting) and Part 2 (effective-rank
increase) fail everywhere and hold with probability `0 < 1 - Real.exp (-c * k)` for all `c > 0`
and `δ > 0`. -/
theorem geglu_repeated_rows_prob_refutation (q k D m : ℕ) (hq : 0 < q) (hk : 2 ≤ k)
    (hkD : k < D) (φ : ℝ → ℝ) (Wr : Matrix (Fin D) (Fin D) ℝ) :
    let X := repeatedEyeMatrix q k D hkD.le
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (A C : Ω → Matrix (Fin D) (Fin m) ℝ) (B : Ω → Matrix (Fin m) (Fin D) ℝ),
      MeasureTheory.IsProbabilityMeasure μ ∧
      effectiveRank X = (k : ℝ) ∧
      IsIIDMeanZeroVarSubgaussianMatrix μ A (1 / (D : ℝ≥0)) (1 / (D : ℝ≥0)) ∧
      IsIIDMeanZeroVarSubgaussianMatrix μ C (1 / (D : ℝ≥0)) (1 / (D : ℝ≥0)) ∧
      IsIIDMeanZeroVarSubgaussianMatrix μ B (1 / (D : ℝ≥0)) (1 / (D : ℝ≥0)) ∧
      ProbabilityTheory.iIndepFun
        (Sum.elim (fun (p : Fin D × Fin m) ω ↦ A ω p.1 p.2)
          (Sum.elim (fun (p : Fin D × Fin m) ω ↦ C ω p.1 p.2)
            (fun (p : Fin m × Fin D) ω ↦ B ω p.1 p.2))) μ ∧
      (∀ ω, ((X * A ω).map φ ⊙ (X * C ω)).rank < min D (k * (k + 1) / 2)) ∧
      (∀ δ : ℝ, 0 < δ → ∀ ω,
        effectiveRank (gluFFN φ X (A ω) (C ω) (B ω) Wr) < effectiveRank X + δ) ∧
      (∀ c : ℝ, 0 < c →
        μ.real {ω | min D (k * (k + 1) / 2) ≤ ((X * A ω).map φ ⊙ (X * C ω)).rank} = 0 ∧
        μ.real {ω | min D (k * (k + 1) / 2) ≤ ((X * A ω).map φ ⊙ (X * C ω)).rank} <
          1 - Real.exp (-c * (k : ℝ))) ∧
      (∀ δ : ℝ, 0 < δ → ∀ c : ℝ, 0 < c →
        μ.real {ω | effectiveRank X + δ ≤
          effectiveRank (gluFFN φ X (A ω) (C ω) (B ω) Wr)} = 0 ∧
        μ.real {ω | effectiveRank X + δ ≤
          effectiveRank (gluFFN φ X (A ω) (C ω) (B ω) Wr)} <
          1 - Real.exp (-c * (k : ℝ))) := by
  intro X
  have hkpos : 0 < k := lt_of_lt_of_le (by norm_num) hk
  let μ := radProductMeasure D m
  let A := radA D m
  let C := radC D m
  let B := radB D m
  have hdet := fun ω ↦ geglu_repeated_rows_det_refutation hq hk hkD φ (A ω) (C ω) (B ω) Wr
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  refine ⟨RadSample D m, inferInstance, μ, A, C, B, inferInstance,
    effectiveRank_repeatedEyeMatrix hq hkpos hkD.le,
    radMatrix_isIID Sum.inl Sum.inl_injective,
    radMatrix_isIID (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective),
    radMatrix_isIID (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective),
    rad_joint_iIndepFun D m,
    fun ω ↦ (hdet ω).2.2.2.1, fun δ hδ ω ↦ (hdet ω).2.2.2.2.2.2 δ hδ, ?_, ?_⟩
  · intro c hc
    refine prob_empty_lt_one_sub_exp μ ?_ hc hk_pos
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact (hdet ω).2.2.2.1
  · intro δ hδ c hc
    refine prob_empty_lt_one_sub_exp μ ?_ hc hk_pos
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact (hdet ω).2.2.2.2.2.2 δ hδ

/-- For any `γ > 0`, one can choose `k ≥ 2` and `D > k` with `k / D ≤ γ` for which
`geglu_repeated_rows_prob_refutation` applies directly. -/
theorem exists_repeatedEyeMatrix_le_gamma {γ : ℝ} (hγ0 : 0 < γ) :
    ∃ k D : ℕ, 2 ≤ k ∧ k < D ∧ (k : ℝ) / (D : ℝ) ≤ γ := by
  let q : ℕ := Nat.ceil (1 / γ) + 2
  have hq_ge : 1 / γ ≤ (q : ℝ) := by
    have h1 : 1 / γ ≤ (Nat.ceil (1 / γ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / γ) : ℝ) ≤ (q : ℝ) := by simp [q]
    linarith
  have hq2 : 2 ≤ q := by simp [q]
  refine ⟨2, 2 * q, le_rfl, by nlinarith, ?_⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hqγ : 1 ≤ γ * (q : ℝ) := by linarith [(div_le_iff₀ hγ0).mp hq_ge]
  calc ((2 : ℕ) : ℝ) / ((2 * q : ℕ) : ℝ) = 1 / (q : ℝ) := by push_cast; field_simp
    _ ≤ γ := (div_le_iff₀ hqpos).mpr hqγ

end RepeatedRowsRefutation

/-! ### 4. Counterexample 2 — Width-Threshold Refutation of Part 1 -/

section WidthThresholdRefutation

/-- **Counterexample 2 (Width-Threshold Refutation of Part 1 of `thm:geglu_recovery`)**:
For every constant `C > 0`, choosing `k = t ^ 2` with `t = Nat.ceil (8 * C) + 4`, `D = k ^ 2`, and
`m = Nat.ceil (C * k * Real.log D)` satisfies `k ≥ 2`, `m ≥ C * k * Real.log D`, and
`k / D ≤ 1 / 2`, yet `m < min D (k * (k + 1) / 2)`. Consequently, for ALL `T, X, A, C_mat, φ`,
the Hadamard gate matrix `(X * A).map φ ⊙ (X * C_mat)` has rank at most `m`, strictly below
`min D (k * (k + 1) / 2)`. -/
theorem geglu_width_threshold_refutation {C : ℝ} (hC : 0 < C) :
    ∃ k D m : ℕ,
      2 ≤ k ∧
      D = k ^ 2 ∧
      m = Nat.ceil (C * (k : ℝ) * Real.log (D : ℝ)) ∧
      C * (k : ℝ) * Real.log (D : ℝ) ≤ (m : ℝ) ∧
      (k : ℝ) / (D : ℝ) ≤ 1 / 2 ∧
      m < min D (k * (k + 1) / 2) ∧
      ∀ (T : ℕ) (φ : ℝ → ℝ) (X : Matrix (Fin T) (Fin D) ℝ)
        (A C_mat : Matrix (Fin D) (Fin m) ℝ),
        ((X * A).map φ ⊙ (X * C_mat)).rank ≤ m ∧
        ((X * A).map φ ⊙ (X * C_mat)).rank < min D (k * (k + 1) / 2) := by
  let t : ℕ := Nat.ceil (8 * C) + 4
  let k : ℕ := t ^ 2
  let D : ℕ := k ^ 2
  let m : ℕ := Nat.ceil (C * (k : ℝ) * Real.log (D : ℝ))
  have ht4 : 4 ≤ t := by simp [t]
  have htR : (8 * C + 4 : ℝ) ≤ (t : ℝ) := by
    have := Nat.le_ceil (8 * C); simp only [t, Nat.cast_add, Nat.cast_ofNat]; linarith
  have hk2 : 2 ≤ k := by have := Nat.mul_le_mul ht4 ht4; dsimp [k]; nlinarith
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hkR : (k : ℝ) = (t : ℝ) ^ 2 := by simp [k]
  have hDR : (D : ℝ) = (t : ℝ) ^ 4 := by simp [D, k]; ring
  have hlog : Real.log (D : ℝ) = 4 * Real.log (t : ℝ) := by rw [hDR, Real.log_pow]; norm_num
  have hlog_nn : 0 ≤ Real.log (D : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by dsimp [D]; nlinarith))
  have hm_ge : C * (k : ℝ) * Real.log (D : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hceil_lt : (m : ℝ) < C * (k : ℝ) * Real.log (D : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hupper : C * (k : ℝ) * Real.log (D : ℝ) + 1 < (t : ℝ) ^ 4 / 2 := by
    have hmul : C * (k : ℝ) * Real.log (D : ℝ) ≤ 4 * C * (t : ℝ) ^ 2 * ((t : ℝ) - 1) := by
      rw [hkR, hlog, show C * (t : ℝ) ^ 2 * (4 * Real.log (t : ℝ)) =
        4 * C * (t : ℝ) ^ 2 * Real.log (t : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos htpos) (by positivity)
    have ht4_lb : 4 * C * (t : ℝ) ^ 3 + 2 * (t : ℝ) ^ 3 ≤ (t : ℝ) ^ 4 / 2 := by
      have h1 : (4 * C + 2) * (t : ℝ) ^ 3 ≤ ((t : ℝ) / 2) * (t : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have ht3_ge : (64 : ℝ) ≤ (t : ℝ) ^ 3 := (by norm_num : (64 : ℝ) ≤ 4 ^ 3).trans
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast ht4) 3)
    nlinarith
  have hk_half_lt : (t : ℝ) ^ 4 / 2 ≤ ((k * (k + 1) / 2 : ℕ) : ℝ) := by
    have heven : 2 ∣ k * (k + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self k)
    rw [Nat.cast_div heven (by norm_num)]; push_cast [k]; nlinarith [sq_nonneg (t : ℝ)]
  have hm_lt_quad : m < k * (k + 1) / 2 := by
    exact_mod_cast (hceil_lt.trans hupper).trans_le hk_half_lt
  have hquad_le_D : k * (k + 1) / 2 ≤ D := Nat.div_le_of_le_mul (by simp only [D]; nlinarith)
  have hm_lt_min : m < min D (k * (k + 1) / 2) :=
    lt_min (hm_lt_quad.trans_le hquad_le_D) hm_lt_quad
  have hgamma : (k : ℝ) / (D : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; push_cast [D, k]
    have : (16 : ℝ) ≤ (t : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 16 ≤ t ^ 2)
    nlinarith
  refine ⟨k, D, m, hk2, rfl, rfl, hm_ge, hgamma, hm_lt_min, fun T φ X A C_mat ↦ ?_⟩
  have hbr : ((X * A).map φ ⊙ (X * C_mat)).rank ≤ m :=
    (rank_glu_branch_le_min φ X A C_mat).trans (min_le_right T m)
  exact ⟨hbr, lt_of_le_of_lt hbr hm_lt_min⟩

end WidthThresholdRefutation

/-! ### 5. Counterexample 3 — Scale-Invariance Refutation of Part 2 (`Real.gelu`, `Wr = 1`) -/

section ScaleInvarianceRefutation

private noncomputable def spikedDiag : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![4, 1, 1, 1]

private theorem spikedDiag_smul_rank {ε : ℝ} (hε : ε ≠ 0) : (ε • spikedDiag).rank = 4 := by
  have heq : ε • spikedDiag = Matrix.diagonal (fun i : Fin 4 ↦ ε * ![4, 1, 1, 1] i) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [spikedDiag]
  rw [heq, Matrix.rank_diagonal, Fintype.card_subtype,
    show Finset.univ.filter (fun i : Fin 4 ↦ ε * (![4, 1, 1, 1] : Fin 4 → ℝ) i ≠ 0) =
      Finset.univ from by ext i; fin_cases i <;> simp [hε],
    Finset.card_univ, Fintype.card_fin]

private theorem spikedDiag_rank : spikedDiag.rank = 4 := by
  simpa using spikedDiag_smul_rank one_ne_zero

private theorem spikedDiag_frob_sq : ‖spikedDiag‖ ^ 2 = 19 := by
  rw [frobenius_norm_sq_eq_sum_sq]; norm_num [spikedDiag, Fin.sum_univ_four]

private theorem spikedDiag_toEuclideanLin_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    (spikedDiag.toEuclideanLin x).ofLp i = (![4, 1, 1, 1] : Fin 4 → ℝ) i * x.ofLp i := by
  fin_cases i <;> simp [spikedDiag, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four]

private theorem spikedDiag_spectralNorm : Matrix.spectralNorm spikedDiag = 4 := by
  refine le_antisymm ?_ ?_
  · refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
      Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs, spikedDiag_toEuclideanLin_apply]; norm_num
    nlinarith [sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 2), sq_nonneg (x.ofLp 3)]
  · let e0 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (![1, 0, 0, 0] : Fin 4 → ℝ)
    have he0 : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e0, Fin.sum_univ_four]
    have hXe0 : ‖spikedDiag.toEuclideanLin e0‖ = 4 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs, spikedDiag_toEuclideanLin_apply]
      norm_num [e0]; rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hbd := Matrix.norm_toEuclideanLin_le_spectralNorm spikedDiag e0
    rwa [hXe0, he0, mul_one] at hbd

private theorem effectiveRank_spikedDiag : effectiveRank spikedDiag = 19 / 16 := by
  rw [effectiveRank_def, spikedDiag_frob_sq, spikedDiag_spectralNorm]; norm_num

private theorem spikedDiag_mul_rad_entry_le {m : ℕ} (M : Matrix (Fin 4) (Fin m) ℝ)
    (hM : ∀ r j, |M r j| ≤ 1 / 2) (t : Fin 4) (j : Fin m) : |(spikedDiag * M) t j| ≤ 2 := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases t <;> dsimp <;> simp only [spikedDiag, Matrix.diagonal_apply, Fin.isValue, zero_mul,
    zero_add, add_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    one_mul, Fin.reduceEq]
  · rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith [hM 0 j]
  all_goals first | linarith [hM 1 j] | linarith [hM 2 j] | linarith [hM 3 j]

private theorem glu_branch_rad_frob_le {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (A C : Matrix (Fin 4) (Fin m) ℝ) (B : Matrix (Fin m) (Fin 4) ℝ)
    (hA : ∀ r j, |A r j| ≤ 1 / 2) (hC : ∀ r j, |C r j| ≤ 1 / 2)
    (hB : ∀ j d, |B j d| ≤ 1 / 2) :
    ‖(((ε • spikedDiag) * A).map Real.gelu ⊙ ((ε • spikedDiag) * C)) * B‖ ≤
      8 * (m : ℝ) * ε ^ 2 := by
  let H : Matrix (Fin 4) (Fin m) ℝ :=
    ((ε • spikedDiag) * A).map Real.gelu ⊙ ((ε • spikedDiag) * C)
  have hH : ∀ t j, |H t j| ≤ 4 * ε ^ 2 := fun t j ↦ by
    simp only [H, Matrix.hadamard_apply, Matrix.map_apply, Matrix.smul_mul, abs_mul]
    have h1 : |Real.gelu (ε * (spikedDiag * A) t j)| ≤ 2 * ε :=
      (Real.abs_gelu_le _).trans (by
        rw [abs_mul, abs_of_pos hε]
        exact (mul_le_mul_of_nonneg_left (spikedDiag_mul_rad_entry_le A hA t j) hε.le).trans_eq
          (by ring))
    have h2 : |ε * (spikedDiag * C) t j| ≤ 2 * ε := by
      rw [abs_mul, abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left (spikedDiag_mul_rad_entry_le C hC t j) hε.le).trans_eq
        (by ring)
    exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hHB : ∀ t d, |(H * B) t d| ≤ 2 * (m : ℝ) * ε ^ 2 := fun t d ↦ by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin m, |H t j * B j d|
        ≤ ∑ _j : Fin m, (2 * ε ^ 2) := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact (mul_le_mul (hH t j) (hB j d) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      _ = 2 * (m : ℝ) * ε ^ 2 := by simp; ring
  have hsq : ‖H * B‖ ^ 2 ≤ (8 * (m : ℝ) * ε ^ 2) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    calc ∑ t : Fin 4, ∑ d : Fin 4, (H * B) t d ^ 2
        ≤ ∑ _t : Fin 4, ∑ _d : Fin 4, (2 * (m : ℝ) * ε ^ 2) ^ 2 :=
          Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun d _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hHB t d) 2
      _ = (8 * (m : ℝ) * ε ^ 2) ^ 2 := by norm_num; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private theorem scale_invariance_uniform_bound {m : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (A C : Matrix (Fin 4) (Fin m) ℝ) (B : Matrix (Fin m) (Fin 4) ℝ),
      (∀ r j, |A r j| ≤ 1 / 2) → (∀ r j, |C r j| ≤ 1 / 2) → (∀ j d, |B j d| ≤ 1 / 2) →
      effectiveRank (gluFFN Real.gelu (ε • spikedDiag) A C B 1) <
        effectiveRank (ε • spikedDiag) + δ := by
  let δ' : ℝ := min δ 1
  have hδ'pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'le : δ' ≤ 1 := min_le_right δ 1
  let η : ℝ := δ' / 4
  have hηpos : 0 < η := by positivity
  have hηle : η ≤ 1 / 4 := by dsimp [η]; linarith
  let ε : ℝ := η / (8 * ((m : ℝ) + 1))
  have hεpos : 0 < ε := by positivity
  refine ⟨ε, hεpos, fun A C B hA hC hB ↦ ?_⟩
  let N : Matrix (Fin 4) (Fin 4) ℝ :=
    (((ε • spikedDiag) * A).map Real.gelu ⊙ ((ε • spikedDiag) * C)) * B
  let E : Matrix (Fin 4) (Fin 4) ℝ := ε⁻¹ • N
  have hG : gluFFN Real.gelu (ε • spikedDiag) A C B 1 = ε • (spikedDiag + E) := by
    rw [gluFFN_def, Matrix.mul_one, smul_add, smul_smul, mul_inv_cancel₀ hεpos.ne', one_smul,
      add_comm]
  have hN_frob : ‖N‖ ≤ 8 * (m : ℝ) * ε ^ 2 := glu_branch_rad_frob_le hεpos A C B hA hC hB
  have hE_frob : ‖E‖ ≤ η := by
    rw [show E = ε⁻¹ • N from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hεpos)]
    have hmul := mul_le_mul_of_nonneg_left hN_frob (inv_nonneg.mpr hεpos.le)
    have h1 : ε⁻¹ * (8 * (m : ℝ) * ε ^ 2) = 8 * (m : ℝ) * ε := by field_simp
    have h2 : 8 * ((m : ℝ) + 1) * ε = η := by dsimp [ε]; field_simp
    nlinarith
  have hE_sp : Matrix.spectralNorm E ≤ η :=
    (Matrix.spectralNorm_le_frobenius_norm E).trans hE_frob
  have hF_le : ‖spikedDiag‖ ≤ 5 :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [spikedDiag_frob_sq]; norm_num)
  have hnum : ‖spikedDiag + E‖ ^ 2 ≤ (‖spikedDiag‖ + η) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le spikedDiag E).trans (by linarith)) 2
  have hden_ge : 4 - η ≤ Matrix.spectralNorm (spikedDiag + E) := by
    have hsub := Matrix.spectralNorm_sub_le (spikedDiag + E) E
    rw [add_sub_cancel_right, spikedDiag_spectralNorm] at hsub; linarith
  have hden_pos : 0 < 4 - η := by linarith
  have herank_le : effectiveRank (spikedDiag + E) ≤ (‖spikedDiag‖ + η) ^ 2 / (4 - η) ^ 2 := by
    rw [effectiveRank_def]
    exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hden_pos)
      (pow_le_pow_left₀ hden_pos.le hden_ge 2)
  have hpoly : (‖spikedDiag‖ + η) ^ 2 / (4 - η) ^ 2 < 19 / 16 + δ' := by
    rw [div_lt_iff₀ (sq_pos_of_pos hden_pos)]
    have hlhs : (‖spikedDiag‖ + η) ^ 2 ≤ 19 + 11 * η := by
      have hsqF : ‖spikedDiag‖ ^ 2 = 19 := spikedDiag_frob_sq
      nlinarith [sq_nonneg η, norm_nonneg spikedDiag]
    have hrhs : (19 / 16 + δ') * (4 - η) ^ 2 ≥ 19 + 16 * δ' - 26 * η := by
      have hmul : (19 / 16 + δ') * (16 - 8 * η) ≤ (19 / 16 + δ') * (4 - η) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg η]) (by positivity)
      nlinarith
    have heta : η = δ' / 4 := rfl
    linarith
  have herankX : effectiveRank (ε • spikedDiag) = 19 / 16 := by
    rw [effectiveRank_eq_stableRank, Matrix.stableRank_smul hεpos.ne',
      ← effectiveRank_eq_stableRank, effectiveRank_spikedDiag]
  rw [hG, effectiveRank_eq_stableRank, Matrix.stableRank_smul hεpos.ne',
    ← effectiveRank_eq_stableRank, herankX]
  exact lt_of_le_of_lt herank_le (lt_of_lt_of_le hpoly (by linarith [min_le_left δ 1]))

/-- **Counterexample 3 (Scale-Invariance Refutation of Part 2 of `thm:geglu_recovery`)**:
For the full-rank spiked matrix `X₀ = Matrix.diagonal ![4, 1, 1, 1]` (`X₀.rank = 4`,
`effectiveRank X₀ = 19 / 16`, `effectiveRank X₀ / 4 ≤ 1 / 2`) with `φ = Real.gelu` and `Wr = 1`,
for every hidden width `m : ℕ` and target gain `δ > 0`, there exists `ε > 0` such that on the
joint product Rademacher space `(Ω, μ)` (`A, C, B` jointly i.i.d. mean-zero, variance-`1/4`,
sub-Gaussian), `effectiveRank (gluFFN Real.gelu (ε • X₀) (A ω) (C ω) (B ω) 1)` is strictly less
than `effectiveRank (ε • X₀) + δ` for ALL `ω`, refuting Part 2 with probability `1`. -/
theorem geglu_scale_invariance_refutation :
    let X₀ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![4, 1, 1, 1]
    X₀.rank = 4 ∧
    effectiveRank X₀ = 19 / 16 ∧
    effectiveRank X₀ / (4 : ℝ) ≤ (1 / 2 : ℝ) ∧
    ∀ (m : ℕ), ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (A C : Ω → Matrix (Fin 4) (Fin m) ℝ) (B : Ω → Matrix (Fin m) (Fin 4) ℝ),
      MeasureTheory.IsProbabilityMeasure μ ∧
      IsIIDMeanZeroVarSubgaussianMatrix μ A (1 / 4) (1 / 4) ∧
      IsIIDMeanZeroVarSubgaussianMatrix μ C (1 / 4) (1 / 4) ∧
      IsIIDMeanZeroVarSubgaussianMatrix μ B (1 / 4) (1 / 4) ∧
      ProbabilityTheory.iIndepFun
        (Sum.elim (fun (p : Fin 4 × Fin m) ω ↦ A ω p.1 p.2)
          (Sum.elim (fun (p : Fin 4 × Fin m) ω ↦ C ω p.1 p.2)
            (fun (p : Fin m × Fin 4) ω ↦ B ω p.1 p.2))) μ ∧
      ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
        (ε • X₀).rank = 4 ∧
        effectiveRank (ε • X₀) = effectiveRank X₀ ∧
        (∀ ω, effectiveRank (gluFFN Real.gelu (ε • X₀) (A ω) (C ω) (B ω) 1) <
          effectiveRank (ε • X₀) + δ) ∧
        ∀ c : ℝ, 0 < c →
          μ.real {ω | effectiveRank (ε • X₀) + δ ≤
            effectiveRank (gluFFN Real.gelu (ε • X₀) (A ω) (C ω) (B ω) 1)} = 0 ∧
          μ.real {ω | effectiveRank (ε • X₀) + δ ≤
            effectiveRank (gluFFN Real.gelu (ε • X₀) (A ω) (C ω) (B ω) 1)} <
            1 - Real.exp (-c * effectiveRank (ε • X₀)) := by
  intro X₀
  have hX0 : X₀ = spikedDiag := rfl
  rw [hX0]
  refine ⟨spikedDiag_rank, effectiveRank_spikedDiag, ?_, fun m ↦ ?_⟩
  · rw [effectiveRank_spikedDiag]; norm_num
  · let μ := radProductMeasure 4 m
    let A := radA 4 m
    let C := radC 4 m
    let B := radB 4 m
    have h4 : (1 / ((4 : ℕ) : ℝ≥0)) = (1 / 4 : ℝ≥0) := by norm_num
    have hsqrt4 : 1 / Real.sqrt 4 = 1 / 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hA_bd : ∀ ω r j, |A ω r j| ≤ 1 / 2 := fun ω r j ↦ by simp [A, radA, abs_radEntry, hsqrt4]
    have hC_bd : ∀ ω r j, |C ω r j| ≤ 1 / 2 := fun ω r j ↦ by simp [C, radC, abs_radEntry, hsqrt4]
    have hB_bd : ∀ ω j d, |B ω j d| ≤ 1 / 2 := fun ω j d ↦ by simp [B, radB, abs_radEntry, hsqrt4]
    refine ⟨RadSample 4 m, inferInstance, μ, A, C, B, inferInstance,
      h4 ▸ radMatrix_isIID Sum.inl Sum.inl_injective,
      h4 ▸ radMatrix_isIID (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective),
      h4 ▸ radMatrix_isIID (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective),
      rad_joint_iIndepFun 4 m, fun δ hδ ↦ ?_⟩
    obtain ⟨ε, hεpos, hεbd⟩ := scale_invariance_uniform_bound (m := m) hδ
    have herank_smul : effectiveRank (ε • spikedDiag) = effectiveRank spikedDiag := by
      rw [effectiveRank_eq_stableRank, Matrix.stableRank_smul hεpos.ne',
        effectiveRank_eq_stableRank]
    refine ⟨ε, hεpos, spikedDiag_smul_rank hεpos.ne', herank_smul,
      fun ω ↦ hεbd (A ω) (C ω) (B ω) (hA_bd ω) (hC_bd ω) (hB_bd ω), fun c hc ↦ ?_⟩
    refine prob_empty_lt_one_sub_exp μ ?_ hc
      (by rw [herank_smul, effectiveRank_spikedDiag]; norm_num)
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hεbd (A ω) (C ω) (B ω) (hA_bd ω) (hC_bd ω) (hB_bd ω)

end ScaleInvarianceRefutation

/-! ### 6. Non-Vacuity / Positive Effective-Rank Increase Witness -/

section NonVacuityWitness

private theorem half_le_standardNormalCDF_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (1 / 2 : ℝ) ≤ Real.standardNormalCDF x := by
  rw [← Real.standardNormalCDF_zero, Real.standardNormalCDF_def, Real.standardNormalCDF_def]
  exact MeasureTheory.setIntegral_mono_set
    (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
    (Filter.Eventually.of_forall (ProbabilityTheory.gaussianPDFReal_nonneg 0 1))
    (Filter.Eventually.of_forall fun _ ha ↦ Set.Iic_subset_Iic.mpr hx ha)

private theorem witness_quad_bound {p q : ℝ} (hp0 : 1 / 4 ≤ p) (hp1 : p ≤ 1 / 2)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) (x u1 u2 u3 : ℝ) :
    (x + p * (u1 + u2 + u3)) ^ 2 + (-x + q * (u1 + u2 + u3)) ^ 2 ≤
      (2 + 3 * p ^ 2 + 3 * q ^ 2 - 1 / 48) * (x ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2) := by
  let s : ℝ := u1 + u2 + u3
  let r2 : ℝ := u1 ^ 2 + u2 ^ 2 + u3 ^ 2
  let a : ℝ := 3 * p * x - s
  let b : ℝ := 3 * q * x + s
  have hcs : s ^ 2 ≤ 3 * r2 := by
    have : 0 ≤ (u1 - u2) ^ 2 + (u2 - u3) ^ 2 + (u3 - u1) ^ 2 := by positivity
    dsimp [s, r2]; linarith
  have ha_lb : (9 / 32 : ℝ) * x ^ 2 ≤ a ^ 2 + b ^ 2 := by
    have hsum : a + b = 3 * (p + q) * x := by dsimp [a, b]; ring
    have h1 : (3 * (p + q) * x) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
      rw [← hsum]; nlinarith [sq_nonneg (a - b)]
    have h2 : (9 / 16 : ℝ) * x ^ 2 ≤ (3 * (p + q) * x) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg x)
    linarith
  have hb_lb : (1 / 8 : ℝ) * s ^ 2 ≤ a ^ 2 + b ^ 2 := by
    have hlin : q * a - p * b = -(p + q) * s := by dsimp [a, b]; ring
    have hcs2 : (-(p + q) * s) ^ 2 ≤ (q ^ 2 + p ^ 2) * (a ^ 2 + b ^ 2) := by
      rw [← hlin]; nlinarith [sq_nonneg (p * a + q * b)]
    have hlo2 : (1 / 16 : ℝ) * s ^ 2 ≤ (-(p + q) * s) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg s)
    have hhi : (q ^ 2 + p ^ 2) * (a ^ 2 + b ^ 2) ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  have hdiff_id :
      (2 + 3 * p ^ 2 + 3 * q ^ 2) * (x ^ 2 + r2) - ((x + p * s) ^ 2 + (-x + q * s) ^ 2) =
        (1 / 3 : ℝ) * (a ^ 2 + b ^ 2) + (2 / 3 + p ^ 2 + q ^ 2) * (3 * r2 - s ^ 2) := by
    dsimp [a, b]; ring
  have hrem : (1 / 144 : ℝ) * (3 * r2 - s ^ 2) ≤ (2 / 3 + p ^ 2 + q ^ 2) * (3 * r2 - s ^ 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg p, sq_nonneg q]) (by linarith)
  have hdist : (2 + 3 * p ^ 2 + 3 * q ^ 2 - 1 / 48) * (x ^ 2 + r2) =
      (2 + 3 * p ^ 2 + 3 * q ^ 2) * (x ^ 2 + r2) - 1 / 48 * (x ^ 2 + r2) := by ring
  simpa only [s, r2, add_assoc] using (by linarith [sq_nonneg x, sq_nonneg s] :
    (x + p * s) ^ 2 + (-x + q * s) ^ 2 ≤ (2 + 3 * p ^ 2 + 3 * q ^ 2 - 1 / 48) * (x ^ 2 + r2))

/-- **Non-vacuity / positive witness**: on `Fin 2 × Fin 4` with rank-`1`, distinct-row input
`X = ![![1, 0, 0, 0], ![-1, 0, 0, 0]]` (`effectiveRank X = 1`, `effectiveRank X / 4 ≤ 1 / 2`)
and Rademacher-scaled weights `A, C, B` (all entries `± 1 / 2`), `gluFFN Real.gelu X A C B 1`
strictly increases effective rank and raises algebraic rank to `2`. -/
theorem geglu_erank_increase_witness :
    let X : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0], ![-1, 0, 0, 0]]
    let A : Matrix (Fin 4) (Fin 4) ℝ := (1 / 2 : ℝ) • Matrix.of fun _ _ ↦ 1
    let C : Matrix (Fin 4) (Fin 4) ℝ := (1 / 2 : ℝ) • Matrix.of fun _ _ ↦ 1
    let B : Matrix (Fin 4) (Fin 4) ℝ :=
      (1 / 2 : ℝ) • Matrix.of ![![-1, 1, 1, 1], ![-1, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 1]]
    X.rank = 1 ∧ effectiveRank X = 1 ∧ effectiveRank X / (4 : ℝ) ≤ (1 / 2 : ℝ) ∧
    (∀ i j, |A i j| = 1 / 2) ∧ (∀ i j, |C i j| = 1 / 2) ∧ (∀ i j, |B i j| = 1 / 2) ∧
    (gluFFN Real.gelu X A C B 1).rank = 2 ∧
    effectiveRank X < effectiveRank (gluFFN Real.gelu X A C B 1) := by
  intro X A C B
  let Y : Matrix (Fin 2) (Fin 4) ℝ := gluFFN Real.gelu X A C B 1
  have hX_rank : X.rank = 1 := by
    have hX_le : X.rank ≤ 1 := by
      rw [Matrix.rank_le_iff_exists_eq_mul]
      refine ⟨Matrix.of ![![1], ![-1]], Matrix.of ![![1, 0, 0, 0]], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply]
    have hX_ne : X ≠ 0 := fun h0 ↦ by
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 4) ℝ ↦ M 0 0) h0; norm_num [X] at h00
    by_contra hne
    obtain ⟨L, R, hLR⟩ := Matrix.exists_eq_mul_of_rank_le X (by omega : X.rank ≤ 0)
    apply hX_ne; rw [hLR]; ext i j; simp [Matrix.mul_apply]
  have hX_erank : effectiveRank X = 1 := by
    rw [effectiveRank_eq_stableRank]; exact Matrix.stableRank_eq_one_of_rank_eq_one hX_rank
  let p : ℝ := (1 / 2 : ℝ) * Real.standardNormalCDF (1 / 2)
  let q : ℝ := (1 / 2 : ℝ) * Real.standardNormalCDF (-(1 / 2))
  have hp_lo : (1 / 4 : ℝ) ≤ p := by
    have := half_le_standardNormalCDF_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    dsimp [p]; linarith
  have hp_hi : p ≤ 1 / 2 := by have := Real.standardNormalCDF_le_one (1 / 2); dsimp [p]; linarith
  have hq_lo : 0 ≤ q := by have := Real.standardNormalCDF_nonneg (-(1 / 2)); dsimp [q]; linarith
  have hq_hi : q ≤ 1 / 2 := by
    have := Real.standardNormalCDF_le_one (-(1 / 2)); dsimp [q]; linarith
  have hY_eq : Y = Matrix.of ![![1, p, p, p], ![-1, q, q, q]] := by
    ext t d
    fin_cases t <;> fin_cases d <;>
      simp only [Y, gluFFN_apply, Fin.sum_univ_four, Matrix.one_apply, X, A, C, B,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Real.gelu_def, p, q] <;>
      norm_num <;> ring
  have hY_frob : ‖Y‖ ^ 2 = 2 + 3 * p ^ 2 + 3 * q ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, hY_eq]; norm_num [Fin.sum_univ_two, Fin.sum_univ_four]; ring
  have hY_sp_lt : Matrix.spectralNorm Y ^ 2 ≤ ‖Y‖ ^ 2 - 1 / 48 := by
    have hposF : 0 ≤ ‖Y‖ ^ 2 - 1 / 48 := by rw [hY_frob]; nlinarith [sq_nonneg p, sq_nonneg q]
    have hsp_le : Matrix.spectralNorm Y ≤ Real.sqrt (‖Y‖ ^ 2 - 1 / 48) := by
      refine (Matrix.spectralNorm_le_iff (Real.sqrt_nonneg _)).mpr fun u ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
      rw [mul_pow, Real.sq_sqrt hposF, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_four]
      have h0 : (Y.toEuclideanLin u).ofLp 0 =
          u.ofLp 0 + p * (u.ofLp 1 + u.ofLp 2 + u.ofLp 3) := by
        rw [hY_eq]
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      have h1 : (Y.toEuclideanLin u).ofLp 1 =
          -u.ofLp 0 + q * (u.ofLp 1 + u.ofLp 2 + u.ofLp 3) := by
        rw [hY_eq]
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      simp only [Real.norm_eq_abs, sq_abs, h0, h1, hY_frob]
      simpa only [add_assoc] using
        witness_quad_bound hp_lo hp_hi hq_lo hq_hi (u.ofLp 0) (u.ofLp 1) (u.ofLp 2) (u.ofLp 3)
    exact (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg Y) hsp_le 2).trans_eq (Real.sq_sqrt hposF)
  have hY_ne : Y ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 4) ℝ ↦ M 0 0) h0
    rw [hY_eq] at h00; norm_num at h00
  have hY_sp_pos : 0 < Matrix.spectralNorm Y ^ 2 := sq_pos_of_pos
    ((Matrix.spectralNorm_nonneg Y).lt_of_ne' (mt (Matrix.spectralNorm_eq_zero_iff Y).mp hY_ne))
  have hY_erank_gt : 1 < effectiveRank Y := by
    rw [effectiveRank_def, one_lt_div hY_sp_pos]; linarith
  have hY_rank : Y.rank = 2 := by
    have hle : Y.rank ≤ 2 := (rank_le_rows_min_cols Y).trans (min_le_left 2 4)
    have hgt : (1 : ℝ) < (Y.rank : ℝ) := hY_erank_gt.trans_le
      (by rw [effectiveRank_eq_stableRank]; exact Matrix.stableRank_le_rank Y)
    have hgt_nat : 1 < Y.rank := by exact_mod_cast hgt
    omega
  refine ⟨hX_rank, hX_erank, by rw [hX_erank]; norm_num, ?_, ?_, ?_, hY_rank,
    by rw [hX_erank]; exact hY_erank_gt⟩
  all_goals intro i j; fin_cases i <;> fin_cases j <;> norm_num [A, C, B]

end NonVacuityWitness

end Papers.arxiv_2605_23191
