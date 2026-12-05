module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihan Xu, Jiajin Li, Yiping Lu, "On the
   Width Scaling of Neural Optimizers Under Matrix Operator Norms I: Row/Column Normalization
   and Hyperparameter Transfer", arXiv:2603.09952 (v1), https://arxiv.org/abs/2603.09952.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2603_09952.OperatorNorms

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# SignSGD, RMSprop Limit, and Spectral Muon Steepest Descent (`arXiv:2603.09952v1`)

Formalization of the `1 → ∞` entrywise sign steepest-descent characterization (SignSGD), the
RMSprop/Adam zero-smoothing limit to SignSGD, and the spectral `2 → 2` SVD (`U * Vᵀ`) and
canonical
polar-factor (`Matrix.polarFactor`) steepest-descent directions (Muon).

## Main declarations

- `signEntrywise`, `opNorm_one_top_le_iff`, `opNorm_one_top_eq_sup`,
  `opNorm_one_top_neg_signEntrywise_le`, `signEntrywise_steepest_descent`:
  `‖D‖_{1 → ∞} = max_{i, j} |D i j|` and SignSGD steepest-descent optimality.
- `rmspropStep`, `signVec`, `tendsto_rmspropStep`: convergence of RMSprop/Adam (`β₁ = 0`)
  update directions to `signVec g` as `(β₂, ε) → (0, 0)`.
- `opNorm_two_two_svd_mul_transpose_le`, `frobInner_svd_mul_transpose`,
  `svd_mul_transpose_steepest_ascent`, `svd_mul_transpose_steepest_descent`,
  `isCompactSVD_mul_transpose_steepest_descent`: `2 → 2` steepest-ascent and steepest-descent
  optimality of `U * Vᵀ` and `-(U * Vᵀ)` for any compact SVD `G = U * Matrix.diagonal σ * Vᵀ`.
- `opNorm_two_two_polarFactor_le`, `frobInner_polarFactor_eq_sum_canonicalThinSVD`,
  `polarFactor_steepest_ascent`, `neg_polarFactor_steepest_descent`: `2 → 2` steepest-ascent and
  steepest-descent optimality of canonical `G.polarFactor` and `-G.polarFactor` (Muon).

## Source correspondence

- `\label{eq:steep_descent}`: `signEntrywise_steepest_descent`,
  `svd_mul_transpose_steepest_descent`, `neg_polarFactor_steepest_descent`
- `\label{prop:signdgasoperator}`: `opNorm_one_top_eq_sup`, `signEntrywise_steepest_descent`
- `\label{remark:adamassigngd}`: `rmspropStep`, `tendsto_rmspropStep`
-/

public section

open Filter Finset Matrix
open PaperLib.Matrix (polarFactor)
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2603_09952

section SignAndMuon

private theorem mul_sign_self (x : ℝ) : x * Real.sign x = |x| := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · simp [Real.sign_of_neg hneg, abs_of_neg hneg]
  · simp
  · simp [Real.sign_of_pos hpos, abs_of_pos hpos]

private theorem abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · simp [Real.sign_of_neg hneg]
  · simp
  · simp [Real.sign_of_pos hpos]

/-- Entrywise sign matrix `Real.sign (G i j)`. -/
noncomputable def signEntrywise {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.sign (G i j)

theorem signEntrywise_def {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    signEntrywise G = Matrix.of fun i j ↦ Real.sign (G i j) := by rfl

@[simp]
theorem signEntrywise_apply {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    signEntrywise G i j = Real.sign (G i j) := by rfl

theorem opNorm_one_top_le_iff {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ)
    {M : ℝ} (hM : 0 ≤ M) :
    opNorm 1 ⊤ D ≤ M ↔ ∀ i j, |D i j| ≤ M := by
  constructor
  · intro h i j
    have hx := opNorm_mul_vec_le 1 ⊤ D (Pi.single j (1 : ℝ))
    have h1 : ‖WithLp.toLp (p := 1) (Pi.single j (1 : ℝ) : Fin n → ℝ)‖ = 1 := by
      rw [PiLp.norm_eq_sum (by norm_num)]
      simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk]
      · simp
    have h2 : |D i j| ≤ ‖WithLp.toLp (p := ⊤) (D *ᵥ (Pi.single j (1 : ℝ)))‖ := by
      have hle := PiLp.norm_apply_le (WithLp.toLp (p := ⊤) (D *ᵥ (Pi.single j (1 : ℝ)))) i
      simpa [Matrix.mulVec_single] using hle
    rw [h1, mul_one] at hx
    linarith
  · intro h
    refine opNorm_le_of_forall 1 ⊤ D hM fun x ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm
    · have h0 : (WithLp.toLp (p := ⊤) (D *ᵥ x) : PiLp ⊤ (fun _ : Fin 0 ↦ ℝ)) = 0 :=
        Subsingleton.elim _ _
      rw [h0, norm_zero]
      exact mul_nonneg hM (norm_nonneg _)
    · have h_ne : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_sum (by norm_num)]
      simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
      refine ciSup_le fun i ↦ ?_
      calc ‖(WithLp.toLp (p := ⊤) (D *ᵥ x)).ofLp i‖
          = |∑ j : Fin n, D i j * x j| := rfl
        _ ≤ ∑ j : Fin n, |D i j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, |D i j| * |x j| := by simp [abs_mul]
        _ ≤ ∑ j : Fin n, M * |x j| :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)
        _ = M * ∑ j : Fin n, |x j| := (Finset.mul_sum _ _ _).symm

/-- Entrywise max-norm characterization of `‖D‖_{1 → ∞}`. -/
theorem opNorm_one_top_eq_sup {m n : ℕ} [NeZero m] [NeZero n]
    (D : Matrix (Fin m) (Fin n) ℝ) :
    opNorm 1 ⊤ D =
      Finset.univ.sup' Finset.univ_nonempty (fun ij : Fin m × Fin n ↦ |D ij.1 ij.2|) := by
  set S := Finset.univ.sup' Finset.univ_nonempty (fun ij : Fin m × Fin n ↦ |D ij.1 ij.2|)
  have hS_nonneg : 0 ≤ S := by
    obtain ⟨ij, _⟩ := Finset.univ_nonempty (α := Fin m × Fin n)
    exact (abs_nonneg _).trans (Finset.le_sup' (fun ij : Fin m × Fin n ↦ |D ij.1 ij.2|)
      (Finset.mem_univ ij))
  apply le_antisymm
  · rw [opNorm_one_top_le_iff D hS_nonneg]
    intro i j
    exact Finset.le_sup' (fun ij : Fin m × Fin n ↦ |D ij.1 ij.2|) (Finset.mem_univ (i, j))
  · refine Finset.sup'_le _ _ fun ij _ ↦ ?_
    exact (opNorm_one_top_le_iff D (opNorm_nonneg 1 ⊤ D)).mp le_rfl ij.1 ij.2

theorem opNorm_one_top_neg_signEntrywise_le {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    opNorm 1 ⊤ (-signEntrywise G) ≤ 1 := by
  rw [opNorm_one_top_le_iff _ zero_le_one]
  intro i j
  simpa using abs_sign_le_one (G i j)

/-- Steepest-descent optimality of `-signEntrywise G` under `1 → ∞`. -/
theorem signEntrywise_steepest_descent {m n : ℕ}
    (G D : Matrix (Fin m) (Fin n) ℝ) (hD : opNorm 1 ⊤ D ≤ 1) :
    Matrix.frobInner G (-signEntrywise G) ≤ Matrix.frobInner G D := by
  have hbound : ∀ i j, |D i j| ≤ 1 := (opNorm_one_top_le_iff D zero_le_one).mp hD
  rw [Matrix.frobInner_eq_sum, Matrix.frobInner_eq_sum]
  simp only [Matrix.neg_apply, signEntrywise_apply, mul_neg, Finset.sum_neg_distrib]
  rw [neg_le_iff_add_nonneg, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have h1 : -(G i j * D i j) ≤ |G i j| := by
    calc -(G i j * D i j)
        ≤ |G i j * D i j| := neg_le_abs _
      _ = |G i j| * |D i j| := abs_mul _ _
      _ ≤ |G i j| * 1 := mul_le_mul_of_nonneg_left (hbound i j) (abs_nonneg _)
      _ = |G i j| := mul_one _
  rw [mul_sign_self]
  linarith

/-- One step of RMSprop / Adam (`β₁ = 0`) direction normalization. -/
noncomputable def rmspropStep {n : ℕ} (β₂ ε : ℝ) (v g : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ g i / Real.sqrt (β₂ * v i + (1 - β₂) * g i ^ 2 + ε)

theorem rmspropStep_def {n : ℕ} (β₂ ε : ℝ) (v g : Fin n → ℝ) :
    rmspropStep β₂ ε v g = fun i ↦ g i / Real.sqrt (β₂ * v i + (1 - β₂) * g i ^ 2 + ε) := by rfl

@[simp]
theorem rmspropStep_apply {n : ℕ} (β₂ ε : ℝ) (v g : Fin n → ℝ) (i : Fin n) :
    rmspropStep β₂ ε v g i = g i / Real.sqrt (β₂ * v i + (1 - β₂) * g i ^ 2 + ε) := by rfl

/-- For `0 ≤ β₂ ≤ 1`, nonnegative `v`, and `0 < ε`, the RMSprop denominator is strictly positive
at every coordinate. -/
theorem rmspropDenom_pos {n : ℕ} {β₂ ε : ℝ} (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ ≤ 1) (hε : 0 < ε)
    {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (g : Fin n → ℝ) (i : Fin n) :
    0 < Real.sqrt (β₂ * v i + (1 - β₂) * g i ^ 2 + ε) := by
  refine Real.sqrt_pos.mpr ?_
  have h1 : 0 ≤ β₂ * v i := mul_nonneg hβ₀ (hv i)
  have h2 : 0 ≤ (1 - β₂) * g i ^ 2 := mul_nonneg (sub_nonneg.mpr hβ₁) (sq_nonneg _)
  linarith

/-- Coordinatewise sign vector. -/
noncomputable def signVec {n : ℕ} (g : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Real.sign (g i)

theorem signVec_def {n : ℕ} (g : Fin n → ℝ) :
    signVec g = fun i ↦ Real.sign (g i) := by rfl

@[simp]
theorem signVec_apply {n : ℕ} (g : Fin n → ℝ) (i : Fin n) :
    signVec g i = Real.sign (g i) := by rfl

/-- As `(β₂, ε) → (0, 0)`, the RMSprop update direction converges to `signVec g`. -/
theorem tendsto_rmspropStep {n : ℕ} (v g : Fin n → ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ rmspropStep p.1 p.2 v g) (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 (signVec g)) := by
  rw [tendsto_pi_nhds]
  intro i
  rcases eq_or_ne (g i) 0 with hgi | hgi
  · simp [hgi]
  · have hpos : 0 < (0 : ℝ) * v i + (1 - 0) * g i ^ 2 + 0 := by
      simpa using sq_pos_of_ne_zero hgi
    have hcont : ContinuousAt
        (fun p : ℝ × ℝ ↦ g i / Real.sqrt (p.1 * v i + (1 - p.1) * g i ^ 2 + p.2))
        ((0 : ℝ), (0 : ℝ)) := by
      refine ContinuousAt.div continuousAt_const ?_ ?_
      · exact (continuousAt_fst.mul continuousAt_const |>.add
          ((continuousAt_const.sub continuousAt_fst).mul continuousAt_const) |>.add
          continuousAt_snd).sqrt
      · exact (Real.sqrt_pos.mpr hpos).ne'
    have hval : g i / Real.sqrt ((0 : ℝ) * v i + (1 - 0) * g i ^ 2 + 0) = signVec g i := by
      simp only [zero_mul, sub_zero, one_mul, add_zero, zero_add, Real.sqrt_sq_eq_abs,
        signVec_apply]
      rcases lt_trichotomy (g i) 0 with hneg | h0 | hpos'
      · rw [abs_of_neg hneg, Real.sign_of_neg hneg, div_neg_self hgi]
      · exact absurd h0 hgi
      · rw [abs_of_pos hpos', Real.sign_of_pos hpos', div_self hgi]
    simpa only [rmspropStep_apply, hval] using hcont.tendsto

/-! ### Spectral `2 → 2` SVD and `Matrix.polarFactor` steepest descent (`template.tex:861–868`) -/

private theorem norm_l2_sq_eq_dotProduct {k : ℕ} (x : Fin k → ℝ) :
    ∑ i : Fin k, ‖x i‖ ^ 2 = dotProduct x x := by
  simp [dotProduct, Real.norm_eq_abs, sq]

private theorem dotProduct_mulVec_self_of_transpose_mul_self_eq_one {m r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1) (y : Fin r → ℝ) :
    dotProduct (U *ᵥ y) (U *ᵥ y) = dotProduct y y := by
  calc dotProduct (U *ᵥ y) (U *ᵥ y)
      = dotProduct y (Uᵀ *ᵥ (U *ᵥ y)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    _ = dotProduct y ((Uᵀ * U) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
    _ = dotProduct y y := by rw [hU, Matrix.one_mulVec]

private theorem dotProduct_transpose_mulVec_self_le {n r : ℕ}
    {V : Matrix (Fin n) (Fin r) ℝ} (hV : Vᵀ * V = 1) (x : Fin n → ℝ) :
    dotProduct (Vᵀ *ᵥ x) (Vᵀ *ᵥ x) ≤ dotProduct x x := by
  set y : Fin r → ℝ := Vᵀ *ᵥ x
  set z : Fin n → ℝ := x - V *ᵥ y
  have hVz : Vᵀ *ᵥ z = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
    exact sub_self y
  have horth : dotProduct (V *ᵥ y) z = 0 := by
    calc dotProduct (V *ᵥ y) z
        = dotProduct z (V *ᵥ y) := dotProduct_comm _ _
      _ = dotProduct (z ᵥ* V) y := Matrix.dotProduct_mulVec z V y
      _ = dotProduct (Vᵀ *ᵥ z) y := by rw [← Matrix.mulVec_transpose]
      _ = 0 := by rw [hVz, zero_dotProduct]
  have hVy : dotProduct (V *ᵥ y) (V *ᵥ y) = dotProduct y y :=
    dotProduct_mulVec_self_of_transpose_mul_self_eq_one hV y
  have hzz : 0 ≤ dotProduct z z := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)
  have hx_eq : x = V *ᵥ y + z := (add_sub_cancel (V *ᵥ y) x).symm
  have hexp : dotProduct x x = dotProduct y y + dotProduct z z := by
    conv_lhs => rw [hx_eq]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hVy, horth,
      dotProduct_comm z (V *ᵥ y), horth, add_zero, zero_add]
  linarith

private theorem opNorm_two_two_mul_diagonal_mul_transpose_le {m n r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ} {d : Fin r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hd : ∀ k, |d k| ≤ 1) :
    opNorm 2 2 (U * Matrix.diagonal d * Vᵀ) ≤ 1 := by
  refine opNorm_le_of_forall 2 2 _ zero_le_one fun x ↦ ?_
  rw [one_mul, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt ?_
  change ∑ i : Fin m, ‖((U * Matrix.diagonal d * Vᵀ) *ᵥ x) i‖ ^ 2 ≤ ∑ j : Fin n, ‖x j‖ ^ 2
  rw [norm_l2_sq_eq_dotProduct, norm_l2_sq_eq_dotProduct,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec_self_of_transpose_mul_self_eq_one hU]
  refine (?_ : dotProduct (Matrix.diagonal d *ᵥ (Vᵀ *ᵥ x)) (Matrix.diagonal d *ᵥ (Vᵀ *ᵥ x)) ≤
      dotProduct (Vᵀ *ᵥ x) (Vᵀ *ᵥ x)).trans
    (dotProduct_transpose_mulVec_self_le hV x)
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hdk : d k ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (d k)) (hd k) 2
  calc d k * (Vᵀ *ᵥ x) k * (d k * (Vᵀ *ᵥ x) k)
      = d k ^ 2 * ((Vᵀ *ᵥ x) k * (Vᵀ *ᵥ x) k) := by ring
    _ ≤ 1 * ((Vᵀ *ᵥ x) k * (Vᵀ *ᵥ x) k) :=
        mul_le_mul_of_nonneg_right hdk (mul_self_nonneg _)
    _ = (Vᵀ *ᵥ x) k * (Vᵀ *ᵥ x) k := one_mul _

private theorem frobInner_svd_eq_sum {m n r : ℕ}
    {G : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hG : G = U * Matrix.diagonal σ * Vᵀ) (D : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.frobInner G D =
      ∑ k : Fin r, σ k * dotProduct (fun i ↦ U i k) (D *ᵥ fun j ↦ V j k) := by
  subst hG
  rw [Matrix.frobInner_eq_sum]
  have hentry : ∀ (i : Fin m) (j : Fin n),
      (U * Matrix.diagonal σ * Vᵀ) i j * D i j =
        ∑ k : Fin r, σ k * (U i k * (D i j * V j k)) := fun i j ↦ by
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  simp_rw [hentry]
  trans ∑ i : Fin m, ∑ k : Fin r, ∑ j : Fin n, σ k * (U i k * (D i j * V j k))
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]

private theorem norm_col_eq_one_of_transpose_mul_self_eq_one {m r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1) (k : Fin r) :
    ‖WithLp.toLp 2 (fun i ↦ U i k)‖ = 1 := by
  have hdiag : (Uᵀ * U) k k = 1 := by rw [hU]; simp
  rw [Matrix.mul_apply] at hdiag
  rw [PiLp.norm_eq_of_L2]
  have hsq : ∑ i : Fin m, ‖U i k‖ ^ 2 = 1 := by
    rw [← hdiag]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.transpose_apply, Real.norm_eq_abs, sq]
  rw [hsq, Real.sqrt_one]

private theorem dotProduct_col_mulVec_le_one {m n r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {D : Matrix (Fin m) (Fin n) ℝ} (hD : opNorm 2 2 D ≤ 1) (k : Fin r) :
    dotProduct (fun i ↦ U i k) (D *ᵥ fun j ↦ V j k) ≤ 1 := by
  set u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ U i k)
  have hu : ‖u‖ = 1 := norm_col_eq_one_of_transpose_mul_self_eq_one hU k
  have hv : ‖WithLp.toLp 2 (fun j ↦ V j k)‖ = 1 :=
    norm_col_eq_one_of_transpose_mul_self_eq_one hV k
  have hDv : ‖WithLp.toLp 2 (D *ᵥ fun j ↦ V j k)‖ ≤ 1 := by
    calc ‖WithLp.toLp 2 (D *ᵥ fun j ↦ V j k)‖
        ≤ opNorm 2 2 D * ‖WithLp.toLp 2 (fun j ↦ V j k)‖ := opNorm_mul_vec_le 2 2 D _
      _ ≤ 1 * 1 := mul_le_mul hD hv.le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hinner : dotProduct (fun i ↦ U i k) (D *ᵥ fun j ↦ V j k) =
      ⟪u, WithLp.toLp 2 (D *ᵥ fun j ↦ V j k)⟫_ℝ := by
    simp [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hinner]
  calc ⟪u, WithLp.toLp 2 (D *ᵥ fun j ↦ V j k)⟫_ℝ
      ≤ ‖u‖ * ‖WithLp.toLp 2 (D *ᵥ fun j ↦ V j k)‖ := real_inner_le_norm _ _
    _ ≤ 1 * 1 := mul_le_mul hu.le hDv (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private theorem transpose_mulVec_col_eq_single {n r : ℕ}
    {V : Matrix (Fin n) (Fin r) ℝ} (hV : Vᵀ * V = 1) (k : Fin r) :
    Vᵀ *ᵥ (fun j ↦ V j k) = Pi.single k 1 := by
  ext l
  have hkl : (Vᵀ * V) l k = (1 : Matrix (Fin r) (Fin r) ℝ) l k := by rw [hV]
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
    eq_comm] using hkl

/-- Spectral unit-ball bound `opNorm 2 2 (U * Vᵀ) ≤ 1` for orthonormal-column factors `U` and `V`
(`template.tex:861–868`). -/
theorem opNorm_two_two_svd_mul_transpose_le {m n r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    opNorm 2 2 (U * Vᵀ) ≤ 1 := by
  have heq : U * Matrix.diagonal (fun _ : Fin r ↦ (1 : ℝ)) * Vᵀ = U * Vᵀ := by simp
  rw [← heq]
  exact opNorm_two_two_mul_diagonal_mul_transpose_le hU hV fun _ ↦ by simp

/-- Spectral unit-ball bound `opNorm 2 2 (-(U * Vᵀ)) ≤ 1` for orthonormal-column factors `U`, `V`
(`template.tex:861–868`). -/
theorem opNorm_two_two_neg_svd_mul_transpose_le {m n r : ℕ}
    {U : Matrix (Fin m) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    opNorm 2 2 (-(U * Vᵀ)) ≤ 1 := by
  rw [opNorm_def, toLpCLM_neg, norm_neg, ← opNorm_def]
  exact opNorm_two_two_svd_mul_transpose_le hU hV

/-- Nuclear-norm Frobenius pairing `Matrix.frobInner G (U * Vᵀ) = ∑ k, σ k` for any compact SVD
`G = U * Matrix.diagonal σ * Vᵀ` (`template.tex:861–868`). -/
theorem frobInner_svd_mul_transpose {m n r : ℕ}
    {G : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hG : G = U * Matrix.diagonal σ * Vᵀ) :
    Matrix.frobInner G (U * Vᵀ) = ∑ k : Fin r, σ k := by
  rw [frobInner_svd_eq_sum hG (U * Vᵀ)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcol : (U * Vᵀ) *ᵥ (fun j ↦ V j k) = fun i ↦ U i k := by
    rw [← Matrix.mulVec_mulVec, transpose_mulVec_col_eq_single hV k]
    ext i
    simp [Matrix.mulVec_single]
  have huu : dotProduct (fun i ↦ U i k) (fun i ↦ U i k) = 1 := by
    have h1 := transpose_mulVec_col_eq_single hU k
    simpa [Matrix.mulVec, dotProduct] using congrFun h1 k
  rw [hcol, huu, mul_one]

/-- Spectral `2 → 2` steepest-ascent optimality of `U * Vᵀ` for any compact SVD
`G = U * Matrix.diagonal σ * Vᵀ` with `0 ≤ σ k` (`template.tex:861–868`). -/
theorem svd_mul_transpose_steepest_ascent {m n r : ℕ}
    {G : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ k, 0 ≤ σ k)
    (hG : G = U * Matrix.diagonal σ * Vᵀ) :
    ∀ D : Matrix (Fin m) (Fin n) ℝ, opNorm 2 2 D ≤ 1 →
      Matrix.frobInner G D ≤ Matrix.frobInner G (U * Vᵀ) := by
  intro D hD
  rw [frobInner_svd_mul_transpose hU hV hG, frobInner_svd_eq_sum hG D]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_of_le_one_right (hσ k) (dotProduct_col_mulVec_le_one hU hV hD k)

/-- Spectral `2 → 2` steepest-descent optimality of `-(U * Vᵀ)` (Muon) for any compact SVD
`G = U * Matrix.diagonal σ * Vᵀ` with `0 ≤ σ k` (`template.tex:861–868`). -/
theorem svd_mul_transpose_steepest_descent {m n r : ℕ}
    {G : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ k, 0 ≤ σ k)
    (hG : G = U * Matrix.diagonal σ * Vᵀ) :
    ∀ D : Matrix (Fin m) (Fin n) ℝ, opNorm 2 2 D ≤ 1 →
      Matrix.frobInner G (-(U * Vᵀ)) ≤ Matrix.frobInner G D := by
  intro D hD
  have hneg : opNorm 2 2 (-D) ≤ 1 := by
    rw [opNorm_def, toLpCLM_neg, norm_neg, ← opNorm_def]
    exact hD
  have h1 := svd_mul_transpose_steepest_ascent hU hV hσ hG (-D) hneg
  rw [Matrix.frobInner_neg_right] at h1 ⊢
  linarith

/-- Convenience `Matrix.CompactSVD.IsCompactSVD` wrapper for
`opNorm_two_two_svd_mul_transpose_le`. -/
theorem opNorm_two_two_isCompactSVD_mul_transpose_le {m n r : ℕ}
    {S : Matrix.CompactSVD m n r} {G : Matrix (Fin m) (Fin n) ℝ} (hS : S.IsCompactSVD G) :
    opNorm 2 2 (S.U * S.Vᵀ) ≤ 1 := by
  rcases (S.isCompactSVD_iff G).mp hS with ⟨hU, hV, _, _⟩
  exact opNorm_two_two_svd_mul_transpose_le hU hV

/-- Convenience `Matrix.CompactSVD.IsCompactSVD` wrapper for
`opNorm_two_two_neg_svd_mul_transpose_le`. -/
theorem opNorm_two_two_neg_isCompactSVD_mul_transpose_le {m n r : ℕ}
    {S : Matrix.CompactSVD m n r} {G : Matrix (Fin m) (Fin n) ℝ} (hS : S.IsCompactSVD G) :
    opNorm 2 2 (-(S.U * S.Vᵀ)) ≤ 1 := by
  rcases (S.isCompactSVD_iff G).mp hS with ⟨hU, hV, _, _⟩
  exact opNorm_two_two_neg_svd_mul_transpose_le hU hV

/-- Convenience `Matrix.CompactSVD.IsCompactSVD` wrapper for `frobInner_svd_mul_transpose`. -/
theorem frobInner_isCompactSVD_mul_transpose {m n r : ℕ}
    {S : Matrix.CompactSVD m n r} {G : Matrix (Fin m) (Fin n) ℝ} (hS : S.IsCompactSVD G) :
    Matrix.frobInner G (S.U * S.Vᵀ) = ∑ k : Fin r, S.s k := by
  rcases (S.isCompactSVD_iff G).mp hS with ⟨hU, hV, _, hG⟩
  exact frobInner_svd_mul_transpose hU hV (hG.trans S.eval_def)

/-- Convenience `Matrix.CompactSVD.IsCompactSVD` wrapper for `svd_mul_transpose_steepest_ascent`.
-/
theorem isCompactSVD_mul_transpose_steepest_ascent {m n r : ℕ}
    {S : Matrix.CompactSVD m n r} {G : Matrix (Fin m) (Fin n) ℝ} (hS : S.IsCompactSVD G)
    (D : Matrix (Fin m) (Fin n) ℝ) (hD : opNorm 2 2 D ≤ 1) :
    Matrix.frobInner G D ≤ Matrix.frobInner G (S.U * S.Vᵀ) := by
  rcases (S.isCompactSVD_iff G).mp hS with ⟨hU, hV, hσ, hG⟩
  exact svd_mul_transpose_steepest_ascent hU hV hσ (hG.trans S.eval_def) D hD

/-- Convenience `Matrix.CompactSVD.IsCompactSVD` wrapper for `svd_mul_transpose_steepest_descent`.
-/
theorem isCompactSVD_mul_transpose_steepest_descent {m n r : ℕ}
    {S : Matrix.CompactSVD m n r} {G : Matrix (Fin m) (Fin n) ℝ} (hS : S.IsCompactSVD G)
    (D : Matrix (Fin m) (Fin n) ℝ) (hD : opNorm 2 2 D ≤ 1) :
    Matrix.frobInner G (-(S.U * S.Vᵀ)) ≤ Matrix.frobInner G D := by
  rcases (S.isCompactSVD_iff G).mp hS with ⟨hU, hV, hσ, hG⟩
  exact svd_mul_transpose_steepest_descent hU hV hσ (hG.trans S.eval_def) D hD

/-- Spectral unit-ball bound `opNorm 2 2 G.polarFactor ≤ 1` for the canonical matrix polar factor
(`template.tex:861–868`). -/
theorem opNorm_two_two_polarFactor_le {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    opNorm 2 2 (polarFactor G) ≤ 1 := by
  let S := Matrix.canonicalThinSVD G
  have hS : S.IsCompactSVD G := (Matrix.isOrderedThinSVD_canonicalThinSVD G).1
  rcases (S.isCompactSVD_iff G).mp hS with ⟨hU, hV, _, _⟩
  rw [PaperLib.Matrix.CompactSVD.IsCompactSVD.polarFactor_eq hS]
  refine opNorm_two_two_mul_diagonal_mul_transpose_le hU hV fun k ↦ ?_
  split_ifs <;> simp

/-- Spectral unit-ball bound `opNorm 2 2 (-G.polarFactor) ≤ 1` for the negated polar factor. -/
theorem opNorm_two_two_neg_polarFactor_le {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    opNorm 2 2 (-polarFactor G) ≤ 1 := by
  rw [opNorm_def, toLpCLM_neg, norm_neg, ← opNorm_def]
  exact opNorm_two_two_polarFactor_le G

/-- The Frobenius inner product of `G` with `G.polarFactor` equals the sum of singular values in
`Matrix.canonicalThinSVD G`. -/
theorem frobInner_polarFactor_eq_sum_canonicalThinSVD {m n : ℕ}
    (G : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.frobInner G (polarFactor G) =
      ∑ k : Fin (min m n), (Matrix.canonicalThinSVD G).s k := by
  set S := Matrix.canonicalThinSVD G
  have hS : S.IsCompactSVD G := (Matrix.isOrderedThinSVD_canonicalThinSVD G).1
  rcases (S.isCompactSVD_iff G).mp hS with ⟨hU, hV, hσ, hG⟩
  rw [PaperLib.Matrix.CompactSVD.IsCompactSVD.polarFactor_eq hS,
    frobInner_svd_eq_sum (hG.trans S.eval_def)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcol : (S.U * Matrix.diagonal (fun i ↦ if 0 < S.s i then (1 : ℝ) else 0) * S.Vᵀ) *ᵥ
      (fun j ↦ S.V j k) =
      (if 0 < S.s k then (1 : ℝ) else 0) • (fun i ↦ S.U i k) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, transpose_mulVec_col_eq_single hV k]
    ext i
    simp [Matrix.mulVec_single]
  have huu : dotProduct (fun i ↦ S.U i k) (fun i ↦ S.U i k) = 1 := by
    have h1 := transpose_mulVec_col_eq_single hU k
    simpa [Matrix.mulVec, dotProduct] using congrFun h1 k
  rw [hcol, dotProduct_smul, smul_eq_mul, huu, mul_one]
  rcases eq_or_lt_of_le (hσ k) with h0 | hpos
  · simp [← h0]
  · simp [hpos]

/-- Spectral `2 → 2` steepest-ascent optimality of canonical `G.polarFactor`
(`template.tex:861–868`). -/
theorem polarFactor_steepest_ascent {m n : ℕ} (G D : Matrix (Fin m) (Fin n) ℝ)
    (hD : opNorm 2 2 D ≤ 1) :
    Matrix.frobInner G D ≤ Matrix.frobInner G (polarFactor G) := by
  have hS : (Matrix.canonicalThinSVD G).IsCompactSVD G :=
    (Matrix.isOrderedThinSVD_canonicalThinSVD G).1
  rw [frobInner_polarFactor_eq_sum_canonicalThinSVD G, ← frobInner_isCompactSVD_mul_transpose hS]
  exact isCompactSVD_mul_transpose_steepest_ascent hS D hD

/-- Spectral `2 → 2` steepest-descent optimality of canonical `-G.polarFactor` (Muon,
`template.tex:861–868`). -/
theorem neg_polarFactor_steepest_descent {m n : ℕ} (G D : Matrix (Fin m) (Fin n) ℝ)
    (hD : opNorm 2 2 D ≤ 1) :
    Matrix.frobInner G (-polarFactor G) ≤ Matrix.frobInner G D := by
  have hneg : opNorm 2 2 (-D) ≤ 1 := by
    rw [opNorm_def, toLpCLM_neg, norm_neg, ← opNorm_def]
    exact hD
  have h1 := polarFactor_steepest_ascent G (-D) hneg
  rw [Matrix.frobInner_neg_right] at h1 ⊢
  linarith

end SignAndMuon

end Papers.arxiv_2603_09952
