module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, "Feature Normalization under
   Finite Training Budgets", arXiv:2610.16845 (v1), https://arxiv.org/abs/2610.16845. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16845.StochasticMoments

/-! # Paths to a Shared Least-Squares Solution (`arXiv:2610.16845v1`, Appendix E.4)
200-row dataset `(98, 2, 98, 2)`, Gram `diag(1/4, 49/2500)`, OLS `![1, 1]`, gradient paths
(`η_U = 2/5`, `η_S = 1/10`), decreasing loss, convergence, and step-20 separation. -/

public section
namespace Papers.arxiv_2610_16845
open Filter
open scoped Topology Matrix

/-- Binary cell `(I_i, J_i) ∈ Bool × Bool` for the 200-row dataset (`main.tex:1966-1969`). -/
def olsCell (i : Fin 200) : Bool × Bool :=
  if i.val < 98 then (false, false) else if i.val < 100 then (false, true)
  else if i.val < 198 then (true, false) else (true, true)

private lemma sum_olsCell {M : Type*} [AddCommMonoid M] (f : Bool × Bool → M) :
    ∑ i : Fin 200, f (olsCell i) = 98 • f (false, false) + 2 • f (false, true) +
      98 • f (true, false) + 2 • f (true, true) := by
  let g (k : ℕ) := if k < 98 then (false, false) else if k < 100 then (false, true)
    else if k < 198 then (true, false) else (true, true)
  have hb (a m : ℕ) (c : Bool × Bool) (hc : ∀ k < m, g (a + k) = c) :
      ∑ k ∈ Finset.range m, f (g (a + k)) = m • f c :=
    (Finset.sum_congr rfl fun k hk ↦ by rw [hc k (Finset.mem_range.mp hk)]).trans (by simp)
  change ∑ i : Fin 200, f (g i.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (g k)), show (200 : ℕ) = 198 + 2 from rfl,
    Finset.sum_range_add, show (198 : ℕ) = 100 + 98 from rfl, Finset.sum_range_add,
    show (100 : ℕ) = 98 + 2 from rfl, Finset.sum_range_add,
    show ∑ k ∈ Finset.range 98, f (g k) = 98 • f (false, false) from by
      simpa using hb 0 98 (false, false) fun k hk ↦ by simp [g, hk],
    hb 98 2 (false, true) (fun k hk ↦ by simp only [g]; split_ifs <;> first | rfl | omega),
    hb 100 98 (true, false) (fun k hk ↦ by simp only [g]; split_ifs <;> first | rfl | omega),
    hb 198 2 (true, true) (fun k hk ↦ by simp only [g]; split_ifs <;> first | rfl | omega)]

/-- Exact counts `(98, 2, 98, 2)` of the four binary cells `(I, J)` in `olsCell`. -/
theorem olsCell_counts :
    (Finset.univ.filter fun i : Fin 200 ↦ olsCell i = (false, false)).card = 98 ∧
      (Finset.univ.filter fun i : Fin 200 ↦ olsCell i = (false, true)).card = 2 ∧
      (Finset.univ.filter fun i : Fin 200 ↦ olsCell i = (true, false)).card = 98 ∧
      (Finset.univ.filter fun i : Fin 200 ↦ olsCell i = (true, true)).card = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [Finset.card_filter, sum_olsCell (fun c ↦ if c = _ then (1 : ℕ) else 0)]; simp

/-- Centered binary design matrix `X ∈ ℝ^{200 × 2}` centered by `(1/2, 1/50)`. -/
noncomputable def olsCenteredDesign : Matrix (Fin 200) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then (if (olsCell i).1 then 1 else 0) - 1 / 2
    else (if (olsCell i).2 then 1 else 0) - 1 / 50

private lemma sum_olsCentered (g : ℝ → ℝ → ℝ) :
    ∑ i : Fin 200, g (olsCenteredDesign i 0) (olsCenteredDesign i 1) =
      98 * g (-1 / 2) (-1 / 50) + 2 * g (-1 / 2) (49 / 50) +
        98 * g (1 / 2) (-1 / 50) + 2 * g (1 / 2) (49 / 50) := by
  have h (i : Fin 200) : g (olsCenteredDesign i 0) (olsCenteredDesign i 1) =
      g ((if (olsCell i).1 then 1 else 0) - 1 / 2) ((if (olsCell i).2 then 1 else 0) - 1 / 50) :=
    by simp [olsCenteredDesign, Matrix.of_apply, show (1 : Fin 2) ≠ 0 by decide]
  rw [Finset.sum_congr rfl fun i _ ↦ h i, sum_olsCell (fun c ↦
    g ((if c.1 then 1 else 0) - 1 / 2) ((if c.2 then 1 else 0) - 1 / 50))]; norm_num

/-- Sample means of the raw binary columns equal `(1/2, 1/50)` (`main.tex:1969`). -/
theorem olsBinary_sample_means :
    (1 / 200 : ℝ) * (∑ i : Fin 200, if (olsCell i).1 then (1 : ℝ) else 0) = 1 / 2 ∧
      (1 / 200 : ℝ) * (∑ i : Fin 200, if (olsCell i).2 then (1 : ℝ) else 0) = 1 / 50 := by
  constructor <;> [rw [sum_olsCell (fun c ↦ if c.1 then (1 : ℝ) else 0)];
    rw [sum_olsCell (fun c ↦ if c.2 then (1 : ℝ) else 0)]] <;> norm_num

/-- Noiseless linear response `y = x_C + x_R` (`main.tex:1969-1970`). -/
noncomputable def olsTarget (i : Fin 200) : ℝ := olsCenteredDesign i 0 + olsCenteredDesign i 1

/-- Empirical Gram matrix `Xᵀ X / 200 = diag(1/4, 0.0196)` (`main.tex:1970-1971`). -/
theorem olsEmpiricalGram_eq :
    (1 / 200 : ℝ) • (olsCenteredDesignᵀ * olsCenteredDesign) =
      Matrix.diagonal ![1 / 4, 49 / 2500] := by
  ext r c; rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1) with rfl | rfl <;>
    rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl <;>
    simp only [Matrix.transpose_apply]
  · rw [Matrix.diagonal_apply_eq, sum_olsCentered (fun x _ ↦ x * x)]; norm_num
  · rw [Matrix.diagonal_apply_ne _ (by decide), sum_olsCentered (fun x y ↦ x * y)]; norm_num
  · rw [Matrix.diagonal_apply_ne _ (by decide), sum_olsCentered (fun x y ↦ y * x)]; norm_num
  · rw [Matrix.diagonal_apply_eq, sum_olsCentered (fun _ y ↦ y * y)]; norm_num

/-- Empirical half squared loss `(1 / 400) ∑_i ((X β)_i - y_i)²` (`main.tex:1972-1973`). -/
noncomputable def olsEmpiricalLoss (β : Fin 2 → ℝ) : ℝ :=
  (1 / 400 : ℝ) * ∑ i : Fin 200, ((olsCenteredDesign *ᵥ β) i - olsTarget i) ^ 2

/-- Exact diagonal quadratic form of `olsEmpiricalLoss` (`main.tex:1970-1973`). -/
theorem olsEmpiricalLoss_eq (β : Fin 2 → ℝ) :
    olsEmpiricalLoss β = (1 / 8 : ℝ) * (β 0 - 1) ^ 2 + (49 / 5000 : ℝ) * (β 1 - 1) ^ 2 := by
  rw [olsEmpiricalLoss, Finset.sum_congr rfl (g := fun i ↦ (olsCenteredDesign i 0 * (β 0 - 1) +
      olsCenteredDesign i 1 * (β 1 - 1)) ^ 2) fun i _ ↦ by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, olsTarget]; ring,
    sum_olsCentered (fun x y ↦ (x * (β 0 - 1) + y * (β 1 - 1)) ^ 2)]; ring

attribute [irreducible] olsEmpiricalLoss

/-- `![1, 1]` is the unique global minimizer of `olsEmpiricalLoss` (`main.tex:1971`). -/
theorem olsUniqueMinimizer :
    olsEmpiricalLoss ![1, 1] = 0 ∧ ∀ β : Fin 2 → ℝ, olsEmpiricalLoss β = 0 ↔ β = ![1, 1] := by
  have h0 : olsEmpiricalLoss ![1, 1] = 0 := by simp [olsEmpiricalLoss_eq]
  refine ⟨h0, fun β ↦ ⟨fun hβ ↦ ?_, fun hβ ↦ hβ ▸ h0⟩⟩; rw [olsEmpiricalLoss_eq] at hβ
  have hb0 : β 0 = 1 := by nlinarith [sq_nonneg (β 0 - 1), sq_nonneg (β 1 - 1)]
  have hb1 : β 1 = 1 := by nlinarith [sq_nonneg (β 0 - 1), sq_nonneg (β 1 - 1)]
  ext i; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hb0, hb1]

/-- Full gradient of empirical half squared loss `(1 / 200) Xᵀ (X β - y)`. -/
noncomputable def olsLossGradient (β : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (1 / 200 : ℝ) • (olsCenteredDesignᵀ *ᵥ (olsCenteredDesign *ᵥ β - olsTarget))

/-- Exact diagonal form `diag(1/4, 49/2500) (β - ![1, 1])` of `olsLossGradient`. -/
theorem olsLossGradient_eq (β : Fin 2 → ℝ) :
    olsLossGradient β = Matrix.diagonal ![1 / 4, 49 / 2500] *ᵥ (β - ![1, 1]) := by
  ext j; simp only [olsLossGradient, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Pi.sub_apply, olsTarget, Fin.sum_univ_two, Matrix.diagonal_apply]
  have hs (c : Fin 2) : ∑ i : Fin 200, olsCenteredDesign i c * (olsCenteredDesign i 0 * β 0 +
      olsCenteredDesign i 1 * β 1 - (olsCenteredDesign i 0 + olsCenteredDesign i 1)) =
      ∑ i : Fin 200, olsCenteredDesign i c * (olsCenteredDesign i 0 * (β 0 - 1) +
        olsCenteredDesign i 1 * (β 1 - 1)) := Finset.sum_congr rfl fun i _ ↦ by ring
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;>
    [rw [hs 0, sum_olsCentered (fun x y ↦ x * (x * (β 0 - 1) + y * (β 1 - 1)))];
     rw [hs 1, sum_olsCentered (fun x y ↦ y * (x * (β 0 - 1) + y * (β 1 - 1)))]] <;> simp <;> ring

/-- Full-gradient learning rate (`η_U = 2/5 = 0.4`, `η_S = 1/10 = 0.1`, `main.tex:1973-1974`). -/
noncomputable def olsLearningRate : FeatureScaling → ℝ
  | .unscaled => 2 / 5 | .standardized => 1 / 10

/-- Full-gradient trajectory `β_A(k)` initialized at `0` (`main.tex:1971-1975`). -/
noncomputable def olsPath (A : FeatureScaling) : ℕ → Fin 2 → ℝ
  | 0 => 0
  | k + 1 => olsPath A k - olsLearningRate A •
      (Matrix.diagonal (precondDiag (1 / 50) A) *ᵥ olsLossGradient (olsPath A k))

/-- Closed-form unscaled trajectory `β_U(k) = (1 - (9/10)^k, 1 - (6201/6250)^k)`. -/
theorem olsPath_unscaled_eq (k : ℕ) :
    olsPath .unscaled k 0 = 1 - (9 / 10 : ℝ) ^ k ∧
      olsPath .unscaled k 1 = 1 - (6201 / 6250 : ℝ) ^ k := by
  induction k with | zero => simp [olsPath] | succ k ih =>
    simp only [olsPath, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, olsLossGradient_eq,
      Matrix.mulVec_diagonal, precondDiag_unscaled_zero, precondDiag_unscaled_one, olsLearningRate,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
    rw [ih.1, ih.2]; constructor <;> ring

/-- Closed-form standardized trajectory `β_S(k) = (1 - (9/10)^k, 1 - (9/10)^k)`. -/
theorem olsPath_standardized_eq (k : ℕ) :
    olsPath .standardized k 0 = 1 - (9 / 10 : ℝ) ^ k ∧
      olsPath .standardized k 1 = 1 - (9 / 10 : ℝ) ^ k := by
  induction k with | zero => simp [olsPath] | succ k ih =>
    simp only [olsPath, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, olsLossGradient_eq,
      Matrix.mulVec_diagonal, precondDiag_standardized_zero, precondDiag_standardized_one,
      olsLearningRate, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      rareVar_def]; rw [ih.1, ih.2]; constructor <;> norm_num <;> ring

/-- Training loss strictly decreases at every update along both paths (`main.tex:1981`). -/
theorem olsEmpiricalLoss_olsPath_strictAnti (A : FeatureScaling) :
    StrictAnti (fun k ↦ olsEmpiricalLoss (olsPath A k)) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  have hd (r : ℝ) (h0 : 0 < r) (h1 : r < 1) : (r ^ (k + 1)) ^ 2 < (r ^ k) ^ 2 := by
    have : r ^ 2 < 1 := by nlinarith
    rw [pow_succ r k, mul_pow]
    nlinarith [sq_pos_of_pos (pow_pos h0 k)]
  rw [olsEmpiricalLoss_eq, olsEmpiricalLoss_eq]; cases A
  · rw [(olsPath_unscaled_eq k).1, (olsPath_unscaled_eq k).2, (olsPath_unscaled_eq (k + 1)).1,
      (olsPath_unscaled_eq (k + 1)).2]
    linarith [hd (9 / 10) (by norm_num) (by norm_num), hd (6201 / 6250) (by norm_num) (by norm_num)]
  · rw [(olsPath_standardized_eq k).1, (olsPath_standardized_eq k).2,
      (olsPath_standardized_eq (k + 1)).1, (olsPath_standardized_eq (k + 1)).2]
    linarith [hd (9 / 10) (by norm_num) (by norm_num)]

/-- Convergence of both trajectories to `![1, 1]` and zero training loss (`main.tex:1981-1982`). -/
theorem tendsto_olsPath (A : FeatureScaling) :
    Tendsto (olsPath A) atTop (nhds ![1, 1]) ∧
      Tendsto (fun k ↦ olsEmpiricalLoss (olsPath A k)) atTop (nhds 0) := by
  have hT (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) : Tendsto (fun k : ℕ ↦ 1 - r ^ k) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)
  have hp : Tendsto (olsPath A) atTop (nhds ![1, 1]) := by
    rw [tendsto_pi_nhds]; intro j
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;> cases A
    · simpa [(olsPath_unscaled_eq _).1] using hT (9 / 10) (by norm_num) (by norm_num)
    · simpa [(olsPath_standardized_eq _).1] using hT (9 / 10) (by norm_num) (by norm_num)
    · simpa [(olsPath_unscaled_eq _).2] using hT (6201 / 6250) (by norm_num) (by norm_num)
    · simpa [(olsPath_standardized_eq _).2] using hT (9 / 10) (by norm_num) (by norm_num)
  refine ⟨hp, ?_⟩
  rw [show (fun k ↦ olsEmpiricalLoss (olsPath A k)) = fun k ↦ (1 / 8 : ℝ) * (olsPath A k 0 - 1) ^ 2
    + (49 / 5000 : ℝ) * (olsPath A k 1 - 1) ^ 2 from funext fun k ↦ olsEmpiricalLoss_eq _]
  have h0 := (tendsto_pi_nhds.mp hp) 0; have h1 := (tendsto_pi_nhds.mp hp) 1
  simpa using ((tendsto_const_nhds (x := (1 / 8 : ℝ))).mul ((h0.sub (tendsto_const_nhds
    (x := (1 : ℝ)))).pow 2)).add ((tendsto_const_nhds (x := (49 / 5000 : ℝ))).mul
      ((h1.sub (tendsto_const_nhds (x := (1 : ℝ)))).pow 2))

/-- Update-20 separation (`main.tex:1977-1979`): `β_U(20) 1 < 0.15 < 0.87 < β_S(20) 1`. -/
theorem olsPath_step20_separation :
    (0.87 : ℝ) < olsPath .unscaled 20 0 ∧ olsPath .unscaled 20 0 < 0.88 ∧
      olsPath .standardized 20 0 = olsPath .unscaled 20 0 ∧
      (0.14 : ℝ) < olsPath .unscaled 20 1 ∧ olsPath .unscaled 20 1 < (0.15 : ℝ) ∧
      (0.87 : ℝ) < olsPath .standardized 20 1 ∧ olsPath .standardized 20 1 < 0.88 := by
  rw [(olsPath_unscaled_eq 20).1, (olsPath_unscaled_eq 20).2,
    (olsPath_standardized_eq 20).1, (olsPath_standardized_eq 20).2]; norm_num
end Papers.arxiv_2610_16845
