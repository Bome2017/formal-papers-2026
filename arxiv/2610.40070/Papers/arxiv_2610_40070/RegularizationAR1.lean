module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Naepels, Paul Freulon, Victor M.
   Panaretos, "Graphical Modeling from Marginal Information via Optimal Transport",
   arXiv:2610.40070 (v1), https://arxiv.org/abs/2610.40070v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40070.KKT
public import Papers.arxiv_2610_40070.GaussianMarkov

import TauCeti.Analysis.Matrix.PosDef

/-!
# Joint Homogeneity and AR(1) Path-Graph Regularization

This module formalizes the joint scaling homogeneity and the AR(1) path-graph closed form from
Section 4.4 (`subsec:choice-epsilon`) of *Graphical Modeling from Marginal Information via Optimal
Transport* (`arXiv:2610.40070v1`):

* Joint homogeneity of `weightedSolution` and `graphSolution` under simultaneous positive scaling
  of the marginal covariances and the entropic regularization parameter `ε`
  (`weightedSolution_smul_both`, `graphSolution_smul_both`).
* Exact AR(1) covariance `ar1CovMat` and tridiagonal precision `ar1PrecMat` for the path graph
  `bandedGraph p 1` with scalar marginals `σ² I_d`.

## Main declarations

* `weightedSolution_smul_both`, `graphSolution_smul_both`
* `ar1CovMat`, `ar1PrecMat`, `ar1PrecMat_mul_ar1CovMat`, `ar1PrecMat_posDef`, `ar1CovMat_posDef`,
  `graphSolution_path_eq_ar1CovMat`

## Source correspondence

* Section 4.4 (`multimargins_main.tex:538-554`, `subsec:choice-epsilon`): joint homogeneity and
  AR(1) path-graph closed form.

## Formalization notes

None.
-/

namespace Papers.arxiv_2610_40070

open Matrix

public section

/-! ### Joint Homogeneity in Marginals and Regularization -/

private lemma inv_smul_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.PosDef) {c : ℝ} (hc : c ≠ 0) :
    (c • C)⁻¹ = c⁻¹ • C⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hC.det_pos.ne')]

/-- Joint homogeneity of `weightedSolution` in `(S, ε)` (`subsec:choice-epsilon`): scaling both the
marginal covariances `S` and the regularization parameter `ε` by `c > 0` scales the optimal
covariance solution by `c`. -/
theorem weightedSolution_smul_both {p d : ℕ} (w : WeightTuple p d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hS : ∀ i, (S i).PosDef) :
    weightedSolution w (fun i ↦ c • S i) (c * ε) = c • weightedSolution w S ε := by
  symm
  set C := weightedSolution w S ε
  have hC_pd : C.PosDef := weightedSolution_posDef w hε hS
  have hC_diag : blockDiag C = S := weightedSolution_blockDiag w hε hS
  have hcε : 0 < c * ε := mul_pos hc hε
  have hcS : ∀ i, (c • S i).PosDef := fun i ↦ (hS i).smul hc
  have hcC_pd : (c • C).PosDef := hC_pd.smul hc
  have hcC_mem : c • C ∈ CovConstraintSet (fun i ↦ c • S i) := by
    refine mem_covConstraintSet_iff.mpr ⟨hcC_pd.posSemidef, ?_⟩
    rw [blockDiag_smul, hC_diag]
    rfl
  obtain ⟨Λ, hΛ_symm, _, hkkt, _, _⟩ := exists_kkt_weightedSolution w hε hS
  refine weightedSolution_of_kkt w hcε hcS hcC_mem hcC_pd ⟨Λ, hΛ_symm, ?_⟩
  rw [inv_smul_of_posDef hC_pd hc.ne', smul_smul]
  have hscalar : (c * ε) * c⁻¹ = ε := by field_simp [hc.ne']
  rw [hscalar, hkkt]

/-- Joint homogeneity of `graphSolution` in `(S, ε)` (`subsec:choice-epsilon`). -/
theorem graphSolution_smul_both {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hS : ∀ i, (S i).PosDef) :
    graphSolution G (fun i ↦ c • S i) (c * ε) = c • graphSolution G S ε := by
  rw [graphSolution_def, graphSolution_def]
  exact weightedSolution_smul_both (defaultGraphWeights G d) hc hε hS

/-! ### AR(1) Path Graph Closed Form -/

/-- Stationary AR(1) covariance matrix `C_{ij} = \sigma^2 \rho^{|i-j|} I_d`. -/
noncomputable def ar1CovMat (p d : ℕ) (σSq ρ : ℝ) :
    Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ :=
  Matrix.of fun (i, a) (j, b) ↦ if a = b then σSq * ρ ^ Nat.dist i.1 j.1 else 0

lemma ar1CovMat_def (p d : ℕ) (σSq ρ : ℝ) :
    ar1CovMat p d σSq ρ =
      Matrix.of fun (i, a) (j, b) ↦ if a = b then σSq * ρ ^ Nat.dist i.1 j.1 else 0 := by
  rfl

@[simp]
lemma ar1CovMat_apply (p d : ℕ) (σSq ρ : ℝ) (i j : Fin p) (a b : Fin d) :
    ar1CovMat p d σSq ρ (i, a) (j, b) =
      if a = b then σSq * ρ ^ Nat.dist i.1 j.1 else 0 := by
  rfl

lemma ar1CovMat_isSymm (p d : ℕ) (σSq ρ : ℝ) : (ar1CovMat p d σSq ρ).IsSymm := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.transpose_apply, ar1CovMat_apply]
  by_cases hab : a = b
  · subst hab
    simp [Nat.dist_comm]
  · simp [hab, Ne.symm hab]

lemma blockDiag_ar1CovMat (p d : ℕ) (σSq ρ : ℝ) :
    blockDiag (ar1CovMat p d σSq ρ) = fun _ ↦ σSq • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i a b
  simp only [blockDiag_apply, ar1CovMat_apply, Nat.dist_self, pow_zero, mul_one,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

private def ar1PrecScalar (p : ℕ) (ρ : ℝ) (i j : Fin p) : ℝ :=
  if i = j then (if 0 < i.1 ∧ i.1 + 1 < p then 1 + ρ ^ 2 else 1)
  else if Nat.dist i.1 j.1 = 1 then -ρ else 0

/-- Tridiagonal AR(1) precision matrix corresponding to `ar1CovMat p d σSq ρ` for `2 ≤ p`. -/
noncomputable def ar1PrecMat (p d : ℕ) (σSq ρ : ℝ) :
    Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ :=
  Matrix.of fun (i, a) (j, b) ↦
    if a = b then (σSq * (1 - ρ ^ 2))⁻¹ * ar1PrecScalar p ρ i j else 0

lemma ar1PrecMat_def (p d : ℕ) (σSq ρ : ℝ) :
    ar1PrecMat p d σSq ρ =
      Matrix.of fun (i, a) (j, b) ↦
        if a = b then (σSq * (1 - ρ ^ 2))⁻¹ *
          (if i = j then (if 0 < i.1 ∧ i.1 + 1 < p then 1 + ρ ^ 2 else 1)
           else if Nat.dist i.1 j.1 = 1 then -ρ else 0)
        else 0 := by
  rfl

@[simp]
lemma ar1PrecMat_apply (p d : ℕ) (σSq ρ : ℝ) (i j : Fin p) (a b : Fin d) :
    ar1PrecMat p d σSq ρ (i, a) (j, b) =
      if a = b then (σSq * (1 - ρ ^ 2))⁻¹ *
        (if i = j then (if 0 < i.1 ∧ i.1 + 1 < p then 1 + ρ ^ 2 else 1)
         else if Nat.dist i.1 j.1 = 1 then -ρ else 0)
      else 0 := by
  rfl

lemma ar1PrecMat_isSymm (p d : ℕ) (σSq ρ : ℝ) : (ar1PrecMat p d σSq ρ).IsSymm := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.transpose_apply, ar1PrecMat_apply]
  by_cases hab : a = b
  · subst hab
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, Nat.dist_comm]
  · simp [hab, Ne.symm hab]

private lemma ar1PrecScalar_sum_mul_pow {p : ℕ} (hp : 2 ≤ p) (ρ : ℝ) (i j : Fin p) :
    ∑ k : Fin p, ar1PrecScalar p ρ i k * ρ ^ Nat.dist k.1 j.1 =
      if i = j then 1 - ρ ^ 2 else 0 := by
  have hsum_single : ∀ (k₀ : Fin p) (f : Fin p → ℝ),
      (∑ k : Fin p, if k = k₀ then f k else 0) = f k₀ := fun k₀ f ↦ by
    rw [Finset.sum_eq_single k₀] <;> simp_all
  by_cases hi0 : i.1 = 0
  · let k₁ : Fin p := ⟨1, by omega⟩
    have hik1 : i ≠ k₁ := Fin.ne_of_val_ne (by dsimp [k₁]; omega)
    have hk1_dist : Nat.dist i.1 k₁.1 = 1 := by
      simp [Nat.dist_eq_max_sub_min, hi0, k₁]
    have hsplit : ∀ k : Fin p,
        ar1PrecScalar p ρ i k * ρ ^ Nat.dist k.1 j.1 =
          (if k = i then ρ ^ Nat.dist i.1 j.1 else 0) +
          (if k = k₁ then (-ρ) * ρ ^ Nat.dist k₁.1 j.1 else 0) := by
      intro k
      by_cases hki : k = i
      · rw [hki]
        simp [ar1PrecScalar, hi0, hik1]
      · by_cases hk1 : k = k₁
        · rw [hk1]
          simp [ar1PrecScalar, hik1, hik1.symm, hk1_dist]
        · have hdist : Nat.dist i.1 k.1 ≠ 1 := by
            rw [Nat.dist_eq_max_sub_min]
            intro h
            apply hk1
            ext
            have : k.1 ≠ i.1 := fun h0 ↦ hki (Fin.ext h0)
            dsimp [k₁]
            omega
          rw [ar1PrecScalar, ite_eq_right (Ne.symm hki), ite_eq_right hdist, zero_mul,
            ite_eq_right hki, ite_eq_right hk1, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib, hsum_single]
    by_cases hij : i = j
    · subst hij
      have hd1 : Nat.dist k₁.1 i.1 = 1 := by rw [Nat.dist_comm]; exact hk1_dist
      simp [hd1]
      ring
    · have hj0 : 0 < j.1 := by
        have : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm)
        omega
      have hdist1 : Nat.dist i.1 j.1 = j.1 := by simp [Nat.dist_eq_max_sub_min, hi0]
      have hdist2 : Nat.dist k₁.1 j.1 = j.1 - 1 := by
        rw [Nat.dist_eq_max_sub_min]; dsimp [k₁]; omega
      rw [hdist1, hdist2, ite_eq_right hij]
      conv_lhs =>
        lhs
        rw [show j.1 = (j.1 - 1) + 1 by omega, pow_succ']
      ring
  · by_cases hip : i.1 + 1 = p
    · let k₀ : Fin p := ⟨i.1 - 1, by omega⟩
      have hik0 : i ≠ k₀ := Fin.ne_of_val_ne (by dsimp [k₀]; omega)
      have hk0_dist : Nat.dist i.1 k₀.1 = 1 := by
        rw [Nat.dist_eq_max_sub_min]; dsimp [k₀]; omega
      have hsplit : ∀ k : Fin p,
          ar1PrecScalar p ρ i k * ρ ^ Nat.dist k.1 j.1 =
            (if k = i then ρ ^ Nat.dist i.1 j.1 else 0) +
            (if k = k₀ then (-ρ) * ρ ^ Nat.dist k₀.1 j.1 else 0) := by
        intro k
        by_cases hki : k = i
        · rw [hki]
          simp [ar1PrecScalar, hip, hik0]
        · by_cases hk0 : k = k₀
          · rw [hk0]
            simp [ar1PrecScalar, hik0, hik0.symm, hk0_dist]
          · have hdist : Nat.dist i.1 k.1 ≠ 1 := by
              rw [Nat.dist_eq_max_sub_min]
              intro h
              apply hk0
              ext
              have hkne : k.1 ≠ i.1 := fun h0 ↦ hki (Fin.ext h0)
              have hklt : k.1 < p := k.isLt
              dsimp [k₀]
              omega
            rw [ar1PrecScalar, ite_eq_right (Ne.symm hki), ite_eq_right hdist, zero_mul,
              ite_eq_right hki, ite_eq_right hk0, add_zero]
      simp_rw [hsplit, Finset.sum_add_distrib, hsum_single]
      by_cases hij : i = j
      · subst hij
        have hd1 : Nat.dist k₀.1 i.1 = 1 := by rw [Nat.dist_comm]; exact hk0_dist
        simp [hd1]
        ring
      · have hj_lt : j.1 < i.1 := by
          have : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm)
          have := j.isLt
          omega
        have hdist1 : Nat.dist i.1 j.1 = i.1 - j.1 := by
          rw [Nat.dist_eq_max_sub_min]; omega
        have hdist2 : Nat.dist k₀.1 j.1 = i.1 - j.1 - 1 := by
          rw [Nat.dist_eq_max_sub_min]; dsimp [k₀]; omega
        rw [hdist1, hdist2, ite_eq_right hij]
        conv_lhs =>
          lhs
          rw [show i.1 - j.1 = (i.1 - j.1 - 1) + 1 by omega, pow_succ']
        ring
    · have hi_mid : 0 < i.1 ∧ i.1 + 1 < p := ⟨by omega, by omega⟩
      let k₀ : Fin p := ⟨i.1 - 1, by omega⟩
      let k₁ : Fin p := ⟨i.1 + 1, by omega⟩
      have hik0 : i ≠ k₀ := Fin.ne_of_val_ne (by dsimp [k₀]; omega)
      have hik1 : i ≠ k₁ := Fin.ne_of_val_ne (by dsimp [k₁]; omega)
      have hk0k1 : k₀ ≠ k₁ := Fin.ne_of_val_ne (by dsimp [k₀, k₁]; omega)
      have hk0_dist : Nat.dist i.1 k₀.1 = 1 := by
        rw [Nat.dist_eq_max_sub_min]; dsimp [k₀]; omega
      have hk1_dist : Nat.dist i.1 k₁.1 = 1 := by
        rw [Nat.dist_eq_max_sub_min]; dsimp [k₁]; omega
      have hsplit : ∀ k : Fin p,
          ar1PrecScalar p ρ i k * ρ ^ Nat.dist k.1 j.1 =
            (if k = i then (1 + ρ ^ 2) * ρ ^ Nat.dist i.1 j.1 else 0) +
            (if k = k₀ then (-ρ) * ρ ^ Nat.dist k₀.1 j.1 else 0) +
            (if k = k₁ then (-ρ) * ρ ^ Nat.dist k₁.1 j.1 else 0) := by
        intro k
        by_cases hki : k = i
        · rw [hki]
          simp [ar1PrecScalar, hi_mid, hik0, hik1]
        · by_cases hk0 : k = k₀
          · rw [hk0]
            simp [ar1PrecScalar, hik0, hik0.symm, hk0k1, hk0_dist]
          · by_cases hk1 : k = k₁
            · rw [hk1]
              simp [ar1PrecScalar, hik1, hik1.symm, hk0k1.symm, hk1_dist]
            · have hdist : Nat.dist i.1 k.1 ≠ 1 := by
                rw [Nat.dist_eq_max_sub_min]
                intro h
                have hkne : k.1 ≠ i.1 := fun h0 ↦ hki (Fin.ext h0)
                by_cases hklt : k.1 < i.1
                · exact hk0 (Fin.ext (by dsimp [k₀]; omega))
                · exact hk1 (Fin.ext (by dsimp [k₁]; omega))
              rw [ar1PrecScalar, ite_eq_right (Ne.symm hki), ite_eq_right hdist, zero_mul,
                ite_eq_right hki, ite_eq_right hk0, ite_eq_right hk1]
              ring
      simp_rw [hsplit, Finset.sum_add_distrib, hsum_single]
      by_cases hij : i = j
      · subst hij
        have hd0 : Nat.dist k₀.1 i.1 = 1 := by rw [Nat.dist_comm]; exact hk0_dist
        have hd1 : Nat.dist k₁.1 i.1 = 1 := by rw [Nat.dist_comm]; exact hk1_dist
        simp [hd0, hd1]
        ring
      · rw [ite_eq_right hij]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · have hd1 : Nat.dist i.1 j.1 = j.1 - i.1 := by rw [Nat.dist_eq_max_sub_min]; omega
          have hd0 : Nat.dist k₀.1 j.1 = (j.1 - i.1) + 1 := by
            rw [Nat.dist_eq_max_sub_min]; dsimp [k₀]; omega
          have hd2 : Nat.dist k₁.1 j.1 = (j.1 - i.1) - 1 := by
            rw [Nat.dist_eq_max_sub_min]; dsimp [k₁]; omega
          rw [hd1, hd0, hd2]
          set m := j.1 - i.1 - 1
          have hm1 : j.1 - i.1 = m + 1 := by omega
          rw [hm1]
          have hp1 : ρ ^ (m + 1) = ρ ^ m * ρ := pow_succ ρ m
          have hp2 : ρ ^ (m + 1 + 1) = ρ ^ m * ρ ^ 2 := by
            rw [pow_succ, pow_succ]; ring
          rw [hp1, hp2]
          ring
        · have hd1 : Nat.dist i.1 j.1 = i.1 - j.1 := by rw [Nat.dist_eq_max_sub_min]; omega
          have hd0 : Nat.dist k₀.1 j.1 = (i.1 - j.1) - 1 := by
            rw [Nat.dist_eq_max_sub_min]; dsimp [k₀]; omega
          have hd2 : Nat.dist k₁.1 j.1 = (i.1 - j.1) + 1 := by
            rw [Nat.dist_eq_max_sub_min]; dsimp [k₁]; omega
          rw [hd1, hd0, hd2]
          set m := i.1 - j.1 - 1
          have hm1 : i.1 - j.1 = m + 1 := by omega
          rw [hm1]
          have hp1 : ρ ^ (m + 1) = ρ ^ m * ρ := pow_succ ρ m
          have hp2 : ρ ^ (m + 1 + 1) = ρ ^ m * ρ ^ 2 := by
            rw [pow_succ, pow_succ]; ring
          rw [hp1, hp2]
          ring

/-- Matrix-inverse product identity `ar1PrecMat * ar1CovMat = 1` for `2 ≤ p`, `σSq ≠ 0`, and
`ρ ^ 2 ≠ 1` (`subsec:choice-epsilon`). -/
theorem ar1PrecMat_mul_ar1CovMat {p d : ℕ} (hp : 2 ≤ p) {σSq ρ : ℝ}
    (hσ : σSq ≠ 0) (hρ : ρ ^ 2 ≠ 1) :
    ar1PrecMat p d σSq ρ * ar1CovMat p d σSq ρ = 1 := by
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := sub_ne_zero.mpr hρ.symm
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, ar1PrecMat_apply, ar1CovMat_apply,
    Matrix.one_apply, Prod.mk.injEq]
  change (∑ k : Fin p, ∑ c : Fin d,
    (if a = c then (σSq * (1 - ρ ^ 2))⁻¹ * ar1PrecScalar p ρ i k else 0) *
      (if c = b then σSq * ρ ^ Nat.dist k.1 j.1 else 0)) = if i = j ∧ a = b then 1 else 0
  by_cases hab : a = b
  · subst hab
    have hc : ∀ k : Fin p,
        (∑ c : Fin d, (if a = c then (σSq * (1 - ρ ^ 2))⁻¹ * ar1PrecScalar p ρ i k else 0) *
          (if c = a then σSq * ρ ^ Nat.dist k.1 j.1 else 0)) =
          (1 - ρ ^ 2)⁻¹ * (ar1PrecScalar p ρ i k * ρ ^ Nat.dist k.1 j.1) := fun k ↦ by
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte]
        field_simp [hσ, h1ρ]
      · intro c _ hca; simp [hca]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hc, ← Finset.mul_sum, ar1PrecScalar_sum_mul_pow hp ρ i j, and_true]
    split_ifs with hij
    · simp [inv_mul_cancel₀ h1ρ]
    · simp
  · have hc0 : ∀ k : Fin p, ∀ c : Fin d,
        (if a = c then (σSq * (1 - ρ ^ 2))⁻¹ * ar1PrecScalar p ρ i k else 0) *
          (if c = b then σSq * ρ ^ Nat.dist k.1 j.1 else 0) = 0 := fun k c ↦ by
      split_ifs with hac hcb
      · exact absurd (hac.trans hcb) hab
      · ring
      · ring
      · ring
    rw [Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ hc0 k c]
    simp [hab]

private lemma ar1PrecScalar_quad {p : ℕ} (hp : 2 ≤ p) (ρ : ℝ) (y : Fin p → ℝ) :
    ∑ i : Fin p, ∑ j : Fin p, y i * ar1PrecScalar p ρ i j * y j =
      (1 - ρ ^ 2) * y ⟨0, by omega⟩ ^ 2 +
        ∑ k : Fin (p - 1), (ρ * y ⟨k.1, by omega⟩ - y ⟨k.1 + 1, by omega⟩) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hm_eq : m + 1 - 1 = m := Nat.succ_sub_one m
  have hdiag_split : ∀ i : Fin (m + 1),
      (if 0 < i.1 ∧ i.1 + 1 < m + 1 then 1 + ρ ^ 2 else 1) =
        (if i.1 = 0 then 1 - ρ ^ 2 else 0) +
        (if i.1 + 1 < m + 1 then ρ ^ 2 else 0) +
        (if 0 < i.1 then 1 else 0) := fun i ↦ by
    have hi := i.isLt
    split_ifs <;> first | omega | ring
  have hsum_split : ∀ i j : Fin (m + 1),
      y i * ar1PrecScalar (m + 1) ρ i j * y j =
        (if i = j then
          (if i.1 = 0 then (1 - ρ ^ 2) * y i ^ 2 else 0) +
          (if i.1 + 1 < m + 1 then ρ ^ 2 * y i ^ 2 else 0) +
          (if 0 < i.1 then y i ^ 2 else 0)
        else 0) +
        (if j.1 = i.1 + 1 then (-ρ) * y i * y j else 0) +
        (if i.1 = j.1 + 1 then (-ρ) * y i * y j else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hji : ¬ i.1 = i.1 + 1 := by omega
      simp only [ar1PrecScalar, ↓reduceIte, hji, add_zero, hdiag_split i]
      split_ifs <;> ring
    · have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      have hdist : Nat.dist i.1 j.1 = 1 ↔ j.1 = i.1 + 1 ∨ i.1 = j.1 + 1 := by
        rw [Nat.dist_eq_max_sub_min]; omega
      by_cases h1 : j.1 = i.1 + 1
      · have h2 : ¬ i.1 = j.1 + 1 := by omega
        have hd : Nat.dist i.1 j.1 = 1 := hdist.mpr (Or.inl h1)
        rw [ar1PrecScalar, ite_eq_right hij, ite_eq_left hd, ite_eq_right hij, ite_eq_left h1,
          ite_eq_right h2]
        ring
      · by_cases h2 : i.1 = j.1 + 1
        · have hd : Nat.dist i.1 j.1 = 1 := hdist.mpr (Or.inr h2)
          rw [ar1PrecScalar, ite_eq_right hij, ite_eq_left hd, ite_eq_right hij, ite_eq_right h1,
            ite_eq_left h2]
          ring
        · have hd : Nat.dist i.1 j.1 ≠ 1 := fun h ↦ by
            rcases hdist.mp h with h | h <;> contradiction
          rw [ar1PrecScalar, ite_eq_right hij, ite_eq_right hd, ite_eq_right hij, ite_eq_right h1,
            ite_eq_right h2]
          ring
  simp_rw [hsum_split, Finset.sum_add_distrib]
  have hdiag : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if i = j then
        (if i.1 = 0 then (1 - ρ ^ 2) * y i ^ 2 else 0) +
        (if i.1 + 1 < m + 1 then ρ ^ 2 * y i ^ 2 else 0) +
        (if 0 < i.1 then y i ^ 2 else 0)
      else 0) =
      (1 - ρ ^ 2) * y ⟨0, by omega⟩ ^ 2 +
      (∑ k : Fin m, ρ ^ 2 * y ⟨k.1, by omega⟩ ^ 2) +
      (∑ k : Fin m, y ⟨k.1 + 1, by omega⟩ ^ 2) := by
    have hinner : ∀ i : Fin (m + 1),
        (∑ j : Fin (m + 1), if i = j then
          (if i.1 = 0 then (1 - ρ ^ 2) * y i ^ 2 else 0) +
          (if i.1 + 1 < m + 1 then ρ ^ 2 * y i ^ 2 else 0) +
          (if 0 < i.1 then y i ^ 2 else 0) else 0) =
          (if i.1 = 0 then (1 - ρ ^ 2) * y i ^ 2 else 0) +
          (if i.1 + 1 < m + 1 then ρ ^ 2 * y i ^ 2 else 0) +
          (if 0 < i.1 then y i ^ 2 else 0) := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner, Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin (m + 1), if i.1 = 0 then (1 - ρ ^ 2) * y i ^ 2 else 0) =
        (1 - ρ ^ 2) * y ⟨0, by omega⟩ ^ 2 := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro i _ hi
        have : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs2 : (∑ i : Fin (m + 1), if i.1 + 1 < m + 1 then ρ ^ 2 * y i ^ 2 else 0) =
        ∑ k : Fin m, ρ ^ 2 * y ⟨k.1, by omega⟩ ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ ((Fin.last m).1 + 1 < m + 1) := by simp
      rw [ite_eq_right hlast, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : (k.castSucc).1 + 1 < m + 1 := by simp [k.isLt]
      rw [ite_eq_left hk]
      rfl
    have hs3 : (∑ i : Fin (m + 1), if 0 < i.1 then y i ^ 2 else 0) =
        ∑ k : Fin m, y ⟨k.1 + 1, by omega⟩ ^ 2 := by
      rw [Fin.sum_univ_succ]
      have h0 : ¬ (0 < (0 : Fin (m + 1)).1) := by simp
      rw [ite_eq_right h0, zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : 0 < (k.succ).1 := by simp
      rw [ite_eq_left hk]
      rfl
    rw [hs1, hs2, hs3]
  have hoff1 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if j.1 = i.1 + 1 then (-ρ) * y i * y j else 0) =
      ∑ k : Fin m, (-ρ) * y ⟨k.1, by omega⟩ * y ⟨k.1 + 1, by omega⟩ := by
    have hinner : ∀ i : Fin (m + 1),
        (∑ j : Fin (m + 1), if j.1 = i.1 + 1 then (-ρ) * y i * y j else 0) =
          if h : i.1 + 1 < m + 1 then (-ρ) * y i * y ⟨i.1 + 1, h⟩ else 0 := fun i ↦ by
      by_cases h : i.1 + 1 < m + 1
      · rw [dite_eq_left h, Finset.sum_eq_single ⟨i.1 + 1, h⟩]
        · simp
        · intro j _ hne
          have : j.1 ≠ i.1 + 1 := fun heq ↦ hne (Fin.ext heq)
          simp [this]
        · intro hi; exact absurd (Finset.mem_univ _) hi
      · rw [dite_eq_right h]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have : j.1 ≠ i.1 + 1 := by have := j.isLt; omega
        simp [this]
    simp_rw [hinner]
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ ((Fin.last m).1 + 1 < m + 1) := by simp
    rw [dite_eq_right hlast, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (k.castSucc).1 + 1 < m + 1 := by simp [k.isLt]
    rw [dite_eq_left hk]
    rfl
  have hoff2 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if i.1 = j.1 + 1 then (-ρ) * y i * y j else 0) =
      ∑ k : Fin m, (-ρ) * y ⟨k.1, by omega⟩ * y ⟨k.1 + 1, by omega⟩ := by
    rw [Finset.sum_comm]
    calc
      (∑ j : Fin (m + 1), ∑ i : Fin (m + 1),
          if i.1 = j.1 + 1 then (-ρ) * y i * y j else 0) =
          ∑ j : Fin (m + 1), ∑ i : Fin (m + 1),
            if i.1 = j.1 + 1 then (-ρ) * y j * y i else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring
      _ = _ := hoff1
  rw [hdiag, hoff1, hoff2]
  simp only [add_assoc]
  congr 1
  simp only [← add_assoc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Positive definiteness of `ar1PrecMat p d σSq ρ` when `2 ≤ p`, `0 < σSq`, and `|ρ| < 1`
(`subsec:choice-epsilon`). -/
theorem ar1PrecMat_posDef {p d : ℕ} (hp : 2 ≤ p) {σSq ρ : ℝ}
    (hσ : 0 < σSq) (hρ : |ρ| < 1) :
    (ar1PrecMat p d σSq ρ).PosDef := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have hfac : 0 < (σSq * (1 - ρ ^ 2))⁻¹ := inv_pos.mpr (mul_pos hσ h1ρ)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (ar1PrecMat_isSymm p d σSq ρ), fun {x} hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ (ar1PrecMat p d σSq ρ *ᵥ x) =
      (σSq * (1 - ρ ^ 2))⁻¹ * ∑ a : Fin d,
        ((1 - ρ ^ 2) * x (⟨0, by omega⟩, a) ^ 2 +
          ∑ k : Fin (p - 1),
            (ρ * x (⟨k.1, by omega⟩, a) - x (⟨k.1 + 1, by omega⟩, a)) ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, star_trivial, ar1PrecMat_apply]
    calc
      ∑ i : Fin p, ∑ a : Fin d, x (i, a) *
          ∑ j : Fin p, ∑ b : Fin d,
            (if a = b then (σSq * (1 - ρ ^ 2))⁻¹ * ar1PrecScalar p ρ i j else 0) * x (j, b)
          = ∑ a : Fin d, ∑ i : Fin p, ∑ j : Fin p,
              (σSq * (1 - ρ ^ 2))⁻¹ * (x (i, a) * ar1PrecScalar p ρ i j * x (j, a)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte]; ring
        · intro b _ hba; simp [hba.symm]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      _ = (σSq * (1 - ρ ^ 2))⁻¹ * ∑ a : Fin d,
            ∑ i : Fin p, ∑ j : Fin p, x (i, a) * ar1PrecScalar p ρ i j * x (j, a) := by
        simp_rw [← Finset.mul_sum]
      _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        exact ar1PrecScalar_quad hp ρ (fun i ↦ x (i, a))
  rw [hquad]
  refine mul_pos hfac ?_
  have hex : ∃ a₀ : Fin d, ∃ i₀ : Fin p, x (i₀, a₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx
    ext ⟨i, a⟩
    exact hall a i
  obtain ⟨a₀, i₀, hia⟩ := hex
  refine Finset.sum_pos' (fun a _ ↦ ?_) ⟨a₀, Finset.mem_univ a₀, ?_⟩
  · exact add_nonneg (mul_nonneg h1ρ.le (sq_nonneg _))
      (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
  · by_contra hle
    push Not at hle
    have hnonneg : 0 ≤ (1 - ρ ^ 2) * x (⟨0, by omega⟩, a₀) ^ 2 +
        ∑ k : Fin (p - 1), (ρ * x (⟨k.1, by omega⟩, a₀) - x (⟨k.1 + 1, by omega⟩, a₀)) ^ 2 :=
      add_nonneg (mul_nonneg h1ρ.le (sq_nonneg _)) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    have hzero : (1 - ρ ^ 2) * x (⟨0, by omega⟩, a₀) ^ 2 +
        ∑ k : Fin (p - 1), (ρ * x (⟨k.1, by omega⟩, a₀) - x (⟨k.1 + 1, by omega⟩, a₀)) ^ 2 = 0 :=
      le_antisymm hle hnonneg
    have hstep_sum_nonneg : 0 ≤ ∑ k : Fin (p - 1),
        (ρ * x (⟨k.1, by omega⟩, a₀) - x (⟨k.1 + 1, by omega⟩, a₀)) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have h0sq : (1 - ρ ^ 2) * x (⟨0, by omega⟩, a₀) ^ 2 = 0 := by
      have h0le : (1 - ρ ^ 2) * x (⟨0, by omega⟩, a₀) ^ 2 ≤ 0 := by linarith
      exact le_antisymm h0le (mul_nonneg h1ρ.le (sq_nonneg _))
    have hstep_sum : ∑ k : Fin (p - 1),
        (ρ * x (⟨k.1, by omega⟩, a₀) - x (⟨k.1 + 1, by omega⟩, a₀)) ^ 2 = 0 := by
      have h0 : (1 - ρ ^ 2) * x (⟨0, by omega⟩, a₀) ^ 2 = 0 := h0sq
      rw [h0, zero_add] at hzero
      exact hzero
    have hx0 : x (⟨0, by omega⟩, a₀) = 0 := by
      have : x (⟨0, by omega⟩, a₀) ^ 2 = 0 := (mul_eq_zero.mp h0sq).resolve_left h1ρ.ne'
      exact sq_eq_zero_iff.mp this
    have hstep : ∀ k : Fin (p - 1),
        x (⟨k.1 + 1, by omega⟩, a₀) = ρ * x (⟨k.1, by omega⟩, a₀) := by
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hstep_sum
      intro k
      have hk := sq_eq_zero_iff.mp (hall0 k (Finset.mem_univ k))
      linarith
    have hind : ∀ n (hn : n < p), x (⟨n, hn⟩, a₀) = 0 := by
      intro n
      induction n with
      | zero => intro _; exact hx0
      | succ m ih =>
        intro hm
        rw [hstep ⟨m, by omega⟩, ih (by omega), mul_zero]
    exact hia (hind i₀.1 i₀.isLt)

lemma ar1PrecMat_inv {p d : ℕ} (hp : 2 ≤ p) {σSq ρ : ℝ} (hσ : σSq ≠ 0) (hρ : ρ ^ 2 ≠ 1) :
    (ar1PrecMat p d σSq ρ)⁻¹ = ar1CovMat p d σSq ρ :=
  Matrix.inv_eq_right_inv (ar1PrecMat_mul_ar1CovMat hp hσ hρ)

lemma ar1CovMat_inv {p d : ℕ} (hp : 2 ≤ p) {σSq ρ : ℝ} (hσ : σSq ≠ 0) (hρ : ρ ^ 2 ≠ 1) :
    (ar1CovMat p d σSq ρ)⁻¹ = ar1PrecMat p d σSq ρ :=
  Matrix.inv_eq_left_inv (ar1PrecMat_mul_ar1CovMat hp hσ hρ)

/-- Positive definiteness of `ar1CovMat p d σSq ρ` when `2 ≤ p`, `0 < σSq`, and `|ρ| < 1`
(`subsec:choice-epsilon`). -/
theorem ar1CovMat_posDef {p d : ℕ} (hp : 2 ≤ p) {σSq ρ : ℝ} (hσ : 0 < σSq) (hρ : |ρ| < 1) :
    (ar1CovMat p d σSq ρ).PosDef := by
  have hρ2 : ρ ^ 2 ≠ 1 := by nlinarith [abs_lt.mp hρ]
  rw [← ar1PrecMat_inv hp hσ.ne' hρ2]
  exact (ar1PrecMat_posDef hp hσ hρ).inv

/-- Closed-form path-graph entropic OT solution (`subsec:choice-epsilon`): for `2 ≤ p`, `0 < σSq`,
`0 < ρ < 1`, and scalar marginals `σSq • 1`, the stationary AR(1) covariance `ar1CovMat p d σSq ρ`
solves the `bandedGraph p 1` problem at regularization `ε = σSq * (1 - ρ ^ 2) / ρ`. -/
theorem graphSolution_path_eq_ar1CovMat {p d : ℕ} (hp : 2 ≤ p) {σSq ρ : ℝ}
    (hσ : 0 < σSq) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    graphSolution (bandedGraph p 1) (fun _ ↦ σSq • (1 : Matrix (Fin d) (Fin d) ℝ))
        (σSq * (1 - ρ ^ 2) / ρ) =
      ar1CovMat p d σSq ρ := by
  symm
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hρ2 : ρ ^ 2 ≠ 1 := by nlinarith
  have hε : 0 < σSq * (1 - ρ ^ 2) / ρ := div_pos (mul_pos hσ h1ρ) hρ₀
  have hS : ∀ _ : Fin p, (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    fun _ ↦ Matrix.PosDef.one.smul hσ
  have hC_pd : (ar1CovMat p d σSq ρ).PosDef :=
    ar1CovMat_posDef hp hσ (abs_lt.mpr ⟨by linarith, hρ₁⟩)
  have hC_mem : ar1CovMat p d σSq ρ ∈
      CovConstraintSet (fun _ : Fin p ↦ σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    mem_covConstraintSet_iff.mpr ⟨hC_pd.posSemidef, blockDiag_ar1CovMat p d σSq ρ⟩
  let G := bandedGraph p 1
  let C := ar1CovMat p d σSq ρ
  let ε := σSq * (1 - ρ ^ 2) / ρ
  let M : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ := ε • C⁻¹ - tensorLaplacian G d
  let Λ : Fin p → Matrix (Fin d) (Fin d) ℝ := blockDiag M
  have hM_symm : M.IsSymm :=
    ((Matrix.isHermitian_iff_isSymm.mp hC_pd.inv.isHermitian).smul ε).sub
      (tensorLaplacian_isSymm G d)
  have hΛ_symm : ∀ i, (Λ i).IsSymm := fun i ↦ by
    rw [show Λ i = M.submatrix (Prod.mk i) (Prod.mk i) from blockDiag_def M i]
    exact hM_symm.submatrix (Prod.mk i)
  refine graphSolution_of_kkt G hε hS hC_mem hC_pd ⟨Λ, hΛ_symm, ?_⟩
  rw [ar1CovMat_inv hp hσ.ne' hρ2]
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    simp only [M, Λ, Matrix.add_apply, blockDiagAdj_apply, ↓reduceIte, blockDiag_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [ar1CovMat_inv hp hσ.ne' hρ2]
    ring
  · have hdist_iff : (bandedGraph p 1).Adj i j ↔ Nat.dist i.1 j.1 = 1 :=
      bandedGraph_one_eq_path p i j
    simp only [G, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ar1PrecMat_apply,
      tensorLaplacian_apply, hij, ↓reduceIte, blockDiagAdj_apply, add_zero, hdist_iff]
    by_cases hadj : Nat.dist i.1 j.1 = 1 <;> by_cases hab : a = b <;>
      simp only [hadj, hab, ↓reduceIte]
    · field_simp [hσ.ne', hρ₀.ne', h1ρ.ne']
    · ring
    · ring
    · ring

end

end Papers.arxiv_2610_40070
