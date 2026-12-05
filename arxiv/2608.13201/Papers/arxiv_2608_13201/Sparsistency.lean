module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Dong, Jiaming Li, Yongqiang Gong, Ruixi
   Li, Yin Liu, "Sinkhorn Linearization and the Spectral Proxy: Unifying the Statistical and
   Algorithmic Theory of Feature-Parameterized Inverse Optimal Transport via a Single Spectral
   Sandwich", arXiv:2608.13201 (v1), https://arxiv.org/abs/2608.13201. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13201.SinkhornJacobian
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import PaperLib.Probability.Concentration.Hoeffding
public import PaperLib.Statistics.Asymptotic.MEstimator
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sparsistency, Primal-Dual Witness, Concentration Bounds, and Debiased Refit (Section 5)

Mutual incoherence and Gram-matrix irrepresentability, matrix `ℓ_∞` Neumann inverse stability,
deterministic Primal-Dual Witness (`PDW`) support and sign recovery under Assumptions A2.1–A2.3,
single-marginal Hoeffding, Bernstein, row-conditioned Hoeffding + Binomial Chernoff, and
multi-marginal block concentration inequalities, Main Sparsistency (`thm:T2`), debiased refit
asymptotic normality, and a concrete `K = 3, F = 2` witness for `arXiv:2608.13201v1` under
standard Lean axioms.

## Main declarations
- `vecInftyNorm`, `matInftyNorm`, `matInftyNorm_mul_le`, `vecInftyNorm_mulVec_le`,
  `neumann_inv_matInftyNorm_le`.
- `mutualIncoherence`, `gramSupportBlock`, `gramOffSupportBlock`,
  `mutual_incoherence_gram_irrepresentable`, `mutual_incoherence_lt_one_sub`.

## Source correspondence
- `sections/t2_sparsistency.tex`: Theorem 5.1 (`thm:T2`, 11–40), score range & concentration
  (42–83, 142–145), Assumptions A2.1–A2.3 & PDW (90–142), debiased refit (145–158),
  multi-marginal concentration scale `eq:multimarg` (159–171), Lemma 5.2 (`lem:mutual_incoherence`,
  173–200).
-/

public section

namespace Papers.arxiv_2608_13201

open Matrix Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Topology

local notation:max "Mat" K:max => Matrix (Fin K) (Fin K) ℝ

/-! ### 1. Matrix and Vector `ℓ_∞` Operator Norms and Neumann Inverse Stability -/

section MatrixInftyNorm

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-- Vector `ℓ_∞` norm `‖x‖_∞ = max_j |x j|`, guarded to `0` when the index type is empty. -/
@[expose] noncomputable def vecInftyNorm (x : n → ℝ) : ℝ :=
  if h : (Finset.univ : Finset n).Nonempty then Finset.univ.sup' h fun j ↦ |x j| else 0

theorem vecInftyNorm_def (x : n → ℝ) :
    vecInftyNorm x =
      if h : (Finset.univ : Finset n).Nonempty then Finset.univ.sup' h fun j ↦ |x j| else 0 :=
  rfl

theorem vecInftyNorm_nonneg (x : n → ℝ) : 0 ≤ vecInftyNorm x := by
  rw [vecInftyNorm_def]
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact (abs_nonneg (x j)).trans (Finset.le_sup' (fun k ↦ |x k|) hj)
  · exact le_rfl

theorem abs_apply_le_vecInftyNorm (x : n → ℝ) (j : n) : |x j| ≤ vecInftyNorm x := by
  rw [vecInftyNorm_def]
  split_ifs with h
  · exact Finset.le_sup' (fun k ↦ |x k|) (Finset.mem_univ j)
  · exact False.elim (h ⟨j, Finset.mem_univ j⟩)

theorem vecInftyNorm_le_iff [Nonempty n] {x : n → ℝ} {c : ℝ} :
    vecInftyNorm x ≤ c ↔ ∀ j, |x j| ≤ c := by
  simp [vecInftyNorm_def, Finset.univ_nonempty, Finset.sup'_le_iff]

/-- Matrix `ℓ_∞` operator norm `‖M‖_∞ = max_i ∑_j |M i j|`, guarded to `0` when `m` is empty. -/
@[expose] noncomputable def matInftyNorm (M : Matrix m n ℝ) : ℝ :=
  if h : (Finset.univ : Finset m).Nonempty then
    Finset.univ.sup' h fun i ↦ ∑ j : n, |M i j|
  else 0

theorem matInftyNorm_def (M : Matrix m n ℝ) :
    matInftyNorm M = if h : (Finset.univ : Finset m).Nonempty then
      Finset.univ.sup' h fun i ↦ ∑ j : n, |M i j| else 0 := rfl

theorem matInftyNorm_nonneg (M : Matrix m n ℝ) : 0 ≤ matInftyNorm M := by
  rw [matInftyNorm_def]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact (Finset.sum_nonneg fun j _ ↦ abs_nonneg (M i j)).trans
      (Finset.le_sup' (fun r ↦ ∑ j : n, |M r j|) hi)
  · exact le_rfl

theorem row_sum_abs_le_matInftyNorm (M : Matrix m n ℝ) (i : m) :
    ∑ j : n, |M i j| ≤ matInftyNorm M := by
  rw [matInftyNorm_def]
  split_ifs with h
  · exact Finset.le_sup' (fun r ↦ ∑ j : n, |M r j|) (Finset.mem_univ i)
  · exact False.elim (h ⟨i, Finset.mem_univ i⟩)

theorem matInftyNorm_le_iff [Nonempty m] {M : Matrix m n ℝ} {c : ℝ} :
    matInftyNorm M ≤ c ↔ ∀ i, ∑ j : n, |M i j| ≤ c := by
  simp [matInftyNorm_def, Finset.univ_nonempty, Finset.sup'_le_iff]

theorem matInftyNorm_neg (M : Matrix m n ℝ) : matInftyNorm (-M) = matInftyNorm M := by
  simp [matInftyNorm_def, abs_neg]

theorem matInftyNorm_add_le (M N : Matrix m n ℝ) :
    matInftyNorm (M + N) ≤ matInftyNorm M + matInftyNorm N := by
  by_cases hm : Nonempty m
  · rw [matInftyNorm_le_iff]
    intro i
    calc ∑ j : n, |(M + N) i j|
        ≤ ∑ j : n, (|M i j| + |N i j|) :=
          Finset.sum_le_sum fun j _ ↦ abs_add_le (M i j) (N i j)
      _ = ∑ j : n, |M i j| + ∑ j : n, |N i j| := Finset.sum_add_distrib
      _ ≤ matInftyNorm M + matInftyNorm N :=
          add_le_add (row_sum_abs_le_matInftyNorm M i) (row_sum_abs_le_matInftyNorm N i)
  · have hemp : ¬ (Finset.univ : Finset m).Nonempty := fun ⟨i, _⟩ ↦ hm ⟨i⟩
    simp [matInftyNorm_def, hemp]

theorem matInftyNorm_sub_le (M N : Matrix m n ℝ) :
    matInftyNorm (M - N) ≤ matInftyNorm M + matInftyNorm N := by
  simpa only [sub_eq_add_neg, matInftyNorm_neg] using matInftyNorm_add_le M (-N)

theorem abs_mulVec_le_matInftyNorm (M : Matrix m n ℝ) (x : n → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hx : ∀ j, |x j| ≤ B) (i : m) : |(M *ᵥ x) i| ≤ matInftyNorm M * B := by
  calc |(M *ᵥ x) i| = |∑ j : n, M i j * x j| := by simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ j : n, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : n, |M i j| * |x j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : n, |M i j| * B :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
    _ = (∑ j : n, |M i j|) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ matInftyNorm M * B :=
        mul_le_mul_of_nonneg_right (row_sum_abs_le_matInftyNorm M i) hB

theorem vecInftyNorm_mulVec_le (M : Matrix m n ℝ) (x : n → ℝ) :
    vecInftyNorm (M *ᵥ x) ≤ matInftyNorm M * vecInftyNorm x := by
  by_cases hm : Nonempty m
  · rw [vecInftyNorm_le_iff]
    exact fun i ↦ abs_mulVec_le_matInftyNorm M x (vecInftyNorm_nonneg x)
      (abs_apply_le_vecInftyNorm x) i
  · have hemp : ¬ (Finset.univ : Finset m).Nonempty := fun ⟨i, _⟩ ↦ hm ⟨i⟩
    rw [vecInftyNorm_def]
    split_ifs
    exact mul_nonneg (matInftyNorm_nonneg M) (vecInftyNorm_nonneg x)

theorem matInftyNorm_mul_le (M : Matrix m n ℝ) (N : Matrix n p ℝ) :
    matInftyNorm (M * N) ≤ matInftyNorm M * matInftyNorm N := by
  by_cases hm : Nonempty m
  · rw [matInftyNorm_le_iff]
    intro i
    calc ∑ k : p, |(M * N) i k|
        = ∑ k : p, |∑ j : n, M i j * N j k| := by simp [Matrix.mul_apply]
      _ ≤ ∑ k : p, ∑ j : n, |M i j * N j k| :=
          Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : n, ∑ k : p, |M i j| * |N j k| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
      _ = ∑ j : n, |M i j| * ∑ k : p, |N j k| :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ j : n, |M i j| * matInftyNorm N :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (row_sum_abs_le_matInftyNorm N j) (abs_nonneg _)
      _ = (∑ j : n, |M i j|) * matInftyNorm N := (Finset.sum_mul _ _ _).symm
      _ ≤ matInftyNorm M * matInftyNorm N :=
          mul_le_mul_of_nonneg_right (row_sum_abs_le_matInftyNorm M i) (matInftyNorm_nonneg N)
  · have hemp : ¬ (Finset.univ : Finset m).Nonempty := fun ⟨i, _⟩ ↦ hm ⟨i⟩
    rw [matInftyNorm_def]
    split_ifs
    exact mul_nonneg (matInftyNorm_nonneg M) (matInftyNorm_nonneg N)

private theorem isUnit_det_of_mulVec_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hinj : Function.Injective M.mulVec) : IsUnit M.det := by
  have hlin_inj : Function.Injective (Matrix.toLin' M) := hinj
  have hbij : Function.Bijective (Matrix.toLin' M) :=
    ⟨hlin_inj, LinearMap.injective_iff_surjective.mp hlin_inj⟩
  let e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) := LinearEquiv.ofBijective (Matrix.toLin' M) hbij
  have hdet : LinearMap.det e.toLinearMap = M.det := LinearMap.det_toLin' M
  rw [← hdet]
  exact LinearEquiv.isUnit_det' e

private theorem neumann_inj_helper {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H_SS H_tilde_SS A_S : Matrix ι ι ℝ} (hA_mul : A_S * H_SS = 1)
    (hprod_le : matInftyNorm A_S * matInftyNorm (H_tilde_SS - H_SS) ≤ 1 / 2) :
    Function.Injective H_tilde_SS.mulVec := by
  have h_id : A_S * H_tilde_SS = 1 + A_S * (H_tilde_SS - H_SS) := by
    calc A_S * H_tilde_SS = A_S * (H_SS + (H_tilde_SS - H_SS)) := by rw [add_sub_cancel]
      _ = A_S * H_SS + A_S * (H_tilde_SS - H_SS) := Matrix.mul_add _ _ _
      _ = 1 + A_S * (H_tilde_SS - H_SS) := by rw [hA_mul]
  intro x y hxy
  suffices h0 : ∀ z : ι → ℝ, H_tilde_SS *ᵥ z = 0 → z = 0 from
    sub_eq_zero.mp (h0 (x - y) (by simp [Matrix.mulVec_sub, hxy]))
  intro z hz
  have hz1 : (1 + A_S * (H_tilde_SS - H_SS)) *ᵥ z = 0 := by
    rw [← h_id, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
  have hz_eq : z = -((A_S * (H_tilde_SS - H_SS)) *ᵥ z) := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at hz1
    exact eq_neg_of_add_eq_zero_left hz1
  have hnorm_z : vecInftyNorm z ≤ (1 / 2) * vecInftyNorm z := by
    calc vecInftyNorm z
        = vecInftyNorm (-((A_S * (H_tilde_SS - H_SS)) *ᵥ z)) := by
            conv_lhs => rw [hz_eq]
      _ = vecInftyNorm ((A_S * (H_tilde_SS - H_SS)) *ᵥ z) := by
            simp [vecInftyNorm_def, abs_neg]
      _ ≤ matInftyNorm (A_S * (H_tilde_SS - H_SS)) * vecInftyNorm z :=
            vecInftyNorm_mulVec_le (A_S * (H_tilde_SS - H_SS)) z
      _ ≤ (matInftyNorm A_S * matInftyNorm (H_tilde_SS - H_SS)) * vecInftyNorm z :=
            mul_le_mul_of_nonneg_right (matInftyNorm_mul_le A_S (H_tilde_SS - H_SS))
              (vecInftyNorm_nonneg z)
      _ ≤ (1 / 2) * vecInftyNorm z :=
            mul_le_mul_of_nonneg_right hprod_le (vecInftyNorm_nonneg z)
  have hz_norm0 : vecInftyNorm z = 0 := by linarith [vecInftyNorm_nonneg z]
  ext i
  have hi := (abs_apply_le_vecInftyNorm z i).trans_eq hz_norm0
  exact abs_nonpos_iff.mp hi

private theorem neumann_inv_norm_helper {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H_SS H_tilde_SS A_S B_S : Matrix ι ι ℝ}
    (hA_mul : A_S * H_SS = 1) (hB_mul : H_tilde_SS * B_S = 1) {δ_S : ℝ}
    (hδ : matInftyNorm (H_tilde_SS - H_SS) ≤ δ_S)
    (h_half : matInftyNorm A_S * δ_S ≤ 1 / 2) :
    matInftyNorm B_S ≤ matInftyNorm A_S / (1 - matInftyNorm A_S * δ_S) ∧
      matInftyNorm A_S / (1 - matInftyNorm A_S * δ_S) ≤ 2 * matInftyNorm A_S := by
  have hB_id : B_S = A_S - (A_S * (H_tilde_SS - H_SS)) * B_S := by
    calc B_S = 1 * B_S := (Matrix.one_mul _).symm
      _ = (A_S * H_SS) * B_S := by rw [hA_mul]
      _ = (A_S * (H_tilde_SS - (H_tilde_SS - H_SS))) * B_S := by rw [sub_sub_cancel]
      _ = (A_S * H_tilde_SS - A_S * (H_tilde_SS - H_SS)) * B_S := by rw [Matrix.mul_sub]
      _ = (A_S * H_tilde_SS) * B_S - (A_S * (H_tilde_SS - H_SS)) * B_S := Matrix.sub_mul _ _ _
      _ = A_S * (H_tilde_SS * B_S) - (A_S * (H_tilde_SS - H_SS)) * B_S := by rw [Matrix.mul_assoc]
      _ = A_S - (A_S * (H_tilde_SS - H_SS)) * B_S := by rw [hB_mul, Matrix.mul_one]
  have hA_nonneg : 0 ≤ matInftyNorm A_S := matInftyNorm_nonneg A_S
  have hB_nonneg : 0 ≤ matInftyNorm B_S := matInftyNorm_nonneg B_S
  have hmul1 : matInftyNorm ((A_S * (H_tilde_SS - H_SS)) * B_S) ≤
      matInftyNorm (A_S * (H_tilde_SS - H_SS)) * matInftyNorm B_S :=
    matInftyNorm_mul_le (A_S * (H_tilde_SS - H_SS)) B_S
  have hmul2 : matInftyNorm (A_S * (H_tilde_SS - H_SS)) * matInftyNorm B_S ≤
      (matInftyNorm A_S * matInftyNorm (H_tilde_SS - H_SS)) * matInftyNorm B_S :=
    mul_le_mul_of_nonneg_right (matInftyNorm_mul_le A_S (H_tilde_SS - H_SS)) hB_nonneg
  have hmul3 : (matInftyNorm A_S * matInftyNorm (H_tilde_SS - H_SS)) * matInftyNorm B_S ≤
      (matInftyNorm A_S * δ_S) * matInftyNorm B_S :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ hA_nonneg) hB_nonneg
  have hsub := matInftyNorm_sub_le A_S ((A_S * (H_tilde_SS - H_SS)) * B_S)
  rw [← hB_id] at hsub
  have hB_le : matInftyNorm B_S ≤
      matInftyNorm A_S + (matInftyNorm A_S * δ_S) * matInftyNorm B_S :=
    hsub.trans (add_le_add le_rfl (hmul1.trans (hmul2.trans hmul3)))
  have hden_pos : 0 < 1 - matInftyNorm A_S * δ_S := by linarith
  refine ⟨(le_div_iff₀ hden_pos).mpr (by linarith), ?_⟩
  rw [div_le_iff₀ hden_pos]
  have h_half_le : 1 / 2 ≤ 1 - matInftyNorm A_S * δ_S := by linarith
  nlinarith [hA_nonneg]

/-- **Neumann inverse stability in `matInftyNorm`**: if `A_S = H_SS⁻¹`,
`‖H_tilde_SS - H_SS‖_∞ ≤ δ_S`, and `‖A_S‖_∞ * δ_S ≤ 1 / 2`, then `H_tilde_SS` is invertible and
`‖H_tilde_SS⁻¹‖_∞ ≤ ‖A_S‖_∞ / (1 - ‖A_S‖_∞ * δ_S) ≤ 2 * ‖A_S‖_∞`. -/
theorem neumann_inv_matInftyNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H_SS H_tilde_SS : Matrix ι ι ℝ} (hH : IsUnit H_SS.det) {δ_S : ℝ}
    (hδ : matInftyNorm (H_tilde_SS - H_SS) ≤ δ_S)
    (h_half : matInftyNorm H_SS⁻¹ * δ_S ≤ 1 / 2) :
    IsUnit H_tilde_SS.det ∧
      matInftyNorm H_tilde_SS⁻¹ ≤ matInftyNorm H_SS⁻¹ / (1 - matInftyNorm H_SS⁻¹ * δ_S) ∧
      matInftyNorm H_SS⁻¹ / (1 - matInftyNorm H_SS⁻¹ * δ_S) ≤ 2 * matInftyNorm H_SS⁻¹ := by
  have hA_mul : H_SS⁻¹ * H_SS = 1 := Matrix.nonsing_inv_mul H_SS hH
  have hprod_le : matInftyNorm H_SS⁻¹ * matInftyNorm (H_tilde_SS - H_SS) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hδ (matInftyNorm_nonneg _)).trans h_half
  have h_unit : IsUnit H_tilde_SS.det :=
    isUnit_det_of_mulVec_injective (neumann_inj_helper hA_mul hprod_le)
  exact ⟨h_unit, neumann_inv_norm_helper hA_mul (Matrix.mul_nonsing_inv H_tilde_SS h_unit)
    hδ h_half⟩

end MatrixInftyNorm

/-! ### 2. Lemma 5.2: Mutual Incoherence Implies Gram-Matrix Irrepresentability -/

section MutualIncoherence

variable {F K : ℕ}

/-- Mutual incoherence `μ = max_{k ∈ Sᶜ, j ∈ S} |⟨φ_k^⊥, φ_j^⊥⟩|`, guarded to `0` if empty. -/
@[expose] noncomputable def mutualIncoherence (Φ : Fin F → Mat K) (S : Finset (Fin F)) : ℝ :=
  if h : (Sᶜ ×ˢ S).Nonempty then
    (Sᶜ ×ˢ S).sup' h fun p ↦ |frobInner (cleanedFeature Φ p.1) (cleanedFeature Φ p.2)|
  else 0

theorem mutualIncoherence_def (Φ : Fin F → Mat K) (S : Finset (Fin F)) :
    mutualIncoherence Φ S = if h : (Sᶜ ×ˢ S).Nonempty then
      (Sᶜ ×ˢ S).sup' h fun p ↦ |frobInner (cleanedFeature Φ p.1) (cleanedFeature Φ p.2)|
    else 0 := rfl

theorem mutualIncoherence_nonneg (Φ : Fin F → Mat K) (S : Finset (Fin F)) :
    0 ≤ mutualIncoherence Φ S := by
  rw [mutualIncoherence_def]
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact (abs_nonneg _).trans (Finset.le_sup'
      (fun q : Fin F × Fin F ↦ |frobInner (cleanedFeature Φ q.1) (cleanedFeature Φ q.2)|) hp)
  · exact le_rfl

theorem abs_cleanedGram_le_mutualIncoherence (Φ : Fin F → Mat K) (S : Finset (Fin F))
    {k j : Fin F} (hk : k ∈ Sᶜ) (hj : j ∈ S) :
    |cleanedGram Φ k j| ≤ mutualIncoherence Φ S := by
  have hmem : (k, j) ∈ Sᶜ ×ˢ S := Finset.mem_product.mpr ⟨hk, hj⟩
  rw [cleanedGram_apply, mutualIncoherence_def]
  split_ifs with h
  · exact Finset.le_sup'
      (fun q : Fin F × Fin F ↦ |frobInner (cleanedFeature Φ q.1) (cleanedFeature Φ q.2)|) hmem
  · exact False.elim (h ⟨(k, j), hmem⟩)

/-- Active-set principal submatrix `Σ_{SS}` of `cleanedGram Φ`. -/
noncomputable def gramSupportBlock (Φ : Fin F → Mat K) (S : Finset (Fin F)) :
    Matrix S S ℝ :=
  (cleanedGram Φ).submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1)

theorem gramSupportBlock_def (Φ : Fin F → Mat K) (S : Finset (Fin F)) :
    gramSupportBlock Φ S = (cleanedGram Φ).submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1) := by
  rfl

@[simp, grind =] theorem gramSupportBlock_apply (Φ : Fin F → Mat K) (S : Finset (Fin F))
    (i j : S) : gramSupportBlock Φ S i j = cleanedGram Φ i.1 j.1 := by
  rfl

/-- Off-support-to-support cross-Gram block `Σ_{Sᶜ S}` of `cleanedGram Φ`. -/
noncomputable def gramOffSupportBlock (Φ : Fin F → Mat K) (S : Finset (Fin F)) :
    Matrix (↥Sᶜ) S ℝ :=
  (cleanedGram Φ).submatrix (fun k : ↥Sᶜ ↦ k.1) (fun j : S ↦ j.1)

theorem gramOffSupportBlock_def (Φ : Fin F → Mat K) (S : Finset (Fin F)) :
    gramOffSupportBlock Φ S = (cleanedGram Φ).submatrix (fun k : ↥Sᶜ ↦ k.1) (fun j : S ↦ j.1) := by
  rfl

@[simp, grind =] theorem gramOffSupportBlock_apply (Φ : Fin F → Mat K) (S : Finset (Fin F))
    (k : ↥Sᶜ) (j : S) : gramOffSupportBlock Φ S k j = cleanedGram Φ k.1 j.1 := by
  rfl

theorem gramSupportBlock_isSymm (Φ : Fin F → Mat K) (S : Finset (Fin F)) :
    (gramSupportBlock Φ S).IsSymm := by
  ext i j
  exact (cleanedGram_isSymm Φ).apply i.1 j.1

/-- **Lemma 5.2 (`lem:mutual_incoherence`)**: if `s = S.card > 0` and
`κ_S = λ_min(Σ_{SS}) > 0`, then `‖Σ_{Sᶜ S} Σ_{SS}⁻¹‖_∞ ≤ s^{3/2} μ / κ_S`. -/
theorem mutual_incoherence_gram_irrepresentable (Φ : Fin F → Mat K) (S : Finset (Fin F))
    (hs : 0 < S.card) :
    let _ : Nonempty S := Finset.Nonempty.to_subtype (Finset.card_pos.mp hs)
    let κ_S := (Matrix.isHermitian_iff_isSymm.mpr (gramSupportBlock_isSymm Φ S)).minEigenvalue
    0 < κ_S →
      matInftyNorm (gramOffSupportBlock Φ S * (gramSupportBlock Φ S)⁻¹) ≤
        (S.card : ℝ) ^ (3 / 2 : ℝ) * mutualIncoherence Φ S / κ_S := by
  intro hS_ne κ_S hκ
  let G_SS := gramSupportBlock Φ S
  let G_ScS := gramOffSupportBlock Φ S
  let μ := mutualIncoherence Φ S
  have hG_herm : G_SS.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (gramSupportBlock_isSymm Φ S)
  have hG_pos : G_SS.PosDef := hG_herm.posDef_iff_minEigenvalue_pos.mpr hκ
  have hG_inv_symm : G_SS⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG_pos.inv.isHermitian
  have hs_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hs
  have hμ_nonneg : 0 ≤ μ := mutualIncoherence_nonneg Φ S
  have h_pow_le : (S.card : ℝ) ≤ (S.card : ℝ) ^ (3 / 2 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hs
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 : ℝ) ≤
      3 / 2)
  by_cases hSc : Nonempty (↥Sᶜ)
  · rw [matInftyNorm_le_iff]
    intro k
    let r_k : EuclideanSpace ℝ S := WithLp.toLp 2 (fun j : S ↦ cleanedGram Φ k.1 j.1)
    let u_k : EuclideanSpace ℝ S := G_SS⁻¹.toEuclideanLin r_k
    have h_entry : ∀ j : S, (G_ScS * G_SS⁻¹) k j = u_k j := by
      intro j
      simp only [Matrix.mul_apply, G_ScS, gramOffSupportBlock_apply, u_k,
        Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, r_k]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hG_inv_symm.apply i j, mul_comm]
    have h_cs : (∑ j : S, |u_k j|) ^ 2 ≤ (S.card : ℝ) * ‖u_k‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S) (fun _ ↦ (1 : ℝ))
        (fun j ↦ |u_k j|)
      have h1 : (∑ _j : S, (1 : ℝ) ^ 2) = (S.card : ℝ) := by simp
      have h2 : (∑ j : S, |u_k j| ^ 2) = ‖u_k‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
      simpa only [one_mul, h1, h2] using h
    have h_l1_l2 : ∑ j : S, |u_k j| ≤ Real.sqrt (S.card : ℝ) * ‖u_k‖ := by
      refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
      rw [← sq (∑ j : S, |u_k j|), ← sq (Real.sqrt (S.card : ℝ) * ‖u_k‖),
        mul_pow, Real.sq_sqrt hs_pos.le]
      exact h_cs
    have h_inv_norm : ‖u_k‖ ≤ κ_S⁻¹ * ‖r_k‖ := hG_pos.norm_toEuclideanLin_inv_le r_k
    have h_rk_sq : ‖r_k‖ ^ 2 ≤ (S.card : ℝ) * μ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ j : S, ‖r_k j‖ ^ 2
          = ∑ j : S, |cleanedGram Φ k.1 j.1| ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs]
        _ ≤ ∑ _j : S, μ ^ 2 := Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (abs_nonneg _)
              (abs_cleanedGram_le_mutualIncoherence Φ S k.2 j.2) 2
        _ = (S.card : ℝ) * μ ^ 2 := by simp
    have h_rk_norm : ‖r_k‖ ≤ Real.sqrt (S.card : ℝ) * μ := by
      refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) hμ_nonneg) ?_
      rw [← sq ‖r_k‖, ← sq (Real.sqrt (S.card : ℝ) * μ), mul_pow, Real.sq_sqrt hs_pos.le]
      exact h_rk_sq
    have h_linear : ∑ j : S, |(G_ScS * G_SS⁻¹) k j| ≤ (S.card : ℝ) * μ / κ_S := by
      calc ∑ j : S, |(G_ScS * G_SS⁻¹) k j|
          = ∑ j : S, |u_k j| := Finset.sum_congr rfl fun j _ ↦ by rw [h_entry j]
        _ ≤ Real.sqrt (S.card : ℝ) * ‖u_k‖ := h_l1_l2
        _ ≤ Real.sqrt (S.card : ℝ) * (κ_S⁻¹ * ‖r_k‖) :=
            mul_le_mul_of_nonneg_left h_inv_norm (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt (S.card : ℝ) * (κ_S⁻¹ * (Real.sqrt (S.card : ℝ) * μ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h_rk_norm (inv_pos.mpr hκ).le) (Real.sqrt_nonneg _)
        _ = (Real.sqrt (S.card : ℝ) * Real.sqrt (S.card : ℝ)) * μ / κ_S := by ring
        _ = (S.card : ℝ) * μ / κ_S := by rw [Real.mul_self_sqrt hs_pos.le]
    exact h_linear.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h_pow_le hμ_nonneg) hκ.le)
  · have hemp : ¬ (Finset.univ : Finset (↥Sᶜ)).Nonempty := fun ⟨k, _⟩ ↦ hSc ⟨k⟩
    rw [matInftyNorm_def]
    split_ifs
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg hs_pos.le _) hμ_nonneg) hκ.le

/-- Corollary of Lemma 5.2: if `μ < (1 - η) * κ_S / s^{3/2}`, then
`‖Σ_{Sᶜ S} Σ_{SS}⁻¹‖_∞ < 1 - η`. -/
theorem mutual_incoherence_lt_one_sub (Φ : Fin F → Mat K) (S : Finset (Fin F))
    (hs : 0 < S.card) {η : ℝ} :
    let _ : Nonempty S := Finset.Nonempty.to_subtype (Finset.card_pos.mp hs)
    let κ_S := (Matrix.isHermitian_iff_isSymm.mpr (gramSupportBlock_isSymm Φ S)).minEigenvalue
    0 < κ_S →
      mutualIncoherence Φ S < (1 - η) * κ_S / (S.card : ℝ) ^ (3 / 2 : ℝ) →
      matInftyNorm (gramOffSupportBlock Φ S * (gramSupportBlock Φ S)⁻¹) < 1 - η := by
  intro hS_ne κ_S hκ hμ
  have hs_pow_pos : (0 : ℝ) < (S.card : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hs) _
  have h1 := mutual_incoherence_gram_irrepresentable Φ S hs hκ
  have h2 : (S.card : ℝ) ^ (3 / 2 : ℝ) * mutualIncoherence Φ S / κ_S < 1 - η := by
    rw [div_lt_iff₀ hκ]
    calc (S.card : ℝ) ^ (3 / 2 : ℝ) * mutualIncoherence Φ S
        < (S.card : ℝ) ^ (3 / 2 : ℝ) * ((1 - η) * κ_S / (S.card : ℝ) ^ (3 / 2 : ℝ)) :=
          mul_lt_mul_of_pos_left hμ hs_pow_pos
      _ = (1 - η) * κ_S := by field_simp [hs_pow_pos.ne']
  exact h1.trans_lt h2

end MutualIncoherence

end Papers.arxiv_2608_13201
