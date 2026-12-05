module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alejandro Cohen, Rafael G. L. D'Oliveira, and Alex Sprintson, "Low-Rank Masking for Single-Server
Matrix Multiplication", arXiv:2609.18876 (v1), https://arxiv.org/abs/2609.18876v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_18876.MaximalCorrelationFourier
public import Papers.arxiv_2609_18876.MaximalCorrelationBallSum

import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-!
# Maximal-Correlation Secrecy Achievability Bounds (`arxiv-2609.18876`)

This module formalizes Theorem 4 and a concrete `ZMod 2` witness for Section 2.5
("Maximal-Correlation Secrecy") of Alejandro Cohen, Rafael G. L. D'Oliveira, and Alex Sprintson,
*"Low-Rank Masking for Single-Server Matrix Multiplication"* (`arXiv:2609.18876v1`,
`main.tex`).

## Main declarations

-  `Papers.arxiv_2609_18876.maxCorr_lowRankFactors`,
  `Papers.arxiv_2609_18876.maxCorr_lowRankBall_le`,
  `Papers.arxiv_2609_18876.maxCorr_single_le`,
  `Papers.arxiv_2609_18876.maxCorr_pair_fullView_eq`,
  `Papers.arxiv_2609_18876.providesSingleMaxCorrSecrecy_pow_neg`,
  `Papers.arxiv_2609_18876.providesMaxCorrSecrecy_iff_single`,
  `Papers.arxiv_2609_18876.providesMaxCorrSecrecy_pow_neg`:
  Theorem 4, establishing $\rho_{\mathrm{m}}((A, B); \mathcal{T}) =
  \rho_{\mathrm{m}}(A; A + R) \le q^{-r}$ for both Low-Rank Ball and Low-Rank Factors masks
  when $1 \le r < n$, with exact equality $q^{-r}$ for Low-Rank Factors.
- `Papers.arxiv_2609_18876.witness_maxCorr_zmodTwo`:
  concrete intended-domain witness over $\mathbb{F}_2$ for $n = 2$ and $r = 1$.

## Source correspondence

All labels below refer to `main.tex` (`arXiv:2609.18876v1`):
- Section 2.5, `\label{thm:rho}` (lines 196–198, proof lines 250–257):
  `Papers.arxiv_2609_18876.maxCorr_lowRankFactors`,
  `Papers.arxiv_2609_18876.maxCorr_lowRankBall_le`,
  `Papers.arxiv_2609_18876.maxCorr_single_le`,
  `Papers.arxiv_2609_18876.maxCorr_pair_fullView_eq`,
  `Papers.arxiv_2609_18876.providesSingleMaxCorrSecrecy_pow_neg`,
  `Papers.arxiv_2609_18876.providesMaxCorrSecrecy_iff_single`,
  `Papers.arxiv_2609_18876.providesMaxCorrSecrecy_pow_neg`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_18876

@[expose] public section

open scoped BigOperators ENNReal Matrix

/-! ### Section 1: Achievability Bounds for Low-Rank Factors and Low-Rank Ball (Theorem 4) -/

section TheoremFour

private lemma sum_toReal_map_pmf_smul {α β E : Type*} [Fintype α] [Fintype β]
    [AddCommMonoid E] [Module ℝ E] (p : PMF α) (f : α → β) (g : β → E) :
    ∑ b : β, ((p.map f) b).toReal • g b = ∑ a : α, (p a).toReal • g (f a) := by
  classical
  have hterm : ∀ b : β, ((p.map f) b).toReal =
      ∑ a : α, if b = f a then (p a).toReal else 0 := fun b ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun a _ ↦ by
      split_ifs <;> [exact p.apply_ne_top a; exact ENNReal.zero_ne_top]]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : b = f a
    · simp [h]
    · simp [h]
  simp_rw [hterm, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp

private def factorsKernelEquiv (n r : ℕ) (F : Type*) [Field F]
    (H : Matrix (Fin n) (Fin n) F) :
    { U : Matrix (Fin n) (Fin r) F // Hᵀ * U = 0 } ≃
      (Fin r → LinearMap.ker Hᵀ.mulVecLin) where
  toFun U j := ⟨U.1.col j, LinearMap.mem_ker.mpr (by
    ext i
    have h := congr_fun (congr_fun U.2 i) j
    change (∑ x, Hᵀ i x * U.1.col j x) = 0
    simpa [Matrix.mul_apply] using h)⟩
  invFun f := ⟨Matrix.of fun i j ↦ (f j).1 i, by
    ext i j
    have hj := LinearMap.mem_ker.mp (f j).2
    have h := congr_fun hj i
    change (∑ x, Hᵀ i x * (f j).1 x) = 0 at h
    simpa [Matrix.mul_apply] using h⟩
  left_inv U := by ext i j; rfl
  right_inv f := by ext j i; rfl

private lemma norm_charExp_lowRankFactors {n r : ℕ} {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (H : Matrix (Fin n) (Fin n) F) :
    ‖∑ M, (lowRankFactorsPMF n n F r M).toReal • matAddChar ψ H M‖ =
      (Fintype.card F : ℝ) ^ (-((r * H.rank : ℕ) : ℤ)) := by
  classical
  let q := Fintype.card F
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmap : (∑ M, (lowRankFactorsPMF n n F r M).toReal • matAddChar ψ H M) =
      ∑ uv : Matrix (Fin n) (Fin r) F × Matrix (Fin r) (Fin n) F,
        (PMF.uniformFintype (Matrix (Fin n) (Fin r) F × Matrix (Fin r) (Fin n) F) uv).toReal •
          matAddChar ψ H (uv.1 * uv.2) := by
    rw [lowRankFactorsPMF_def]
    exact sum_toReal_map_pmf_smul _ _ _
  have hcard_prod : Fintype.card (Matrix (Fin n) (Fin r) F × Matrix (Fin r) (Fin n) F) =
      q ^ (n * r) * q ^ (r * n) := by
    rw [Fintype.card_prod]
    congr 1
    · change Fintype.card (Fin n → Fin r → F) = q ^ (n * r)
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
        mul_comm]
    · change Fintype.card (Fin r → Fin n → F) = q ^ (r * n)
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
        mul_comm]
  have hsum_uv : (∑ uv : Matrix (Fin n) (Fin r) F × Matrix (Fin r) (Fin n) F,
      (PMF.uniformFintype (Matrix (Fin n) (Fin r) F × Matrix (Fin r) (Fin n) F) uv).toReal •
        matAddChar ψ H (uv.1 * uv.2)) =
      ((Finset.univ.filter fun U : Matrix (Fin n) (Fin r) F ↦ Hᵀ * U = 0).card : ℂ) /
        (q : ℂ) ^ (n * r) := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ U : Matrix (Fin n) (Fin r) F, ∀ V : Matrix (Fin r) (Fin n) F,
        (PMF.uniformFintype (Matrix (Fin n) (Fin r) F × Matrix (Fin r) (Fin n) F)
          (U, V)).toReal • matAddChar ψ H (U * V) =
        ((q : ℂ) ^ (n * r) * (q : ℂ) ^ (r * n))⁻¹ * matAddChar ψ (Uᵀ * H) V := fun U V ↦ by
      rw [PMF.uniformFintype_apply, hcard_prod, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Complex.real_smul, matAddChar_mul_left]
      push_cast
      rfl
    simp_rw [hterm, ← Finset.mul_sum, sum_matAddChar_eq_ite ψ hψ]
    have htr : ∀ U : Matrix (Fin n) (Fin r) F, (Uᵀ * H = 0) ↔ (Hᵀ * U = 0) := fun U ↦ by
      constructor <;> intro h
      · have h1 := congrArg Matrix.transpose h
        simpa [Matrix.transpose_mul] using h1
      · have h1 := congrArg Matrix.transpose h
        simpa [Matrix.transpose_mul] using h1
    simp_rw [htr]
    have hfilt : (∑ U : Matrix (Fin n) (Fin r) F,
        if Hᵀ * U = 0 then (q : ℂ) ^ (r * n) else 0) =
        ((Finset.univ.filter fun U : Matrix (Fin n) (Fin r) F ↦ Hᵀ * U = 0).card : ℂ) *
          (q : ℂ) ^ (r * n) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hfilt]
    have hpow_ne : (q : ℂ) ^ (r * n) ≠ 0 := pow_ne_zero _ hq_ne
    field_simp [hpow_ne]
  have hker_card : (Finset.univ.filter fun U : Matrix (Fin n) (Fin r) F ↦ Hᵀ * U = 0).card =
      q ^ ((n - H.rank) * r) := by
    have h1 : (Finset.univ.filter fun U : Matrix (Fin n) (Fin r) F ↦ Hᵀ * U = 0).card =
        Fintype.card { U : Matrix (Fin n) (Fin r) F // Hᵀ * U = 0 } := by
      rw [Fintype.card_subtype]
    rw [h1, Fintype.card_congr (factorsKernelEquiv n r F H), Fintype.card_fun, Fintype.card_fin]
    have hker : Nat.card (LinearMap.ker Hᵀ.mulVecLin) = q ^ (n - H.rank) := by
      rw [← Fintype.card_eq_nat_card,
        Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker Hᵀ.mulVecLin)]
      congr 1
      have hrk := Hᵀ.mulVecLin.finrank_range_add_finrank_ker
      have hr1 : Module.finrank F (LinearMap.range Hᵀ.mulVecLin) = H.rank := by
        rw [← Matrix.rank, Matrix.rank_transpose]
      have hr2 : Module.finrank F (Fin n → F) = n := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      omega
    rw [Fintype.card_eq_nat_card, hker, ← pow_mul]
  rw [hmap, hsum_uv, hker_card]
  have hreal : (((q ^ ((n - H.rank) * r) : ℕ) : ℂ) / (q : ℂ) ^ (n * r)) =
      (((q : ℝ) ^ (-((r * H.rank : ℕ) : ℤ)) : ℝ) : ℂ) := by
    have hle : H.rank ≤ n := H.rank_le_height
    have hnat : (n - H.rank) * r + r * H.rank = n * r := by
      rw [Nat.sub_mul, mul_comm r H.rank, Nat.sub_add_cancel (Nat.mul_le_mul_right r hle)]
    push_cast
    rw [← zpow_natCast (q : ℂ) ((n - H.rank) * r), ← zpow_natCast (q : ℂ) (n * r),
      ← hnat, Nat.cast_add, zpow_add₀ hq_ne, div_mul_cancel_left₀ (zpow_ne_zero _ hq_ne),
      ← zpow_neg]
    push_cast
    rfl
  rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **Theorem 4 (`\label{thm:rho}`, Low-Rank Factors exact equality)**: for $1 \le r < n$,
uniform $A \in F^{n \times n}$, and independent Low-Rank Factors mask $R = U V$ with
$U \in F^{n \times r}, V \in F^{r \times n}$ uniform,
$\rho_{\mathrm{m}}(A; A + R) = q^{-r}$ where $q = |F|$. -/
theorem maxCorr_lowRankFactors {F : Type*} [Field F] [Fintype F]
    (n r : ℕ) (_hr1 : 1 ≤ r) (hrn : r < n) :
    maxCorr (singleUploadJointPMF (PMF.uniformFintype (Matrix (Fin n) (Fin n) F))
      (lowRankFactorsPMF n n F r)) = (Fintype.card F : ℝ) ^ (-(r : ℤ)) := by
  classical
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hψ_prim := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  have hψ : ψ ≠ 1 := by simpa using @hψ_prim 1 one_ne_zero
  rw [maxCorr_singleUpload_eq_sup_norm ψ hψ (lowRankFactorsPMF n n F r)]
  let q : ℝ := Fintype.card F
  have hq1 : (1 : ℝ) ≤ q := by
    have hpos : 1 ≤ Fintype.card F := Fintype.card_pos (α := F)
    change (1 : ℝ) ≤ (Fintype.card F : ℝ)
    exact_mod_cast hpos
  have hS_le : ∀ x ∈ {x : ℝ | ∃ H : Matrix (Fin n) (Fin n) F, H ≠ 0 ∧
      x = ‖∑ M, (lowRankFactorsPMF n n F r M).toReal • matAddChar ψ H M‖},
      x ≤ q ^ (-(r : ℤ)) := by
    rintro x ⟨H, hH, rfl⟩
    rw [norm_charExp_lowRankFactors ψ hψ H]
    obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀, H i₀ j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hH (Matrix.ext h)
    have hrk : 1 ≤ H.rank := rank_pos_of_ne_zero hij
    have hexp : -((r * H.rank : ℕ) : ℤ) ≤ -(r : ℤ) := by
      have hmul : r ≤ r * H.rank := Nat.le_mul_of_pos_right r hrk
      omega
    exact zpow_le_zpow_right₀ hq1 hexp
  apply le_antisymm
  · exact Real.sSup_le hS_le (by positivity)
  · have hn0 : 0 < n := by omega
    let i₀ : Fin n := ⟨0, hn0⟩
    let H₁ : Matrix (Fin n) (Fin n) F := Matrix.single i₀ i₀ 1
    have hH₁ : H₁ ≠ 0 := by
      intro h
      have h00 := congr_fun (congr_fun h i₀) i₀
      simp [H₁] at h00
    have hrk1 : H₁.rank = 1 := by
      have hle : H₁.rank ≤ 1 := by
        have hvv : H₁ = Matrix.vecMulVec (Pi.single i₀ 1) (Pi.single i₀ 1) := by
          ext i j
          by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;>
            simp [H₁, Matrix.vecMulVec_apply, hi, hj, eq_comm]
        rw [hvv]
        exact Matrix.rank_vecMulVec_le _ _
      have hpos : 0 < H₁.rank := rank_pos_of_ne_zero (i₀ := i₀) (j₀ := i₀) (by simp [H₁])
      omega
    have hmem : q ^ (-(r : ℤ)) =
        ‖∑ M, (lowRankFactorsPMF n n F r M).toReal • matAddChar ψ H₁ M‖ := by
      rw [norm_charExp_lowRankFactors ψ hψ H₁, hrk1, mul_one]
    rw [hmem]
    exact le_csSup ⟨q ^ (-(r : ℤ)), hS_le⟩ ⟨H₁, hH₁, rfl⟩

/-- **Theorem 4 (`\label{thm:rho}`, Low-Rank Ball upper bound)**: for $1 \le r < n$, uniform
$A \in F^{n \times n}$, and independent Low-Rank Ball mask $R \sim \mathrm{Unif}(\{M :
\mathrm{rank}(M) \le r\})$, $\rho_{\mathrm{m}}(A; A + R) \le q^{-r}$ where $q = |F|$. -/
theorem maxCorr_lowRankBall_le {F : Type*} [Field F] [Fintype F]
    (n r : ℕ) (_hr1 : 1 ≤ r) (hrn : r < n) :
    maxCorr (singleUploadJointPMF (PMF.uniformFintype (Matrix (Fin n) (Fin n) F))
      (lowRankBallPMF n n F r)) ≤ (Fintype.card F : ℝ) ^ (-(r : ℤ)) := by
  classical
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hψ_prim := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  have hψ : ψ ≠ 1 := by simpa using @hψ_prim 1 one_ne_zero
  rw [maxCorr_singleUpload_eq_sup_norm ψ hψ (lowRankBallPMF n n F r)]
  refine Real.sSup_le (fun x hx ↦ ?_) (by positivity)
  rcases hx with ⟨H, hH, rfl⟩
  let V : ℝ := rankBallVolume n n F r
  have hV_pos : 0 < V := Nat.cast_pos.mpr (rankBallVolume_pos n n F r)
  have hchar_eq : (∑ M, (lowRankBallPMF n n F r M).toReal • matAddChar ψ H M) =
      (V⁻¹ : ℝ) • ∑ M ∈ rankBall n n F r 0, matAddChar ψ H M := by
    have hterm : ∀ M : Matrix (Fin n) (Fin n) F,
        (lowRankBallPMF n n F r M).toReal • matAddChar ψ H M =
          if M ∈ rankBall n n F r 0 then (V⁻¹ : ℝ) • matAddChar ψ H M else 0 := fun M ↦ by
      rw [lowRankBallPMF_apply]
      by_cases hM : M ∈ rankBall n n F r 0
      · simp [hM, V]
      · simp [hM]
    simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.smul_sum]
  rw [hchar_eq, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (inv_nonneg.mpr hV_pos.le)]
  have hsum_le := norm_sum_rankBall_matAddChar_le hrn ψ hψ hH
  have hvol_le : (Fintype.card F : ℝ) ^ (2 * r) * (rankBallCount (n - 1) (n - 1) F r : ℝ) ≤ V := by
    dsimp only [V]
    exact_mod_cast pow_two_mul_rankBallCount_le_rankBallVolume hrn F
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ne : (Fintype.card F : ℝ) ≠ 0 := hq_pos.ne'
  calc V⁻¹ * ‖∑ M ∈ rankBall n n F r 0, matAddChar ψ H M‖
      ≤ V⁻¹ * ((Fintype.card F : ℝ) ^ r * (rankBallCount (n - 1) (n - 1) F r : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hV_pos.le)
    _ = V⁻¹ * ((Fintype.card F : ℝ) ^ (-(r : ℤ)) *
          ((Fintype.card F : ℝ) ^ (2 * r) * (rankBallCount (n - 1) (n - 1) F r : ℝ))) := by
          congr 1
          rw [← zpow_natCast (Fintype.card F : ℝ) r,
            ← zpow_natCast (Fintype.card F : ℝ) (2 * r),
            ← mul_assoc, ← zpow_add₀ hq_ne]
          congr 2
          omega
    _ ≤ V⁻¹ * ((Fintype.card F : ℝ) ^ (-(r : ℤ)) * V) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hV_pos.le)
          exact mul_le_mul_of_nonneg_left hvol_le (by positivity)
    _ = (Fintype.card F : ℝ) ^ (-(r : ℤ)) := by
          rw [← mul_assoc, mul_comm V⁻¹ _, mul_assoc, inv_mul_cancel₀ hV_pos.ne', mul_one]

/-- **Theorem 4 (`\label{thm:rho}`, unified single-upload bound)**: for $1 \le r < n$, uniform
$A \in F^{n \times n}$, and either mask sampling method `method`,
$\rho_{\mathrm{m}}(A; A + R) \le q^{-r}$ where $q = |F|$. -/
theorem maxCorr_single_le (method : MaskSamplingMethod) {F : Type*} [Field F] [Fintype F]
    (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r < n) :
    maxCorr (singleUploadJointPMF (PMF.uniformFintype (Matrix (Fin n) (Fin n) F))
      (maskPMF n n F r method)) ≤ (Fintype.card F : ℝ) ^ (-(r : ℤ)) := by
  cases method with
  | lowRankBall =>
    rw [maskPMF_lowRankBall]
    exact maxCorr_lowRankBall_le n r hr1 hrn
  | lowRankFactors =>
    rw [maskPMF_lowRankFactors]
    exact (maxCorr_lowRankFactors n r hr1 hrn).le

/-- **Theorem 4 (`\label{thm:rho}`, full-view equality for protocol masks)**: for independent
uniform inputs $(A, B)$ and independent masks $R, S$ sampled using `method`,
$\rho_{\mathrm{m}}((A, B); (X, Y, X Y)) = \rho_{\mathrm{m}}(A; A + R)$. -/
theorem maxCorr_pair_fullView_eq (method : MaskSamplingMethod)
    {F : Type*} [Field F] [Fintype F] (n r : ℕ) :
    maxCorr (pairFullViewPMF
      (PMF.uniformFintype (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F))
      (maskPMF n n F r method) (maskPMF n n F r method)) =
    maxCorr (singleUploadJointPMF (PMF.uniformFintype (Matrix (Fin n) (Fin n) F))
      (maskPMF n n F r method)) :=
  maxCorr_pairFullView_eq_singleUpload (maskPMF n n F r method)

/-- Single-upload maximal-correlation secrecy at level $q^{-r}$ for $1 \le r < n$. -/
theorem providesSingleMaxCorrSecrecy_pow_neg (method : MaskSamplingMethod)
    (n r : ℕ) (F : Type*) [Field F] [Fintype F] (hr1 : 1 ≤ r) (hrn : r < n) :
    ProvidesSingleMaxCorrSecrecy method n r F ((Fintype.card F : ℝ) ^ (-(r : ℤ))) := by
  rw [providesSingleMaxCorrSecrecy_iff]
  exact maxCorr_single_le method n r hr1 hrn

/-- Equivalence between full-view and single-upload $\rho$-maximal-correlation secrecy. -/
theorem providesMaxCorrSecrecy_iff_single (method : MaskSamplingMethod)
    (n r : ℕ) (F : Type*) [Field F] [Fintype F] (ρ : ℝ) :
    ProvidesMaxCorrSecrecy method n r F ρ ↔ ProvidesSingleMaxCorrSecrecy method n r F ρ := by
  rw [providesMaxCorrSecrecy_iff, providesSingleMaxCorrSecrecy_iff, maxCorr_pair_fullView_eq]

/-- **Theorem 4 (`\label{thm:rho}`, full-protocol secrecy)**: for $1 \le r < n$ and either mask
sampling method `method`, the protocol provides $q^{-r}$-maximal-correlation secrecy against the
complete server view $\mathcal{T} = (X, Y, X Y)$, where $q = |F|$. -/
theorem providesMaxCorrSecrecy_pow_neg (method : MaskSamplingMethod)
    (n r : ℕ) (F : Type*) [Field F] [Fintype F] (hr1 : 1 ≤ r) (hrn : r < n) :
    ProvidesMaxCorrSecrecy method n r F ((Fintype.card F : ℝ) ^ (-(r : ℤ))) := by
  rw [providesMaxCorrSecrecy_iff_single]
  exact providesSingleMaxCorrSecrecy_pow_neg method n r F hr1 hrn

end TheoremFour

/-! ### Section 2: Concrete Intended-Domain Witness over $\mathbb{F}_2$ -/

section Witness

/-- Concrete intended-domain witness over $\mathbb{F}_2$ for $n = 2$ and $r = 1$: the full
server view under Low-Rank Factors masking achieves exact maximal correlation $1 / 2$, and both
masking methods provide $(1 / 2)$-maximal-correlation secrecy. -/
theorem witness_maxCorr_zmodTwo :
    maxCorr (pairFullViewPMF
      (PMF.uniformFintype
        (Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2)))
      (lowRankFactorsPMF 2 2 (ZMod 2) 1) (lowRankFactorsPMF 2 2 (ZMod 2) 1)) = 1 / 2 ∧
    ∀ method : MaskSamplingMethod, ProvidesMaxCorrSecrecy method 2 1 (ZMod 2) (1 / 2) := by
  have hval : ((Fintype.card (ZMod 2) : ℝ) ^ (-((1 : ℕ) : ℤ))) = 1 / 2 := by
    norm_num
  refine ⟨?_, fun method ↦ ?_⟩
  · rw [maxCorr_pairFullView_eq_singleUpload, maxCorr_lowRankFactors 2 1 le_rfl (by omega), hval]
  · simpa [hval] using providesMaxCorrSecrecy_pow_neg method 2 1 (ZMod 2) le_rfl (by omega)

end Witness

end

end Papers.arxiv_2609_18876
