module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phil Howlett, Brendan K Beare, "The natural
   components of an autoregressive time series on Banach space", arXiv:2609.17960,
   https://arxiv.org/abs/2609.17960. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17960.PencilLaurent
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Global Resolvent Representation and Spectral Projection Orthogonality

Global partial-fraction representation of the resolvent $R(z) = (A_0 + z A_1)^{-1}$ of a bounded
linear operator pencil with isolated finite spectrum $\sigma(A) \subset \mathbb{C}_\infty$,
pairwise orthogonality and partition-of-unity properties of the spectral projections $P_\zeta$
and $Q_\zeta$, block diagonalization of $A_0$ and $A_1$, and invertibility on spectral subspaces
(Section 2 of Howlett and Beare, `arXiv:2609.17960`).

## Main declarations

* `Papers.arxiv_2609_17960.resolventAt_eq_sum_laurentSingularPart`: global additive Laurent
  representation $R(z) = \sum_{\zeta \in \sigma(A) \cap \mathbb{C}} R_{\zeta, \mathrm{sg}}(z)
  + R_{\infty, \mathrm{sg}}(z)$ for $z \in \mathbb{C} \setminus (\sigma(A) \cap \mathbb{C})$.
* `Papers.arxiv_2609_17960.resolventAt_eq_sum_inverse`: closed-form representation
  $R(z) = \sum_{\zeta \in \sigma(A) \cap \mathbb{C}} [(z - \zeta) I_X + R_{\zeta, -1}
  A_{\zeta, 0}]^{-1} R_{\zeta, -1} + [I_X + z R_{\infty, 0} A_1]^{-1} R_{\infty, 0}$.
* `Papers.arxiv_2609_17960.projX_mul_projX_of_ne`,
  `Papers.arxiv_2609_17960.projY_mul_projY_of_ne`,
  `Papers.arxiv_2609_17960.projX_mul_projXInfty`,
  `Papers.arxiv_2609_17960.projXInfty_mul_projX`,
  `Papers.arxiv_2609_17960.projY_mul_projYInfty`,
  `Papers.arxiv_2609_17960.projYInfty_mul_projY`,
  `Papers.arxiv_2609_17960.sum_projX_add_projXInfty`, and
  `Papers.arxiv_2609_17960.sum_projY_add_projYInfty`.
* `Papers.arxiv_2609_17960.A₀_eq_sum_proj`, `Papers.arxiv_2609_17960.A₁_eq_sum_proj`,
  `Papers.arxiv_2609_17960.bijOn_A₁_range_projX`,
  `Papers.arxiv_2609_17960.bijOn_A₀_range_projXInfty`,
  `Papers.arxiv_2609_17960.bijOn_linearPencil_range_projX`,
  `Papers.arxiv_2609_17960.not_bijOn_shiftedPencil_range_projX`, and
  `Papers.arxiv_2609_17960.bijOn_linearPencil_range_projXInfty`.
-/

@[expose] public section

open Complex Set Metric Filter Topology
open scoped Real NNReal ENNReal Topology

namespace Papers.arxiv_2609_17960

section SingularPencilIdentities

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

omit [CompleteSpace X] in
private lemma projX_def' (A₀ A₁ : X →L[ℂ] Y) (ζ : ℂ) :
    projX A₀ A₁ ζ = (laurentCoeff A₀ A₁ ζ (-1)).comp A₁ := rfl

omit [CompleteSpace X] in
private lemma projY_def' (A₀ A₁ : X →L[ℂ] Y) (ζ : ℂ) :
    projY A₀ A₁ ζ = A₁.comp (laurentCoeff A₀ A₁ ζ (-1)) := rfl

omit [CompleteSpace X] in
private lemma projXInfty_def' (A₀ A₁ : X →L[ℂ] Y) :
    projXInfty A₀ A₁ = (inftyLaurentCoeff A₀ A₁ 0).comp A₀ := rfl

omit [CompleteSpace X] in
private lemma projYInfty_def' (A₀ A₁ : X →L[ℂ] Y) :
    projYInfty A₀ A₁ = A₀.comp (inftyLaurentCoeff A₀ A₁ 0) := rfl

private lemma unit_inv_commute {E : Type*} [Ring E] (u : Eˣ) {P : E}
    (hcomm : u.val * P = P * u.val) :
    P * (u⁻¹ : Eˣ).val = (u⁻¹ : Eˣ).val * P := by
  calc
    P * (u⁻¹ : Eˣ).val
        = ((u⁻¹ : Eˣ).val * u.val) * (P * (u⁻¹ : Eˣ).val) := by simp
    _ = (u⁻¹ : Eˣ).val * (u.val * P) * (u⁻¹ : Eˣ).val := by simp
    _ = (u⁻¹ : Eˣ).val * (P * u.val) * (u⁻¹ : Eˣ).val := by rw [hcomm]
    _ = (u⁻¹ : Eˣ).val * P * (u.val * (u⁻¹ : Eˣ).val) := by simp [mul_assoc]
    _ = (u⁻¹ : Eˣ).val * P := by simp

private lemma isUnit_zsmul_one_add_of_isQuasinilpotent {E : Type*} [NormedRing E]
    [NormedAlgebra ℂ E] [CompleteSpace E] {M : E} (hM : IsQuasinilpotent M) (c : ℂ) :
    IsUnit ((1 : E) + c • M) := by
  have hqn : IsQuasinilpotent (-(c • M)) := by
    rw [isQuasinilpotent_iff_tendsto_norm_pow_rpow] at hM ⊢
    have hmul : Tendsto (fun n : ℕ => ‖-c‖ * (‖M ^ n‖ ^ (n : ℝ)⁻¹)) atTop (𝓝 (‖-c‖ * 0)) :=
      tendsto_const_nhds.mul hM
    rw [mul_zero] at hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
      (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_le : ‖(-(c • M)) ^ n‖ ≤ ‖-c‖ ^ n * ‖M ^ n‖ := by
      rw [← neg_smul, smul_pow, norm_smul, norm_pow]
    calc
      ‖(-(c • M)) ^ n‖ ^ (n : ℝ)⁻¹
          ≤ (‖-c‖ ^ n * ‖M ^ n‖) ^ (n : ℝ)⁻¹ :=
            Real.rpow_le_rpow (norm_nonneg _) hpow_le (by positivity)
      _ = (‖-c‖ ^ n) ^ (n : ℝ)⁻¹ * ‖M ^ n‖ ^ (n : ℝ)⁻¹ :=
            Real.mul_rpow (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
      _ = ‖-c‖ * ‖M ^ n‖ ^ (n : ℝ)⁻¹ := by
            rw [← Real.rpow_natCast ‖-c‖ n, ← Real.rpow_mul (norm_nonneg _),
              mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
  have hu := hqn.isUnit_one_sub
  rwa [sub_neg_eq_add] at hu

/-- Closed-form representation
$R_{\infty, \mathrm{sg}}(z) = [I_X + z R_{\infty, 0} A_1]^{-1} R_{\infty, 0}$ for all
$z \in \mathbb{C}$ when $\infty$ is isolated in $\sigma(A)$. -/
theorem inftySingularPart_eq_inverse_mul
    {A₀ A₁ : X →L[ℂ] Y} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ) (z : ℂ) :
    inftySingularPart A₀ A₁ z =
      (Ring.inverse ((1 : X →L[ℂ] X) +
        z • ((inftyLaurentCoeff A₀ A₁ 0).comp A₁))).comp
          (inftyLaurentCoeff A₀ A₁ 0) := by
  let M : X →L[ℂ] X := (inftyLaurentCoeff A₀ A₁ 0).comp A₁
  have hunit : IsUnit ((1 : X →L[ℂ] X) + z • M) :=
    isUnit_zsmul_one_add_of_isQuasinilpotent
      (isQuasinilpotent_inftyLaurentCoeff_zero_mul_A₁ hr hsub) z
  let pre := ContinuousLinearMap.compL ℂ Y X X ((1 : X →L[ℂ] X) + z • M)
  let f : ℕ → (Y →L[ℂ] X) := fun l => z ^ l • inftyLaurentCoeff A₀ A₁ l
  have hf0 : f 0 = inftyLaurentCoeff A₀ A₁ 0 := by simp [f]
  have hsum_lhs : HasSum (fun l : ℕ => pre (f l)) (pre (inftySingularPart A₀ A₁ z)) :=
    (hasSum_inftySingularPart hr hsub z).map pre pre.continuous
  have hterm : ∀ l : ℕ, pre (f l) = f l - f (l + 1) := fun l => by
    have hstep_M : M.comp (inftyLaurentCoeff A₀ A₁ l) = -inftyLaurentCoeff A₀ A₁ (l + 1) := by
      have hcast : ((l : ℤ) + 1) = ((l + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast, laurentCoeff_infty_eq_pow hr hsub l, laurentCoeff_infty_eq_pow hr hsub (l + 1)]
      ext x
      simp only [M, ContinuousLinearMap.comp_apply, smul_apply, neg_apply, pow_succ',
        mul_apply_eq_comp]
      rw [map_smul, ← smul_neg, mul_smul]; simp
    ext y
    have h1 : M (inftyLaurentCoeff A₀ A₁ l y) = -(inftyLaurentCoeff A₀ A₁ (l + 1) y) :=
      DFunLike.congr_fun hstep_M y
    simp only [f, pre, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
      add_apply, smul_apply, one_apply_eq_self, sub_apply, map_smul, pow_succ',
      Nat.cast_add, Nat.cast_one]
    rw [smul_add, smul_smul, mul_comm z, h1, smul_neg, ← sub_eq_add_neg]
  have hpartial : ∀ L : ℕ, ∑ l ∈ Finset.range L, pre (f l) = f 0 - f L := fun L => by
    simp_rw [hterm]; exact Finset.sum_range_sub' f L
  have hsum_nat : Tendsto (fun L : ℕ => inftyLaurentCoeff A₀ A₁ 0 - f L) atTop
      (𝓝 (pre (inftySingularPart A₀ A₁ z))) := by
    rw [← hf0]; simpa only [hpartial] using hsum_lhs.tendsto_sum_nat
  have htend_rem : Tendsto (fun L : ℕ => inftyLaurentCoeff A₀ A₁ 0 - f L) atTop
      (𝓝 (inftyLaurentCoeff A₀ A₁ 0)) := by
    simpa using tendsto_const_nhds.sub
      (hasSum_inftySingularPart hr hsub z).summable.tendsto_atTop_zero
  have hlim : pre (inftySingularPart A₀ A₁ z) = inftyLaurentCoeff A₀ A₁ 0 :=
    tendsto_nhds_unique hsum_nat htend_rem
  rcases hunit with ⟨u, hu⟩
  rw [show Ring.inverse ((1 : X →L[ℂ] X) + z • M) = (u⁻¹ : (X →L[ℂ] X)ˣ).val by
    rw [← hu, Ring.inverse_unit]]
  ext y
  have hlu : u.val (inftySingularPart A₀ A₁ z y) = inftyLaurentCoeff A₀ A₁ 0 y := by
    simpa [pre, hu] using DFunLike.congr_fun hlim y
  calc
    inftySingularPart A₀ A₁ z y
        = ((u⁻¹ : (X →L[ℂ] X)ˣ).val * u.val) (inftySingularPart A₀ A₁ z y) := by simp
    _ = (u⁻¹ : (X →L[ℂ] X)ˣ).val (inftyLaurentCoeff A₀ A₁ 0 y) := by rw [← hlu]; rfl

/-- Fundamental right-inverse identity $R_{\zeta, \mathrm{sg}}(z) (A_0 + z A_1) = P_\zeta$ for
all $z \ne \zeta$. -/
theorem laurentSingularPart_mul_linearPencil [CompleteSpace Y]
    {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) {z : ℂ} (hz : z ≠ ζ) :
    (laurentSingularPart A₀ A₁ ζ z).comp (linearPencil A₀ A₁ z) = projX A₀ A₁ ζ := by
  let N : X →L[ℂ] X := (laurentCoeff A₀ A₁ ζ (-1)).comp (shiftedPencil A₀ A₁ ζ)
  let P : X →L[ℂ] X := projX A₀ A₁ ζ
  have hzc : z - ζ ≠ 0 := sub_ne_zero.mpr hz
  have hunit : IsUnit ((z - ζ) • (1 : X →L[ℂ] X) + N) := by
    have hu := (isQuasinilpotent_laurentCoeff_neg_one_mul_shifted hr hsub).isUnit_sub_smul
      (neg_ne_zero.mpr hzc)
    rwa [Algebra.algebraMap_eq_smul_one, neg_smul, sub_neg_eq_add, add_comm] at hu
  rcases hunit with ⟨u, hu⟩
  have hQ_sh : (projY A₀ A₁ ζ).comp (shiftedPencil A₀ A₁ ζ) =
      (shiftedPencil A₀ A₁ ζ).comp P := by
    ext x
    have h0 := DFunLike.congr_fun (projY_mul_A₀ hr hsub) x
    have h1 := DFunLike.congr_fun (projY_mul_A₁ A₀ A₁ ζ) x
    rw [shiftedPencil_def]
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, map_add, map_smul] at h0 h1 ⊢
    rw [h0, h1]
  have hNP : N * P = N := by
    have hid := laurentCoeff_mul_A₁_mul_laurentCoeff_neg_one hr hsub (-1)
    rw [ite_eq_left (by decide)] at hid
    ext x
    have h1 := DFunLike.congr_fun hQ_sh x
    have h2 := DFunLike.congr_fun hid (shiftedPencil A₀ A₁ ζ x)
    dsimp [N]
    rw [projY_def'] at h1
    simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp] at h1 h2 ⊢
    rw [h1] at h2
    exact h2
  have hR1 : (laurentCoeff A₀ A₁ ζ (-1)).comp (linearPencil A₀ A₁ z) = u.val * P := by
    rw [linearPencil_eq_shifted A₀ A₁ ζ z, hu]
    ext x
    have h1 := DFunLike.congr_fun hNP x
    dsimp [N, P] at h1 ⊢
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      one_apply_eq_self, mul_apply_eq_comp] at h1 ⊢
    rw [map_add, map_smul, h1, add_comm, projX_def']; rfl
  rw [laurentSingularPart_eq_inverse_mul hr hsub hz,
    show Ring.inverse ((z - ζ) • (1 : X →L[ℂ] X) + N) = (u⁻¹ : (X →L[ℂ] X)ˣ).val by
      rw [← hu, Ring.inverse_unit]]
  ext x
  have h2 : (laurentCoeff A₀ A₁ ζ (-1)) (linearPencil A₀ A₁ z x) = u.val (P x) :=
    DFunLike.congr_fun hR1 x
  simp only [ContinuousLinearMap.comp_apply, h2]
  change ((u⁻¹ : (X →L[ℂ] X)ˣ).val * u.val) (P x) = P x
  simp

/-- Fundamental left-inverse identity $(A_0 + z A_1) R_{\zeta, \mathrm{sg}}(z) = Q_\zeta$ for
all $z \ne \zeta$. -/
theorem linearPencil_mul_laurentSingularPart [CompleteSpace Y]
    {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) {z : ℂ} (hz : z ≠ ζ) :
    (linearPencil A₀ A₁ z).comp (laurentSingularPart A₀ A₁ ζ z) = projY A₀ A₁ ζ := by
  let N : X →L[ℂ] X := (laurentCoeff A₀ A₁ ζ (-1)).comp (shiftedPencil A₀ A₁ ζ)
  let P : X →L[ℂ] X := projX A₀ A₁ ζ
  have hzc : z - ζ ≠ 0 := sub_ne_zero.mpr hz
  have hunit : IsUnit ((z - ζ) • (1 : X →L[ℂ] X) + N) := by
    have hu := (isQuasinilpotent_laurentCoeff_neg_one_mul_shifted hr hsub).isUnit_sub_smul
      (neg_ne_zero.mpr hzc)
    rwa [Algebra.algebraMap_eq_smul_one, neg_smul, sub_neg_eq_add, add_comm] at hu
  rcases hunit with ⟨u, hu⟩
  have hPR : P.comp (laurentCoeff A₀ A₁ ζ (-1)) = laurentCoeff A₀ A₁ ζ (-1) := by
    have h := laurentCoeff_mul_A₁_mul_laurentCoeff_neg_one hr hsub (-1)
    rw [ite_eq_left (by decide)] at h; exact h
  have hQ_sh : (projY A₀ A₁ ζ).comp (shiftedPencil A₀ A₁ ζ) =
      (shiftedPencil A₀ A₁ ζ).comp P := by
    ext x
    have h0 := DFunLike.congr_fun (projY_mul_A₀ hr hsub) x
    have h1 := DFunLike.congr_fun (projY_mul_A₁ A₀ A₁ ζ) x
    rw [shiftedPencil_def]
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, map_add, map_smul] at h0 h1 ⊢
    rw [h0, h1]
  have hNP : N * P = N := by
    have hid := laurentCoeff_mul_A₁_mul_laurentCoeff_neg_one hr hsub (-1)
    rw [ite_eq_left (by decide)] at hid
    ext x
    have h1 := DFunLike.congr_fun hQ_sh x
    have h2 := DFunLike.congr_fun hid (shiftedPencil A₀ A₁ ζ x)
    dsimp [N]
    rw [projY_def'] at h1
    simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp] at h1 h2 ⊢
    rw [h1] at h2
    exact h2
  have hPN : P * N = N := by
    ext x; have h1 := DFunLike.congr_fun hPR (shiftedPencil A₀ A₁ ζ x)
    dsimp [N, P] at h1 ⊢
    simpa using h1
  have hu_comm : u.val * P = P * u.val := by
    rw [hu, add_mul, mul_add, hNP, hPN]; ext x; simp
  have hinv_comm := unit_inv_commute u hu_comm
  have hPA : (projY A₀ A₁ ζ).comp (linearPencil A₀ A₁ z) = (linearPencil A₀ A₁ z).comp P := by
    rw [linearPencil_eq_shifted A₀ A₁ ζ z]; ext x
    have h1 := DFunLike.congr_fun hQ_sh x
    have h2 := DFunLike.congr_fun (projY_mul_A₁ A₀ A₁ ζ) x
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, map_add, map_smul] at h1 h2 ⊢
    rw [h1, h2]
  have hPR_sg : P.comp (laurentSingularPart A₀ A₁ ζ z) = laurentSingularPart A₀ A₁ ζ z := by
    rw [laurentSingularPart_eq_inverse_mul hr hsub hz,
      show Ring.inverse ((z - ζ) • (1 : X →L[ℂ] X) + N) = (u⁻¹ : (X →L[ℂ] X)ˣ).val by
        rw [← hu, Ring.inverse_unit]]
    ext y
    have h1 := DFunLike.congr_fun hinv_comm (laurentCoeff A₀ A₁ ζ (-1) y)
    have h2 := DFunLike.congr_fun hPR y
    simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp] at h1 h2 ⊢
    rw [h1, h2]
  have hR1 : (laurentCoeff A₀ A₁ ζ (-1)).comp (linearPencil A₀ A₁ z) = u.val * P := by
    rw [linearPencil_eq_shifted A₀ A₁ ζ z, hu]
    ext x
    have hNPx := DFunLike.congr_fun hNP x
    dsimp [N, P] at hNPx ⊢
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      one_apply_eq_self, mul_apply_eq_comp] at hNPx ⊢
    rw [map_add, map_smul, hNPx, add_comm, projX_def']; rfl
  have hinner : (laurentCoeff A₀ A₁ ζ (-1)).comp
      ((linearPencil A₀ A₁ z).comp (laurentSingularPart A₀ A₁ ζ z)) =
      laurentCoeff A₀ A₁ ζ (-1) := by
    have hassoc : (laurentCoeff A₀ A₁ ζ (-1)).comp
        ((linearPencil A₀ A₁ z).comp (laurentSingularPart A₀ A₁ ζ z)) =
        ((laurentCoeff A₀ A₁ ζ (-1)).comp (linearPencil A₀ A₁ z)).comp
          (laurentSingularPart A₀ A₁ ζ z) := by ext y; simp
    rw [hassoc, hR1, laurentSingularPart_eq_inverse_mul hr hsub hz,
      show Ring.inverse ((z - ζ) • (1 : X →L[ℂ] X) + N) = (u⁻¹ : (X →L[ℂ] X)ˣ).val by
        rw [← hu, Ring.inverse_unit]]
    ext y
    have h1 := DFunLike.congr_fun hinv_comm (laurentCoeff A₀ A₁ ζ (-1) y)
    have h2 := DFunLike.congr_fun hPR y
    simp only [ContinuousLinearMap.comp_apply] at h1 h2 ⊢
    change u.val ((P * (u⁻¹ : (X →L[ℂ] X)ˣ).val) (laurentCoeff A₀ A₁ ζ (-1) y)) =
      laurentCoeff A₀ A₁ ζ (-1) y
    rw [h1]
    change (u.val * (u⁻¹ : (X →L[ℂ] X)ˣ).val) (P (laurentCoeff A₀ A₁ ζ (-1) y)) =
      laurentCoeff A₀ A₁ ζ (-1) y
    simp [h2]
  calc
    (linearPencil A₀ A₁ z).comp (laurentSingularPart A₀ A₁ ζ z)
        = (linearPencil A₀ A₁ z).comp (P.comp (laurentSingularPart A₀ A₁ ζ z)) := by rw [hPR_sg]
    _ = ((projY A₀ A₁ ζ).comp (linearPencil A₀ A₁ z)).comp (laurentSingularPart A₀ A₁ ζ z) := by
          rw [hPA]; ext y; simp
    _ = A₁.comp ((laurentCoeff A₀ A₁ ζ (-1)).comp
          ((linearPencil A₀ A₁ z).comp (laurentSingularPart A₀ A₁ ζ z))) := by
          rw [projY_def']; ext y; simp
    _ = projY A₀ A₁ ζ := by rw [hinner, projY_def']

/-- Fundamental right-inverse identity at $\infty$: $R_{\infty, \mathrm{sg}}(z) (A_0 + z A_1) =
P_\infty$ for all $z \in \mathbb{C}$. -/
theorem inftySingularPart_mul_linearPencil [CompleteSpace Y]
    {A₀ A₁ : X →L[ℂ] Y} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ) (z : ℂ) :
    (inftySingularPart A₀ A₁ z).comp (linearPencil A₀ A₁ z) = projXInfty A₀ A₁ := by
  let M : X →L[ℂ] X := (inftyLaurentCoeff A₀ A₁ 0).comp A₁
  let P : X →L[ℂ] X := projXInfty A₀ A₁
  have hunit : IsUnit ((1 : X →L[ℂ] X) + z • M) :=
    isUnit_zsmul_one_add_of_isQuasinilpotent
      (isQuasinilpotent_inftyLaurentCoeff_zero_mul_A₁ hr hsub) z
  rcases hunit with ⟨u, hu⟩
  have hMP : M * P = M := by
    have hQ := projYInfty_mul_A₁ hr hsub
    have hid := laurentCoeff_mul_A₁_mul_laurentCoeff_neg_one hr hsub (-1)
    rw [ite_eq_left (by decide)] at hid
    ext x
    have h1 := DFunLike.congr_fun hQ x
    have h2 := DFunLike.congr_fun hid (A₁ x)
    dsimp [M]
    rw [projYInfty_def', inftyLaurentCoeff_def] at h1
    simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp, neg_zero, zero_sub] at h1 h2 ⊢
    rw [h1] at h2
    exact h2
  have hR0 : (inftyLaurentCoeff A₀ A₁ 0).comp (linearPencil A₀ A₁ z) = u.val * P := by
    rw [hu]; ext x
    have h1 := DFunLike.congr_fun hMP x
    dsimp [M, P] at h1 ⊢
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, one_apply_eq_self,
      mul_apply_eq_comp] at h1 ⊢
    rw [map_add, map_smul, h1, projXInfty_def']; rfl
  rw [inftySingularPart_eq_inverse_mul hr hsub z,
    show Ring.inverse ((1 : X →L[ℂ] X) + z • M) = (u⁻¹ : (X →L[ℂ] X)ˣ).val by
      rw [← hu, Ring.inverse_unit]]
  ext x
  have h2 := DFunLike.congr_fun hR0 x
  simp only [ContinuousLinearMap.comp_apply] at h2 ⊢
  rw [h2]
  change ((u⁻¹ : (X →L[ℂ] X)ˣ).val * u.val) (P x) = P x
  simp

/-- Fundamental left-inverse identity at $\infty$: $(A_0 + z A_1) R_{\infty, \mathrm{sg}}(z) =
Q_\infty$ for all $z \in \mathbb{C}$. -/
theorem linearPencil_mul_inftySingularPart [CompleteSpace Y]
    {A₀ A₁ : X →L[ℂ] Y} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ) (z : ℂ) :
    (linearPencil A₀ A₁ z).comp (inftySingularPart A₀ A₁ z) = projYInfty A₀ A₁ := by
  let M : X →L[ℂ] X := (inftyLaurentCoeff A₀ A₁ 0).comp A₁
  let P : X →L[ℂ] X := projXInfty A₀ A₁
  have hunit : IsUnit ((1 : X →L[ℂ] X) + z • M) :=
    isUnit_zsmul_one_add_of_isQuasinilpotent
      (isQuasinilpotent_inftyLaurentCoeff_zero_mul_A₁ hr hsub) z
  rcases hunit with ⟨u, hu⟩
  have hPR : P.comp (inftyLaurentCoeff A₀ A₁ 0) = inftyLaurentCoeff A₀ A₁ 0 := by
    have h := laurentCoeff_mul_A₁_mul_laurentCoeff_neg_one hr hsub (-1)
    rw [ite_eq_left (by decide)] at h; exact h
  have hMP : M * P = M := by
    have hQ := projYInfty_mul_A₁ hr hsub
    have hid := laurentCoeff_mul_A₁_mul_laurentCoeff_neg_one hr hsub (-1)
    rw [ite_eq_left (by decide)] at hid
    ext x
    have h1 := DFunLike.congr_fun hQ x
    have h2 := DFunLike.congr_fun hid (A₁ x)
    dsimp [M]
    rw [projYInfty_def', inftyLaurentCoeff_def] at h1
    simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp, neg_zero, zero_sub] at h1 h2 ⊢
    rw [h1] at h2
    exact h2
  have hPM : P * M = M := by
    ext x; have h1 := DFunLike.congr_fun hPR (A₁ x)
    dsimp [M, P] at h1 ⊢
    simpa using h1
  have hu_comm : u.val * P = P * u.val := by
    rw [hu, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hMP, hPM, one_mul, mul_one]
  have hinv_comm := unit_inv_commute u hu_comm
  have hR0 : (inftyLaurentCoeff A₀ A₁ 0).comp (linearPencil A₀ A₁ z) = u.val * P := by
    rw [hu]; ext x
    have h1 := DFunLike.congr_fun hMP x
    dsimp [M, P] at h1 ⊢
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, one_apply_eq_self,
      mul_apply_eq_comp] at h1 ⊢
    rw [map_add, map_smul, h1, projXInfty_def']; rfl
  have hinner : (inftyLaurentCoeff A₀ A₁ 0).comp
      ((linearPencil A₀ A₁ z).comp (inftySingularPart A₀ A₁ z)) =
      inftyLaurentCoeff A₀ A₁ 0 := by
    have hassoc : (inftyLaurentCoeff A₀ A₁ 0).comp
        ((linearPencil A₀ A₁ z).comp (inftySingularPart A₀ A₁ z)) =
        ((inftyLaurentCoeff A₀ A₁ 0).comp (linearPencil A₀ A₁ z)).comp
          (inftySingularPart A₀ A₁ z) := by ext y; simp
    rw [hassoc, hR0, inftySingularPart_eq_inverse_mul hr hsub z,
      show Ring.inverse ((1 : X →L[ℂ] X) + z • M) = (u⁻¹ : (X →L[ℂ] X)ˣ).val by
        rw [← hu, Ring.inverse_unit]]
    ext y
    have h1 := DFunLike.congr_fun hinv_comm (inftyLaurentCoeff A₀ A₁ 0 y)
    have h2 := DFunLike.congr_fun hPR y
    simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp] at h1 h2 ⊢
    change u.val (P ((u⁻¹ : (X →L[ℂ] X)ˣ).val (inftyLaurentCoeff A₀ A₁ 0 y))) =
      inftyLaurentCoeff A₀ A₁ 0 y
    rw [h1, h2]
    change (u.val * (u⁻¹ : (X →L[ℂ] X)ˣ).val) (inftyLaurentCoeff A₀ A₁ 0 y) =
      inftyLaurentCoeff A₀ A₁ 0 y
    simp
  have hPA : (projYInfty A₀ A₁).comp (linearPencil A₀ A₁ z) = (linearPencil A₀ A₁ z).comp P := by
    ext x
    have h1 := DFunLike.congr_fun (projYInfty_mul_A₀ A₀ A₁) x
    have h2 := DFunLike.congr_fun (projYInfty_mul_A₁ hr hsub) x
    rw [linearPencil_def]
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, map_add, map_smul] at h1 h2 ⊢
    rw [h1, h2]
  have hPR_sg : P.comp (inftySingularPart A₀ A₁ z) = inftySingularPart A₀ A₁ z := by
    rw [inftySingularPart_eq_inverse_mul hr hsub z,
      show Ring.inverse ((1 : X →L[ℂ] X) + z • M) = (u⁻¹ : (X →L[ℂ] X)ˣ).val by
        rw [← hu, Ring.inverse_unit]]
    ext y
    have h1 := DFunLike.congr_fun hinv_comm (inftyLaurentCoeff A₀ A₁ 0 y)
    have h2 := DFunLike.congr_fun hPR y
    simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp] at h1 h2 ⊢
    rw [h1, h2]
  calc
    (linearPencil A₀ A₁ z).comp (inftySingularPart A₀ A₁ z)
        = (linearPencil A₀ A₁ z).comp (P.comp (inftySingularPart A₀ A₁ z)) := by rw [hPR_sg]
    _ = ((projYInfty A₀ A₁).comp (linearPencil A₀ A₁ z)).comp (inftySingularPart A₀ A₁ z) := by
          rw [hPA]; ext y; simp
    _ = A₀.comp ((inftyLaurentCoeff A₀ A₁ 0).comp
          ((linearPencil A₀ A₁ z).comp (inftySingularPart A₀ A₁ z))) := by
          rw [projYInfty_def']; ext y; simp
    _ = projYInfty A₀ A₁ := by rw [hinner, projYInfty_def']

end SingularPencilIdentities

section GlobalResolvent

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Global additive Laurent representation of the resolvent:
for a linear pencil $A(z) = A_0 + z A_1$ with isolated finite spectrum
$\sigma(A) \subset \mathbb{C}_\infty$,
$$R(z) = \sum_{\zeta \in \sigma(A) \cap \mathbb{C}} R_{\zeta, \mathrm{sg}}(z) +
R_{\infty, \mathrm{sg}}(z)$$
for every $z \in \mathbb{C} \setminus (\sigma(A) \cap \mathbb{C})$. -/
theorem resolventAt_eq_sum_laurentSingularPart {A₀ A₁ : X →L[ℂ] Y}
    (hspec : HasIsolatedFiniteSpectrum A₀ A₁) {z : ℂ} (hz : z ∉ finiteSpectrum A₀ A₁) :
    resolventAt A₀ A₁ z =
      ∑ ζ ∈ hspec.finiteFinset, laurentSingularPart A₀ A₁ ζ z +
        inftySingularPart A₀ A₁ z := by
  classical
  obtain ⟨r_inf, hr_inf, hsub_inf⟩ := hspec.swap.exists_punctured_ball_subset_compl 0
  let D_ext : ℂ → (Y →L[ℂ] X) := fun w =>
    if hw : w ∈ finiteSpectrum A₀ A₁ then
      laurentRegularPart A₀ A₁ w w -
        ∑ η ∈ hspec.finiteFinset.erase w, laurentSingularPart A₀ A₁ η w -
        inftySingularPart A₀ A₁ w
    else
      resolventAt A₀ A₁ w -
        ∑ η ∈ hspec.finiteFinset, laurentSingularPart A₀ A₁ η w -
        inftySingularPart A₀ A₁ w
  have hD_diff : Differentiable ℂ D_ext := by
    intro w
    by_cases hw : w ∈ finiteSpectrum A₀ A₁
    · obtain ⟨r_w, hr_w, hsub_w⟩ := hspec.exists_punctured_ball_subset_compl w
      let S : Finset ℂ := hspec.finiteFinset.erase w
      have hw_not_S : w ∉ (S : Set ℂ) := by simp [S]
      obtain ⟨δ₁, hδ₁, hsub_S⟩ :=
        Metric.isOpen_iff.mp (S.finite_toSet.isClosed.isOpen_compl) w hw_not_S
      let δ : ℝ := min r_w δ₁
      have hδ : 0 < δ := lt_min hr_w hδ₁
      let g : ℂ → (Y →L[ℂ] X) := fun u =>
        laurentRegularPart A₀ A₁ w u -
          ∑ η ∈ S, laurentSingularPart A₀ A₁ η u -
          inftySingularPart A₀ A₁ u
      have hg_diff : DifferentiableOn ℂ g (Metric.ball w δ) := by
        refine (((differentiableOn_laurentRegularPart hr_w hsub_w).mono
          (Metric.ball_subset_ball (min_le_left _ _))).sub ?_).sub
          (differentiable_inftySingularPart hr_inf hsub_inf).differentiableOn
        refine DifferentiableOn.fun_sum fun η hη => ?_
        obtain ⟨r_η, hr_η, hsub_η⟩ := hspec.exists_punctured_ball_subset_compl η
        refine (differentiableOn_laurentSingularPart hr_η hsub_η).mono fun u hu => ?_
        have huS : u ∉ (S : Set ℂ) := hsub_S (Metric.ball_subset_ball (min_le_right _ _) hu)
        exact fun h_eq => huS (Finset.mem_coe.mpr (h_eq ▸ hη))
      have h_eq : D_ext =ᶠ[𝓝 w] g := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with u hu
        rcases eq_or_ne u w with rfl | huw
        · dsimp [D_ext, g, S]; exact ite_eq_left hw
        · have hu_ball : u ∈ Metric.ball w r_w \ {w} :=
            ⟨Metric.ball_subset_ball (min_le_left _ _) hu, huw⟩
          have hu_not : u ∉ finiteSpectrum A₀ A₁ := hsub_w hu_ball
          dsimp [D_ext, g, S]
          rw [ite_eq_right hu_not,
            resolventAt_eq_laurentSingularPart_add_laurentRegularPart hr_w hsub_w hu_ball,
            ← Finset.add_sum_erase hspec.finiteFinset (laurentSingularPart A₀ A₁ · u)
              (hspec.mem_finiteFinset.mpr hw)]
          abel
      exact ((hg_diff w (Metric.mem_ball_self hδ)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))).congr_of_eventuallyEq h_eq
    · let g : ℂ → (Y →L[ℂ] X) := fun u =>
        resolventAt A₀ A₁ u -
          ∑ η ∈ hspec.finiteFinset, laurentSingularPart A₀ A₁ η u -
          inftySingularPart A₀ A₁ u
      have hg_at : DifferentiableAt ℂ g w := by
        refine ((differentiableAt_resolventAt hw).sub ?_).sub
          ((differentiable_inftySingularPart hr_inf hsub_inf) w)
        refine DifferentiableAt.fun_sum fun η hη => ?_
        obtain ⟨r_η, hr_η, hsub_η⟩ := hspec.exists_punctured_ball_subset_compl η
        have hw_ne_η : w ≠ η := fun h_eq => hw (h_eq ▸ hspec.mem_finiteFinset.mp hη)
        exact (differentiableOn_laurentSingularPart hr_η hsub_η w hw_ne_η).differentiableAt
          (isOpen_compl_singleton.mem_nhds hw_ne_η)
      have h_eq : D_ext =ᶠ[𝓝 w] g := by
        filter_upwards [hspec.finite_finiteSpectrum.isClosed.isOpen_compl.mem_nhds hw] with u hu
        dsimp [D_ext, g]; exact ite_eq_right hu
      exact hg_at.congr_of_eventuallyEq h_eq
  have hD_tend : Tendsto D_ext (cocompact ℂ) (𝓝 0) := by
    obtain ⟨R₀, hR₀, hsub_R₀⟩ := hspec.exists_norm_gt_subset_compl
    have h_ev_out : ∀ᶠ w : ℂ in cocompact ℂ, w ∉ finiteSpectrum A₀ A₁ := by
      filter_upwards [Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : ℂ) R₀,
        isCompact_closedBall 0 R₀, fun u hu => hu⟩] with w hw
      refine hsub_R₀ w ?_
      simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hw
      exact hw
    have h_inv_tend : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : ℂ) ε⁻¹,
        isCompact_closedBall 0 ε⁻¹, fun u hu => hu⟩] with w hw
      simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hw ⊢
      rw [norm_inv]
      exact inv_lt_of_inv_lt₀ hε hw
    have h_reg_cont : ContinuousAt (laurentRegularPart A₁ A₀ 0) 0 :=
      ((differentiableOn_laurentRegularPart hr_inf hsub_inf) 0
        (Metric.mem_ball_self hr_inf)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_inf)) |>.continuousAt
    have h_diff_inf : Tendsto (fun w : ℂ => resolventAt A₀ A₁ w - inftySingularPart A₀ A₁ w)
        (cocompact ℂ) (𝓝 0) := by
      have h0 : Tendsto (fun u : ℂ => u • laurentRegularPart A₁ A₀ 0 u) (𝓝 0) (𝓝 0) := by
        simpa using tendsto_id.smul h_reg_cont
      refine (h0.comp h_inv_tend).congr' ?_
      have h_ev_ball : ∀ᶠ w : ℂ in cocompact ℂ, w⁻¹ ∈ Metric.ball (0 : ℂ) r_inf :=
        h_inv_tend.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_inf))
      have h_ev_ne : ∀ᶠ w : ℂ in cocompact ℂ, w ≠ 0 := by
        filter_upwards [Filter.mem_cocompact.mpr ⟨({0} : Set ℂ), isCompact_singleton,
          fun u hu => hu⟩] with w hw
        simpa using hw
      filter_upwards [h_ev_ball, h_ev_ne] with w hw_ball hw0
      have hwinv_ball : w⁻¹ ∈ Metric.ball (0 : ℂ) r_inf \ {0} := ⟨hw_ball, inv_ne_zero hw0⟩
      have hw_res : resolventAt A₀ A₁ w = w⁻¹ • resolventAt A₁ A₀ w⁻¹ := by
        conv_lhs => rw [← inv_inv w]
        exact resolventAt_inv_eq_smul (inv_ne_zero hw0)
      dsimp [Function.comp_def]
      rw [hw_res,
        inftySingularPart_eq_inv_smul_laurentSingularPart hr_inf hsub_inf hw0,
        ← smul_sub,
        resolventAt_eq_laurentSingularPart_add_laurentRegularPart hr_inf hsub_inf hwinv_ball,
        add_sub_cancel_left]
    have h_sum_tend : Tendsto
        (fun w : ℂ => ∑ η ∈ hspec.finiteFinset, laurentSingularPart A₀ A₁ η w)
        (cocompact ℂ) (𝓝 0) := by
      induction hspec.finiteFinset using Finset.induction_on with
      | empty => simp
      | @insert η S hη ih =>
        obtain ⟨r_η, hr_η, hsub_η⟩ := hspec.exists_punctured_ball_subset_compl η
        have h1 : Tendsto (fun w : ℂ =>
            laurentSingularPart A₀ A₁ η w + ∑ θ ∈ S, laurentSingularPart A₀ A₁ θ w)
            (cocompact ℂ) (𝓝 (0 + 0)) :=
          (tendsto_laurentSingularPart_cocompact hr_η hsub_η).add ih
        rw [add_zero] at h1
        refine h1.congr fun w => ?_
        rw [Finset.sum_insert hη]
    have h_comb : Tendsto (fun w : ℂ =>
        resolventAt A₀ A₁ w -
          ∑ η ∈ hspec.finiteFinset, laurentSingularPart A₀ A₁ η w -
          inftySingularPart A₀ A₁ w) (cocompact ℂ) (𝓝 0) := by
      have h1 := h_diff_inf.sub h_sum_tend
      rw [sub_zero] at h1
      refine h1.congr fun w => ?_
      abel
    refine h_comb.congr' ?_
    filter_upwards [h_ev_out] with w hw
    dsimp [D_ext]; exact (ite_eq_right hw).symm
  have hD_bdd : Bornology.IsBounded (Set.range D_ext) := by
    obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp
      (Metric.tendsto_nhds.mp hD_tend 1 zero_lt_one)
    obtain ⟨R₁, hR₁⟩ := (hK_comp.image hD_diff.continuous).isBounded.subset_closedBall 0
    refine isBounded_iff_forall_norm_le.mpr ⟨max R₁ 1, ?_⟩
    rintro _ ⟨w, rfl⟩
    by_cases hwK : w ∈ K
    · have hle : dist (D_ext w) 0 ≤ R₁ := hR₁ (mem_image_of_mem D_ext hwK)
      rw [dist_zero_right] at hle
      exact hle.trans (le_max_left R₁ 1)
    · have hlt : dist (D_ext w) 0 < 1 := hK_sub hwK
      rw [dist_zero_right] at hlt
      exact hlt.le.trans (le_max_right R₁ 1)
  obtain ⟨c, hc⟩ := hD_diff.exists_const_forall_eq_of_bounded hD_bdd
  have hc0 : c = 0 := tendsto_nhds_unique tendsto_const_nhds (hD_tend.congr fun w => hc w)
  have hD_zero : D_ext z = 0 := by rw [hc z, hc0]
  dsimp [D_ext] at hD_zero
  rw [ite_eq_right hz, sub_eq_zero, sub_eq_iff_eq_add, add_comm] at hD_zero
  exact hD_zero

/-- Closed-form global resolvent representation:
$$R(z) = \sum_{\zeta \in \sigma(A) \cap \mathbb{C}} [(z - \zeta) I_X + R_{\zeta, -1}
A_{\zeta, 0}]^{-1} R_{\zeta, -1} + [I_X + z R_{\infty, 0} A_1]^{-1} R_{\infty, 0}$$
for every $z \in \mathbb{C} \setminus (\sigma(A) \cap \mathbb{C})$. -/
theorem resolventAt_eq_sum_inverse {A₀ A₁ : X →L[ℂ] Y}
    (hspec : HasIsolatedFiniteSpectrum A₀ A₁) {z : ℂ} (hz : z ∉ finiteSpectrum A₀ A₁) :
    resolventAt A₀ A₁ z =
      ∑ ζ ∈ hspec.finiteFinset,
        (Ring.inverse ((z - ζ) • (1 : X →L[ℂ] X) +
          (laurentCoeff A₀ A₁ ζ (-1)).comp (shiftedPencil A₀ A₁ ζ))).comp
            (laurentCoeff A₀ A₁ ζ (-1)) +
      (Ring.inverse ((1 : X →L[ℂ] X) +
        z • ((inftyLaurentCoeff A₀ A₁ 0).comp A₁))).comp
          (inftyLaurentCoeff A₀ A₁ 0) := by
  rw [resolventAt_eq_sum_laurentSingularPart hspec hz]
  congr 1
  · refine Finset.sum_congr rfl fun ζ hζ => ?_
    obtain ⟨r_ζ, hr_ζ, hsub_ζ⟩ := hspec.exists_punctured_ball_subset_compl ζ
    have hz_ne : z ≠ ζ := fun h_eq => hz (h_eq ▸ hspec.mem_finiteFinset.mp hζ)
    exact laurentSingularPart_eq_inverse_mul hr_ζ hsub_ζ hz_ne
  · obtain ⟨r_inf, hr_inf, hsub_inf⟩ := hspec.swap.exists_punctured_ball_subset_compl 0
    exact inftySingularPart_eq_inverse_mul hr_inf hsub_inf z

end GlobalResolvent

section SpectralProjections

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private lemma one_lt_rank_real_complex : (1 : Cardinal) < Module.rank ℝ ℂ := by
  rw [← Module.finrank_eq_rank]
  norm_cast
  have hli : LinearIndependent ℝ ![1, Complex.I] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    · have := congrArg Complex.re hg; simpa using this
    · have := congrArg Complex.im hg; simpa using this
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  omega

/-- Global resolvent-kernel identity $P_\zeta R(w) = R_{\zeta, \mathrm{sg}}(w)$ for all
$w \notin (\sigma(A) \cap \mathbb{C}) \cup \{\zeta\}$. -/
theorem projX_mul_resolventAt_eq_laurentSingularPart {A₀ A₁ : X →L[ℂ] Y}
    (hspec : HasIsolatedFiniteSpectrum A₀ A₁) (ζ : ℂ)
    {w : ℂ} (hw : w ∉ finiteSpectrum A₀ A₁) (hwζ : w ≠ ζ) :
    (projX A₀ A₁ ζ).comp (resolventAt A₀ A₁ w) = laurentSingularPart A₀ A₁ ζ w := by
  obtain ⟨r_ζ, hr_ζ, hsub_ζ⟩ := hspec.exists_punctured_ball_subset_compl ζ
  let S : Set ℂ := finiteSpectrum A₀ A₁ ∪ {ζ}
  have hS_fin : S.Finite := hspec.finite_finiteSpectrum.union (Set.finite_singleton ζ)
  have hU_open : IsOpen Sᶜ := hS_fin.isClosed.isOpen_compl
  have hU_conn : IsPreconnected Sᶜ :=
    (Set.Countable.isConnected_compl_of_one_lt_rank one_lt_rank_real_complex
      (Finite.countable hS_fin)).isPreconnected
  let f₁ : ℂ → (Y →L[ℂ] X) := fun u => (projX A₀ A₁ ζ).comp (resolventAt A₀ A₁ u)
  let f₂ : ℂ → (Y →L[ℂ] X) := laurentSingularPart A₀ A₁ ζ
  have hf₁_an : AnalyticOnNhd ℂ f₁ Sᶜ := by
    refine DifferentiableOn.analyticOnNhd (fun u hu => ?_) hU_open
    exact ((ContinuousLinearMap.compL ℂ Y X X (projX A₀ A₁ ζ)).differentiableAt.comp u
      (differentiableAt_resolventAt fun hmem => hu (Or.inl hmem))).differentiableWithinAt
  have hf₂_an : AnalyticOnNhd ℂ f₂ Sᶜ :=
    ((differentiableOn_laurentSingularPart hr_ζ hsub_ζ).mono
      (fun _ (hu : _ ∈ Sᶜ) h_eq => hu (Or.inr h_eq))).analyticOnNhd hU_open
  let w₀ : ℂ := ζ + ((r_ζ / 2 : ℝ) : ℂ)
  have hw₀_ball : w₀ ∈ Metric.ball ζ r_ζ \ {ζ} := by
    refine ⟨?_, ?_⟩
    · simp only [w₀, Metric.mem_ball, dist_self_add_left, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hr_ζ).le]
      exact half_lt_self hr_ζ
    · intro h_eq
      have h0 := congrArg (· - ζ) h_eq
      simp only [w₀, add_sub_cancel_left, sub_self, Complex.ofReal_eq_zero, div_eq_zero_iff,
        OfNat.ofNat_ne_zero, or_false] at h0
      exact hr_ζ.ne' h0
  have hw₀_U : w₀ ∈ Sᶜ := by
    rintro (hmem | h_eq)
    · exact hsub_ζ hw₀_ball hmem
    · exact hw₀_ball.2 h_eq
  have h_ev : f₁ =ᶠ[𝓝 w₀] f₂ := by
    have h_open : IsOpen (Metric.ball ζ r_ζ \ {ζ}) := Metric.isOpen_ball.sdiff isClosed_singleton
    filter_upwards [h_open.mem_nhds hw₀_ball] with u hu
    have h := laurentCoeff_neg_one_mul_A₁_mul_resolventAt hr_ζ hsub_ζ hu
    dsimp [f₁, f₂]
    rw [projX_def']
    ext y; simpa using DFunLike.congr_fun h y
  have hw_U : w ∈ Sᶜ := fun h => h.elim hw hwζ
  exact hf₁_an.eqOn_of_preconnected_of_frequently_eq hf₂_an hU_conn hw₀_U
    (h_ev.filter_mono nhdsWithin_le_nhds).frequently hw_U

/-- Global resolvent-kernel identity at $\infty$: $P_\infty R(w) = R_{\infty, \mathrm{sg}}(w)$ for
all $w \notin \sigma(A) \cap \mathbb{C}$. -/
theorem projXInfty_mul_resolventAt_eq_inftySingularPart {A₀ A₁ : X →L[ℂ] Y}
    (hspec : HasIsolatedFiniteSpectrum A₀ A₁)
    {w : ℂ} (hw : w ∉ finiteSpectrum A₀ A₁) :
    (projXInfty A₀ A₁).comp (resolventAt A₀ A₁ w) = inftySingularPart A₀ A₁ w := by
  obtain ⟨r_inf, hr_inf, hsub_inf⟩ := hspec.swap.exists_punctured_ball_subset_compl 0
  let U : Set ℂ := (finiteSpectrum A₀ A₁)ᶜ
  have hU_open : IsOpen U := hspec.finite_finiteSpectrum.isClosed.isOpen_compl
  have hU_conn : IsPreconnected U :=
    (Set.Countable.isConnected_compl_of_one_lt_rank one_lt_rank_real_complex
      (Finite.countable hspec.finite_finiteSpectrum)).isPreconnected
  let f₁ : ℂ → (Y →L[ℂ] X) := fun u => (projXInfty A₀ A₁).comp (resolventAt A₀ A₁ u)
  let f₂ : ℂ → (Y →L[ℂ] X) := inftySingularPart A₀ A₁
  have hf₁_an : AnalyticOnNhd ℂ f₁ U :=
    (DifferentiableOn.analyticOnNhd (fun u hu =>
      ((ContinuousLinearMap.compL ℂ Y X X (projXInfty A₀ A₁)).differentiableAt.comp u
        (differentiableAt_resolventAt hu)).differentiableWithinAt) hU_open)
  have hf₂_an : AnalyticOnNhd ℂ f₂ U :=
    (differentiable_inftySingularPart hr_inf hsub_inf).differentiableOn.analyticOnNhd hU_open
  obtain ⟨R₀, hR₀, hsub_R₀⟩ := hspec.exists_norm_gt_subset_compl
  let w₀ : ℂ := ((R₀ + 1 : ℝ) : ℂ)
  have hw₀_norm : R₀ < ‖w₀‖ := by
    simp only [w₀, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ R₀ + 1)]
    linarith
  have hw₀_U : w₀ ∈ U := hsub_R₀ w₀ hw₀_norm
  have h_ev : f₁ =ᶠ[𝓝 w₀] f₂ := by
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hw₀_norm; linarith
    filter_upwards [hU_open.mem_nhds hw₀_U, isOpen_ne.mem_nhds hw₀_ne] with u hu hu0
    have hu_inv_not : u⁻¹ ∉ finiteSpectrum A₁ A₀ := by
      rw [← inv_mem_finiteSpectrum_iff (inv_ne_zero hu0), inv_inv]; exact hu
    have h_swap := projX_mul_resolventAt_eq_laurentSingularPart hspec.swap 0 hu_inv_not
      (inv_ne_zero hu0)
    have hu_res : resolventAt A₀ A₁ u = u⁻¹ • resolventAt A₁ A₀ u⁻¹ := by
      conv_lhs => rw [← inv_inv u]
      exact resolventAt_inv_eq_smul (inv_ne_zero hu0)
    dsimp [f₁, f₂]
    rw [hu_res, inftySingularPart_eq_inv_smul_laurentSingularPart hr_inf hsub_inf hu0,
      projXInfty_def', inftyLaurentCoeff_def]
    ext y
    have h1 := DFunLike.congr_fun h_swap y
    rw [projX_def'] at h1
    simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, neg_zero, zero_sub] at h1 ⊢
    rw [h1]
  exact hf₁_an.eqOn_of_preconnected_of_frequently_eq hf₂_an hU_conn hw₀_U
    (h_ev.filter_mono nhdsWithin_le_nhds).frequently hw

private lemma sphere_subset_eball_sdiff_closedBall_repr {c : ℂ} {ρ r : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < r) :
    Metric.sphere c ρ ⊆ Metric.eball c (ENNReal.ofReal r) \ Metric.closedBall c 0 := by
  rw [Metric.eball_ofReal, Metric.closedBall_zero]
  intro z hz
  simp only [Metric.mem_sphere, Set.mem_sdiff] at hz ⊢
  exact ⟨hz.trans_lt hρr, fun h => by rw [h, dist_self] at hz; linarith⟩

private lemma clm_apply_circleIntegral_repr
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) {f : ℂ → E} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ContinuousOn f (Metric.sphere c R)) :
    T (∮ z in C(c, R), f z) = ∮ z in C(c, R), T (f z) := by
  simp only [circleIntegral]
  have hlin : (fun θ : ℝ => deriv (circleMap c R) θ • T (f (circleMap c R θ))) =
      fun θ => T (deriv (circleMap c R) θ • f (circleMap c R θ)) :=
    funext fun θ => (T.map_smul _ _).symm
  have hcont_d : Continuous (deriv (circleMap c R)) := by
    have hfn : deriv (circleMap c R) = fun θ => circleMap 0 R θ * I := funext (deriv_circleMap c R)
    rw [hfn]; exact (continuous_circleMap 0 R).mul continuous_const
  have hint : IntervalIntegrable
      (fun θ : ℝ => deriv (circleMap c R) θ • f (circleMap c R θ))
      MeasureTheory.volume 0 (2 * π) :=
    (hcont_d.continuousOn.smul
      (hf.comp (continuous_circleMap c R).continuousOn fun θ _ =>
        circleMap_mem_sphere c hR θ)).intervalIntegrable
  rw [hlin]
  exact ((T.restrictScalars ℝ).intervalIntegral_comp_comm hint).symm

private lemma circleLaurentCoeff_neg_one_zero_of_diff_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {c : ℂ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hf : DifferentiableOn ℂ f (Metric.ball c r)) :
    TauCeti.circleLaurentCoeff f c ρ (-1) = 0 := by
  have hr : 0 < r := hρ.trans hρr
  have hdiff : DifferentiableOn ℂ f
      (Metric.eball c (ENNReal.ofReal r) \ Metric.closedBall c 0) := by
    rw [Metric.eball_ofReal]; exact hf.mono sdiff_subset
  have hser := hdiff.hasLaurentSeriesOnAnnulus le_rfl hρ
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hρ.le).mpr hρr)
  obtain ⟨p, R₀, hp⟩ := (hf.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))
  have hmin_pos : ENNReal.ofReal 0 < min R₀ (ENNReal.ofReal r) := by
    rw [ENNReal.ofReal_zero]; exact lt_min hp.r_pos (ENNReal.ofReal_pos.mpr hr)
  have heq := (hser.mono le_rfl (min_le_right _ _) hmin_pos).coeff_unique
    (hp.hasLaurentSeriesOnAnnulus.mono le_rfl (min_le_left _ _) hmin_pos)
  simpa using congrFun heq (-1)

/-- Vanishing of $R_{\zeta, -1}$, $P_\zeta$, and $Q_\zeta$ at regular points
$\zeta \notin \sigma(A) \cap \mathbb{C}$. -/
theorem laurentCoeff_neg_one_eq_zero_of_not_mem {A₀ A₁ : X →L[ℂ] Y}
    (hspec : HasIsolatedFiniteSpectrum A₀ A₁) {ζ : ℂ} (hζ : ζ ∉ finiteSpectrum A₀ A₁) :
    laurentCoeff A₀ A₁ ζ (-1) = 0 := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp
    hspec.finite_finiteSpectrum.isClosed.isOpen_compl ζ hζ
  rw [laurentCoeff_eq_circleLaurentCoeff hr (fun _ hz => hsub hz.1) (half_pos hr)
    (half_lt_self hr) (-1)]
  exact circleLaurentCoeff_neg_one_zero_of_diff_ball (half_pos hr) (half_lt_self hr)
    ((differentiableOn_resolventAt A₀ A₁).mono hsub)

/-- Orthogonality $P_\zeta R_{\eta, -1} = 0$ for distinct points $\zeta \ne \eta \in \mathbb{C}$. -/
theorem projX_mul_laurentCoeff_neg_one_of_ne {A₀ A₁ : X →L[ℂ] Y}
    (hspec : HasIsolatedFiniteSpectrum A₀ A₁) {ζ η : ℂ} (hne : ζ ≠ η) :
    (projX A₀ A₁ ζ).comp (laurentCoeff A₀ A₁ η (-1)) = 0 := by
  obtain ⟨r_ζ, hr_ζ, hsub_ζ⟩ := hspec.exists_punctured_ball_subset_compl ζ
  obtain ⟨r_η, hr_η, hsub_η⟩ := hspec.exists_punctured_ball_subset_compl η
  have hdist : 0 < dist η ζ := dist_pos.mpr hne.symm
  let ρ : ℝ := min (r_η / 2) (dist η ζ / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos hr_η) (half_pos hdist)
  have hρ_lt_rη : ρ < r_η := (min_le_left _ _).trans_lt (half_lt_self hr_η)
  have hρ_lt_d : ρ < dist η ζ := (min_le_right _ _).trans_lt (half_lt_self hdist)
  have hcont_R : ContinuousOn (resolventAt A₀ A₁) (Metric.sphere η ρ) := by
    have hdiff : DifferentiableOn ℂ (resolventAt A₀ A₁)
        (Metric.eball η (ENNReal.ofReal r_η) \ Metric.closedBall η 0) := by
      rw [Metric.eball_ofReal, Metric.closedBall_zero]
      exact (differentiableOn_resolventAt A₀ A₁).mono hsub_η
    exact hdiff.continuousOn.mono (sphere_subset_eball_sdiff_closedBall_repr hρ_pos hρ_lt_rη)
  let preP := ContinuousLinearMap.compL ℂ Y X X (projX A₀ A₁ ζ)
  have h1 : (projX A₀ A₁ ζ).comp (laurentCoeff A₀ A₁ η (-1)) =
      TauCeti.circleLaurentCoeff (laurentSingularPart A₀ A₁ ζ) η ρ (-1) := by
    have hchange : (projX A₀ A₁ ζ).comp (laurentCoeff A₀ A₁ η (-1)) =
        preP (laurentCoeff A₀ A₁ η (-1)) := rfl
    rw [hchange, laurentCoeff_eq_circleLaurentCoeff hr_η hsub_η hρ_pos hρ_lt_rη (-1),
      TauCeti.circleLaurentCoeff_def, TauCeti.circleLaurentCoeff_def]
    simp only [neg_neg, sub_self, zpow_zero, one_smul, map_smul]
    rw [clm_apply_circleIntegral_repr preP hρ_pos.le hcont_R]
    congr 1
    refine circleIntegral.integral_congr hρ_pos.le fun u hu => ?_
    have hu_ball : u ∈ Metric.ball η r_η \ {η} := by
      simpa [Metric.eball_ofReal, Metric.closedBall_zero] using
        sphere_subset_eball_sdiff_closedBall_repr hρ_pos hρ_lt_rη hu
    have hu_ne_ζ : u ≠ ζ := by
      intro h_eq
      rw [Metric.mem_sphere, h_eq] at hu
      linarith [dist_comm ζ η]
    exact projX_mul_resolventAt_eq_laurentSingularPart hspec ζ (hsub_η hu_ball) hu_ne_ζ
  rw [h1]
  refine circleLaurentCoeff_neg_one_zero_of_diff_ball hρ_pos hρ_lt_d ?_
  refine (differentiableOn_laurentSingularPart hr_ζ hsub_ζ).mono fun u hu h_eq => ?_
  rw [Metric.mem_ball, h_eq] at hu
  linarith [dist_comm ζ η]

/-- Pairwise orthogonality $P_\zeta P_\eta = 0$ for $\zeta \ne \eta$. -/
theorem projX_mul_projX_of_ne {A₀ A₁ : X →L[ℂ] Y}
    (hspec : HasIsolatedFiniteSpectrum A₀ A₁) {ζ η : ℂ} (hne : ζ ≠ η) :
    projX A₀ A₁ ζ * projX A₀ A₁ η = 0 := by
  ext x
  have h := DFunLike.congr_fun (projX_mul_laurentCoeff_neg_one_of_ne hspec hne) (A₁ x)
  simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, zero_apply] at h ⊢
  conv_lhs => arg 2; rw [projX_def']
  exact h

/-- Pairwise orthogonality $Q_\zeta Q_\eta = 0$ for $\zeta \ne \eta$. -/
theorem projY_mul_projY_of_ne {A₀ A₁ : X →L[ℂ] Y}
    (hspec : HasIsolatedFiniteSpectrum A₀ A₁) {ζ η : ℂ} (hne : ζ ≠ η) :
    projY A₀ A₁ ζ * projY A₀ A₁ η = 0 := by
  ext y
  have h := DFunLike.congr_fun (projX_mul_laurentCoeff_neg_one_of_ne hspec hne) y
  have h1 : A₁ ((projX A₀ A₁ ζ) (laurentCoeff A₀ A₁ η (-1) y)) = 0 := by
    simpa using congrArg A₁ h
  rw [projX_def'] at h1
  simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, zero_apply] at h1 ⊢
  rw [projY_def', projY_def']
  exact h1

/-- Orthogonality $P_\infty R_{\eta, -1} = 0$ for all $\eta \in \mathbb{C}$. -/
theorem projXInfty_mul_laurentCoeff_neg_one {A₀ A₁ : X →L[ℂ] Y}
    (hspec : HasIsolatedFiniteSpectrum A₀ A₁) (η : ℂ) :
    (projXInfty A₀ A₁).comp (laurentCoeff A₀ A₁ η (-1)) = 0 := by
  obtain ⟨r_inf, hr_inf, hsub_inf⟩ := hspec.swap.exists_punctured_ball_subset_compl 0
  obtain ⟨r_η, hr_η, hsub_η⟩ := hspec.exists_punctured_ball_subset_compl η
  let ρ : ℝ := r_η / 2
  have hρ_pos : 0 < ρ := half_pos hr_η
  have hρ_lt_rη : ρ < r_η := half_lt_self hr_η
  have hcont_R : ContinuousOn (resolventAt A₀ A₁) (Metric.sphere η ρ) := by
    have hdiff : DifferentiableOn ℂ (resolventAt A₀ A₁)
        (Metric.eball η (ENNReal.ofReal r_η) \ Metric.closedBall η 0) := by
      rw [Metric.eball_ofReal, Metric.closedBall_zero]
      exact (differentiableOn_resolventAt A₀ A₁).mono hsub_η
    exact hdiff.continuousOn.mono (sphere_subset_eball_sdiff_closedBall_repr hρ_pos hρ_lt_rη)
  let preP := ContinuousLinearMap.compL ℂ Y X X (projXInfty A₀ A₁)
  have h1 : (projXInfty A₀ A₁).comp (laurentCoeff A₀ A₁ η (-1)) =
      TauCeti.circleLaurentCoeff (inftySingularPart A₀ A₁) η ρ (-1) := by
    have hchange : (projXInfty A₀ A₁).comp (laurentCoeff A₀ A₁ η (-1)) =
        preP (laurentCoeff A₀ A₁ η (-1)) := rfl
    rw [hchange, laurentCoeff_eq_circleLaurentCoeff hr_η hsub_η hρ_pos hρ_lt_rη (-1),
      TauCeti.circleLaurentCoeff_def, TauCeti.circleLaurentCoeff_def]
    simp only [neg_neg, sub_self, zpow_zero, one_smul, map_smul]
    rw [clm_apply_circleIntegral_repr preP hρ_pos.le hcont_R]
    congr 1
    refine circleIntegral.integral_congr hρ_pos.le fun u hu => ?_
    have hu_ball : u ∈ Metric.ball η r_η \ {η} := by
      simpa [Metric.eball_ofReal, Metric.closedBall_zero] using
        sphere_subset_eball_sdiff_closedBall_repr hρ_pos hρ_lt_rη hu
    exact projXInfty_mul_resolventAt_eq_inftySingularPart hspec (hsub_η hu_ball)
  rw [h1]
  exact circleLaurentCoeff_neg_one_zero_of_diff_ball hρ_pos hρ_lt_rη
    (differentiable_inftySingularPart hr_inf hsub_inf).differentiableOn

/-- Orthogonality $P_\infty P_\eta = 0$ for all $\eta \in \mathbb{C}$. -/
theorem projXInfty_mul_projX {A₀ A₁ : X →L[ℂ] Y}
    (hspec : HasIsolatedFiniteSpectrum A₀ A₁) (η : ℂ) :
    projXInfty A₀ A₁ * projX A₀ A₁ η = 0 := by
  ext x
  have h := DFunLike.congr_fun (projXInfty_mul_laurentCoeff_neg_one hspec η) (A₁ x)
  rw [projX_def']
  simpa [mul_apply_eq_comp] using h

/-- Orthogonality $Q_\infty Q_\eta = 0$ for all $\eta \in \mathbb{C}$. -/
theorem projYInfty_mul_projY [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (hspec : HasIsolatedFiniteSpectrum A₀ A₁) (η : ℂ) :
    projYInfty A₀ A₁ * projY A₀ A₁ η = 0 := by
  obtain ⟨r_inf, hr_inf, hsub_inf⟩ := hspec.swap.exists_punctured_ball_subset_compl 0
  ext y
  have h1 := DFunLike.congr_fun (projYInfty_mul_A₁ hr_inf hsub_inf)
    (laurentCoeff A₀ A₁ η (-1) y)
  have h2 := DFunLike.congr_fun (projXInfty_mul_laurentCoeff_neg_one hspec η) y
  rw [projYInfty_def'] at h1
  rw [projYInfty_def', projY_def']
  simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply] at h1 h2 ⊢
  rw [h1, h2, zero_apply, map_zero, zero_apply]

/-- Partition of unity on $X$:
$$\sum_{\zeta \in \sigma(A) \cap \mathbb{C}} P_\zeta + P_\infty = I_X.$$ -/
theorem sum_projX_add_projXInfty [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (hspec : HasIsolatedFiniteSpectrum A₀ A₁) :
    ∑ ζ ∈ hspec.finiteFinset, projX A₀ A₁ ζ + projXInfty A₀ A₁ = 1 := by
  obtain ⟨R₀, hR₀, hsub_R₀⟩ := hspec.exists_norm_gt_subset_compl
  let w : ℂ := ((R₀ + 1 : ℝ) : ℂ)
  have hw_norm : R₀ < ‖w‖ := by
    simp only [w, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ R₀ + 1)]
    linarith
  have hw : w ∉ finiteSpectrum A₀ A₁ := hsub_R₀ w hw_norm
  obtain ⟨r_inf, hr_inf, hsub_inf⟩ := hspec.swap.exists_punctured_ball_subset_compl 0
  have h1 := resolventAt_mul_linearPencil hw
  rw [resolventAt_eq_sum_laurentSingularPart hspec hw] at h1
  rw [← h1]
  ext x
  simp only [ContinuousLinearMap.comp_apply, add_apply, sum_apply]
  congr 1
  · refine Finset.sum_congr rfl fun ζ _ => ?_
    obtain ⟨r_ζ, hr_ζ, hsub_ζ⟩ := hspec.exists_punctured_ball_subset_compl ζ
    have hw_ne_ζ : w ≠ ζ := fun h_eq => hw (h_eq ▸ hspec.mem_finiteFinset.mp ‹_›)
    exact (DFunLike.congr_fun (laurentSingularPart_mul_linearPencil hr_ζ hsub_ζ hw_ne_ζ) x).symm
  · exact (DFunLike.congr_fun (inftySingularPart_mul_linearPencil hr_inf hsub_inf w) x).symm

/-- Partition of unity on $Y$:
$$\sum_{\zeta \in \sigma(A) \cap \mathbb{C}} Q_\zeta + Q_\infty = I_Y.$$ -/
theorem sum_projY_add_projYInfty [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (hspec : HasIsolatedFiniteSpectrum A₀ A₁) :
    ∑ ζ ∈ hspec.finiteFinset, projY A₀ A₁ ζ + projYInfty A₀ A₁ = 1 := by
  obtain ⟨R₀, hR₀, hsub_R₀⟩ := hspec.exists_norm_gt_subset_compl
  let w : ℂ := ((R₀ + 1 : ℝ) : ℂ)
  have hw_norm : R₀ < ‖w‖ := by
    simp only [w, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ R₀ + 1)]
    linarith
  have hw : w ∉ finiteSpectrum A₀ A₁ := hsub_R₀ w hw_norm
  obtain ⟨r_inf, hr_inf, hsub_inf⟩ := hspec.swap.exists_punctured_ball_subset_compl 0
  have h1 := linearPencil_mul_resolventAt hw
  rw [resolventAt_eq_sum_laurentSingularPart hspec hw] at h1
  rw [← h1]
  ext y
  simp only [ContinuousLinearMap.comp_apply, add_apply, sum_apply, map_add, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun ζ _ => ?_
    obtain ⟨r_ζ, hr_ζ, hsub_ζ⟩ := hspec.exists_punctured_ball_subset_compl ζ
    have hw_ne_ζ : w ≠ ζ := fun h_eq => hw (h_eq ▸ hspec.mem_finiteFinset.mp ‹_›)
    exact (DFunLike.congr_fun (linearPencil_mul_laurentSingularPart hr_ζ hsub_ζ hw_ne_ζ) y).symm
  · exact (DFunLike.congr_fun (linearPencil_mul_inftySingularPart hr_inf hsub_inf w) y).symm

/-- Orthogonality $P_\zeta P_\infty = 0$ for all $\zeta \in \mathbb{C}$. -/
theorem projX_mul_projXInfty [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (hspec : HasIsolatedFiniteSpectrum A₀ A₁) (ζ : ℂ) :
    projX A₀ A₁ ζ * projXInfty A₀ A₁ = 0 := by
  by_cases hζ : ζ ∈ finiteSpectrum A₀ A₁
  · obtain ⟨r_ζ, hr_ζ, hsub_ζ⟩ := hspec.exists_punctured_ball_subset_compl ζ
    have hsum := congrArg (projX A₀ A₁ ζ * ·) (sum_projX_add_projXInfty hspec)
    rw [mul_one, mul_add, Finset.mul_sum] at hsum
    have hdiag : ∑ η ∈ hspec.finiteFinset, projX A₀ A₁ ζ * projX A₀ A₁ η = projX A₀ A₁ ζ := by
      rw [Finset.sum_eq_single ζ]
      · exact projX_mul_self hr_ζ hsub_ζ
      · intro η _ hne; exact projX_mul_projX_of_ne hspec hne.symm
      · intro hnot; exact absurd (hspec.mem_finiteFinset.mpr hζ) hnot
    rw [hdiag] at hsum
    calc
      projX A₀ A₁ ζ * projXInfty A₀ A₁
          = (projX A₀ A₁ ζ + projX A₀ A₁ ζ * projXInfty A₀ A₁) - projX A₀ A₁ ζ := by abel
      _ = projX A₀ A₁ ζ - projX A₀ A₁ ζ := by rw [hsum]
      _ = 0 := sub_self _
  · have h0 : projX A₀ A₁ ζ = 0 := by
      rw [projX_def', laurentCoeff_neg_one_eq_zero_of_not_mem hspec hζ]; simp
    rw [h0, zero_mul]

/-- Orthogonality $Q_\zeta Q_\infty = 0$ for all $\zeta \in \mathbb{C}$. -/
theorem projY_mul_projYInfty [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (hspec : HasIsolatedFiniteSpectrum A₀ A₁) (ζ : ℂ) :
    projY A₀ A₁ ζ * projYInfty A₀ A₁ = 0 := by
  by_cases hζ : ζ ∈ finiteSpectrum A₀ A₁
  · obtain ⟨r_ζ, hr_ζ, hsub_ζ⟩ := hspec.exists_punctured_ball_subset_compl ζ
    have hsum := congrArg (projY A₀ A₁ ζ * ·) (sum_projY_add_projYInfty hspec)
    rw [mul_one, mul_add, Finset.mul_sum] at hsum
    have hdiag : ∑ η ∈ hspec.finiteFinset, projY A₀ A₁ ζ * projY A₀ A₁ η = projY A₀ A₁ ζ := by
      rw [Finset.sum_eq_single ζ]
      · exact projY_mul_self hr_ζ hsub_ζ
      · intro η _ hne; exact projY_mul_projY_of_ne hspec hne.symm
      · intro hnot; exact absurd (hspec.mem_finiteFinset.mpr hζ) hnot
    rw [hdiag] at hsum
    calc
      projY A₀ A₁ ζ * projYInfty A₀ A₁
          = (projY A₀ A₁ ζ + projY A₀ A₁ ζ * projYInfty A₀ A₁) - projY A₀ A₁ ζ := by abel
      _ = projY A₀ A₁ ζ - projY A₀ A₁ ζ := by rw [hsum]
      _ = 0 := sub_self _
  · have h0 : projY A₀ A₁ ζ = 0 := by
      rw [projY_def', laurentCoeff_neg_one_eq_zero_of_not_mem hspec hζ]; simp
    rw [h0, zero_mul]

end SpectralProjections

section SubspaceDecomposition

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Global block diagonalization of $A_0$:
$$A_0 = \sum_{\zeta \in \sigma(A) \cap \mathbb{C}} Q_\zeta A_0 P_\zeta + Q_\infty A_0 P_\infty.$$
-/
theorem A₀_eq_sum_proj [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (hspec : HasIsolatedFiniteSpectrum A₀ A₁) :
    A₀ = ∑ ζ ∈ hspec.finiteFinset, (projY A₀ A₁ ζ).comp (A₀.comp (projX A₀ A₁ ζ)) +
      (projYInfty A₀ A₁).comp (A₀.comp (projXInfty A₀ A₁)) := by
  have hX := sum_projX_add_projXInfty hspec
  have hY := sum_projY_add_projYInfty hspec
  have hdecomp : (∑ ζ ∈ hspec.finiteFinset, projY A₀ A₁ ζ + projYInfty A₀ A₁).comp
      (A₀.comp (∑ η ∈ hspec.finiteFinset, projX A₀ A₁ η + projXInfty A₀ A₁)) =
      ∑ ζ ∈ hspec.finiteFinset, (projY A₀ A₁ ζ).comp (A₀.comp (projX A₀ A₁ ζ)) +
        (projYInfty A₀ A₁).comp (A₀.comp (projXInfty A₀ A₁)) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, add_apply, sum_apply, map_add, map_sum]
    have h_fin_inf : ∀ i ∈ hspec.finiteFinset,
        (projY A₀ A₁ i) (A₀ (projXInfty A₀ A₁ x)) = 0 := by
      intro i _
      obtain ⟨r_i, hr_i, hsub_i⟩ := hspec.exists_punctured_ball_subset_compl i
      have h_int := DFunLike.congr_fun (projY_mul_A₀ hr_i hsub_i) (projXInfty A₀ A₁ x)
      have h_orth := DFunLike.congr_fun (projX_mul_projXInfty hspec i) x
      simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply] at h_int h_orth
      rw [h_int, h_orth, zero_apply, map_zero]
    have h_inf_fin : ∀ ζ ∈ hspec.finiteFinset,
        (projYInfty A₀ A₁) (A₀ (projX A₀ A₁ ζ x)) = 0 := by
      intro ζ _
      have h_int := DFunLike.congr_fun (projYInfty_mul_A₀ A₀ A₁) (projX A₀ A₁ ζ x)
      have h_orth := DFunLike.congr_fun (projXInfty_mul_projX hspec ζ) x
      simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply] at h_int h_orth
      rw [h_int, h_orth, zero_apply, map_zero]
    have h_fin_fin : ∀ ζ ∈ hspec.finiteFinset,
        ∑ i ∈ hspec.finiteFinset, (projY A₀ A₁ i) (A₀ (projX A₀ A₁ ζ x)) =
          (projY A₀ A₁ ζ) (A₀ (projX A₀ A₁ ζ x)) := by
      intro ζ hζ
      refine Finset.sum_eq_single ζ ?_ (fun hnot => absurd hζ hnot)
      intro i _ hne
      obtain ⟨r_i, hr_i, hsub_i⟩ := hspec.exists_punctured_ball_subset_compl i
      have h_int := DFunLike.congr_fun (projY_mul_A₀ hr_i hsub_i) (projX A₀ A₁ ζ x)
      have h_orth := DFunLike.congr_fun (projX_mul_projX_of_ne hspec hne) x
      simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply] at h_int h_orth
      rw [h_int, h_orth, zero_apply, map_zero]
    rw [Finset.sum_congr rfl fun ζ hζ => by rw [h_fin_fin ζ hζ, h_inf_fin ζ hζ, add_zero],
      Finset.sum_eq_zero h_fin_inf, zero_add]
  calc
    A₀ = (1 : Y →L[ℂ] Y).comp (A₀.comp (1 : X →L[ℂ] X)) := by ext x; simp
    _ = (∑ ζ ∈ hspec.finiteFinset, projY A₀ A₁ ζ + projYInfty A₀ A₁).comp
          (A₀.comp (∑ η ∈ hspec.finiteFinset, projX A₀ A₁ η + projXInfty A₀ A₁)) := by
          rw [hY, hX]
    _ = ∑ ζ ∈ hspec.finiteFinset, (projY A₀ A₁ ζ).comp (A₀.comp (projX A₀ A₁ ζ)) +
          (projYInfty A₀ A₁).comp (A₀.comp (projXInfty A₀ A₁)) := hdecomp

/-- Global block diagonalization of $A_1$:
$$A_1 = \sum_{\zeta \in \sigma(A) \cap \mathbb{C}} Q_\zeta A_1 P_\zeta + Q_\infty A_1 P_\infty.$$
-/
theorem A₁_eq_sum_proj [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (hspec : HasIsolatedFiniteSpectrum A₀ A₁) :
    A₁ = ∑ ζ ∈ hspec.finiteFinset, (projY A₀ A₁ ζ).comp (A₁.comp (projX A₀ A₁ ζ)) +
      (projYInfty A₀ A₁).comp (A₁.comp (projXInfty A₀ A₁)) := by
  obtain ⟨r_inf, hr_inf, hsub_inf⟩ := hspec.swap.exists_punctured_ball_subset_compl 0
  have hX := sum_projX_add_projXInfty hspec
  have hY := sum_projY_add_projYInfty hspec
  have hdecomp : (∑ ζ ∈ hspec.finiteFinset, projY A₀ A₁ ζ + projYInfty A₀ A₁).comp
      (A₁.comp (∑ η ∈ hspec.finiteFinset, projX A₀ A₁ η + projXInfty A₀ A₁)) =
      ∑ ζ ∈ hspec.finiteFinset, (projY A₀ A₁ ζ).comp (A₁.comp (projX A₀ A₁ ζ)) +
        (projYInfty A₀ A₁).comp (A₁.comp (projXInfty A₀ A₁)) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, add_apply, sum_apply, map_add, map_sum]
    have h_fin_inf : ∀ i ∈ hspec.finiteFinset,
        (projY A₀ A₁ i) (A₁ (projXInfty A₀ A₁ x)) = 0 := by
      intro i _
      have h_int := DFunLike.congr_fun (projY_mul_A₁ A₀ A₁ i) (projXInfty A₀ A₁ x)
      have h_orth := DFunLike.congr_fun (projX_mul_projXInfty hspec i) x
      simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply] at h_int h_orth
      rw [h_int, h_orth, zero_apply, map_zero]
    have h_inf_fin : ∀ ζ ∈ hspec.finiteFinset,
        (projYInfty A₀ A₁) (A₁ (projX A₀ A₁ ζ x)) = 0 := by
      intro ζ _
      have h_int := DFunLike.congr_fun (projYInfty_mul_A₁ hr_inf hsub_inf) (projX A₀ A₁ ζ x)
      have h_orth := DFunLike.congr_fun (projXInfty_mul_projX hspec ζ) x
      simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply] at h_int h_orth
      rw [h_int, h_orth, zero_apply, map_zero]
    have h_fin_fin : ∀ ζ ∈ hspec.finiteFinset,
        ∑ i ∈ hspec.finiteFinset, (projY A₀ A₁ i) (A₁ (projX A₀ A₁ ζ x)) =
          (projY A₀ A₁ ζ) (A₁ (projX A₀ A₁ ζ x)) := by
      intro ζ hζ
      refine Finset.sum_eq_single ζ ?_ (fun hnot => absurd hζ hnot)
      intro i _ hne
      have h_int := DFunLike.congr_fun (projY_mul_A₁ A₀ A₁ i) (projX A₀ A₁ ζ x)
      have h_orth := DFunLike.congr_fun (projX_mul_projX_of_ne hspec hne) x
      simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply] at h_int h_orth
      rw [h_int, h_orth, zero_apply, map_zero]
    rw [Finset.sum_congr rfl fun ζ hζ => by rw [h_fin_fin ζ hζ, h_inf_fin ζ hζ, add_zero],
      Finset.sum_eq_zero h_fin_inf, zero_add]
  calc
    A₁ = (1 : Y →L[ℂ] Y).comp (A₁.comp (1 : X →L[ℂ] X)) := by ext x; simp
    _ = (∑ ζ ∈ hspec.finiteFinset, projY A₀ A₁ ζ + projYInfty A₀ A₁).comp
          (A₁.comp (∑ η ∈ hspec.finiteFinset, projX A₀ A₁ η + projXInfty A₀ A₁)) := by
          rw [hY, hX]
    _ = ∑ ζ ∈ hspec.finiteFinset, (projY A₀ A₁ ζ).comp (A₁.comp (projX A₀ A₁ ζ)) +
          (projYInfty A₀ A₁).comp (A₁.comp (projXInfty A₀ A₁)) := hdecomp

/-- Vector decomposition $x = \sum_{\zeta \in \sigma(A) \cap \mathbb{C}} P_\zeta x + P_\infty x$
on $X$. -/
theorem eq_sum_projX_apply [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (hspec : HasIsolatedFiniteSpectrum A₀ A₁) (x : X) :
    x = ∑ ζ ∈ hspec.finiteFinset, projX A₀ A₁ ζ x + projXInfty A₀ A₁ x := by
  simpa using (DFunLike.congr_fun (sum_projX_add_projXInfty hspec) x).symm

/-- Vector decomposition $y = \sum_{\zeta \in \sigma(A) \cap \mathbb{C}} Q_\zeta y + Q_\infty y$
on $Y$. -/
theorem eq_sum_projY_apply [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    (hspec : HasIsolatedFiniteSpectrum A₀ A₁) (y : Y) :
    y = ∑ ζ ∈ hspec.finiteFinset, projY A₀ A₁ ζ y + projYInfty A₀ A₁ y := by
  simpa using (DFunLike.congr_fun (sum_projY_add_projYInfty hspec) y).symm

/-- Bijectivity of the restricted leading operator $A_1 : \mathrm{ran}(P_\zeta) \to
\mathrm{ran}(Q_\zeta)$ with two-sided inverse $R_{\zeta, -1}$. -/
theorem bijOn_A₁_range_projX {A₀ A₁ : X →L[ℂ] Y} {ζ : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) :
    Set.BijOn A₁ (LinearMap.range (projX A₀ A₁ ζ).toLinearMap)
      (LinearMap.range (projY A₀ A₁ ζ).toLinearMap) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨A₁ x, ?_⟩
    rw [projY_def', projX_def']; simp
  · rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ heq
    have h1 := congrArg (fun y : Y => laurentCoeff A₀ A₁ ζ (-1) y) heq
    have hid1 := DFunLike.congr_fun (projX_mul_self hr hsub) x₁
    have hid2 := DFunLike.congr_fun (projX_mul_self hr hsub) x₂
    rw [projX_def'] at h1 hid1 hid2 ⊢
    simp only [ContinuousLinearMap.coe_coe, mul_apply_eq_comp,
      ContinuousLinearMap.comp_apply] at h1 hid1 hid2 ⊢
    rw [hid1, hid2] at h1
    exact h1
  · rintro _ ⟨y, rfl⟩
    refine ⟨laurentCoeff A₀ A₁ ζ (-1) y, ⟨laurentCoeff A₀ A₁ ζ (-1) y, ?_⟩, rfl⟩
    have h := laurentCoeff_mul_A₁_mul_laurentCoeff_neg_one hr hsub (-1)
    rw [ite_eq_left (by decide)] at h
    exact DFunLike.congr_fun h y

/-- Bijectivity of the restricted constant operator $A_0 : \mathrm{ran}(P_\infty) \to
\mathrm{ran}(Q_\infty)$ with two-sided inverse $R_{\infty, 0}$. -/
theorem bijOn_A₀_range_projXInfty {A₀ A₁ : X →L[ℂ] Y} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ) :
    Set.BijOn A₀ (LinearMap.range (projXInfty A₀ A₁).toLinearMap)
      (LinearMap.range (projYInfty A₀ A₁).toLinearMap) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨A₀ x, ?_⟩
    rw [projYInfty_def', projXInfty_def']; simp
  · rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ heq
    have h1 := congrArg (fun y : Y => inftyLaurentCoeff A₀ A₁ 0 y) heq
    have hid1 := DFunLike.congr_fun (projXInfty_mul_self hr hsub) x₁
    have hid2 := DFunLike.congr_fun (projXInfty_mul_self hr hsub) x₂
    rw [projXInfty_def'] at h1 hid1 hid2 ⊢
    simp only [ContinuousLinearMap.coe_coe, mul_apply_eq_comp,
      ContinuousLinearMap.comp_apply] at h1 hid1 hid2 ⊢
    rw [hid1, hid2] at h1
    exact h1
  · rintro _ ⟨y, rfl⟩
    refine ⟨inftyLaurentCoeff A₀ A₁ 0 y, ⟨inftyLaurentCoeff A₀ A₁ 0 y, ?_⟩, rfl⟩
    have h := laurentCoeff_mul_A₁_mul_laurentCoeff_neg_one hr hsub (-1)
    rw [ite_eq_left (by decide)] at h
    rw [projXInfty_def', inftyLaurentCoeff_def]
    simpa using DFunLike.congr_fun h y

/-- Regularity of the restricted pencil $A_0 + z A_1 : \mathrm{ran}(P_\zeta) \to
\mathrm{ran}(Q_\zeta)$ for all $z \ne \zeta$ with two-sided inverse $R_{\zeta, \mathrm{sg}}(z)$. -/
theorem bijOn_linearPencil_range_projX [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    {ζ : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ) {z : ℂ} (hz : z ≠ ζ) :
    Set.BijOn (linearPencil A₀ A₁ z)
      (LinearMap.range (projX A₀ A₁ ζ).toLinearMap)
      (LinearMap.range (projY A₀ A₁ ζ).toLinearMap) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨linearPencil A₀ A₁ z x, ?_⟩
    have h0 := DFunLike.congr_fun (projY_mul_A₀ hr hsub) x
    have h1 := DFunLike.congr_fun (projY_mul_A₁ A₀ A₁ ζ) x
    rw [linearPencil_def]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      add_apply, smul_apply, map_add, map_smul] at h0 h1 ⊢
    rw [h0, h1]
  · rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ heq
    simp only [ContinuousLinearMap.coe_coe] at heq ⊢
    have h1 := congrArg (laurentSingularPart A₀ A₁ ζ z) heq
    have hL := laurentSingularPart_mul_linearPencil hr hsub hz
    have hL1 := DFunLike.congr_fun hL (projX A₀ A₁ ζ x₁)
    have hL2 := DFunLike.congr_fun hL (projX A₀ A₁ ζ x₂)
    have hid1 := DFunLike.congr_fun (projX_mul_self hr hsub) x₁
    have hid2 := DFunLike.congr_fun (projX_mul_self hr hsub) x₂
    simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp] at hL1 hL2 hid1 hid2
    rw [hL1, hL2, hid1, hid2] at h1
    exact h1
  · rintro _ ⟨y, rfl⟩
    have hR := linearPencil_mul_laurentSingularPart hr hsub hz
    have hL := laurentSingularPart_mul_linearPencil hr hsub hz
    have hR_y : (linearPencil A₀ A₁ z) (laurentSingularPart A₀ A₁ ζ z y) = projY A₀ A₁ ζ y :=
      DFunLike.congr_fun hR y
    have hRQ : laurentSingularPart A₀ A₁ ζ z (projY A₀ A₁ ζ y) =
        laurentSingularPart A₀ A₁ ζ z y := by
      have hid := laurentCoeff_mul_A₁_mul_laurentCoeff_neg_one hr hsub (-1)
      rw [ite_eq_left (by decide)] at hid
      rw [laurentSingularPart_eq_inverse_mul hr hsub hz]
      simp only [ContinuousLinearMap.comp_apply]
      congr 1
      rw [projY_def']
      simpa using DFunLike.congr_fun hid y
    have h_in : laurentSingularPart A₀ A₁ ζ z y ∈ LinearMap.range (projX A₀ A₁ ζ).toLinearMap := by
      refine ⟨laurentSingularPart A₀ A₁ ζ z y, ?_⟩
      have h1 := DFunLike.congr_fun hL (laurentSingularPart A₀ A₁ ζ z y)
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply] at h1 ⊢
      rw [hR_y, hRQ] at h1
      exact h1.symm
    exact ⟨laurentSingularPart A₀ A₁ ζ z y, h_in, hR_y⟩

/-- Singularity of the restricted pencil $A_0 + \zeta A_1$ on $\mathrm{ran}(P_\zeta)$ whenever
$\mathrm{ran}(P_\zeta) \ne \{0\}$. -/
theorem not_bijOn_shiftedPencil_range_projX {A₀ A₁ : X →L[ℂ] Y}
    {ζ : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball ζ r \ {ζ} ⊆ (finiteSpectrum A₀ A₁)ᶜ)
    (hne : ∃ x ∈ LinearMap.range (projX A₀ A₁ ζ).toLinearMap, x ≠ 0) :
    ¬ Set.BijOn (shiftedPencil A₀ A₁ ζ)
      (LinearMap.range (projX A₀ A₁ ζ).toLinearMap)
      (LinearMap.range (projY A₀ A₁ ζ).toLinearMap) := by
  intro hbij
  let Xζ : Submodule ℂ X := LinearMap.range (projX A₀ A₁ ζ).toLinearMap
  have hXζ_eq : Xζ = LinearMap.ker (1 - projX A₀ A₁ ζ).toLinearMap := by
    ext x
    simp only [Xζ, LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker,
      sub_apply, one_apply_eq_self, sub_eq_zero]
    refine ⟨?_, fun h => ⟨x, h.symm⟩⟩
    rintro ⟨u, rfl⟩
    exact (by simpa [mul_apply_eq_comp] using DFunLike.congr_fun (projX_mul_self hr hsub) u :
      projX A₀ A₁ ζ (projX A₀ A₁ ζ u) = projX A₀ A₁ ζ u).symm
  have hXζ_closed : IsClosed (Xζ : Set X) := by
    rw [hXζ_eq]
    exact isClosed_singleton.preimage (1 - projX A₀ A₁ ζ).continuous
  have : CompleteSpace Xζ := hXζ_closed.completeSpace_coe
  let N : X →L[ℂ] X := (laurentCoeff A₀ A₁ ζ (-1)).comp (shiftedPencil A₀ A₁ ζ)
  have hN_map : ∀ x ∈ Xζ, N x ∈ Xζ := by
    rintro _ ⟨u, rfl⟩
    refine ⟨N (projX A₀ A₁ ζ u), ?_⟩
    have h := laurentCoeff_mul_A₁_mul_laurentCoeff_neg_one hr hsub (-1)
    rw [ite_eq_left (by decide)] at h
    have h1 := DFunLike.congr_fun h (shiftedPencil A₀ A₁ ζ (projX A₀ A₁ ζ u))
    dsimp [N]
    rw [projX_def'] at h1 ⊢
    simpa using h1
  let Nζ : Xζ →L[ℂ] Xζ := N.restrict hN_map
  have hNζ_bij : Function.Bijective Nζ := by
    refine ⟨?_, ?_⟩
    · intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
      have h1 : N x₁ = N x₂ := congrArg Subtype.val heq
      have h2 := congrArg A₁ h1
      have hQ1 : shiftedPencil A₀ A₁ ζ x₁ ∈ LinearMap.range (projY A₀ A₁ ζ).toLinearMap :=
        hbij.mapsTo hx₁
      have hQ2 : shiftedPencil A₀ A₁ ζ x₂ ∈ LinearMap.range (projY A₀ A₁ ζ).toLinearMap :=
        hbij.mapsTo hx₂
      rcases hQ1 with ⟨y₁, hy₁⟩
      rcases hQ2 with ⟨y₂, hy₂⟩
      have h_id := projY_mul_self hr hsub
      have hy1' : projY A₀ A₁ ζ (shiftedPencil A₀ A₁ ζ x₁) = shiftedPencil A₀ A₁ ζ x₁ := by
        rw [← hy₁]; simpa [mul_apply_eq_comp] using DFunLike.congr_fun h_id y₁
      have hy2' : projY A₀ A₁ ζ (shiftedPencil A₀ A₁ ζ x₂) = shiftedPencil A₀ A₁ ζ x₂ := by
        rw [← hy₂]; simpa [mul_apply_eq_comp] using DFunLike.congr_fun h_id y₂
      have hsh : shiftedPencil A₀ A₁ ζ x₁ = shiftedPencil A₀ A₁ ζ x₂ := by
        rw [← hy1', ← hy2']
        dsimp [N] at h2
        rw [projY_def']
        simpa using h2
      exact Subtype.ext (hbij.injOn hx₁ hx₂ hsh)
    · rintro ⟨x, hx⟩
      have hAx : A₁ x ∈ LinearMap.range (projY A₀ A₁ ζ).toLinearMap :=
        (bijOn_A₁_range_projX hr hsub).mapsTo hx
      obtain ⟨u, huX, hu_eq⟩ := hbij.surjOn hAx
      refine ⟨⟨u, huX⟩, Subtype.ext ?_⟩
      have h1 := congrArg (laurentCoeff A₀ A₁ ζ (-1)) hu_eq
      rcases hx with ⟨v, rfl⟩
      have hv' : projX A₀ A₁ ζ (projX A₀ A₁ ζ v) = projX A₀ A₁ ζ v := by
        simpa [mul_apply_eq_comp] using DFunLike.congr_fun (projX_mul_self hr hsub) v
      simp only [ContinuousLinearMap.coe_coe] at h1 hv' ⊢
      change N u = (projX A₀ A₁ ζ) v
      rw [← hv']
      dsimp [N]
      rw [projX_def'] at h1 ⊢
      simpa using h1
  let eζ : Xζ ≃L[ℂ] Xζ :=
    ContinuousLinearEquiv.ofBijective Nζ (LinearMap.ker_eq_bot.mpr hNζ_bij.1)
      (LinearMap.range_eq_top.mpr hNζ_bij.2)
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne
  have hS_pos : 0 < ‖(eζ.symm : Xζ →L[ℂ] Xζ)‖ := by
    rw [norm_pos_iff]
    intro h0
    have hsub0 : eζ.symm ⟨x₀, hx₀⟩ = 0 := by
      have := DFunLike.congr_fun h0 ⟨x₀, hx₀⟩; simpa using this
    have hx0' : (⟨x₀, hx₀⟩ : Xζ) = 0 := by
      have := congrArg eζ hsub0; simpa using this
    exact hx₀_ne (congrArg Subtype.val hx0')
  have hqn := isQuasinilpotent_laurentCoeff_neg_one_mul_shifted hr hsub
  rw [isQuasinilpotent_iff_tendsto_norm_pow_rpow] at hqn
  obtain ⟨K, hK⟩ :=
    Metric.tendsto_atTop.mp hqn (1 / (2 * ‖(eζ.symm : Xζ →L[ℂ] Xζ)‖)) (by positivity)
  let n : ℕ := max K 1
  have hn_ge : K ≤ n := le_max_left K 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_inv_left : (eζ.symm : Xζ →L[ℂ] Xζ) * Nζ = 1 := by
    ext v
    exact congrArg Subtype.val (eζ.symm_apply_apply v)
  have h_id_pow : (1 : Xζ →L[ℂ] Xζ) = ((eζ.symm : Xζ →L[ℂ] Xζ) ^ n) * (Nζ ^ n) := by
    induction n with
    | zero => simp
    | succ m ihm =>
      calc
        (1 : Xζ →L[ℂ] Xζ) = ((eζ.symm : Xζ →L[ℂ] Xζ) ^ m) * (Nζ ^ m) := ihm
        _ = ((eζ.symm : Xζ →L[ℂ] Xζ) ^ m) * (((eζ.symm : Xζ →L[ℂ] Xζ) * Nζ) * (Nζ ^ m)) := by
              rw [h_inv_left, one_mul]
        _ = ((eζ.symm : Xζ →L[ℂ] Xζ) ^ (m + 1)) * (Nζ ^ (m + 1)) := by
              rw [pow_succ, pow_succ', mul_assoc ((eζ.symm : Xζ →L[ℂ] Xζ) ^ m),
                mul_assoc (eζ.symm : Xζ →L[ℂ] Xζ) Nζ (Nζ ^ m)]
  have h_norm_one : (1 : ℝ) ≤ ‖(1 : Xζ →L[ℂ] Xζ)‖ := by
    have hv : (⟨x₀, hx₀⟩ : Xζ) ≠ 0 := fun h0 => hx₀_ne (congrArg Subtype.val h0)
    have hle := ContinuousLinearMap.le_opNorm (1 : Xζ →L[ℂ] Xζ) ⟨x₀, hx₀⟩
    simp only [one_apply_eq_self] at hle
    exact (le_of_mul_le_mul_right (by simpa using hle) (norm_pos_iff.mpr hv))
  have h_op_le : (1 : ℝ) ≤ ‖(eζ.symm : Xζ →L[ℂ] Xζ)‖ ^ n * ‖N ^ n‖ := by
    have hS_pow_le : ∀ k : ℕ, ‖(eζ.symm : Xζ →L[ℂ] Xζ) ^ k‖ ≤ ‖(eζ.symm : Xζ →L[ℂ] Xζ)‖ ^ k := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero, pow_zero]
        have h1_le : ‖(1 : Xζ →L[ℂ] Xζ)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
        exact h1_le
      | succ m ihm =>
        calc
          ‖(eζ.symm : Xζ →L[ℂ] Xζ) ^ (m + 1)‖
              = ‖((eζ.symm : Xζ →L[ℂ] Xζ) ^ m) * (eζ.symm : Xζ →L[ℂ] Xζ)‖ := by rw [pow_succ]
          _ ≤ ‖(eζ.symm : Xζ →L[ℂ] Xζ) ^ m‖ * ‖(eζ.symm : Xζ →L[ℂ] Xζ)‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖(eζ.symm : Xζ →L[ℂ] Xζ)‖ ^ m * ‖(eζ.symm : Xζ →L[ℂ] Xζ)‖ :=
                mul_le_mul_of_nonneg_right ihm (norm_nonneg _)
          _ = ‖(eζ.symm : Xζ →L[ℂ] Xζ)‖ ^ (m + 1) := by rw [pow_succ]
    have hNζ_le : ‖Nζ ^ n‖ ≤ ‖N ^ n‖ := by
      rw [ContinuousLinearMap.opNorm_le_iff (norm_nonneg _)]
      intro v
      have hv_eq : ((Nζ ^ n) v).val = (N ^ n) v.val := by
        induction n with
        | zero => rfl
        | succ m ihm => simp [pow_succ', Nζ, ihm]
      change ‖((Nζ ^ n) v).val‖ ≤ ‖N ^ n‖ * ‖v.val‖
      rw [hv_eq]
      exact ContinuousLinearMap.le_opNorm (N ^ n) v.val
    calc
      (1 : ℝ) ≤ ‖(1 : Xζ →L[ℂ] Xζ)‖ := h_norm_one
      _ = ‖((eζ.symm : Xζ →L[ℂ] Xζ) ^ n) * (Nζ ^ n)‖ := by rw [← h_id_pow]
      _ ≤ ‖(eζ.symm : Xζ →L[ℂ] Xζ) ^ n‖ * ‖Nζ ^ n‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖(eζ.symm : Xζ →L[ℂ] Xζ)‖ ^ n * ‖N ^ n‖ :=
            mul_le_mul (hS_pow_le n) hNζ_le (norm_nonneg _) (by positivity)
  have h_rpow : 1 / ‖(eζ.symm : Xζ →L[ℂ] Xζ)‖ ≤ ‖N ^ n‖ ^ (n : ℝ)⁻¹ := by
    have h1 : (‖(eζ.symm : Xζ →L[ℂ] Xζ)‖ ^ n)⁻¹ ≤ ‖N ^ n‖ := by
      have hpos : 0 < ‖(eζ.symm : Xζ →L[ℂ] Xζ)‖ ^ n := pow_pos hS_pos n
      nlinarith [inv_mul_cancel₀ hpos.ne']
    calc
      1 / ‖(eζ.symm : Xζ →L[ℂ] Xζ)‖
          = (‖(eζ.symm : Xζ →L[ℂ] Xζ)‖⁻¹ ^ n) ^ (n : ℝ)⁻¹ := by
              rw [one_div, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr (norm_nonneg _)),
                mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
      _ = ((‖(eζ.symm : Xζ →L[ℂ] Xζ)‖ ^ n)⁻¹) ^ (n : ℝ)⁻¹ := by rw [inv_pow]
      _ ≤ ‖N ^ n‖ ^ (n : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have h_lt := hK n hn_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at h_lt
  have h_half : 1 / (2 * ‖(eζ.symm : Xζ →L[ℂ] Xζ)‖) < 1 / ‖(eζ.symm : Xζ →L[ℂ] Xζ)‖ := by
    rw [div_lt_div_iff₀ (by positivity) hS_pos]; linarith
  linarith

/-- Entire regularity of the restricted pencil $A_0 + z A_1 : \mathrm{ran}(P_\infty) \to
\mathrm{ran}(Q_\infty)$ for all $z \in \mathbb{C}$ with two-sided inverse
$R_{\infty, \mathrm{sg}}(z)$. -/
theorem bijOn_linearPencil_range_projXInfty [CompleteSpace Y] {A₀ A₁ : X →L[ℂ] Y}
    {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball (0 : ℂ) r \ {0} ⊆ (finiteSpectrum A₁ A₀)ᶜ) (z : ℂ) :
    Set.BijOn (linearPencil A₀ A₁ z)
      (LinearMap.range (projXInfty A₀ A₁).toLinearMap)
      (LinearMap.range (projYInfty A₀ A₁).toLinearMap) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨linearPencil A₀ A₁ z x, ?_⟩
    have h0 := DFunLike.congr_fun (projYInfty_mul_A₀ A₀ A₁) x
    have h1 := DFunLike.congr_fun (projYInfty_mul_A₁ hr hsub) x
    rw [linearPencil_def]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      add_apply, smul_apply, map_add, map_smul] at h0 h1 ⊢
    rw [h0, h1]
  · rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ heq
    simp only [ContinuousLinearMap.coe_coe] at heq ⊢
    have h1 := congrArg (inftySingularPart A₀ A₁ z) heq
    have hL := inftySingularPart_mul_linearPencil hr hsub z
    have hL1 := DFunLike.congr_fun hL (projXInfty A₀ A₁ x₁)
    have hL2 := DFunLike.congr_fun hL (projXInfty A₀ A₁ x₂)
    have hid1 := DFunLike.congr_fun (projXInfty_mul_self hr hsub) x₁
    have hid2 := DFunLike.congr_fun (projXInfty_mul_self hr hsub) x₂
    simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp] at hL1 hL2 hid1 hid2
    rw [hL1, hL2, hid1, hid2] at h1
    exact h1
  · rintro _ ⟨y, rfl⟩
    have hR := linearPencil_mul_inftySingularPart hr hsub z
    have hL := inftySingularPart_mul_linearPencil hr hsub z
    have hR_y : (linearPencil A₀ A₁ z) (inftySingularPart A₀ A₁ z y) = projYInfty A₀ A₁ y :=
      DFunLike.congr_fun hR y
    have hRQ : inftySingularPart A₀ A₁ z (projYInfty A₀ A₁ y) =
        inftySingularPart A₀ A₁ z y := by
      have hid := laurentCoeff_mul_A₁_mul_laurentCoeff_neg_one hr hsub (-1)
      rw [ite_eq_left (by decide)] at hid
      rw [inftySingularPart_eq_inverse_mul hr hsub z]
      simp only [ContinuousLinearMap.comp_apply]
      congr 1
      rw [projYInfty_def', inftyLaurentCoeff_def]
      simpa using DFunLike.congr_fun hid y
    have h_in : inftySingularPart A₀ A₁ z y ∈ LinearMap.range (projXInfty A₀ A₁).toLinearMap := by
      refine ⟨inftySingularPart A₀ A₁ z y, ?_⟩
      have h1 := DFunLike.congr_fun hL (inftySingularPart A₀ A₁ z y)
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply] at h1 ⊢
      rw [hR_y, hRQ] at h1
      exact h1.symm
    exact ⟨inftySingularPart A₀ A₁ z y, h_in, hR_y⟩

end SubspaceDecomposition

end Papers.arxiv_2609_17960
