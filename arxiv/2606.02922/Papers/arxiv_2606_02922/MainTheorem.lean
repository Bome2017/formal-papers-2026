/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Hartz, John E. McCarthy, "From
   Clouatre-Ostermann-Ransford to Okubo-Ando", arXiv:2606.02922,
   https://arxiv.org/abs/2606.02922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02922.Defs

/-!
# Extremal Orthogonality Lemma, Main Theorem (Theorem 1.2), and `[COR23]` Conjecture 1(ii)

This module formalizes Section 4 and Section 1 (main results) of Michael Hartz and John E.
McCarthy, *From Clouâtre–Ostermann–Ransford to Okubo–Ando* (`arXiv:2606.02922v1`), strictly inside
`namespace Papers.arxiv_2606_02922`:

1. **`lem_extremal`** (Lemma 4.1, `\label{lem:extremal}`): asymptotic orthogonality
   `⟪R_k x_k, (A_k ⊗ I_H) x_k⟫ → 0` for any sequence `R_k ∈ M_n(B(H))` whose Potapov–Möbius
   images satisfy `‖m_{A ⊗ I}(R_k)‖ ≤ C` (`C ∈ (0, ∞) \ {1}`), any unit vectors `x_k ∈ H^n`
   with `‖R_k x_k‖ → C`, and any bounded sequence `A_k ∈ M_n(ℂ)`.
2. **`thm_main_OA`** (Theorem 1.2, `\label{thm:main_OA}`): for every continuous unital homomorphism
   `θ : A →ₐ[ℂ] B(H)` from an operator algebra `A ≤ B(K)`, every `n ∈ ℕ`, and every `β : A →L[ℂ] ℂ`,
   `‖θ^{(n)}‖ ≤ max 1 ‖θ^{(n)} + β^{(n)} I‖`.
3. **`cor_main_OA_cb`** and **`thm_main_OA_one`**: the completely bounded norm bound
   `‖θ‖_cb ≤ max 1 ‖θ + β I‖_cb` (Abstract, Section 1) and the `[COR23, Thm. 4.1]` `n = 1`
   specialization.
4. **`cor_conjecture_one_ii_scalar_range`**: affirmative resolution of `[COR23]` Conjecture 1(ii)
   whenever the range of `α` lies in `ℂ • (1 : A)` (without assuming `α(1) = 1` or
   `‖α‖_cb ≤ 1`).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2606_02922

universe u v

/-! ### 1. Lemma 4.1 (`\label{lem:extremal}`): Asymptotic Extremal Orthogonality -/

section LemmaExtremal

private lemma abs_norm_apply_sq_sub_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (D : E →L[ℂ] E) {δ : ℝ} (hD : ‖D - 1‖ ≤ δ) (hδ : δ ≤ 1) (v : E) :
    |‖D v‖ ^ 2 - ‖v‖ ^ 2| ≤ 3 * δ * ‖v‖ ^ 2 := by
  have hdiff : ‖D v - v‖ ≤ δ * ‖v‖ := by
    have hsub : D v - v = (D - 1) v := by simp
    rw [hsub]
    exact ((D - 1).le_opNorm v).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg v))
  have htri : |‖D v‖ - ‖v‖| ≤ δ * ‖v‖ :=
    (abs_norm_sub_norm_le (D v) v).trans hdiff
  have hsum : ‖D v‖ + ‖v‖ ≤ 3 * ‖v‖ := by
    have hDv : ‖D v‖ ≤ ‖v‖ + δ * ‖v‖ := by
      have := norm_le_norm_add_norm_sub' (D v) v
      linarith
    have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
    nlinarith
  have hsq : |‖D v‖ ^ 2 - ‖v‖ ^ 2| = |‖D v‖ - ‖v‖| * (‖D v‖ + ‖v‖) := by
    rw [show ‖D v‖ ^ 2 - ‖v‖ ^ 2 = (‖D v‖ - ‖v‖) * (‖D v‖ + ‖v‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [hsq]
  calc |‖D v‖ - ‖v‖| * (‖D v‖ + ‖v‖)
      ≤ (δ * ‖v‖) * (3 * ‖v‖) :=
        mul_le_mul htri hsum (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg ((norm_nonneg (D - 1)).trans hD) (norm_nonneg v))
    _ = 3 * δ * ‖v‖ ^ 2 := by ring

private lemma norm_sq_add_smul_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u w : E) (t : ℂ) :
    ‖u‖ ^ 2 + 2 * RCLike.re (t * ⟪u, w⟫_ℂ) ≤ ‖u + t • w‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ) u (t • w), inner_smul_right]
  linarith [sq_nonneg ‖t • w‖]

private lemma norm_sq_add_adjoint_smul_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (y u : E) (S : E →L[ℂ] E) (t : ℂ) :
    ‖y + (t • S).adjoint u‖ ^ 2 ≤ ‖y‖ ^ 2 + 2 * RCLike.re (t * ⟪u, S y⟫_ℂ) +
      (‖t‖ * ‖S‖ * ‖u‖) ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ) y ((t • S).adjoint u)]
  have hre : RCLike.re ⟪y, (t • S).adjoint u⟫_ℂ = RCLike.re (t * ⟪u, S y⟫_ℂ) := by
    rw [ContinuousLinearMap.adjoint_inner_right, smul_apply, inner_smul_left]
    have hconj : RCLike.re ((starRingEnd ℂ) t * ⟪S y, u⟫_ℂ) =
        RCLike.re (star ((starRingEnd ℂ) t * ⟪S y, u⟫_ℂ)) := (Complex.conj_re _).symm
    rw [hconj, star_mul, Complex.star_def, starRingEnd_self_apply, inner_conj_symm, mul_comm]
  have hnorm : ‖(t • S).adjoint u‖ ^ 2 ≤ (‖t‖ * ‖S‖ * ‖u‖) ^ 2 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ?_
    calc ‖(t • S).adjoint u‖ ≤ ‖(t • S).adjoint‖ * ‖u‖ := (t • S).adjoint.le_opNorm u
      _ = ‖t • S‖ * ‖u‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ = ‖t‖ * ‖S‖ * ‖u‖ := by rw [norm_smul]
  linarith

private def scalarAmplifyLM (H : Type*) (n : ℕ) [NormedAddCommGroup H] [NormedSpace ℂ H] :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ]
      (PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H)) where
  toFun := ContinuousLinearMap.scalarAmplifyCLM H
  map_add' M N := by
    ext ξ i
    simp [ContinuousLinearMap.scalarAmplifyCLM_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c M := by
    ext ξ i
    simp [ContinuousLinearMap.scalarAmplifyCLM_apply, mul_smul, Finset.smul_sum]

private lemma tendsto_finset_sum_zero {ι β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] (s : Finset ι) (f : ι → ℕ → β)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert _ _ ha ih =>
      simp only [Finset.sum_insert ha]
      simpa only [zero_add] using
        (hf _ (Finset.mem_insert_self _ _)).add
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma lem_extremal_norm_le {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} {C : ℝ}
    (R : ℕ → Matrix (Fin n) (Fin n) (H →L[ℂ] H))
    (hMob : ∀ (k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
      Matrix.l2OpNorm A * ‖ContinuousLinearMap.blockCLM (R k)‖ < 1 →
      ‖ContinuousLinearMap.potapovMobius
        (ContinuousLinearMap.scalarAmplifyCLM H A)
        (ContinuousLinearMap.blockCLM (R k))‖ ≤ C)
    (k : ℕ) :
    ‖ContinuousLinearMap.blockCLM (R k)‖ ≤ C := by
  have h0_lt : Matrix.l2OpNorm (0 : Matrix (Fin n) (Fin n) ℂ) *
      ‖ContinuousLinearMap.blockCLM (R k)‖ < 1 := by
    rw [Matrix.l2OpNorm_zero, zero_mul]
    exact zero_lt_one
  have h0_sa : ContinuousLinearMap.scalarAmplifyCLM H (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
    ext ξ i; simp
  have h := hMob k 0 h0_lt
  rwa [h0_sa, ContinuousLinearMap.potapovMobius_zero_left] at h

private lemma lem_extremal_pointwise {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} {C : ℝ} (hC_pos : 0 < C) (hC_ne : C ≠ 1)
    (R : ℕ → Matrix (Fin n) (Fin n) (H →L[ℂ] H))
    (hMob : ∀ (k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
      Matrix.l2OpNorm A * ‖ContinuousLinearMap.blockCLM (R k)‖ < 1 →
      ‖ContinuousLinearMap.potapovMobius
        (ContinuousLinearMap.scalarAmplifyCLM H A)
        (ContinuousLinearMap.blockCLM (R k))‖ ≤ C)
    (x : ℕ → PiLp 2 (fun _ : Fin n ↦ H)) (hx : ∀ k, ‖x k‖ = 1)
    (hRx : Filter.Tendsto (fun k ↦ ‖ContinuousLinearMap.blockCLM (R k) (x k)‖)
      Filter.atTop (nhds C))
    (A : Matrix (Fin n) (Fin n) ℂ) :
    Filter.Tendsto
      (fun k ↦ ⟪ContinuousLinearMap.blockCLM (R k) (x k),
        ContinuousLinearMap.scalarAmplifyCLM H A (x k)⟫_ℂ)
      Filter.atTop (nhds 0) := by
  have hR_le : ∀ k, ‖ContinuousLinearMap.blockCLM (R k)‖ ≤ C :=
    lem_extremal_norm_le R hMob
  let S := ContinuousLinearMap.scalarAmplifyCLM H A
  let M : ℝ := Matrix.l2OpNorm A
  have hM_nonneg : 0 ≤ M := Matrix.l2OpNorm_nonneg A
  have hS_le : ‖S‖ ≤ M := ContinuousLinearMap.norm_scalarAmplifyCLM_le A
  let r₀ : ℝ := (2 * (M + 1) * (C + 1))⁻¹
  have hr₀_pos : 0 < r₀ := by positivity
  let K : ℝ := 6 * (C + M) ^ 2 * M ^ 2 + C ^ 2 * (6 * (1 + M * C) ^ 2 * M ^ 2 + M ^ 2 * C ^ 2)
  have hK_nonneg : 0 ≤ K := by positivity
  have h_key : ∀ (k : ℕ) (r : ℝ), 0 < r → r ≤ r₀ →
      2 * |1 - C ^ 2| * r *
        ‖⟪ContinuousLinearMap.blockCLM (R k) (x k), S (x k)⟫_ℂ‖ ≤
      C ^ 2 - ‖ContinuousLinearMap.blockCLM (R k) (x k)‖ ^ 2 + K * r ^ 2 := by
    intro k r hr_pos hr_le
    let X := ContinuousLinearMap.blockCLM (R k)
    let y := x k
    have hy1 : ‖y‖ = 1 := hx k
    have hX_le : ‖X‖ ≤ C := hR_le k
    have hXy_le : ‖X y‖ ≤ C := by
      calc ‖X y‖ ≤ ‖X‖ * ‖y‖ := X.le_opNorm y
        _ = ‖X‖ := by rw [hy1, mul_one]
        _ ≤ C := hX_le
    have hsub_nonneg : 0 ≤ C ^ 2 - ‖X y‖ ^ 2 := by
      have hsq : ‖X y‖ ^ 2 ≤ C ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hC_pos.le).mpr hXy_le
      linarith
    let w : ℂ := ((1 - C ^ 2 : ℝ) : ℂ) * ⟪X y, S y⟫_ℂ
    by_cases hw : w = 0
    · have hnorm_w : |1 - C ^ 2| * ‖⟪X y, S y⟫_ℂ‖ = 0 := by
        have h := congrArg norm hw
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_zero] at h
        exact h
      calc 2 * |1 - C ^ 2| * r * ‖⟪X y, S y⟫_ℂ‖
          = 2 * r * (|1 - C ^ 2| * ‖⟪X y, S y⟫_ℂ‖) := by ring
        _ = 0 := by rw [hnorm_w, mul_zero]
        _ ≤ C ^ 2 - ‖X y‖ ^ 2 + K * r ^ 2 := by positivity
    · let t : ℂ := (r : ℂ) * (‖w‖ / w)
      have ht_norm : ‖t‖ = r := by
        dsimp only [t]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg w), div_self (norm_ne_zero_iff.mpr hw), mul_one]
      have hMC1 : 0 < M + 1 := by linarith
      have hCC1 : 0 < C + 1 := by linarith
      have htr_le : ‖t‖ ≤ 1 := by
        rw [ht_norm]
        refine hr_le.trans ?_
        have h2 : (1 : ℝ) ≤ 2 * (M + 1) * (C + 1) := by nlinarith
        exact inv_le_one_of_one_le₀ h2
      have htM_half : ‖t‖ * M ≤ 1 / 2 := by
        rw [ht_norm]
        calc r * M ≤ r₀ * (M + 1) := mul_le_mul hr_le (by linarith) hM_nonneg hr₀_pos.le
          _ = (2 * (C + 1))⁻¹ := by
              dsimp only [r₀]; field_simp [hMC1.ne', hCC1.ne']
          _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
          _ = 1 / 2 := by norm_num
      have htM_lt : ‖t‖ * M < 1 := htM_half.trans_lt (by norm_num)
      have htCM_lt : ‖t‖ * C * M < 1 := by
        rw [ht_norm]
        calc r * C * M ≤ r₀ * (C + 1) * (M + 1) := by
              refine mul_le_mul (mul_le_mul hr_le (by linarith) hC_pos.le hr₀_pos.le)
                (by linarith) hM_nonneg (by positivity)
          _ = 1 / 2 := by
              dsimp only [r₀]; field_simp [hMC1.ne', hCC1.ne']
          _ < 1 := by norm_num
      have htM_sq : ‖t‖ ^ 2 * M ^ 2 ≤ 1 / 2 := by
        have h1 : (‖t‖ * M) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
          (sq_le_sq₀ (mul_nonneg (norm_nonneg t) hM_nonneg) (by norm_num)).mpr htM_half
        nlinarith
      have htS_sq : ‖t‖ ^ 2 * ‖S‖ ^ 2 ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg S) hM_nonneg).mpr hS_le)
          (sq_nonneg ‖t‖)).trans htM_sq
      have htAX_lt : Matrix.l2OpNorm (t • A) * ‖X‖ < 1 := by
        rw [Matrix.l2OpNorm_smul]
        exact (mul_le_mul_of_nonneg_left hX_le (mul_nonneg (norm_nonneg t) hM_nonneg)).trans_lt
          (by simpa only [mul_assoc, mul_comm C M] using htCM_lt)
      have hSt_eq : ContinuousLinearMap.scalarAmplifyCLM H (t • A) = t • S :=
        (scalarAmplifyLM H n).map_smul t A
      have hmob_le : ‖ContinuousLinearMap.potapovMobius (t • S) X‖ ≤ C := by
        have h := hMob k (t • A) htAX_lt
        rwa [hSt_eq] at h
      have hSt_lt : ‖t • S‖ < 1 := by
        rw [norm_smul]
        exact (mul_le_mul_of_nonneg_left hS_le (norm_nonneg t)).trans_lt htM_lt
      have hStX_lt : ‖t • S‖ * ‖X‖ < 1 := by
        rw [norm_smul]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hS_le (norm_nonneg t)) hX_le
          (norm_nonneg X) (mul_nonneg (norm_nonneg t) hM_nonneg)).trans_lt
          (by simpa only [mul_assoc, mul_comm C M] using htCM_lt)
      let S_t := t • S
      let D_L := (1 - S_t * S_t.adjoint) ^ (-(1 / 2 : ℝ))
      let D_R := (1 - S_t.adjoint * S_t) ^ (-(1 / 2 : ℝ))
      let v₁ : PiLp 2 (fun _ : Fin n ↦ H) := (X + S_t) y
      let v₂ : PiLp 2 (fun _ : Fin n ↦ H) := (1 + S_t.adjoint * X) y
      have hmob_eq : ContinuousLinearMap.potapovMobius S_t X (D_R v₂) = D_L v₁ :=
        ContinuousLinearMap.potapovMobius_apply_invDefect_one_add hSt_lt hStX_lt y
      have hDL_le_DR : ‖D_L v₁‖ ^ 2 ≤ C ^ 2 * ‖D_R v₂‖ ^ 2 := by
        have h1 : ‖D_L v₁‖ ≤ C * ‖D_R v₂‖ := by
          rw [← hmob_eq]
          exact ((ContinuousLinearMap.potapovMobius S_t X).le_opNorm (D_R v₂)).trans
            (mul_le_mul_of_nonneg_right hmob_le (norm_nonneg _))
        rw [← mul_pow]
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg _))).mpr h1
      let δ : ℝ := 2 * ‖t‖ ^ 2 * M ^ 2
      have hδ1 : δ ≤ 1 := by dsimp only [δ]; linarith
      have hDL_sub : ‖D_L - 1‖ ≤ δ :=
        (ContinuousLinearMap.norm_rpow_neg_half_one_sub_smul_mul_adjoint_self_sub_one_le
          htS_sq).trans (by dsimp only [δ]; gcongr)
      have hDR_sub : ‖D_R - 1‖ ≤ δ :=
        (ContinuousLinearMap.norm_rpow_neg_half_one_sub_smul_adjoint_mul_self_sub_one_le
          htS_sq).trans (by dsimp only [δ]; gcongr)
      have hv₁_norm : ‖v₁‖ ≤ C + M := by
        change ‖X y + t • S y‖ ≤ C + M
        calc ‖X y + t • S y‖ ≤ ‖X y‖ + ‖t • S y‖ := norm_add_le _ _
          _ ≤ C + ‖t‖ * ‖S y‖ := by gcongr; rw [norm_smul]
          _ ≤ C + 1 * (M * ‖y‖) := by
              gcongr; exact (S.le_opNorm y).trans
                (mul_le_mul_of_nonneg_right hS_le (norm_nonneg y))
          _ = C + M := by rw [hy1, mul_one, one_mul]
      have hv₂_norm : ‖v₂‖ ≤ 1 + M * C := by
        change ‖y + S_t.adjoint (X y)‖ ≤ 1 + M * C
        calc ‖y + S_t.adjoint (X y)‖ ≤ ‖y‖ + ‖S_t.adjoint (X y)‖ := norm_add_le _ _
          _ ≤ 1 + ‖S_t.adjoint‖ * ‖X y‖ := by rw [hy1]; gcongr; exact S_t.adjoint.le_opNorm _
          _ = 1 + ‖t‖ * ‖S‖ * ‖X y‖ := by
              rw [ContinuousLinearMap.adjoint.norm_map]; dsimp only [S_t]; rw [norm_smul]
          _ ≤ 1 + 1 * M * C := by gcongr
          _ = 1 + M * C := by ring
      have hv₁_sq : ‖v₁‖ ^ 2 ≤ ‖D_L v₁‖ ^ 2 + 6 * (C + M) ^ 2 * M ^ 2 * ‖t‖ ^ 2 := by
        have habs := abs_le.mp (abs_norm_apply_sq_sub_norm_sq_le D_L hDL_sub hδ1 v₁)
        have h3 : 3 * δ * ‖v₁‖ ^ 2 ≤ 6 * (C + M) ^ 2 * M ^ 2 * ‖t‖ ^ 2 := by
          have hvsq : ‖v₁‖ ^ 2 ≤ (C + M) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hv₁_norm
          have hδ_nonneg : 0 ≤ δ := by dsimp only [δ]; positivity
          calc 3 * δ * ‖v₁‖ ^ 2 ≤ 3 * δ * (C + M) ^ 2 := by gcongr
            _ = 6 * (C + M) ^ 2 * M ^ 2 * ‖t‖ ^ 2 := by dsimp only [δ]; ring
        linarith [habs.1]
      have hDR_sq : ‖D_R v₂‖ ^ 2 ≤ ‖v₂‖ ^ 2 + 6 * (1 + M * C) ^ 2 * M ^ 2 * ‖t‖ ^ 2 := by
        have habs := abs_le.mp (abs_norm_apply_sq_sub_norm_sq_le D_R hDR_sub hδ1 v₂)
        have h3 : 3 * δ * ‖v₂‖ ^ 2 ≤ 6 * (1 + M * C) ^ 2 * M ^ 2 * ‖t‖ ^ 2 := by
          have hvsq : ‖v₂‖ ^ 2 ≤ (1 + M * C) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hv₂_norm
          have hδ_nonneg : 0 ≤ δ := by dsimp only [δ]; positivity
          calc 3 * δ * ‖v₂‖ ^ 2 ≤ 3 * δ * (1 + M * C) ^ 2 := by gcongr
            _ = 6 * (1 + M * C) ^ 2 * M ^ 2 * ‖t‖ ^ 2 := by dsimp only [δ]; ring
        linarith [habs.2]
      have hv₁_exp : ‖X y‖ ^ 2 + 2 * RCLike.re (t * ⟪X y, S y⟫_ℂ) ≤ ‖v₁‖ ^ 2 := by
        change ‖X y‖ ^ 2 + 2 * RCLike.re (t * ⟪X y, S y⟫_ℂ) ≤ ‖X y + t • S y‖ ^ 2
        exact norm_sq_add_smul_ge (X y) (S y) t
      have hv₂_exp : ‖v₂‖ ^ 2 ≤ ‖y‖ ^ 2 + 2 * RCLike.re (t * ⟪X y, S y⟫_ℂ) +
          (M * C) ^ 2 * ‖t‖ ^ 2 := by
        have h := norm_sq_add_adjoint_smul_le y (X y) S t
        have hbound : (‖t‖ * ‖S‖ * ‖X y‖) ^ 2 ≤ (M * C) ^ 2 * ‖t‖ ^ 2 := by
          have h1 : ‖t‖ * ‖S‖ * ‖X y‖ ≤ ‖t‖ * M * C := by gcongr
          calc (‖t‖ * ‖S‖ * ‖X y‖) ^ 2 ≤ (‖t‖ * M * C) ^ 2 :=
                (sq_le_sq₀ (by positivity) (by positivity)).mpr h1
            _ = (M * C) ^ 2 * ‖t‖ ^ 2 := by ring
        change ‖y + S_t.adjoint (X y)‖ ^ 2 ≤ _
        exact h.trans (by linarith)
      have hcomb :
          ‖X y‖ ^ 2 + 2 * RCLike.re (t * ⟪X y, S y⟫_ℂ) ≤
            C ^ 2 * (1 + 2 * RCLike.re (t * ⟪X y, S y⟫_ℂ)) + K * ‖t‖ ^ 2 := by
        have hy_sq : ‖y‖ ^ 2 = 1 := by rw [hy1, one_pow]
        have hDR_exp : ‖D_R v₂‖ ^ 2 ≤ 1 + 2 * RCLike.re (t * ⟪X y, S y⟫_ℂ) +
            (6 * (1 + M * C) ^ 2 * M ^ 2 + M ^ 2 * C ^ 2) * ‖t‖ ^ 2 := by
          rw [hy_sq] at hv₂_exp
          linarith [hDR_sq, hv₂_exp]
        have hC2 := mul_le_mul_of_nonneg_left hDR_exp (sq_nonneg C)
        have hK_eq : 6 * (C + M) ^ 2 * M ^ 2 * ‖t‖ ^ 2 +
            C ^ 2 * ((6 * (1 + M * C) ^ 2 * M ^ 2 + M ^ 2 * C ^ 2) * ‖t‖ ^ 2) =
            K * ‖t‖ ^ 2 := by
          dsimp only [K]
          ring
        calc ‖X y‖ ^ 2 + 2 * RCLike.re (t * ⟪X y, S y⟫_ℂ)
            ≤ ‖v₁‖ ^ 2 := hv₁_exp
          _ ≤ ‖D_L v₁‖ ^ 2 + 6 * (C + M) ^ 2 * M ^ 2 * ‖t‖ ^ 2 := hv₁_sq
          _ ≤ C ^ 2 * ‖D_R v₂‖ ^ 2 + 6 * (C + M) ^ 2 * M ^ 2 * ‖t‖ ^ 2 := by gcongr
          _ ≤ C ^ 2 * (1 + 2 * RCLike.re (t * ⟪X y, S y⟫_ℂ) +
                (6 * (1 + M * C) ^ 2 * M ^ 2 + M ^ 2 * C ^ 2) * ‖t‖ ^ 2) +
                6 * (C + M) ^ 2 * M ^ 2 * ‖t‖ ^ 2 := by gcongr
          _ = C ^ 2 * (1 + 2 * RCLike.re (t * ⟪X y, S y⟫_ℂ)) + K * ‖t‖ ^ 2 := by
              rw [← hK_eq]
              ring
      have htw :
          (1 - C ^ 2) * RCLike.re (t * ⟪X y, S y⟫_ℂ) = r * |1 - C ^ 2| * ‖⟪X y, S y⟫_ℂ‖ := by
        have hre1 : (1 - C ^ 2) * RCLike.re (t * ⟪X y, S y⟫_ℂ) =
            RCLike.re (((1 - C ^ 2 : ℝ) : ℂ) * (t * ⟪X y, S y⟫_ℂ)) := by
          have hz : (((1 - C ^ 2 : ℝ) : ℂ) * (t * ⟪X y, S y⟫_ℂ)).re =
              (1 - C ^ 2) * (t * ⟪X y, S y⟫_ℂ).re := by
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          exact hz.symm
        have hprod : ((1 - C ^ 2 : ℝ) : ℂ) * (t * ⟪X y, S y⟫_ℂ) = ((r * ‖w‖ : ℝ) : ℂ) := by
          calc ((1 - C ^ 2 : ℝ) : ℂ) * (t * ⟪X y, S y⟫_ℂ)
              = t * w := by dsimp only [w]; ring
            _ = (r : ℂ) * (‖w‖ : ℂ) := by
                dsimp only [t]
                rw [mul_assoc, div_mul_cancel₀ _ hw]
            _ = ((r * ‖w‖ : ℝ) : ℂ) := by push_cast; rfl
        have hre2 : RCLike.re ((r * ‖w‖ : ℝ) : ℂ) = r * ‖w‖ := Complex.ofReal_re _
        rw [hre1, hprod, hre2]
        have hnorm_w : ‖w‖ = |1 - C ^ 2| * ‖⟪X y, S y⟫_ℂ‖ := by
          dsimp only [w]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [hnorm_w]; ring
      rw [ht_norm] at hcomb
      have hrearr : 2 * ((1 - C ^ 2) * RCLike.re (t * ⟪X y, S y⟫_ℂ)) ≤
          C ^ 2 - ‖X y‖ ^ 2 + K * r ^ 2 := by
        linarith only [hcomb]
      calc 2 * |1 - C ^ 2| * r * ‖⟪X y, S y⟫_ℂ‖
          = 2 * (r * |1 - C ^ 2| * ‖⟪X y, S y⟫_ℂ‖) := by ring
        _ = 2 * ((1 - C ^ 2) * RCLike.re (t * ⟪X y, S y⟫_ℂ)) := by rw [htw]
        _ ≤ C ^ 2 - ‖X y‖ ^ 2 + K * r ^ 2 := hrearr
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1C2 : |1 - C ^ 2| ≠ 0 := by
    rw [abs_ne_zero]
    intro heq
    have hsq : C ^ 2 = 1 := by linarith
    have hC1 : C = 1 := by nlinarith
    exact hC_ne hC1
  have habs_pos : 0 < |1 - C ^ 2| := abs_pos.mpr (abs_ne_zero.mp h1C2)
  let r := min r₀ (ε * |1 - C ^ 2| / (2 * (K + 1)))
  have hr_pos : 0 < r := lt_min hr₀_pos (by positivity)
  have hr_le : r ≤ r₀ := min_le_left _ _
  have hr_K : K * r / (2 * |1 - C ^ 2|) < ε / 2 := by
    have hle1 : r ≤ ε * |1 - C ^ 2| / (2 * (K + 1)) := min_le_right _ _
    have hK_lt : K < K + 1 := by linarith
    calc K * r / (2 * |1 - C ^ 2|)
        ≤ K * (ε * |1 - C ^ 2| / (2 * (K + 1))) / (2 * |1 - C ^ 2|) := by
          gcongr
      _ = (K / (K + 1)) * (ε / 4) := by field_simp [habs_pos.ne']; ring
      _ ≤ 1 * (ε / 4) := by
          gcongr
          exact (div_le_one (by linarith)).mpr hK_lt.le
      _ < ε / 2 := by linarith
  have hdiff_tend : Filter.Tendsto
      (fun k ↦ C ^ 2 - ‖ContinuousLinearMap.blockCLM (R k) (x k)‖ ^ 2)
      Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = C ^ 2 - C ^ 2 from (sub_self _).symm]
    exact (tendsto_const_nhds (x := C ^ 2)).sub (hRx.pow 2)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff_tend (ε * |1 - C ^ 2| * r) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk_bound := hN k hk
  rw [Real.dist_eq, sub_zero] at hk_bound
  have hdiff_lt : C ^ 2 - ‖ContinuousLinearMap.blockCLM (R k) (x k)‖ ^ 2 <
      ε * |1 - C ^ 2| * r := (le_abs_self _).trans_lt hk_bound
  have hkey := h_key k r hr_pos hr_le
  have hden_pos : 0 < 2 * |1 - C ^ 2| * r := by positivity
  have hnorm_lt : ‖⟪ContinuousLinearMap.blockCLM (R k) (x k), S (x k)⟫_ℂ‖ < ε := by
    have hdiv : ‖⟪ContinuousLinearMap.blockCLM (R k) (x k), S (x k)⟫_ℂ‖ ≤
        (C ^ 2 - ‖ContinuousLinearMap.blockCLM (R k) (x k)‖ ^ 2 + K * r ^ 2) /
          (2 * |1 - C ^ 2| * r) := (le_div_iff₀ hden_pos).mpr (by linarith)
    have hsplit : (C ^ 2 - ‖ContinuousLinearMap.blockCLM (R k) (x k)‖ ^ 2 + K * r ^ 2) /
        (2 * |1 - C ^ 2| * r) =
        (C ^ 2 - ‖ContinuousLinearMap.blockCLM (R k) (x k)‖ ^ 2) / (2 * |1 - C ^ 2| * r) +
          K * r / (2 * |1 - C ^ 2|) := by field_simp [habs_pos.ne', hr_pos.ne']
    have h1 : (C ^ 2 - ‖ContinuousLinearMap.blockCLM (R k) (x k)‖ ^ 2) / (2 * |1 - C ^ 2| * r) <
        ε / 2 := by
      rw [div_lt_iff₀ hden_pos]
      calc C ^ 2 - ‖ContinuousLinearMap.blockCLM (R k) (x k)‖ ^ 2
          < ε * |1 - C ^ 2| * r := hdiff_lt
        _ = ε / 2 * (2 * |1 - C ^ 2| * r) := by ring
    linarith
  simpa only [Complex.dist_eq, sub_zero] using hnorm_lt

/-- **Lemma 4.1 (`\label{lem:extremal}`)**: Let `(R_k)` be a sequence in `M_n(B(H))`, let
`C ∈ (0, ∞) \ {1}`, and suppose `‖m_{A ⊗ I_H}(R_k)‖ ≤ C` whenever `‖A‖ ‖R_k‖ < 1`. If `(x_k)`
is a sequence of unit vectors in `H^n` with `‖R_k x_k‖ → C`, then for every bounded sequence
`(A_k)` in `M_n(ℂ)`, `⟪R_k x_k, (A_k ⊗ I_H) x_k⟫ → 0`. -/
theorem lem_extremal {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} {C : ℝ} (hC_pos : 0 < C) (hC_ne : C ≠ 1)
    (R : ℕ → Matrix (Fin n) (Fin n) (H →L[ℂ] H))
    (hMob : ∀ (k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
      Matrix.l2OpNorm A * ‖ContinuousLinearMap.blockCLM (R k)‖ < 1 →
      ‖ContinuousLinearMap.potapovMobius
        (ContinuousLinearMap.scalarAmplifyCLM H A)
        (ContinuousLinearMap.blockCLM (R k))‖ ≤ C)
    (x : ℕ → PiLp 2 (fun _ : Fin n ↦ H)) (hx : ∀ k, ‖x k‖ = 1)
    (hRx : Filter.Tendsto (fun k ↦ ‖ContinuousLinearMap.blockCLM (R k) (x k)‖)
      Filter.atTop (nhds C))
    (A : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (hAbdd : ∃ M : ℝ, ∀ k, Matrix.l2OpNorm (A k) ≤ M) :
    Filter.Tendsto
      (fun k ↦ ⟪ContinuousLinearMap.blockCLM (R k) (x k),
        ContinuousLinearMap.scalarAmplifyCLM H (A k) (x k)⟫_ℂ)
      Filter.atTop (nhds 0) := by
  obtain ⟨M, hM⟩ := hAbdd
  have hdecomp : ∀ k : ℕ,
      ContinuousLinearMap.scalarAmplifyCLM H (A k) (x k) =
        ∑ i : Fin n, ∑ j : Fin n,
          A k i j • ContinuousLinearMap.scalarAmplifyCLM H (Matrix.single i j (1 : ℂ)) (x k) := by
    intro k
    have hMat : A k = ∑ i : Fin n, ∑ j : Fin n, A k i j • Matrix.single i j (1 : ℂ) := by
      ext r c
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single r
        (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
        (fun hr ↦ absurd (Finset.mem_univ r) hr)]
      rw [Finset.sum_eq_single c (fun j _ hj ↦ by simp [hj])
        (fun hc ↦ absurd (Finset.mem_univ c) hc)]
      simp
    have hCLM :
        ContinuousLinearMap.scalarAmplifyCLM H (A k) =
          ∑ i : Fin n, ∑ j : Fin n,
            A k i j • ContinuousLinearMap.scalarAmplifyCLM H (Matrix.single i j (1 : ℂ)) := by
      change scalarAmplifyLM H n (A k) =
        ∑ i : Fin n, ∑ j : Fin n, A k i j • scalarAmplifyLM H n (Matrix.single i j (1 : ℂ))
      conv_lhs => rw [hMat]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact map_smul (scalarAmplifyLM H n) (A k i j) (Matrix.single i j (1 : ℂ))
    rw [hCLM]
    simp only [sum_apply, smul_apply]
  have hinner : (fun k ↦ ⟪ContinuousLinearMap.blockCLM (R k) (x k),
        ContinuousLinearMap.scalarAmplifyCLM H (A k) (x k)⟫_ℂ) =
      fun k ↦ ∑ i : Fin n, ∑ j : Fin n,
        A k i j * ⟪ContinuousLinearMap.blockCLM (R k) (x k),
          ContinuousLinearMap.scalarAmplifyCLM H (Matrix.single i j (1 : ℂ)) (x k)⟫_ℂ := by
    funext k
    rw [hdecomp k, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact inner_smul_right _ _ _
  rw [hinner]
  refine tendsto_finset_sum_zero Finset.univ _ fun i _ ↦ ?_
  refine tendsto_finset_sum_zero Finset.univ _ fun j _ ↦ ?_
  have ht := lem_extremal_pointwise hC_pos hC_ne R hMob x hx hRx (Matrix.single i j (1 : ℂ))
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hbound : Filter.Tendsto
      (fun k ↦ max M 0 * ‖⟪ContinuousLinearMap.blockCLM (R k) (x k),
        ContinuousLinearMap.scalarAmplifyCLM H (Matrix.single i j (1 : ℂ)) (x k)⟫_ℂ‖)
      Filter.atTop (nhds 0) := by
    simpa only [norm_zero, mul_zero] using ht.norm.const_mul (max M 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun k ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_mul]
  have hentry : ‖A k i j‖ ≤ max M 0 :=
    (Matrix.norm_entry_le_l2OpNorm (A k) i j).trans ((hM k).trans (le_max_left M 0))
  exact mul_le_mul_of_nonneg_right hentry (norm_nonneg _)

end LemmaExtremal

/-! ### 2. Main Theorem (Theorem 1.2, `\label{thm:main_OA}`) and Corollaries -/

section MainTheorem

private lemma exists_unit_op_gt_of_lt_opNorm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (T : E →L[ℂ] F) {t : ℝ} (ht : 0 ≤ t)
    (hlt : t < ‖T‖) :
    ∃ x : E, ‖x‖ = 1 ∧ t < ‖T x‖ := by
  by_contra h
  push Not at h
  have hle : ‖T‖ ≤ t := T.opNorm_le_bound ht fun x ↦ by
    by_cases hx : x = 0
    · simp [hx]
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hunit : ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le),
          inv_mul_cancel₀ hxpos.ne']
      have hT := h (((‖x‖⁻¹ : ℝ) : ℂ) • x) hunit
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le),
        inv_mul_le_iff₀ hxpos] at hT
      linarith
  linarith

private lemma thm_main_OA_mobius_bound {K : Type u} {H : Type v}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Subalgebra ℂ (K →L[ℂ] K)) (hA : IsClosed (A : Set (K →L[ℂ] K)))
    (θ : A →ₐ[ℂ] (H →L[ℂ] H)) (hθ : Continuous θ) {n : ℕ}
    {C : ℝ} (hC_pos : 0 < C) (hθ_le : ‖ampliation n (ContinuousLinearMap.mk θ.toLinearMap hθ)‖ ≤ C)
    (y : OpMatrix ℂ n n A) (hy : ‖y‖ = 1)
    (hR1 : 1 ≤ ‖ContinuousLinearMap.blockCLM (y.toMatrix.map θ)‖)
    (M : Matrix (Fin n) (Fin n) ℂ)
    (hMR : Matrix.l2OpNorm M * ‖ContinuousLinearMap.blockCLM (y.toMatrix.map θ)‖ < 1) :
    ‖ContinuousLinearMap.potapovMobius
      (ContinuousLinearMap.scalarAmplifyCLM H M)
      (ContinuousLinearMap.blockCLM (y.toMatrix.map θ))‖ ≤ C := by
  let a : Matrix (Fin n) (Fin n) A := y.toMatrix
  have ha_norm : ‖ContinuousLinearMap.blockCLM (a.map A.val)‖ = 1 := by
    rw [← matrixNorm_subalgebra_eq_opNorm_blockCLM A n n a]
    exact hy
  have hM_lt : Matrix.l2OpNorm M < 1 := by nlinarith [Matrix.l2OpNorm_nonneg M]
  have hMa_lt : Matrix.l2OpNorm M * ‖ContinuousLinearMap.blockCLM (a.map A.val)‖ < 1 := by
    rwa [ha_norm, mul_one]
  obtain ⟨b, hb⟩ := ContinuousLinearMap.potapovMobius_scalarAmplify_mem A hA hM_lt
    (fun i j ↦ (a i j).2) hMa_lt
  have hb_norm : ‖OpMatrix.ofMatrix (𝕜 := ℂ) b‖ ≤ 1 := by
    change (Subalgebra.instOperatorSpace A).matrixNorm n n b ≤ 1
    rw [matrixNorm_subalgebra_eq_opNorm_blockCLM A n n b, hb]
    refine ContinuousLinearMap.norm_potapovMobius_le_one
      ((ContinuousLinearMap.norm_scalarAmplifyCLM_le M).trans_lt hM_lt) ha_norm.le
  have hMR_eq : ContinuousLinearMap.blockCLM (b.map θ) =
      ContinuousLinearMap.potapovMobius
        (ContinuousLinearMap.scalarAmplifyCLM H M)
        (ContinuousLinearMap.blockCLM (a.map θ)) :=
    ContinuousLinearMap.blockCLM_map_algHom_potapovMobius hA θ hθ hM_lt hMa_lt hMR hb
  rw [← hMR_eq]
  let θCLM := ContinuousLinearMap.mk θ.toLinearMap hθ
  calc ‖ContinuousLinearMap.blockCLM (b.map θ)‖
      = ‖ampliation n θCLM (OpMatrix.ofMatrix (𝕜 := ℂ) b)‖ := by
        change _ = OperatorSpace.matrixNorm ℂ n n (b.map θCLM)
        rw [ContinuousLinearMap.matrixNorm_apply]; rfl
    _ ≤ ‖ampliation n θCLM‖ * ‖OpMatrix.ofMatrix (𝕜 := ℂ) b‖ :=
        (ampliation n θCLM).le_opNorm (OpMatrix.ofMatrix (𝕜 := ℂ) b)
    _ ≤ C * 1 := mul_le_mul hθ_le hb_norm (norm_nonneg _) hC_pos.le
    _ = C := mul_one C

private lemma l2OpNorm_map_subalgebra_le {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (A : Subalgebra ℂ (K →L[ℂ] K)) (β : A →L[ℂ] ℂ) (n : ℕ)
    (a : Matrix (Fin n) (Fin n) A) (ha : ‖ContinuousLinearMap.blockCLM (a.map A.val)‖ = 1) :
    Matrix.l2OpNorm (a.map β) ≤ (n : ℝ) * (n : ℝ) * ‖β‖ := by
  have hentry : ∀ i j : Fin n, ‖(a.map β) i j‖ ≤ ‖β‖ := fun i j ↦ by
    have ha_ij : ‖a i j‖ ≤ 1 := by
      have hle := @OperatorSpace.norm_entry_le_matrixNorm ℂ ↥A _ _ _
        (Subalgebra.instOperatorSpace A) n n a i j
      rw [matrixNorm_subalgebra_eq_opNorm_blockCLM A n n a, ha] at hle
      exact hle
    calc ‖(a.map β) i j‖ = ‖β (a i j)‖ := rfl
      _ ≤ ‖β‖ * ‖a i j‖ := β.le_opNorm (a i j)
      _ ≤ ‖β‖ * 1 := mul_le_mul_of_nonneg_left ha_ij (norm_nonneg β)
      _ = ‖β‖ := mul_one _
  calc Matrix.l2OpNorm (a.map β)
      = OperatorSpace.matrixNorm ℂ n n (a.map β) :=
        (OperatorSpace.matrixNorm_self n n (a.map β)).symm
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖(a.map β) i j‖ :=
        OperatorSpace.matrixNorm_le_sum_norm (a.map β)
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ‖β‖ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = (n : ℝ) * (n : ℝ) * ‖β‖ := by simp [mul_assoc]

private lemma shifted_norm_ge_of_orthogonality {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ} {C L : ℝ}
    (hC_nonneg : 0 ≤ C) (hL_nonneg : 0 ≤ L)
    (R : ℕ → Matrix (Fin n) (Fin n) (H →L[ℂ] H))
    (B : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (x : ℕ → PiLp 2 (fun _ : Fin n ↦ H))
    (hRx_tend : Filter.Tendsto (fun k ↦ ‖ContinuousLinearMap.blockCLM (R k) (x k)‖)
      Filter.atTop (nhds C))
    (h_orth : Filter.Tendsto
      (fun k ↦ ⟪ContinuousLinearMap.blockCLM (R k) (x k),
        ContinuousLinearMap.scalarAmplifyCLM H (B k) (x k)⟫_ℂ)
      Filter.atTop (nhds 0))
    (hL_bound : ∀ k : ℕ,
      ‖ContinuousLinearMap.blockCLM (R k) (x k) +
        ContinuousLinearMap.scalarAmplifyCLM H (B k) (x k)‖ ≤ L) :
    C ≤ L := by
  have hsq_bound : ∀ k : ℕ,
      ‖ContinuousLinearMap.blockCLM (R k) (x k)‖ ^ 2 +
        2 * (⟪ContinuousLinearMap.blockCLM (R k) (x k),
          ContinuousLinearMap.scalarAmplifyCLM H (B k) (x k)⟫_ℂ).re ≤ L ^ 2 := by
    intro k
    have hsq1 :
        ‖ContinuousLinearMap.blockCLM (R k) (x k)‖ ^ 2 +
          2 * (⟪ContinuousLinearMap.blockCLM (R k) (x k),
            ContinuousLinearMap.scalarAmplifyCLM H (B k) (x k)⟫_ℂ).re ≤
          ‖ContinuousLinearMap.blockCLM (R k) (x k) +
            ContinuousLinearMap.scalarAmplifyCLM H (B k) (x k)‖ ^ 2 := by
      have hna := norm_add_sq (𝕜 := ℂ) (ContinuousLinearMap.blockCLM (R k) (x k))
        (ContinuousLinearMap.scalarAmplifyCLM H (B k) (x k))
      have hre : RCLike.re ⟪ContinuousLinearMap.blockCLM (R k) (x k),
          ContinuousLinearMap.scalarAmplifyCLM H (B k) (x k)⟫_ℂ =
          (⟪ContinuousLinearMap.blockCLM (R k) (x k),
            ContinuousLinearMap.scalarAmplifyCLM H (B k) (x k)⟫_ℂ).re := rfl
      rw [hre] at hna
      linarith [hna, sq_nonneg ‖ContinuousLinearMap.scalarAmplifyCLM H (B k) (x k)‖]
    exact hsq1.trans ((sq_le_sq₀ (norm_nonneg _) hL_nonneg).mpr (hL_bound k))
  have hre0 : Filter.Tendsto
      (fun k ↦ (⟪ContinuousLinearMap.blockCLM (R k) (x k),
        ContinuousLinearMap.scalarAmplifyCLM H (B k) (x k)⟫_ℂ).re)
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Complex.zero_re] using
      (Complex.continuous_re.tendsto 0).comp h_orth
  have h_re_tend : Filter.Tendsto
      (fun k ↦ ‖ContinuousLinearMap.blockCLM (R k) (x k)‖ ^ 2 +
        2 * (⟪ContinuousLinearMap.blockCLM (R k) (x k),
          ContinuousLinearMap.scalarAmplifyCLM H (B k) (x k)⟫_ℂ).re)
      Filter.atTop (nhds (C ^ 2)) := by
    simpa only [mul_zero, add_zero] using (hRx_tend.pow 2).add (hre0.const_mul 2)
  have hC2_le : C ^ 2 ≤ L ^ 2 := le_of_tendsto h_re_tend (Filter.Eventually.of_forall hsq_bound)
  exact (sq_le_sq₀ hC_nonneg hL_nonneg).mp hC2_le

private lemma thm_main_OA_of_isClosed {K : Type u} {H : Type v}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Subalgebra ℂ (K →L[ℂ] K)) (hA : IsClosed (A : Set (K →L[ℂ] K)))
    (θ : A →ₐ[ℂ] (H →L[ℂ] H)) (hθ : Continuous θ)
    (n : ℕ) (β : A →L[ℂ] ℂ) :
    ‖ampliation n (ContinuousLinearMap.mk θ.toLinearMap hθ)‖ ≤
      max 1 ‖ampliation n (twistedLinearShift (ContinuousLinearMap.mk θ.toLinearMap hθ) β)‖ := by
  let θCLM := ContinuousLinearMap.mk θ.toLinearMap hθ
  set C : ℝ := ‖ampliation n θCLM‖
  by_cases hC1 : C ≤ 1
  · exact hC1.trans (le_max_left _ _)
  have hC_gt : 1 < C := lt_of_not_ge hC1
  have hC_pos : 0 < C := zero_lt_one.trans hC_gt
  let t : ℕ → ℝ := fun k ↦ max 1 (C - 1 / ((k : ℝ) + 1))
  have ht_ge1 : ∀ k, 1 ≤ t k := fun k ↦ le_max_left _ _
  have ht_ltC : ∀ k, t k < C := fun k ↦ by
    refine max_lt hC_gt ?_
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hy_exists : ∀ k : ℕ, ∃ y : OpMatrix ℂ n n A,
      ‖y‖ = 1 ∧ t k < ‖ampliation n θCLM y‖ := fun k ↦
    exists_unit_op_gt_of_lt_opNorm (ampliation n θCLM) (zero_le_one.trans (ht_ge1 k)) (ht_ltC k)
  choose y hy_norm hy_gt using hy_exists
  let a : ℕ → Matrix (Fin n) (Fin n) A := fun k ↦ (y k).toMatrix
  let R : ℕ → Matrix (Fin n) (Fin n) (H →L[ℂ] H) := fun k ↦ (a k).map θ
  have ha_norm : ∀ k, ‖ContinuousLinearMap.blockCLM ((a k).map A.val)‖ = 1 := fun k ↦ by
    rw [← matrixNorm_subalgebra_eq_opNorm_blockCLM A n n (a k)]
    exact hy_norm k
  have hR_norm_eq : ∀ k, ‖ContinuousLinearMap.blockCLM (R k)‖ = ‖ampliation n θCLM (y k)‖ :=
    fun k ↦ by
      change ‖ContinuousLinearMap.blockCLM ((a k).map θ)‖ =
        OperatorSpace.matrixNorm ℂ n n ((a k).map θCLM)
      rw [ContinuousLinearMap.matrixNorm_apply]
      rfl
  have hR_gt : ∀ k, t k < ‖ContinuousLinearMap.blockCLM (R k)‖ := fun k ↦ by
    rw [hR_norm_eq k]; exact hy_gt k
  have hR_le : ∀ k, ‖ContinuousLinearMap.blockCLM (R k)‖ ≤ C := fun k ↦ by
    rw [hR_norm_eq k]
    calc ‖ampliation n θCLM (y k)‖
        ≤ ‖ampliation n θCLM‖ * ‖y k‖ := (ampliation n θCLM).le_opNorm (y k)
      _ = C := by rw [hy_norm k, mul_one]
  have hx_exists : ∀ k : ℕ, ∃ x : PiLp 2 (fun _ : Fin n ↦ H),
      ‖x‖ = 1 ∧ t k < ‖ContinuousLinearMap.blockCLM (R k) x‖ := fun k ↦
    exists_unit_op_gt_of_lt_opNorm (ContinuousLinearMap.blockCLM (R k))
      (zero_le_one.trans (ht_ge1 k)) (hR_gt k)
  choose x hx_norm hx_gt using hx_exists
  have ht_tend : Filter.Tendsto (fun k : ℕ ↦ C - 1 / ((k : ℝ) + 1)) Filter.atTop (nhds C) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := C)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hRx_tend : Filter.Tendsto (fun k ↦ ‖ContinuousLinearMap.blockCLM (R k) (x k)‖)
      Filter.atTop (nhds C) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht_tend tendsto_const_nhds
      (fun k ↦ ((le_max_right 1 _).trans (hx_gt k).le)) fun k ↦ ?_
    calc ‖ContinuousLinearMap.blockCLM (R k) (x k)‖
        ≤ ‖ContinuousLinearMap.blockCLM (R k)‖ * ‖x k‖ :=
          (ContinuousLinearMap.blockCLM (R k)).le_opNorm (x k)
      _ = ‖ContinuousLinearMap.blockCLM (R k)‖ := by rw [hx_norm k, mul_one]
      _ ≤ C := hR_le k
  have hMob : ∀ (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ),
      Matrix.l2OpNorm M * ‖ContinuousLinearMap.blockCLM (R k)‖ < 1 →
      ‖ContinuousLinearMap.potapovMobius
        (ContinuousLinearMap.scalarAmplifyCLM H M)
        (ContinuousLinearMap.blockCLM (R k))‖ ≤ C := fun k M hMR ↦
    thm_main_OA_mobius_bound A hA θ hθ hC_pos le_rfl (y k) (hy_norm k)
      ((ht_ge1 k).trans (hR_gt k).le) M hMR
  let B : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k ↦ (a k).map β
  have hB_bdd : ∃ M : ℝ, ∀ k, Matrix.l2OpNorm (B k) ≤ M :=
    ⟨(n : ℝ) * (n : ℝ) * ‖β‖, fun k ↦ l2OpNorm_map_subalgebra_le A β n (a k) (ha_norm k)⟩
  have h_orth := lem_extremal hC_pos hC_gt.ne' R hMob x hx_norm hRx_tend B hB_bdd
  let Φ := twistedLinearShift θCLM β
  let L : ℝ := ‖ampliation n Φ‖
  have hL_nonneg : 0 ≤ L := norm_nonneg (ampliation n Φ)
  have hL_bound : ∀ k : ℕ,
      ‖ContinuousLinearMap.blockCLM (R k) (x k) +
        ContinuousLinearMap.scalarAmplifyCLM H (B k) (x k)‖ ≤ L := by
    intro k
    have hshift_eq : ContinuousLinearMap.blockCLM ((a k).map Φ) =
        ContinuousLinearMap.blockCLM (R k) + ContinuousLinearMap.scalarAmplifyCLM H (B k) :=
      blockCLM_map_twistedLinearShift θCLM β (a k)
    have hΦ_norm : ‖ContinuousLinearMap.blockCLM ((a k).map Φ)‖ = ‖ampliation n Φ (y k)‖ := by
      change ‖ContinuousLinearMap.blockCLM ((a k).map Φ)‖ =
        OperatorSpace.matrixNorm ℂ n n ((a k).map Φ)
      rw [ContinuousLinearMap.matrixNorm_apply]
    have h_apply :
        ContinuousLinearMap.blockCLM (R k) (x k) +
          ContinuousLinearMap.scalarAmplifyCLM H (B k) (x k) =
          ContinuousLinearMap.blockCLM ((a k).map Φ) (x k) := by
      rw [hshift_eq, add_apply]
    rw [h_apply]
    calc ‖ContinuousLinearMap.blockCLM ((a k).map Φ) (x k)‖
        ≤ ‖ContinuousLinearMap.blockCLM ((a k).map Φ)‖ * ‖x k‖ :=
          (ContinuousLinearMap.blockCLM ((a k).map Φ)).le_opNorm (x k)
      _ = ‖ampliation n Φ (y k)‖ := by rw [hx_norm k, mul_one, hΦ_norm]
      _ ≤ L * ‖y k‖ := (ampliation n Φ).le_opNorm (y k)
      _ = L := by rw [hy_norm k, mul_one]
  exact (shifted_norm_ge_of_orthogonality hC_pos.le hL_nonneg R B x hRx_tend h_orth
    hL_bound).trans (le_max_right _ _)

/-- **Theorem 1.2 (`\label{thm:main_OA}`)**: Let `A ≤ B(K)` be a unital operator algebra and
`θ : A →ₐ[ℂ] B(H)` a continuous unital algebra homomorphism. Then for all `n ∈ ℕ` and all
`β ∈ A^*`, `‖θ^{(n)}‖ ≤ max 1 ‖(θ + β I)^{(n)}‖`. -/
theorem thm_main_OA {K : Type u} {H : Type v}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Subalgebra ℂ (K →L[ℂ] K)) (θ : A →ₐ[ℂ] (H →L[ℂ] H)) (hθ : Continuous θ)
    (n : ℕ) (β : A →L[ℂ] ℂ) :
    ‖ampliation n (ContinuousLinearMap.mk θ.toLinearMap hθ)‖ ≤
      max 1 ‖ampliation n (twistedLinearShift (ContinuousLinearMap.mk θ.toLinearMap hθ) β)‖ := by
  let Abar := A.topologicalClosure
  let θbar := θ.extendTopologicalClosure A hθ
  have hθbar : Continuous θbar := θ.continuous_extendTopologicalClosure A hθ
  let βbar := β.extendTopologicalClosure A
  let θCLM := ContinuousLinearMap.mk θ.toLinearMap hθ
  let θbarCLM := ContinuousLinearMap.mk θbar.toLinearMap hθbar
  have hnorm_θ : ‖ampliation n θCLM‖ = ‖ampliation n θbarCLM‖ := by
    change ‖θCLM.opAmplify n n‖ = ‖θbarCLM.opAmplify n n‖
    have hext : θbarCLM = θCLM.extendTopologicalClosure A :=
      AlgHom.toContinuousLinearMap_extendTopologicalClosure A θ hθ
    rw [hext, ContinuousLinearMap.norm_opAmplify_extendTopologicalClosure_eq]
  have hnorm_shift :
      ‖ampliation n (twistedLinearShift θCLM β)‖ =
        ‖ampliation n (twistedLinearShift θbarCLM βbar)‖ := by
    change ‖(twistedLinearShift θCLM β).opAmplify n n‖ =
      ‖(twistedLinearShift θbarCLM βbar).opAmplify n n‖
    rw [← extendTopologicalClosure_twistedLinearShift A θ hθ β,
      ContinuousLinearMap.norm_opAmplify_extendTopologicalClosure_eq]
  rw [hnorm_θ, hnorm_shift]
  exact thm_main_OA_of_isClosed Abar A.isClosed_topologicalClosure θbar hθbar n βbar

/-- **Completely bounded norm corollary (`\label{thm:main_OA}`, Abstract & Section 1)**:
`‖θ‖_cb ≤ max 1 ‖θ + β I‖_cb`. -/
theorem cor_main_OA_cb {K : Type u} {H : Type v}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Subalgebra ℂ (K →L[ℂ] K)) (θ : A →ₐ[ℂ] (H →L[ℂ] H)) (hθ : Continuous θ)
    (β : A →L[ℂ] ℂ) :
    cbNorm (ContinuousLinearMap.mk θ.toLinearMap hθ) ≤
      max 1 (cbNorm (twistedLinearShift (ContinuousLinearMap.mk θ.toLinearMap hθ) β)) := by
  let θCLM := ContinuousLinearMap.mk θ.toLinearMap hθ
  let ΦCLM := twistedLinearShift θCLM β
  rw [cbNorm_eq_iSup, cbNorm_eq_iSup]
  refine iSup_le fun n ↦ ?_
  have hn := thm_main_OA A θ hθ n β
  have hnn : (‖ampliation n θCLM‖₊ : ℝ≥0∞) ≤
      max 1 (‖ampliation n ΦCLM‖₊ : ℝ≥0∞) := by
    rcases le_max_iff.mp hn with h1 | hΦ
    · exact le_trans (by exact_mod_cast h1) (le_max_left _ _)
    · exact le_trans (by exact_mod_cast hΦ) (le_max_right _ _)
  exact hnn.trans (max_le (le_max_left _ _)
    ((le_iSup (fun m : ℕ ↦ (‖ampliation m ΦCLM‖₊ : ℝ≥0∞)) n).trans (le_max_right _ _)))

/-- **Case `n = 1` of Theorem 1.2 (`[COR23, Thm. 4.1]`)**:
`‖θ‖ ≤ max 1 ‖θ + β I‖`. -/
theorem thm_main_OA_one {K : Type u} {H : Type v}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Subalgebra ℂ (K →L[ℂ] K)) (θ : A →ₐ[ℂ] (H →L[ℂ] H)) (hθ : Continuous θ)
    (β : A →L[ℂ] ℂ) :
    ‖ContinuousLinearMap.mk θ.toLinearMap hθ‖ ≤
      max 1 ‖twistedLinearShift (ContinuousLinearMap.mk θ.toLinearMap hθ) β‖ := by
  have h1 := thm_main_OA A θ hθ 1 β
  rwa [ampliation_def, ampliation_def, ContinuousLinearMap.norm_opAmplify_one_one,
    ContinuousLinearMap.norm_opAmplify_one_one] at h1

example (n : ℕ) :
    ∃ (A : Subalgebra ℂ (ℂ →L[ℂ] ℂ)) (θ : A →ₐ[ℂ] (ℂ →L[ℂ] ℂ)) (hθ : Continuous θ)
      (β : A →L[ℂ] ℂ),
      β 1 = 1 ∧
      ‖ampliation n (ContinuousLinearMap.mk θ.toLinearMap hθ)‖ ≤
        max 1 ‖ampliation n
          (twistedLinearShift (ContinuousLinearMap.mk θ.toLinearMap hθ) β)‖ := by
  let A : Subalgebra ℂ (ℂ →L[ℂ] ℂ) := ⊤
  let θ : A →ₐ[ℂ] (ℂ →L[ℂ] ℂ) := A.val
  have hθ : Continuous θ := continuous_subtype_val
  let β : A →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun a ↦ a.1 (1 : ℂ)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun a ↦ by
        change ‖a.1 (1 : ℂ)‖ ≤ 1 * ‖a.1‖
        rw [one_mul]
        have h := a.1.le_opNorm (1 : ℂ)
        rw [norm_one, mul_one] at h
        exact h
  exact ⟨A, θ, hθ, β, rfl, thm_main_OA A θ hθ n β⟩

end MainTheorem

/-! ### 3. Scalar-Range Resolution of `[COR23]` Conjecture 1(ii) (Section 1) -/

section ScalarRangeCOR

private lemma norm_opAmplify_le_via_isom {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [OperatorSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [OperatorSpace ℂ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [OperatorSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [OperatorSpace ℂ F₂]
    (eE : E₁ ≃ₗ[ℂ] E₂)
    (heE : ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) E₁),
      OperatorSpace.matrixNorm ℂ m m (M.map eE) = OperatorSpace.matrixNorm ℂ m m M)
    (jF : F₁ →L[ℂ] F₂) (hjF : jF.IsCompleteLinearIsometry ℂ)
    (u₁ : E₁ →L[ℂ] F₁) (u₂ : E₂ →L[ℂ] F₂) (hu : ∀ a : E₁, jF (u₁ a) = u₂ (eE a))
    (m : ℕ) :
    ‖u₂.opAmplify m m‖ ≤ ‖u₁.opAmplify m m‖ := by
  rw [ContinuousLinearMap.norm_opAmplify_le_iff _ (norm_nonneg (u₁.opAmplify m m))]
  intro G
  let F : Matrix (Fin m) (Fin m) E₁ := G.map eE.symm
  have hFG : F.map eE = G := Matrix.ext fun i j ↦ eE.apply_symm_apply (G i j)
  have hmap1 : G.map u₂ = (F.map u₁).map jF := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, F]
    rw [hu (eE.symm (G i j)), eE.apply_symm_apply]
  have hcli := (ContinuousLinearMap.isCompleteLinearIsometry_iff _).mp hjF m m (F.map u₁)
  have hmat1 : OperatorSpace.matrixNorm ℂ m m G = OperatorSpace.matrixNorm ℂ m m F := by
    rw [← hFG, heE m F]
  calc OperatorSpace.matrixNorm ℂ m m (G.map u₂)
      = OperatorSpace.matrixNorm ℂ m m ((F.map u₁).map jF) := by rw [hmap1]
    _ = OperatorSpace.matrixNorm ℂ m m (F.map u₁) := hcli
    _ ≤ ‖u₁.opAmplify m m‖ * OperatorSpace.matrixNorm ℂ m m F :=
        u₁.matrixNorm_map_le_opAmplify m m F
    _ = ‖u₁.opAmplify m m‖ * OperatorSpace.matrixNorm ℂ m m G := by rw [hmat1]

private lemma norm_opAmplify_ge_via_isom {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [OperatorSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [OperatorSpace ℂ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [OperatorSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [OperatorSpace ℂ F₂]
    (eE : E₁ ≃ₗ[ℂ] E₂)
    (heE : ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) E₁),
      OperatorSpace.matrixNorm ℂ m m (M.map eE) = OperatorSpace.matrixNorm ℂ m m M)
    (jF : F₁ →L[ℂ] F₂) (hjF : jF.IsCompleteLinearIsometry ℂ)
    (u₁ : E₁ →L[ℂ] F₁) (u₂ : E₂ →L[ℂ] F₂) (hu : ∀ a : E₁, jF (u₁ a) = u₂ (eE a))
    (m : ℕ) :
    ‖u₁.opAmplify m m‖ ≤ ‖u₂.opAmplify m m‖ := by
  rw [ContinuousLinearMap.norm_opAmplify_le_iff _ (norm_nonneg (u₂.opAmplify m m))]
  intro F
  have hcli := (ContinuousLinearMap.isCompleteLinearIsometry_iff _).mp hjF m m (F.map u₁)
  have hmap1 : (F.map u₁).map jF = (F.map eE).map u₂ :=
    Matrix.ext fun i j ↦ by simp only [Matrix.map_apply, hu]
  calc OperatorSpace.matrixNorm ℂ m m (F.map u₁)
      = OperatorSpace.matrixNorm ℂ m m ((F.map u₁).map jF) := hcli.symm
    _ = OperatorSpace.matrixNorm ℂ m m ((F.map eE).map u₂) := by rw [hmap1]
    _ ≤ ‖u₂.opAmplify m m‖ * OperatorSpace.matrixNorm ℂ m m (F.map eE) :=
        u₂.matrixNorm_map_le_opAmplify m m (F.map eE)
    _ = ‖u₂.opAmplify m m‖ * OperatorSpace.matrixNorm ℂ m m F := by rw [heE m F]

private lemma cor_scalar_range_of_opAlg
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra)
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (πA : A →ₐ[ℂ] (K →L[ℂ] K)) (hπA_inj : Function.Injective πA)
    (hπA_mat : ∀ (m k : ℕ) (F : Matrix (Fin m) (Fin k) A),
      OperatorSpace.matrixNorm ℂ m k (F.map πA) =
        (A.uniformOperatorSpace hA).matrixNorm m k F)
    (α : A →SL[starRingEnd ℂ] A) (hα_range : ∀ f : A, ∃ c : ℂ, α f = c • (1 : A))
    (n : ℕ) (θ : A →ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ) (hθ : Continuous θ)
    (hΛ :
      let _ : OperatorSpace ℂ A := A.uniformOperatorSpace hA
      (ContinuousLinearMap.twistedAdjointSum α
        (ContinuousLinearMap.mk θ.toLinearMap hθ)).ecbNorm ≤ 2) :
    let _ : OperatorSpace ℂ A := A.uniformOperatorSpace hA
    IsCompletelyBounded (ContinuousLinearMap.mk θ.toLinearMap hθ) ∧
      cbNorm (ContinuousLinearMap.mk θ.toLinearMap hθ) ≤ 2 := by
  let _ : OperatorSpace ℂ A := A.uniformOperatorSpace hA
  let θCLM := ContinuousLinearMap.mk θ.toLinearMap hθ
  by_cases hA_sub : Subsingleton A
  · have hθ0 : θCLM = 0 := by ext f; rw [Subsingleton.elim f 0]; simp [θCLM]
    have hcb : cbNorm θCLM ≤ 2 := by rw [cbNorm_def, hθ0, ContinuousLinearMap.ecbNorm_zero]; simp
    exact ⟨(isCompletelyBounded_iff θCLM).mpr (hcb.trans_lt (by norm_num)), hcb⟩
  have hA_nt : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA_sub
  have h1_ne : (1 : A) ≠ 0 := one_ne_zero
  have hnorm1_pos : 0 < ‖(1 : A)‖ := norm_pos_iff.mpr h1_ne
  let cα : A → ℂ := fun f ↦ Classical.choose (hα_range f)
  have hcα_eq : ∀ f : A, α f = cα f • (1 : A) := fun f ↦ Classical.choose_spec (hα_range f)
  have hsmul_inj : ∀ {c₁ c₂ : ℂ}, c₁ • (1 : A) = c₂ • (1 : A) → c₁ = c₂ := fun {c₁ c₂} h ↦ by
    have hsub : (c₁ - c₂) • (1 : A) = 0 := by rw [sub_smul, h, sub_self]
    have hn := congrArg norm hsub
    rw [norm_smul, norm_zero, mul_eq_zero, norm_eq_zero, sub_eq_zero] at hn
    exact hn.resolve_right (norm_ne_zero_iff.mpr h1_ne)
  let β : A →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ star (cα f)
        map_add' := fun f g ↦ by
          have hadd : (cα (f + g)) • (1 : A) = (cα f + cα g) • (1 : A) := by
            rw [← hcα_eq (f + g), map_add, hcα_eq f, hcα_eq g, add_smul]
          rw [hsmul_inj hadd, star_add]
        map_smul' := fun z f ↦ by
          have hsm : (cα (z • f)) • (1 : A) = (starRingEnd ℂ z * cα f) • (1 : A) := by
            rw [← hcα_eq (z • f), map_smulₛₗ, hcα_eq f, smul_smul]
          rw [hsmul_inj hsm, star_mul, RingHom.id_apply, Complex.star_def,
            starRingEnd_self_apply, smul_eq_mul, mul_comm] }
      (‖α‖ / ‖(1 : A)‖) fun f ↦ by
        change ‖star (cα f)‖ ≤ (‖α‖ / ‖(1 : A)‖) * ‖f‖
        rw [norm_star]
        have hnorm_α : ‖α f‖ = ‖cα f‖ * ‖(1 : A)‖ := by rw [hcα_eq f, norm_smul]
        have hle := α.le_opNorm f
        rw [hnorm_α, mul_comm ‖cα f‖ _] at hle
        rw [div_mul_eq_mul_div, le_div_iff₀ hnorm1_pos, mul_comm _ ‖(1 : A)‖]
        exact hle
  let Aop : Subalgebra ℂ (K →L[ℂ] K) := πA.range
  let eA : A ≃ₐ[ℂ] Aop := AlgEquiv.ofInjective πA hπA_inj
  have heA_norm : ∀ f : A, ‖(eA f : K →L[ℂ] K)‖ = ‖f‖ := fun f ↦ by
    have h1 := hπA_mat 1 1 (Matrix.of fun _ _ ↦ f)
    have hmap : (Matrix.of fun _ _ : Fin 1 ↦ f).map πA = Matrix.of fun _ _ ↦ πA f := rfl
    rw [hmap, OperatorSpace.matrixNorm_one_one,
      (A.uniformOperatorSpace hA).matrixNorm_one_one] at h1
    exact h1
  have heAsymm_isom : Isometry (eA.symm : Aop → A) := by
    refine Isometry.of_dist_eq fun g₁ g₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have hdiff : ((g₁ - g₂ : Aop) : K →L[ℂ] K) = (eA (eA.symm (g₁ - g₂)) : K →L[ℂ] K) := by
      rw [eA.apply_symm_apply]
    have hnorm : ‖eA.symm (g₁ - g₂)‖ = ‖(eA (eA.symm (g₁ - g₂)) : K →L[ℂ] K)‖ :=
      (heA_norm (eA.symm (g₁ - g₂))).symm
    rw [hnorm, ← hdiff]
    rfl
  let H : Type := EuclideanSpace ℂ (Fin n)
  let πH := CStarMatrix.toEuclideanCLMHom n
  have hπH_cli := CStarMatrix.isCompleteLinearIsometry_toEuclideanCLMHom n
  let πHCLM := ContinuousLinearMap.mk πH.toLinearMap
    (CStarMatrix.isometry_toEuclideanCLMHom n).continuous
  let θop : Aop →ₐ[ℂ] (H →L[ℂ] H) := πH.toAlgHom.comp (θ.comp eA.symm.toAlgHom)
  have hθop : Continuous θop :=
    (CStarMatrix.isometry_toEuclideanCLMHom n).continuous.comp
      (hθ.comp heAsymm_isom.continuous)
  let θopCLM := ContinuousLinearMap.mk θop.toLinearMap hθop
  let βop : Aop →L[ℂ] ℂ :=
    { toFun := fun g ↦ β (eA.symm g)
      map_add' := fun g₁ g₂ ↦ by rw [map_add, β.map_add]
      map_smul' := fun c g ↦ by
        have hsm : eA.symm (c • g) = c • eA.symm g := map_smul eA.symm c g
        change β (eA.symm (c • g)) = c • β (eA.symm g)
        rw [hsm, β.map_smul]
      cont := β.continuous.comp heAsymm_isom.continuous }
  let Λ := ContinuousLinearMap.twistedAdjointSum α θCLM
  have heA_mat : ∀ (m : ℕ) (F : Matrix (Fin m) (Fin m) A),
      OperatorSpace.matrixNorm ℂ m m (F.map eA.toLinearEquiv) =
        OperatorSpace.matrixNorm ℂ m m F := fun m F ↦ by
    rw [Subalgebra.matrixNorm_apply Aop m m (F.map eA.toLinearEquiv)]
    have hmap2 :
        (F.map eA.toLinearEquiv).map ((↑) : Aop → (K →L[ℂ] K)) = F.map πA :=
      Matrix.ext fun _ _ ↦ rfl
    rw [hmap2]
    exact hπA_mat m m F
  have hθ_rel : ∀ f : A, πHCLM (θCLM f) = θopCLM (eA.toLinearEquiv f) := fun f ↦ by
    change πH (θ f) = θop (eA f)
    simp [θop, eA.symm_apply_apply]
  have hΛ_rel : ∀ f : A,
      πHCLM (Λ f) = (twistedLinearShift θopCLM βop) (eA.toLinearEquiv f) := fun f ↦ by
    change πH (θ f + star (θ (α f))) = θop (eA f) + βop (eA f) • (1 : H →L[ℂ] H)
    have h1 : θ (α f) = cα f • (1 : CStarMatrix (Fin n) (Fin n) ℂ) := by
      rw [hcα_eq f, map_smul, map_one]
    have h2 : star (θ (α f)) = star (cα f) • (1 : CStarMatrix (Fin n) (Fin n) ℂ) := by
      rw [h1, star_smul, star_one]
    have h3 : πH (star (θ (α f))) = βop (eA f) • (1 : H →L[ℂ] H) := by
      rw [h2, map_smul, map_one]
      have hβ_eq : βop (eA f) = star (cα f) := by
        change β (eA.symm (eA f)) = star (cα f)
        rw [eA.symm_apply_apply]
        rfl
      rw [hβ_eq]
    rw [map_add, h3]
    simp [θop, eA.symm_apply_apply]
  have hcb_eq : cbNorm θCLM = cbNorm θopCLM := by
    rw [cbNorm_eq_iSup, cbNorm_eq_iSup]
    refine iSup_congr fun m ↦ ?_
    have hle := norm_opAmplify_ge_via_isom eA.toLinearEquiv heA_mat πHCLM hπH_cli θCLM θopCLM
      hθ_rel m
    have hge := norm_opAmplify_le_via_isom eA.toLinearEquiv heA_mat πHCLM hπH_cli θCLM θopCLM
      hθ_rel m
    exact le_antisymm (by exact_mod_cast hle) (by exact_mod_cast hge)
  have hshift_le_Λ : cbNorm (twistedLinearShift θopCLM βop) ≤ 2 := by
    refine le_trans ?_ hΛ
    rw [cbNorm_eq_iSup, ContinuousLinearMap.ecbNorm_def]
    refine iSup_le fun m ↦ ?_
    have hle := norm_opAmplify_le_via_isom eA.toLinearEquiv heA_mat πHCLM hπH_cli Λ
      (twistedLinearShift θopCLM βop) hΛ_rel m
    exact (ENNReal.coe_le_coe.mpr hle).trans
      (le_iSup (fun k : ℕ ↦ (‖Λ.opAmplify k k‖₊ : ℝ≥0∞)) m)
  have hcb_le : cbNorm θCLM ≤ 2 := by
    rw [hcb_eq]
    exact (cor_main_OA_cb Aop θop hθop βop).trans (max_le one_le_two hshift_le_Λ)
  exact ⟨(isCompletelyBounded_iff θCLM).mpr (hcb_le.trans_lt (by norm_num)), hcb_le⟩

/-- **Resolution of `[COR23]` Conjecture 1(ii) in the scalar-range case** (Section 1,
`CORtoOA.tex` lines 83–86): if `A` is a uniform algebra on a compact Hausdorff space `X`,
`α : A →SL[starRingEnd ℂ] A` is a continuous conjugate-linear map whose range is contained in
`ℂ • (1 : A)` (even without assuming `α 1 = 1` or `‖α‖_cb ≤ 1`), `θ : A →ₐ[ℂ] M_n(ℂ)` is a
continuous unital homomorphism, and `Λ(f) = θ(f) + θ(α(f))^*` satisfies `‖Λ‖_cb ≤ 2`, then
`θ` is completely bounded and `‖θ‖_cb ≤ 2`. -/
theorem cor_conjecture_one_ii_scalar_range
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra)
    (α : A →SL[starRingEnd ℂ] A) (hα_range : ∀ f : A, ∃ c : ℂ, α f = c • (1 : A))
    (n : ℕ) (θ : A →ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ) (hθ : Continuous θ)
    (hΛ :
      let _ : OperatorSpace ℂ A := A.uniformOperatorSpace hA
      (ContinuousLinearMap.twistedAdjointSum α
        (ContinuousLinearMap.mk θ.toLinearMap hθ)).ecbNorm ≤ 2) :
    let _ : OperatorSpace ℂ A := A.uniformOperatorSpace hA
    IsCompletelyBounded (ContinuousLinearMap.mk θ.toLinearMap hθ) ∧
      cbNorm (ContinuousLinearMap.mk θ.toLinearMap hθ) ≤ 2 := by
  let K : Type u := lp (fun _ : X ↦ ℂ) 2
  let πA : A →ₐ[ℂ] (K →L[ℂ] K) :=
    (CStarAlgebra.diagMulContinuousMap (X := X)).toAlgHom.comp A.toContinuousMap
  have hπA_inj : Function.Injective πA :=
    CStarAlgebra.injective_diagMulContinuousMap.comp A.toContinuousMap_injective
  have hπA_mat : ∀ (m k : ℕ) (F : Matrix (Fin m) (Fin k) A),
      OperatorSpace.matrixNorm ℂ m k (F.map πA) =
        (A.uniformOperatorSpace hA).matrixNorm m k F := by
    intro m k F
    rw [A.matrixNorm_uniformOperatorSpace_apply hA]
    have hmap : F.map πA =
        (F.map A.toContinuousMap).map
          (CStarAlgebra.diagMulContinuousMap (X := X)).toNonUnitalStarAlgHom := by
      refine Matrix.ext fun i j ↦ rfl
    rw [hmap]
    exact CStarAlgebra.matrixNorm_map_representation
      (CStarAlgebra.diagMulContinuousMap (X := X)).toNonUnitalStarAlgHom
      CStarAlgebra.injective_diagMulContinuousMap m k (F.map A.toContinuousMap)
  exact cor_scalar_range_of_opAlg A hA πA hπA_inj hπA_mat α hα_range n θ hθ hΛ

end ScalarRangeCOR

end Papers.arxiv_2606_02922
