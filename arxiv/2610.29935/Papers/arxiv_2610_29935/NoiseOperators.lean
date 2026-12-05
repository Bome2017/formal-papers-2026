module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damiano Greco, Tadahiro Oh, Philippe Sosoe,
   Yuzhao Wang, "Normal form approach to unconditional well-posedness of the periodic stochastic
   Korteweg-de Vries equation with an additive noise", arXiv:2610.29935,
   https://arxiv.org/abs/2610.29935. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29935.NormalFormContinuity

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Bundled Hilbert–Schmidt Noise-Integrand Operators, Continuity, and Progressivity

This module bundles the multiplicative stochastic normal-form integrands $\Gamma^{(2)}$,
$\Gamma^{(2)}_N$, $\Gamma^{(3), 1}$, and $\Gamma^{(3), 2}$ as Hilbert–Schmidt operators
`RealHSpace 0 →L[ℝ] RealHSpaceZero s`, establishes their Hilbert–Schmidt and operator-norm bounds
(eqs. (4.37) `\label{SS4}` and (4.44) `\label{SS9}`), high-frequency tail estimate supporting
eq. (5.6), polarization and difference estimates, `4 * L ≤ N` Galerkin agreement,
operator-norm time continuity, joint continuity, and strong progressive measurability.

## Main declarations

* `Papers.arxiv_2610_29935.opGamma2`, `Papers.arxiv_2610_29935.opGamma2Trunc`,
  `Papers.arxiv_2610_29935.opGamma31`, `Papers.arxiv_2610_29935.opGamma32`.
* `Papers.arxiv_2610_29935.hilbertSchmidtNorm_opGamma2_le`,
  `Papers.arxiv_2610_29935.hilbertSchmidtNorm_opGamma2_sub_trunc_le`,
  `Papers.arxiv_2610_29935.hilbertSchmidtNorm_opGamma31_le`,
  `Papers.arxiv_2610_29935.hilbertSchmidtNorm_opGamma32_le`.
* `Papers.arxiv_2610_29935.opGamma2_some_eq_none_of_supp`,
  `Papers.arxiv_2610_29935.opGamma31_some_eq_none_of_supp`,
  `Papers.arxiv_2610_29935.opGamma32_some_eq_none_of_supp`.
* `Papers.arxiv_2610_29935.isStronglyProgressiveOn_opGamma2`,
  `Papers.arxiv_2610_29935.isStronglyProgressiveOn_opGamma2Trunc`,
  `Papers.arxiv_2610_29935.isStronglyProgressiveOn_opGamma31_diag`,
  `Papers.arxiv_2610_29935.isStronglyProgressiveOn_opGamma32_diag`.

## Source correspondence

* Section 3, Section 4.2, and Section 5.1 of
  `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2610_29935

/-! ### Section 1: Bundled Hilbert–Schmidt Noise-Integrand Operators -/

section BundledNoiseOperators

theorem summable_coeff_realHSpace {s : ℝ} (g : RealHSpace s) :
    Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖g.coeff n‖ ^ 2) :=
  (RealHSpace.hasSum_norm_sq g).summable

/-- Vector-valued action $g \mapsto \Gamma^{(2)}(t)(u, g) \in H^s_0(\mathbb{T})$. -/
def opGamma2Apply {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u : RealHSpaceZero s) (g : RealHSpace s) : RealHSpaceZero s :=
  if h : 0 ≤ s ∧ 0 ≤ K then
    mkRealHSpaceZeroOfCoeff s (opGamma2Coeff K M t u.coeff g.coeff)
      (opGamma2Coeff_l2s_bound h.1 K M t (summable_coeff_realHSpaceZero u)
        (summable_coeff_realHSpace g)).2.1
      (opGamma2Coeff_neg K M t u.coeff_neg g.coeff_neg)
      (opGamma2Coeff_zero_mode h.2 M t u.coeff g.coeff)
  else 0

@[simp] theorem coeff_opGamma2Apply {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K)
    (M : Option ℕ) (t : ℝ) (u : RealHSpaceZero s) (g : RealHSpace s) (n : ℤ) :
    (opGamma2Apply K M t u g).coeff n = opGamma2Coeff K M t u.coeff g.coeff n := by
  unfold opGamma2Apply
  simp only [hs, hK, and_self, ↓reduceDIte, coeff_mkRealHSpaceZeroOfCoeff]

theorem norm_opGamma2Apply_le {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u : RealHSpaceZero s) (g : RealHSpace s) :
    ‖opGamma2Apply K M t u g‖ ≤ constGamma2 * ‖u‖ * ‖g‖ := by
  by_cases h : 0 ≤ s ∧ 0 ≤ K
  · have hb := (opGamma2Coeff_l2s_bound h.1 K M t (summable_coeff_realHSpaceZero u)
      (summable_coeff_realHSpace g)).2.2
    have heq : ‖opGamma2Apply K M t u g‖ = l2sNorm s (opGamma2Coeff K M t u.coeff g.coeff) := by
      unfold opGamma2Apply
      simp only [h.1, h.2, and_self, ↓reduceDIte, norm_mkRealHSpaceZeroOfCoeff_eq_l2sNorm]
    simpa [heq, l2sNorm_coeff_realHSpaceZero, l2sNorm_coeff_realHSpace] using hb
  · have hz : opGamma2Apply K M t u g = 0 := by unfold opGamma2Apply; simp [h]
    rw [hz, norm_zero]
    exact mul_nonneg (mul_nonneg constGamma2_pos.le (norm_nonneg u)) (norm_nonneg g)

/-- Continuous linear map $g \mapsto \Gamma^{(2)}(t)(u, g)$ from `RealHSpace s` to
`RealHSpaceZero s`. -/
def opGamma2Left {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u : RealHSpaceZero s) : RealHSpace s →L[ℝ] RealHSpaceZero s :=
  LinearMap.mkContinuous
    { toFun := opGamma2Apply K M t u
      map_add' := fun g₁ g₂ ↦ by
        by_cases h : 0 ≤ s ∧ 0 ≤ K
        · refine ext_realHSpaceZero fun n ↦ ?_
          rw [RealHSpaceZero.coeff_add, coeff_opGamma2Apply h.1 h.2,
            coeff_opGamma2Apply h.1 h.2, coeff_opGamma2Apply h.1 h.2]
          have hs1 := (opGamma2Coeff_l2s_bound h.1 K M t (summable_coeff_realHSpaceZero u)
            (summable_coeff_realHSpace g₁)).1 n
          have hs2 := (opGamma2Coeff_l2s_bound h.1 K M t (summable_coeff_realHSpaceZero u)
            (summable_coeff_realHSpace g₂)).1 n
          rw [opGamma2Coeff_def, opGamma2Coeff_def, opGamma2Coeff_def, ← mul_add,
            ← hs1.tsum_add hs2]
          congr 1; refine tsum_congr fun n₁ ↦ ?_
          simp only [RealHSpace.coeff_add]
          split_ifs <;> ring
        · unfold opGamma2Apply; simp [h]
      map_smul' := fun r g ↦ by
        by_cases h : 0 ≤ s ∧ 0 ≤ K
        · refine ext_realHSpaceZero fun n ↦ ?_
          rw [RealHSpaceZero.coeff_smul, coeff_opGamma2Apply h.1 h.2,
            coeff_opGamma2Apply h.1 h.2, opGamma2Coeff_def, opGamma2Coeff_def]
          simp only [RingHom.id_apply]
          rw [← mul_left_comm (-(2 / 3 : ℂ)) (r : ℂ)]
          congr 1
          refine (tsum_congr fun n₁ ↦ ?_).trans tsum_mul_left
          simp only [RealHSpace.coeff_smul]
          split_ifs <;> ring
        · unfold opGamma2Apply; simp [h] }
    (constGamma2 * ‖u‖)
    (norm_opGamma2Apply_le K M t u)

theorem norm_opGamma2Left_le {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ) (u : RealHSpaceZero s) :
    ‖opGamma2Left K M t u‖ ≤ constGamma2 * ‖u‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg constGamma2_pos.le (norm_nonneg u)) _

/-- Bundled Hilbert–Schmidt integrand $\Gamma^{(2)}(t, u, \Phi) = \Gamma^{(2)}(t, u, \cdot) \circ
\Phi$ (eq. (4.35) `\label{SS2}`). -/
def opGamma2 {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u : RealHSpaceZero s) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) :
    RealHSpace 0 →L[ℝ] RealHSpaceZero s :=
  (opGamma2Left K M t u).comp Φ

@[simp] theorem coeff_opGamma2 {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (u : RealHSpaceZero s) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (f : RealHSpace 0) (n : ℤ) :
    (opGamma2 K M t u Φ f).coeff n = opGamma2Coeff K M t u.coeff (Φ f).coeff n :=
  coeff_opGamma2Apply hs hK M t u (Φ f) n

theorem isHilbertSchmidt_opGamma2 {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u : RealHSpaceZero s) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    (opGamma2 K M t u Φ).IsHilbertSchmidt :=
  hΦ.comp_left (opGamma2Left K M t u)

/-- Eq. (4.37): $\|\Gamma^{(2)}(t, u, \Phi)\|_{\mathrm{HS}(L^2; H^s_0)} \le
C_{\Gamma, 2} \|\Phi\|_{\mathrm{HS}(L^2; H^s)} \|u\|_{H^s}$. -/
theorem hilbertSchmidtNorm_opGamma2_le {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u : RealHSpaceZero s) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    (opGamma2 K M t u Φ).hilbertSchmidtNorm ≤ constGamma2 * Φ.hilbertSchmidtNorm * ‖u‖ := by
  have h1 := hilbertSchmidtNorm_comp_left_le hΦ (opGamma2Left K M t u)
  have h2 := mul_le_mul_of_nonneg_right (norm_opGamma2Left_le K M t u)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
  exact h1.trans (h2.trans_eq (by ring))

/-- High-frequency truncated action $g \mapsto \Gamma^{(2)}_N(t)(u, g) \in L^2_0(\mathbb{T})$. -/
def opGamma2TruncApply (N : ℕ) (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u : RealHSpaceZero 0) (g : RealHSpace 0) : RealHSpaceZero 0 :=
  if hK : 0 ≤ K then
    mkRealHSpaceZeroOfCoeff 0 (opGamma2TruncCoeff N K M t u.coeff g.coeff)
      (by
        refine summable_of_ne_finset_zero (s := Finset.Icc (-(2 * N : ℤ)) (2 * N : ℤ))
          fun n hn ↦ ?_
        have hnot : ¬ |n| ≤ (2 * N : ℤ) := not_mem_box1 hn
        have hz : opGamma2TruncCoeff N K M t u.coeff g.coeff n = 0 := by
          rw [opGamma2TruncCoeff_def]
          refine mul_tsum_eq_zero_of_forall_zero _ fun n₁ ↦ ?_
          rcases not_le_conv2_of_gt N le_rfl hnot n₁ with h1 | h2
          · simp [h1]
          · simp [h2]
        simp [hz])
      (opGamma2TruncCoeff_neg N K M t u.coeff_neg g.coeff_neg)
      (opGamma2TruncCoeff_zero_mode hK N M t u.coeff g.coeff)
  else 0

@[simp] theorem coeff_opGamma2TruncApply (N : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (M : Option ℕ) (t : ℝ) (u : RealHSpaceZero 0) (g : RealHSpace 0) (n : ℤ) :
    (opGamma2TruncApply N K M t u g).coeff n =
      opGamma2TruncCoeff N K M t u.coeff g.coeff n := by
  unfold opGamma2TruncApply
  simp only [hK, ↓reduceDIte, coeff_mkRealHSpaceZeroOfCoeff]

theorem norm_opGamma2Apply_sub_trunc_le (N : ℕ) (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u : RealHSpaceZero 0) (g : RealHSpace 0) :
    ‖opGamma2Apply K M t u g - opGamma2TruncApply N K M t u g‖ ≤
      constGamma2Tail * ((N : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * ‖u‖ * ‖g‖ := by
  by_cases hK : 0 ≤ K
  · rw [norm_sub_eq_l2sNorm]
    have heq : (fun n : ℤ ↦ (opGamma2Apply K M t u g).coeff n -
        (opGamma2TruncApply N K M t u g).coeff n) =
        fun n : ℤ ↦ opGamma2Coeff K M t u.coeff g.coeff n -
          opGamma2TruncCoeff N K M t u.coeff g.coeff n := by
      funext n
      rw [coeff_opGamma2Apply le_rfl hK, coeff_opGamma2TruncApply N hK]
    rw [heq]
    simpa [l2sNorm_coeff_realHSpaceZero, l2sNorm_coeff_realHSpace] using
      (opGamma2Coeff_tail_l2_bound N K M t (summable_coeff_realHSpaceZero u)
        (summable_coeff_realHSpace g)).2
  · have h1 : opGamma2Apply K M t u g = 0 := by unfold opGamma2Apply; simp [hK]
    have h2 : opGamma2TruncApply N K M t u g = 0 := by unfold opGamma2TruncApply; simp [hK]
    rw [h1, h2, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg constGamma2Tail_pos.le
      (Real.rpow_nonneg (by positivity) _)) (norm_nonneg u)) (norm_nonneg g)

theorem norm_opGamma2TruncApply_le (N : ℕ) (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u : RealHSpaceZero 0) (g : RealHSpace 0) :
    ‖opGamma2TruncApply N K M t u g‖ ≤ (constGamma2 + constGamma2Tail) * ‖u‖ * ‖g‖ := by
  have h1 := norm_opGamma2Apply_le K M t u g
  have h2 := norm_opGamma2Apply_sub_trunc_le N K M t u g
  have hpow : ((N : ℝ) + 1) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
    have hge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    rw [show -(1 / 4 : ℝ) = -((1 / 4 : ℝ)) by ring, Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hge1 (by positivity))
  have h2' : ‖opGamma2Apply K M t u g - opGamma2TruncApply N K M t u g‖ ≤
      constGamma2Tail * ‖u‖ * ‖g‖ := by
    refine h2.trans ?_
    calc constGamma2Tail * ((N : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * ‖u‖ * ‖g‖
        ≤ constGamma2Tail * 1 * ‖u‖ * ‖g‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow constGamma2Tail_pos.le) (norm_nonneg u))
            (norm_nonneg g)
      _ = constGamma2Tail * ‖u‖ * ‖g‖ := by ring
  have htri : ‖opGamma2TruncApply N K M t u g‖ ≤
      ‖opGamma2Apply K M t u g‖ +
        ‖opGamma2Apply K M t u g - opGamma2TruncApply N K M t u g‖ := by
    simpa [sub_sub_cancel] using
      norm_sub_le (opGamma2Apply K M t u g)
        (opGamma2Apply K M t u g - opGamma2TruncApply N K M t u g)
  linarith [show constGamma2 * ‖u‖ * ‖g‖ + constGamma2Tail * ‖u‖ * ‖g‖ =
    (constGamma2 + constGamma2Tail) * ‖u‖ * ‖g‖ by ring]

/-- Continuous linear map $g \mapsto \Gamma^{(2)}_N(t)(u, g)$ on $L^2(\mathbb{T}) \to
L^2_0(\mathbb{T})$. -/
def opGamma2TruncLeft (N : ℕ) (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u : RealHSpaceZero 0) : RealHSpace 0 →L[ℝ] RealHSpaceZero 0 :=
  LinearMap.mkContinuous
    { toFun := opGamma2TruncApply N K M t u
      map_add' := fun g₁ g₂ ↦ by
        by_cases hK : 0 ≤ K
        · refine ext_realHSpaceZero fun n ↦ ?_
          rw [RealHSpaceZero.coeff_add, coeff_opGamma2TruncApply N hK,
            coeff_opGamma2TruncApply N hK, coeff_opGamma2TruncApply N hK]
          have hfin (g : RealHSpace 0) : Summable (fun n₁ : ℤ ↦
              if memA1c K M n n₁ (n - n₁) ∧ |n₁| ≤ (N : ℤ) ∧ |n - n₁| ≤ (N : ℤ) then
                oscPhase t (modulation n n₁ (n - n₁) - (n - n₁) ^ 3) /
                  ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * u.coeff n₁ * g.coeff (n - n₁) else 0) :=
            summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun n₁ hn₁ ↦ by
              simp [not_mem_box1 hn₁]
          rw [opGamma2TruncCoeff_def, opGamma2TruncCoeff_def, opGamma2TruncCoeff_def, ← mul_add,
            ← (hfin g₁).tsum_add (hfin g₂)]
          congr 1; refine tsum_congr fun n₁ ↦ ?_
          simp only [RealHSpace.coeff_add]
          split_ifs <;> ring
        · unfold opGamma2TruncApply; simp [hK]
      map_smul' := fun r g ↦ by
        by_cases hK : 0 ≤ K
        · refine ext_realHSpaceZero fun n ↦ ?_
          rw [RealHSpaceZero.coeff_smul, coeff_opGamma2TruncApply N hK,
            coeff_opGamma2TruncApply N hK, opGamma2TruncCoeff_def, opGamma2TruncCoeff_def]
          simp only [RingHom.id_apply]
          rw [← mul_left_comm (-(2 / 3 : ℂ)) (r : ℂ)]
          congr 1
          refine (tsum_congr fun n₁ ↦ ?_).trans tsum_mul_left
          simp only [RealHSpace.coeff_smul]
          split_ifs <;> ring
        · unfold opGamma2TruncApply; simp [hK] }
    ((constGamma2 + constGamma2Tail) * ‖u‖)
    (norm_opGamma2TruncApply_le N K M t u)

theorem norm_opGamma2TruncLeft_le (N : ℕ) (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u : RealHSpaceZero 0) :
    ‖opGamma2TruncLeft N K M t u‖ ≤ (constGamma2 + constGamma2Tail) * ‖u‖ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (add_nonneg constGamma2_pos.le constGamma2Tail_pos.le) (norm_nonneg u)) _

theorem norm_opGamma2Left_sub_trunc_le (N : ℕ) (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u : RealHSpaceZero 0) :
    ‖opGamma2Left K M t u - opGamma2TruncLeft N K M t u‖ ≤
      constGamma2Tail * ((N : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * ‖u‖ :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg constGamma2Tail_pos.le (Real.rpow_nonneg (by positivity) _))
      (norm_nonneg u))
    (fun g ↦ norm_opGamma2Apply_sub_trunc_le N K M t u g)

/-- Bundled truncated Hilbert–Schmidt integrand $\Gamma^{(2)}_N(t, u, \Phi)$ (eq. (5.6)). -/
def opGamma2Trunc (N : ℕ) (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u : RealHSpaceZero 0) (Φ : RealHSpace 0 →L[ℝ] RealHSpace 0) :
    RealHSpace 0 →L[ℝ] RealHSpaceZero 0 :=
  (opGamma2TruncLeft N K M t u).comp Φ

@[simp] theorem coeff_opGamma2Trunc (N : ℕ) {K : ℝ} (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (u : RealHSpaceZero 0) (Φ : RealHSpace 0 →L[ℝ] RealHSpace 0) (f : RealHSpace 0) (n : ℤ) :
    (opGamma2Trunc N K M t u Φ f).coeff n =
      opGamma2TruncCoeff N K M t u.coeff (Φ f).coeff n :=
  coeff_opGamma2TruncApply N hK M t u (Φ f) n

theorem isHilbertSchmidt_opGamma2Trunc (N : ℕ) (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u : RealHSpaceZero 0) {Φ : RealHSpace 0 →L[ℝ] RealHSpace 0} (hΦ : Φ.IsHilbertSchmidt) :
    (opGamma2Trunc N K M t u Φ).IsHilbertSchmidt :=
  hΦ.comp_left (opGamma2TruncLeft N K M t u)

/-- High-frequency HS-norm tail bound supporting eq. (5.6):
$\|\Gamma^{(2)}(t, u, \Phi) - \Gamma^{(2)}_N(t, u, \Phi)\|_{\mathrm{HS}(L^2; L^2_0)} \le
C_{\Gamma, 2, \mathrm{tail}} (N + 1)^{-1/4} \|\Phi\|_{\mathrm{HS}} \|u\|_{L^2}$. -/
theorem hilbertSchmidtNorm_opGamma2_sub_trunc_le (N : ℕ) (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u : RealHSpaceZero 0) {Φ : RealHSpace 0 →L[ℝ] RealHSpace 0} (hΦ : Φ.IsHilbertSchmidt) :
    (opGamma2 K M t u Φ - opGamma2Trunc N K M t u Φ).hilbertSchmidtNorm ≤
      constGamma2Tail * ((N : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * Φ.hilbertSchmidtNorm * ‖u‖ := by
  have heq : opGamma2 K M t u Φ - opGamma2Trunc N K M t u Φ =
      (opGamma2Left K M t u - opGamma2TruncLeft N K M t u).comp Φ :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [heq]
  have h1 := hilbertSchmidtNorm_comp_left_le hΦ
    (opGamma2Left K M t u - opGamma2TruncLeft N K M t u)
  have h2 := mul_le_mul_of_nonneg_right (norm_opGamma2Left_sub_trunc_le N K M t u)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
  exact h1.trans (h2.trans_eq (by ring))

/-- Bilinear vector-valued action $g \mapsto \Gamma^{(3), 1}(t)(u, v, g) \in H^s_0(\mathbb{T})$. -/
def opGamma31Apply {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) (g : RealHSpace s) : RealHSpaceZero s :=
  if h : 0 ≤ s ∧ 0 ≤ K then
    mkRealHSpaceZeroOfCoeff s (opGamma31Coeff K M t u.coeff v.coeff g.coeff)
      (opGamma31Coeff_l2s_bound h.1 h.2 M t (summable_coeff_realHSpaceZero u)
        (summable_coeff_realHSpaceZero v) (summable_coeff_realHSpace g)).2.1
      (opGamma31Coeff_neg K M t u.coeff_neg v.coeff_neg g.coeff_neg)
      (opGamma31Coeff_zero_mode h.2 M t u.coeff v.coeff g.coeff)
  else 0

@[simp] theorem coeff_opGamma31Apply {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K)
    (M : Option ℕ) (t : ℝ) (u v : RealHSpaceZero s) (g : RealHSpace s) (n : ℤ) :
    (opGamma31Apply K M t u v g).coeff n = opGamma31Coeff K M t u.coeff v.coeff g.coeff n := by
  unfold opGamma31Apply
  simp only [hs, hK, and_self, ↓reduceDIte, coeff_mkRealHSpaceZeroOfCoeff]

theorem norm_opGamma31Apply_le {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) (g : RealHSpace s) :
    ‖opGamma31Apply K M t u v g‖ ≤ constGamma31 * ‖u‖ * ‖v‖ * ‖g‖ := by
  by_cases h : 0 ≤ s ∧ 0 ≤ K
  · have hb := (opGamma31Coeff_l2s_bound h.1 h.2 M t (summable_coeff_realHSpaceZero u)
      (summable_coeff_realHSpaceZero v) (summable_coeff_realHSpace g)).2.2
    have heq : ‖opGamma31Apply K M t u v g‖ =
        l2sNorm s (opGamma31Coeff K M t u.coeff v.coeff g.coeff) := by
      unfold opGamma31Apply
      simp only [h.1, h.2, and_self, ↓reduceDIte, norm_mkRealHSpaceZeroOfCoeff_eq_l2sNorm]
    simpa [heq, l2sNorm_coeff_realHSpaceZero, l2sNorm_coeff_realHSpace] using hb
  · have hz : opGamma31Apply K M t u v g = 0 := by unfold opGamma31Apply; simp [h]
    rw [hz, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg constGamma31_pos.le (norm_nonneg u))
      (norm_nonneg v)) (norm_nonneg g)

/-- Continuous linear map $g \mapsto \Gamma^{(3), 1}(t)(u, v, g)$ on `RealHSpace s →L[ℝ]
RealHSpaceZero s`. -/
def opGamma31Left {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) : RealHSpace s →L[ℝ] RealHSpaceZero s :=
  LinearMap.mkContinuous
    { toFun := opGamma31Apply K M t u v
      map_add' := fun g₁ g₂ ↦ by
        by_cases h : 0 ≤ s ∧ 0 ≤ K
        · refine ext_realHSpaceZero fun n ↦ ?_
          rw [RealHSpaceZero.coeff_add, coeff_opGamma31Apply h.1 h.2,
            coeff_opGamma31Apply h.1 h.2, coeff_opGamma31Apply h.1 h.2]
          have hs1 := (opGamma31Coeff_l2s_bound h.1 h.2 M t (summable_coeff_realHSpaceZero u)
            (summable_coeff_realHSpaceZero v) (summable_coeff_realHSpace g₁)).1 n
          have hs2 := (opGamma31Coeff_l2s_bound h.1 h.2 M t (summable_coeff_realHSpaceZero u)
            (summable_coeff_realHSpaceZero v) (summable_coeff_realHSpace g₂)).1 n
          rw [opGamma31Coeff_def, opGamma31Coeff_def, opGamma31Coeff_def, ← mul_add,
            ← hs1.tsum_add hs2]
          congr 1; refine tsum_congr fun p ↦ ?_
          simp only [RealHSpace.coeff_add]
          split_ifs <;> ring
        · unfold opGamma31Apply; simp [h]
      map_smul' := fun r g ↦ by
        by_cases h : 0 ≤ s ∧ 0 ≤ K
        · refine ext_realHSpaceZero fun n ↦ ?_
          rw [RealHSpaceZero.coeff_smul, coeff_opGamma31Apply h.1 h.2,
            coeff_opGamma31Apply h.1 h.2, opGamma31Coeff_def, opGamma31Coeff_def]
          simp only [RingHom.id_apply]
          rw [← mul_left_comm (4 / 9 : ℂ) (r : ℂ)]
          congr 1
          refine (tsum_congr fun p ↦ ?_).trans tsum_mul_left
          simp only [RealHSpace.coeff_smul]
          split_ifs <;> ring
        · unfold opGamma31Apply; simp [h] }
    (constGamma31 * ‖u‖ * ‖v‖)
    (norm_opGamma31Apply_le K M t u v)

theorem norm_opGamma31Left_le {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) :
    ‖opGamma31Left K M t u v‖ ≤ constGamma31 * ‖u‖ * ‖v‖ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (mul_nonneg constGamma31_pos.le (norm_nonneg u)) (norm_nonneg v)) _

/-- Bundled Hilbert–Schmidt integrand $\Gamma^{(3), 1}(t, u, v, \Phi)$ (eq. (4.42) `\label{SS7}`).
The diagonal evaluation `opGamma31 K M t u u Φ` gives $\widetilde{\Gamma}(u, \Phi)(t)$. -/
def opGamma31 {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) :
    RealHSpace 0 →L[ℝ] RealHSpaceZero s :=
  (opGamma31Left K M t u v).comp Φ

@[simp] theorem coeff_opGamma31 {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (f : RealHSpace 0) (n : ℤ) :
    (opGamma31 K M t u v Φ f).coeff n = opGamma31Coeff K M t u.coeff v.coeff (Φ f).coeff n :=
  coeff_opGamma31Apply hs hK M t u v (Φ f) n

theorem isHilbertSchmidt_opGamma31 {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    (opGamma31 K M t u v Φ).IsHilbertSchmidt :=
  hΦ.comp_left (opGamma31Left K M t u v)

/-- Eq. (4.44) for $\Gamma^{(3), 1}$. -/
theorem hilbertSchmidtNorm_opGamma31_le {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    (opGamma31 K M t u v Φ).hilbertSchmidtNorm ≤
      constGamma31 * Φ.hilbertSchmidtNorm * ‖u‖ * ‖v‖ := by
  have h1 := hilbertSchmidtNorm_comp_left_le hΦ (opGamma31Left K M t u v)
  have h2 := mul_le_mul_of_nonneg_right (norm_opGamma31Left_le K M t u v)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
  exact h1.trans (h2.trans_eq (by ring))

/-- Bilinear vector-valued action $g \mapsto \Gamma^{(3), 2}(t)(u, v, g) \in H^s_0(\mathbb{T})$. -/
def opGamma32Apply {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) (g : RealHSpace s) : RealHSpaceZero s :=
  if h : 0 ≤ s ∧ 0 ≤ K then
    mkRealHSpaceZeroOfCoeff s (opGamma32Coeff K M t u.coeff v.coeff g.coeff)
      (opGamma32Coeff_l2s_bound h.1 h.2 M t (summable_coeff_realHSpaceZero u)
        (summable_coeff_realHSpaceZero v) (summable_coeff_realHSpace g)).2.1
      (opGamma32Coeff_neg K M t u.coeff_neg v.coeff_neg g.coeff_neg)
      (opGamma32Coeff_zero_mode h.2 M t u.coeff v.coeff g.coeff)
  else 0

@[simp] theorem coeff_opGamma32Apply {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K)
    (M : Option ℕ) (t : ℝ) (u v : RealHSpaceZero s) (g : RealHSpace s) (n : ℤ) :
    (opGamma32Apply K M t u v g).coeff n = opGamma32Coeff K M t u.coeff v.coeff g.coeff n := by
  unfold opGamma32Apply
  simp only [hs, hK, and_self, ↓reduceDIte, coeff_mkRealHSpaceZeroOfCoeff]

theorem norm_opGamma32Apply_le {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) (g : RealHSpace s) :
    ‖opGamma32Apply K M t u v g‖ ≤ constGamma32 * ‖u‖ * ‖v‖ * ‖g‖ := by
  by_cases h : 0 ≤ s ∧ 0 ≤ K
  · have hb := (opGamma32Coeff_l2s_bound h.1 h.2 M t (summable_coeff_realHSpaceZero u)
      (summable_coeff_realHSpaceZero v) (summable_coeff_realHSpace g)).2.2
    have heq : ‖opGamma32Apply K M t u v g‖ =
        l2sNorm s (opGamma32Coeff K M t u.coeff v.coeff g.coeff) := by
      unfold opGamma32Apply
      simp only [h.1, h.2, and_self, ↓reduceDIte, norm_mkRealHSpaceZeroOfCoeff_eq_l2sNorm]
    simpa [heq, l2sNorm_coeff_realHSpaceZero, l2sNorm_coeff_realHSpace] using hb
  · have hz : opGamma32Apply K M t u v g = 0 := by unfold opGamma32Apply; simp [h]
    rw [hz, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg constGamma32_pos.le (norm_nonneg u))
      (norm_nonneg v)) (norm_nonneg g)

/-- Continuous linear map $g \mapsto \Gamma^{(3), 2}(t)(u, v, g)$ on `RealHSpace s →L[ℝ]
RealHSpaceZero s`. -/
def opGamma32Left {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) : RealHSpace s →L[ℝ] RealHSpaceZero s :=
  LinearMap.mkContinuous
    { toFun := opGamma32Apply K M t u v
      map_add' := fun g₁ g₂ ↦ by
        by_cases h : 0 ≤ s ∧ 0 ≤ K
        · refine ext_realHSpaceZero fun n ↦ ?_
          rw [RealHSpaceZero.coeff_add, coeff_opGamma32Apply h.1 h.2,
            coeff_opGamma32Apply h.1 h.2, coeff_opGamma32Apply h.1 h.2]
          have hs1 := (opGamma32Coeff_l2s_bound h.1 h.2 M t (summable_coeff_realHSpaceZero u)
            (summable_coeff_realHSpaceZero v) (summable_coeff_realHSpace g₁)).1 n
          have hs2 := (opGamma32Coeff_l2s_bound h.1 h.2 M t (summable_coeff_realHSpaceZero u)
            (summable_coeff_realHSpaceZero v) (summable_coeff_realHSpace g₂)).1 n
          rw [opGamma32Coeff_def, opGamma32Coeff_def, opGamma32Coeff_def, ← mul_add,
            ← hs1.tsum_add hs2]
          congr 1; refine tsum_congr fun p ↦ ?_
          simp only [RealHSpace.coeff_add]
          split_ifs <;> ring
        · unfold opGamma32Apply; simp [h]
      map_smul' := fun r g ↦ by
        by_cases h : 0 ≤ s ∧ 0 ≤ K
        · refine ext_realHSpaceZero fun n ↦ ?_
          rw [RealHSpaceZero.coeff_smul, coeff_opGamma32Apply h.1 h.2,
            coeff_opGamma32Apply h.1 h.2, opGamma32Coeff_def, opGamma32Coeff_def]
          simp only [RingHom.id_apply]
          rw [← mul_left_comm (2 / 9 : ℂ) (r : ℂ)]
          congr 1
          refine (tsum_congr fun p ↦ ?_).trans tsum_mul_left
          simp only [RealHSpace.coeff_smul]
          split_ifs <;> ring
        · unfold opGamma32Apply; simp [h] }
    (constGamma32 * ‖u‖ * ‖v‖)
    (norm_opGamma32Apply_le K M t u v)

theorem norm_opGamma32Left_le {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) :
    ‖opGamma32Left K M t u v‖ ≤ constGamma32 * ‖u‖ * ‖v‖ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (mul_nonneg constGamma32_pos.le (norm_nonneg u)) (norm_nonneg v)) _

/-- Bundled Hilbert–Schmidt integrand $\Gamma^{(3), 2}(t, u, v, \Phi)$ (eq. (3.19)). -/
def opGamma32 {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) :
    RealHSpace 0 →L[ℝ] RealHSpaceZero s :=
  (opGamma32Left K M t u v).comp Φ

@[simp] theorem coeff_opGamma32 {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (f : RealHSpace 0) (n : ℤ) :
    (opGamma32 K M t u v Φ f).coeff n = opGamma32Coeff K M t u.coeff v.coeff (Φ f).coeff n :=
  coeff_opGamma32Apply hs hK M t u v (Φ f) n

theorem isHilbertSchmidt_opGamma32 {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    (opGamma32 K M t u v Φ).IsHilbertSchmidt :=
  hΦ.comp_left (opGamma32Left K M t u v)

/-- Eq. (4.44) for $\Gamma^{(3), 2}$. -/
theorem hilbertSchmidtNorm_opGamma32_le {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    (opGamma32 K M t u v Φ).hilbertSchmidtNorm ≤
      constGamma32 * Φ.hilbertSchmidtNorm * ‖u‖ * ‖v‖ := by
  have h1 := hilbertSchmidtNorm_comp_left_le hΦ (opGamma32Left K M t u v)
  have h2 := mul_le_mul_of_nonneg_right (norm_opGamma32Left_le K M t u v)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
  exact h1.trans (h2.trans_eq (by ring))

end BundledNoiseOperators

/-! ### Section 2: Polarization, Difference Bounds, and `4 * L ≤ N` Galerkin Agreement -/

section PolarizationAndGalerkin

theorem opGamma2Left_sub {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ) (u v : RealHSpaceZero s) :
    opGamma2Left K M t u - opGamma2Left K M t v = opGamma2Left K M t (u - v) := by
  refine ContinuousLinearMap.ext fun g ↦ ?_
  by_cases h : 0 ≤ s ∧ 0 ≤ K
  · refine ext_realHSpaceZero fun n ↦ ?_
    rw [sub_apply, RealHSpaceZero.coeff_sub]
    change (opGamma2Apply K M t u g).coeff n - (opGamma2Apply K M t v g).coeff n =
      (opGamma2Apply K M t (u - v) g).coeff n
    rw [coeff_opGamma2Apply h.1 h.2, coeff_opGamma2Apply h.1 h.2, coeff_opGamma2Apply h.1 h.2]
    have hs1 := (opGamma2Coeff_l2s_bound h.1 K M t (summable_coeff_realHSpaceZero u)
      (summable_coeff_realHSpace g)).1 n
    have hs2 := (opGamma2Coeff_l2s_bound h.1 K M t (summable_coeff_realHSpaceZero v)
      (summable_coeff_realHSpace g)).1 n
    rw [opGamma2Coeff_def, opGamma2Coeff_def, opGamma2Coeff_def, ← mul_sub,
      ← hs1.tsum_sub hs2]
    congr 1; refine tsum_congr fun n₁ ↦ ?_
    simp only [RealHSpaceZero.coeff_sub]
    split_ifs <;> ring
  · rw [sub_apply]
    change opGamma2Apply K M t u g - opGamma2Apply K M t v g = opGamma2Apply K M t (u - v) g
    unfold opGamma2Apply; simp [h]

theorem opGamma2_sub_u {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ) (u v : RealHSpaceZero s)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) :
    opGamma2 K M t u Φ - opGamma2 K M t v Φ = opGamma2 K M t (u - v) Φ := by
  rw [opGamma2, opGamma2, opGamma2, ← opGamma2Left_sub]
  exact ContinuousLinearMap.ext fun _ ↦ rfl

theorem hilbertSchmidtNorm_opGamma2_sub_u_le {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    (opGamma2 K M t u Φ - opGamma2 K M t v Φ).hilbertSchmidtNorm ≤
      constGamma2 * Φ.hilbertSchmidtNorm * ‖u - v‖ := by
  rw [opGamma2_sub_u]
  exact hilbertSchmidtNorm_opGamma2_le K M t (u - v) hΦ

theorem norm_opGamma2_sub_u_le {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    ‖opGamma2 K M t u Φ - opGamma2 K M t v Φ‖ ≤
      constGamma2 * Φ.hilbertSchmidtNorm * ‖u - v‖ := by
  rw [opGamma2_sub_u]
  have hhs := isHilbertSchmidt_opGamma2 K M t (u - v) hΦ
  exact ((opGamma2 K M t (u - v) Φ).norm_le_hilbertSchmidtNorm realFourierBasis
    ((isHilbertSchmidt_iff_energy_realFourierBasis _).1 hhs)).trans
    (hilbertSchmidtNorm_opGamma2_le K M t (u - v) hΦ)

theorem opGamma2_sub_phi {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ) (u : RealHSpaceZero s)
    (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] RealHSpace s) :
    opGamma2 K M t u Φ₁ - opGamma2 K M t u Φ₂ = opGamma2 K M t u (Φ₁ - Φ₂) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [sub_apply]
  change opGamma2Left K M t u (Φ₁ f) - opGamma2Left K M t u (Φ₂ f) =
    opGamma2Left K M t u ((Φ₁ - Φ₂) f)
  rw [sub_apply, map_sub]

theorem hilbertSchmidtNorm_opGamma2_sub_phi_le {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u : RealHSpaceZero s) {Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] RealHSpace s}
    (hΦ₁ : Φ₁.IsHilbertSchmidt) (hΦ₂ : Φ₂.IsHilbertSchmidt) :
    (opGamma2 K M t u Φ₁ - opGamma2 K M t u Φ₂).hilbertSchmidtNorm ≤
      constGamma2 * (Φ₁ - Φ₂).hilbertSchmidtNorm * ‖u‖ := by
  rw [opGamma2_sub_phi]
  exact hilbertSchmidtNorm_opGamma2_le K M t u (hΦ₁.sub hΦ₂)

theorem opGamma2TruncLeft_sub (N : ℕ) (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero 0) :
    opGamma2TruncLeft N K M t u - opGamma2TruncLeft N K M t v =
      opGamma2TruncLeft N K M t (u - v) := by
  refine ContinuousLinearMap.ext fun g ↦ ?_
  by_cases hK : 0 ≤ K
  · refine ext_realHSpaceZero fun n ↦ ?_
    rw [sub_apply, RealHSpaceZero.coeff_sub]
    change (opGamma2TruncApply N K M t u g).coeff n -
        (opGamma2TruncApply N K M t v g).coeff n =
      (opGamma2TruncApply N K M t (u - v) g).coeff n
    rw [coeff_opGamma2TruncApply N hK, coeff_opGamma2TruncApply N hK,
      coeff_opGamma2TruncApply N hK]
    have hfin (w : RealHSpaceZero 0) : Summable (fun n₁ : ℤ ↦
        if memA1c K M n n₁ (n - n₁) ∧ |n₁| ≤ (N : ℤ) ∧ |n - n₁| ≤ (N : ℤ) then
          oscPhase t (modulation n n₁ (n - n₁) - (n - n₁) ^ 3) /
            ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * w.coeff n₁ * g.coeff (n - n₁) else 0) :=
      summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun n₁ hn₁ ↦ by
        simp [not_mem_box1 hn₁]
    rw [opGamma2TruncCoeff_def, opGamma2TruncCoeff_def, opGamma2TruncCoeff_def, ← mul_sub,
      ← (hfin u).tsum_sub (hfin v)]
    congr 1; refine tsum_congr fun n₁ ↦ ?_
    simp only [RealHSpaceZero.coeff_sub]
    split_ifs <;> ring
  · rw [sub_apply]
    change opGamma2TruncApply N K M t u g - opGamma2TruncApply N K M t v g =
      opGamma2TruncApply N K M t (u - v) g
    unfold opGamma2TruncApply; simp [hK]

theorem norm_opGamma2Trunc_sub_u_le (N : ℕ) (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero 0) {Φ : RealHSpace 0 →L[ℝ] RealHSpace 0} (hΦ : Φ.IsHilbertSchmidt) :
    ‖opGamma2Trunc N K M t u Φ - opGamma2Trunc N K M t v Φ‖ ≤
      (constGamma2 + constGamma2Tail) * Φ.hilbertSchmidtNorm * ‖u - v‖ := by
  have heq : opGamma2Trunc N K M t u Φ - opGamma2Trunc N K M t v Φ =
      opGamma2Trunc N K M t (u - v) Φ := by
    rw [opGamma2Trunc, opGamma2Trunc, opGamma2Trunc, ← opGamma2TruncLeft_sub]
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  rw [heq]
  have hhs := isHilbertSchmidt_opGamma2Trunc N K M t (u - v) hΦ
  have h1 := (opGamma2Trunc N K M t (u - v) Φ).norm_le_hilbertSchmidtNorm realFourierBasis
    ((isHilbertSchmidt_iff_energy_realFourierBasis _).1 hhs)
  have h2 := hilbertSchmidtNorm_comp_left_le hΦ (opGamma2TruncLeft N K M t (u - v))
  have h3 := mul_le_mul_of_nonneg_right (norm_opGamma2TruncLeft_le N K M t (u - v))
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
  exact h1.trans (h2.trans (h3.trans_eq (by ring)))

theorem opGamma31Left_diag_sub {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) :
    opGamma31Left K M t u u - opGamma31Left K M t v v =
      opGamma31Left K M t (u - v) u + opGamma31Left K M t v (u - v) := by
  refine ContinuousLinearMap.ext fun g ↦ ?_
  by_cases h : 0 ≤ s ∧ 0 ≤ K
  · refine ext_realHSpaceZero fun n ↦ ?_
    rw [sub_apply, add_apply, RealHSpaceZero.coeff_sub, RealHSpaceZero.coeff_add]
    change (opGamma31Apply K M t u u g).coeff n - (opGamma31Apply K M t v v g).coeff n =
      (opGamma31Apply K M t (u - v) u g).coeff n + (opGamma31Apply K M t v (u - v) g).coeff n
    rw [coeff_opGamma31Apply h.1 h.2, coeff_opGamma31Apply h.1 h.2,
      coeff_opGamma31Apply h.1 h.2, coeff_opGamma31Apply h.1 h.2]
    have hdom (a c : RealHSpaceZero s) :=
      (opGamma31Coeff_l2s_bound h.1 h.2 M t (summable_coeff_realHSpaceZero a)
        (summable_coeff_realHSpaceZero c) (summable_coeff_realHSpace g)).1 n
    rw [opGamma31Coeff_def, opGamma31Coeff_def, opGamma31Coeff_def, opGamma31Coeff_def,
      ← mul_sub, ← (hdom u u).tsum_sub (hdom v v), ← mul_add,
      ← (hdom (u - v) u).tsum_add (hdom v (u - v))]
    congr 1; refine tsum_congr fun p ↦ ?_
    simp only [RealHSpaceZero.coeff_sub]
    split_ifs <;> ring
  · rw [sub_apply, add_apply]
    change opGamma31Apply K M t u u g - opGamma31Apply K M t v v g =
      opGamma31Apply K M t (u - v) u g + opGamma31Apply K M t v (u - v) g
    unfold opGamma31Apply; simp [h]

theorem opGamma31_diag_sub {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) :
    opGamma31 K M t u u Φ - opGamma31 K M t v v Φ =
      opGamma31 K M t (u - v) u Φ + opGamma31 K M t v (u - v) Φ := by
  rw [opGamma31, opGamma31, opGamma31, opGamma31,
    ← ContinuousLinearMap.sub_comp, opGamma31Left_diag_sub, ContinuousLinearMap.add_comp]

theorem hilbertSchmidtNorm_opGamma31_diag_sub_le {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    (opGamma31 K M t u u Φ - opGamma31 K M t v v Φ).hilbertSchmidtNorm ≤
      constGamma31 * Φ.hilbertSchmidtNorm * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have heq : opGamma31 K M t u u Φ - opGamma31 K M t v v Φ =
      (opGamma31Left K M t u u - opGamma31Left K M t v v).comp Φ :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [heq, opGamma31Left_diag_sub]
  have hop : ‖opGamma31Left K M t (u - v) u + opGamma31Left K M t v (u - v)‖ ≤
      constGamma31 * (‖u‖ + ‖v‖) * ‖u - v‖ := by
    calc ‖opGamma31Left K M t (u - v) u + opGamma31Left K M t v (u - v)‖
        ≤ ‖opGamma31Left K M t (u - v) u‖ + ‖opGamma31Left K M t v (u - v)‖ := norm_add_le _ _
      _ ≤ constGamma31 * ‖u - v‖ * ‖u‖ + constGamma31 * ‖v‖ * ‖u - v‖ :=
          add_le_add (norm_opGamma31Left_le K M t (u - v) u)
            (norm_opGamma31Left_le K M t v (u - v))
      _ = constGamma31 * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring
  have h1 := hilbertSchmidtNorm_comp_left_le hΦ
    (opGamma31Left K M t (u - v) u + opGamma31Left K M t v (u - v))
  have h2 := mul_le_mul_of_nonneg_right hop (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
  exact h1.trans (h2.trans_eq (by ring))

theorem norm_opGamma31_diag_sub_le {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    ‖opGamma31 K M t u u Φ - opGamma31 K M t v v Φ‖ ≤
      constGamma31 * Φ.hilbertSchmidtNorm * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have hhs := (isHilbertSchmidt_opGamma31 K M t u u hΦ).sub
    (isHilbertSchmidt_opGamma31 K M t v v hΦ)
  exact ((opGamma31 K M t u u Φ - opGamma31 K M t v v Φ).norm_le_hilbertSchmidtNorm
    realFourierBasis ((isHilbertSchmidt_iff_energy_realFourierBasis _).1 hhs)).trans
    (hilbertSchmidtNorm_opGamma31_diag_sub_le K M t u v hΦ)

theorem opGamma31_sub_phi {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ) (u v : RealHSpaceZero s)
    (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] RealHSpace s) :
    opGamma31 K M t u v Φ₁ - opGamma31 K M t u v Φ₂ = opGamma31 K M t u v (Φ₁ - Φ₂) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [sub_apply]
  change opGamma31Left K M t u v (Φ₁ f) - opGamma31Left K M t u v (Φ₂ f) =
    opGamma31Left K M t u v ((Φ₁ - Φ₂) f)
  rw [sub_apply, map_sub]

theorem hilbertSchmidtNorm_opGamma31_sub_phi_le {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) {Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] RealHSpace s}
    (hΦ₁ : Φ₁.IsHilbertSchmidt) (hΦ₂ : Φ₂.IsHilbertSchmidt) :
    (opGamma31 K M t u v Φ₁ - opGamma31 K M t u v Φ₂).hilbertSchmidtNorm ≤
      constGamma31 * (Φ₁ - Φ₂).hilbertSchmidtNorm * ‖u‖ * ‖v‖ := by
  rw [opGamma31_sub_phi]
  exact hilbertSchmidtNorm_opGamma31_le K M t u v (hΦ₁.sub hΦ₂)

theorem opGamma32Left_diag_sub {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) :
    opGamma32Left K M t u u - opGamma32Left K M t v v =
      opGamma32Left K M t (u - v) u + opGamma32Left K M t v (u - v) := by
  refine ContinuousLinearMap.ext fun g ↦ ?_
  by_cases h : 0 ≤ s ∧ 0 ≤ K
  · refine ext_realHSpaceZero fun n ↦ ?_
    rw [sub_apply, add_apply, RealHSpaceZero.coeff_sub, RealHSpaceZero.coeff_add]
    change (opGamma32Apply K M t u u g).coeff n - (opGamma32Apply K M t v v g).coeff n =
      (opGamma32Apply K M t (u - v) u g).coeff n + (opGamma32Apply K M t v (u - v) g).coeff n
    rw [coeff_opGamma32Apply h.1 h.2, coeff_opGamma32Apply h.1 h.2,
      coeff_opGamma32Apply h.1 h.2, coeff_opGamma32Apply h.1 h.2]
    have hdom (a c : RealHSpaceZero s) :=
      (opGamma32Coeff_l2s_bound h.1 h.2 M t (summable_coeff_realHSpaceZero a)
        (summable_coeff_realHSpaceZero c) (summable_coeff_realHSpace g)).1 n
    rw [opGamma32Coeff_def, opGamma32Coeff_def, opGamma32Coeff_def, opGamma32Coeff_def,
      ← mul_sub, ← (hdom u u).tsum_sub (hdom v v), ← mul_add,
      ← (hdom (u - v) u).tsum_add (hdom v (u - v))]
    congr 1; refine tsum_congr fun p ↦ ?_
    simp only [RealHSpaceZero.coeff_sub]
    split_ifs <;> ring
  · rw [sub_apply, add_apply]
    change opGamma32Apply K M t u u g - opGamma32Apply K M t v v g =
      opGamma32Apply K M t (u - v) u g + opGamma32Apply K M t v (u - v) g
    unfold opGamma32Apply; simp [h]

theorem opGamma32_diag_sub {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) :
    opGamma32 K M t u u Φ - opGamma32 K M t v v Φ =
      opGamma32 K M t (u - v) u Φ + opGamma32 K M t v (u - v) Φ := by
  rw [opGamma32, opGamma32, opGamma32, opGamma32,
    ← ContinuousLinearMap.sub_comp, opGamma32Left_diag_sub, ContinuousLinearMap.add_comp]

theorem hilbertSchmidtNorm_opGamma32_diag_sub_le {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    (opGamma32 K M t u u Φ - opGamma32 K M t v v Φ).hilbertSchmidtNorm ≤
      constGamma32 * Φ.hilbertSchmidtNorm * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have heq : opGamma32 K M t u u Φ - opGamma32 K M t v v Φ =
      (opGamma32Left K M t u u - opGamma32Left K M t v v).comp Φ :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [heq, opGamma32Left_diag_sub]
  have hop : ‖opGamma32Left K M t (u - v) u + opGamma32Left K M t v (u - v)‖ ≤
      constGamma32 * (‖u‖ + ‖v‖) * ‖u - v‖ := by
    calc ‖opGamma32Left K M t (u - v) u + opGamma32Left K M t v (u - v)‖
        ≤ ‖opGamma32Left K M t (u - v) u‖ + ‖opGamma32Left K M t v (u - v)‖ := norm_add_le _ _
      _ ≤ constGamma32 * ‖u - v‖ * ‖u‖ + constGamma32 * ‖v‖ * ‖u - v‖ :=
          add_le_add (norm_opGamma32Left_le K M t (u - v) u)
            (norm_opGamma32Left_le K M t v (u - v))
      _ = constGamma32 * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring
  have h1 := hilbertSchmidtNorm_comp_left_le hΦ
    (opGamma32Left K M t (u - v) u + opGamma32Left K M t v (u - v))
  have h2 := mul_le_mul_of_nonneg_right hop (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
  exact h1.trans (h2.trans_eq (by ring))

theorem norm_opGamma32_diag_sub_le {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    ‖opGamma32 K M t u u Φ - opGamma32 K M t v v Φ‖ ≤
      constGamma32 * Φ.hilbertSchmidtNorm * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have hhs := (isHilbertSchmidt_opGamma32 K M t u u hΦ).sub
    (isHilbertSchmidt_opGamma32 K M t v v hΦ)
  exact ((opGamma32 K M t u u Φ - opGamma32 K M t v v Φ).norm_le_hilbertSchmidtNorm
    realFourierBasis ((isHilbertSchmidt_iff_energy_realFourierBasis _).1 hhs)).trans
    (hilbertSchmidtNorm_opGamma32_diag_sub_le K M t u v hΦ)

theorem opGamma32_sub_phi {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ) (u v : RealHSpaceZero s)
    (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] RealHSpace s) :
    opGamma32 K M t u v Φ₁ - opGamma32 K M t u v Φ₂ = opGamma32 K M t u v (Φ₁ - Φ₂) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [sub_apply]
  change opGamma32Left K M t u v (Φ₁ f) - opGamma32Left K M t u v (Φ₂ f) =
    opGamma32Left K M t u v ((Φ₁ - Φ₂) f)
  rw [sub_apply, map_sub]

theorem hilbertSchmidtNorm_opGamma32_sub_phi_le {s : ℝ} (K : ℝ) (M : Option ℕ) (t : ℝ)
    (u v : RealHSpaceZero s) {Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] RealHSpace s}
    (hΦ₁ : Φ₁.IsHilbertSchmidt) (hΦ₂ : Φ₂.IsHilbertSchmidt) :
    (opGamma32 K M t u v Φ₁ - opGamma32 K M t u v Φ₂).hilbertSchmidtNorm ≤
      constGamma32 * (Φ₁ - Φ₂).hilbertSchmidtNorm * ‖u‖ * ‖v‖ := by
  rw [opGamma32_sub_phi]
  exact hilbertSchmidtNorm_opGamma32_le K M t u v (hΦ₁.sub hΦ₂)

/-- Exact Galerkin agreement `M = some N` vs `M = none` for `opGamma2` on `hsTrunc s L Φ` when
`4 * L ≤ N` and `u` is supported on `|k| ≤ L`. -/
theorem opGamma2_some_eq_none_of_supp {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K)
    {L N : ℕ} (hLN : 4 * L ≤ N) (t : ℝ) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s)
    {u : RealHSpaceZero s} (hu : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → u.coeff k = 0) :
    opGamma2 K (some N) t u (hsTrunc s L Φ) = opGamma2 K none t u (hsTrunc s L Φ) := by
  refine clm_ext_realFourierBasis fun m ↦ ext_realHSpaceZero fun n ↦ ?_
  rw [coeff_opGamma2 hs hK, coeff_opGamma2 hs hK]
  have hm : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → (hsTrunc s L Φ (realFourierBasis m)).coeff k = 0 := by
    intro k hk
    rw [hsTrunc_realFourierBasis]
    split_ifs <;> simp [coeff_dirichletProjReal, hk]
  exact opGamma2Coeff_some_eq_none_of_supp hLN K t hu hm n

/-- Exact Galerkin agreement `M = some N` vs `M = none` for `opGamma31` on `hsTrunc s L Φ` when
`4 * L ≤ N` and `u, v` are supported on `|k| ≤ L`. -/
theorem opGamma31_some_eq_none_of_supp {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K)
    {L N : ℕ} (hLN : 4 * L ≤ N) (t : ℝ) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s)
    {u v : RealHSpaceZero s}
    (hu : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → u.coeff k = 0)
    (hv : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → v.coeff k = 0) :
    opGamma31 K (some N) t u v (hsTrunc s L Φ) = opGamma31 K none t u v (hsTrunc s L Φ) := by
  refine clm_ext_realFourierBasis fun m ↦ ext_realHSpaceZero fun n ↦ ?_
  rw [coeff_opGamma31 hs hK, coeff_opGamma31 hs hK]
  have hm : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → (hsTrunc s L Φ (realFourierBasis m)).coeff k = 0 := by
    intro k hk
    rw [hsTrunc_realFourierBasis]
    split_ifs <;> simp [coeff_dirichletProjReal, hk]
  exact opGamma31Coeff_some_eq_none_of_supp hLN K t hu hv hm n

/-- Exact Galerkin agreement `M = some N` vs `M = none` for `opGamma32` on `hsTrunc s L Φ` when
`4 * L ≤ N` and `u, v` are supported on `|k| ≤ L`. -/
theorem opGamma32_some_eq_none_of_supp {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K)
    {L N : ℕ} (hLN : 4 * L ≤ N) (t : ℝ) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s)
    {u v : RealHSpaceZero s}
    (hu : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → u.coeff k = 0)
    (hv : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → v.coeff k = 0) :
    opGamma32 K (some N) t u v (hsTrunc s L Φ) = opGamma32 K none t u v (hsTrunc s L Φ) := by
  refine clm_ext_realFourierBasis fun m ↦ ext_realHSpaceZero fun n ↦ ?_
  rw [coeff_opGamma32 hs hK, coeff_opGamma32 hs hK]
  have hm : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → (hsTrunc s L Φ (realFourierBasis m)).coeff k = 0 := by
    intro k hk
    rw [hsTrunc_realFourierBasis]
    split_ifs <;> simp [coeff_dirichletProjReal, hk]
  exact opGamma32Coeff_some_eq_none_of_supp hLN K t hu hv hm n

end PolarizationAndGalerkin

/-! ### Section 3: Time Continuity, Joint Continuity, and Strong Progressivity -/

section ContinuityAndProgressivity

private lemma continuous_oscPhase_no (k : ℤ) : Continuous (fun t : ℝ ↦ oscPhase t k) := by
  have heq : (fun t : ℝ ↦ oscPhase t k) =
      fun t : ℝ ↦ Complex.exp (Complex.I * ((t * (k : ℝ) : ℝ) : ℂ)) := by
    funext t; exact oscPhase_def t k
  rw [heq]
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))

private lemma supp_dirichletProjReal_no {s : ℝ} (L : ℕ) (g : RealHSpace s)
    (k : ℤ) (hk : ¬ |k| ≤ (L : ℤ)) :
    (dirichletProjReal s L g).coeff k = 0 := by
  simp [coeff_dirichletProjReal, hk]

/-- Any uniformly norm-bounded family `L : ℝ → (RealHSpace s →L[ℝ] RealHSpaceZero s)` that is
strongly continuous on vectors becomes operator-norm continuous upon right-composition with any
Hilbert–Schmidt operator `Φ`. -/
theorem continuous_comp_of_sot_continuous_of_isHilbertSchmidt {s : ℝ}
    {L : ℝ → (RealHSpace s →L[ℝ] RealHSpaceZero s)}
    (hsot : ∀ g : RealHSpace s, Continuous (fun t : ℝ ↦ L t g))
    {C : ℝ} (_hC : 0 ≤ C) (hbd : ∀ t : ℝ, ‖L t‖ ≤ C)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    Continuous (fun t : ℝ ↦ (L t).comp Φ) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff']
  have hdom : Summable (fun k : ℤ ↦ (4 * C ^ 2) * ‖Φ (realFourierBasis k)‖ ^ 2) :=
    ((isHilbertSchmidt_iff_summable_realFourierBasis Φ).1 hΦ).mul_left (4 * C ^ 2)
  have htsum : Tendsto (fun t : ℝ ↦ ∑' k : ℤ,
      ‖L t (Φ (realFourierBasis k)) - L t₀ (Φ (realFourierBasis k))‖ ^ 2)
      (𝓝 t₀) (𝓝 0) := by
    have h0 := tendsto_tsum_of_dominated_convergence hdom
      (f := fun t k ↦ ‖L t (Φ (realFourierBasis k)) - L t₀ (Φ (realFourierBasis k))‖ ^ 2)
      (g := fun _ ↦ 0)
      (fun k ↦ by
        have hc : Continuous (fun t : ℝ ↦
            ‖L t (Φ (realFourierBasis k)) - L t₀ (Φ (realFourierBasis k))‖ ^ 2) :=
          ((hsot (Φ (realFourierBasis k))).sub
            (continuous_const (y := L t₀ (Φ (realFourierBasis k))))).norm.pow 2
        simpa using hc.tendsto t₀)
      (Eventually.of_forall fun t k ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖L t (Φ (realFourierBasis k)) - L t₀ (Φ (realFourierBasis k))‖ ≤
            2 * C * ‖Φ (realFourierBasis k)‖ := by
          have h1 := ((L t).le_opNorm (Φ (realFourierBasis k))).trans
            (mul_le_mul_of_nonneg_right (hbd t) (norm_nonneg _))
          have h2 := ((L t₀).le_opNorm (Φ (realFourierBasis k))).trans
            (mul_le_mul_of_nonneg_right (hbd t₀) (norm_nonneg _))
          linarith [norm_sub_le (L t (Φ (realFourierBasis k))) (L t₀ (Φ (realFourierBasis k)))]
        calc _ ≤ (2 * C * ‖Φ (realFourierBasis k)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ = (4 * C ^ 2) * ‖Φ (realFourierBasis k)‖ ^ 2 := by ring)
    simpa using h0
  have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (∑' k : ℤ,
      ‖L t (Φ (realFourierBasis k)) - L t₀ (Φ (realFourierBasis k))‖ ^ 2))
      (𝓝 t₀) (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp htsum
    rwa [Real.sqrt_zero] at hcomp
  have hnorm_tendsto : Tendsto (fun t : ℝ ↦ ‖(L t).comp Φ - (L t₀).comp Φ‖)
      (𝓝 t₀) (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hsqrt
    let Δ := (L t).comp Φ - (L t₀).comp Φ
    have hΔ_hs : Δ.IsHilbertSchmidt := (hΦ.comp_left (L t)).sub (hΦ.comp_left (L t₀))
    have hle1 : ‖Δ‖ ≤ Δ.hilbertSchmidtNorm :=
      Δ.norm_le_hilbertSchmidtNorm realFourierBasis
        ((isHilbertSchmidt_iff_energy_realFourierBasis Δ).1 hΔ_hs)
    have hsq_eq : Δ.hilbertSchmidtNorm ^ 2 = ∑' k : ℤ,
        ‖L t (Φ (realFourierBasis k)) - L t₀ (Φ (realFourierBasis k))‖ ^ 2 := by
      rw [ContinuousLinearMap.sq_hilbertSchmidtNorm Δ realFourierBasis]
      have he : Δ.hilbertSchmidtEnergy realFourierBasis =
          ∑' k : ℤ, ENNReal.ofReal (‖Δ (realFourierBasis k)‖ ^ 2) := by
        simp only [ContinuousLinearMap.hilbertSchmidtEnergy_def]
        exact tsum_congr fun k ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [he, ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
      exact tsum_congr fun k ↦ by rw [ENNReal.toReal_ofReal (sq_nonneg _)]; rfl
    rw [← hsq_eq, Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Δ)]
    exact hle1
  intro ε hε
  filter_upwards [hnorm_tendsto (Iio_mem_nhds hε)] with t ht
  rwa [dist_eq_norm]

private lemma continuous_opGamma2Left_sot {s : ℝ} (K : ℝ) (M : Option ℕ)
    (u : RealHSpaceZero s) (g : RealHSpace s) :
    Continuous (fun t : ℝ ↦ opGamma2Left K M t u g) := by
  by_cases h : 0 ≤ s ∧ 0 ≤ K
  · have hlim_u : Tendsto (fun L : ℕ ↦ ‖u - dirichletProjRealZero s L u‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := u)).sub (tendsto_dirichletProjRealZero u)).norm
    have hlim_g : Tendsto (fun L : ℕ ↦ ‖g - dirichletProjReal s L g‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := g)).sub (tendsto_dirichletProjReal g)).norm
    have herr : Tendsto (fun L : ℕ ↦ constGamma2 * ‖u - dirichletProjRealZero s L u‖ * ‖g‖ +
        constGamma2 * ‖u‖ * ‖g - dirichletProjReal s L g‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun L : ℕ ↦ (constGamma2 * ‖g‖) *
          ‖u - dirichletProjRealZero s L u‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using hlim_u.const_mul (constGamma2 * ‖g‖)
      have h2 : Tendsto (fun L : ℕ ↦ (constGamma2 * ‖u‖) *
          ‖g - dirichletProjReal s L g‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using hlim_g.const_mul (constGamma2 * ‖u‖)
      have h12 : Tendsto (fun L : ℕ ↦ (constGamma2 * ‖g‖) * ‖u - dirichletProjRealZero s L u‖ +
          (constGamma2 * ‖u‖) * ‖g - dirichletProjReal s L g‖) atTop (𝓝 0) := by
        simpa only [add_zero] using h1.add h2
      exact h12.congr fun L ↦ by ring
    refine continuous_of_uniform_approx
      (FL := fun L t ↦ opGamma2Left K M t (dirichletProjRealZero s L u)
        (dirichletProjReal s L g))
      (fun L ↦ ?_) herr (fun L t ↦ ?_)
    · let uL := dirichletProjRealZero s L u
      let gL := dirichletProjReal s L g
      have huL_s : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → uL.coeff k = 0 := supp_dirichletProjRealZero L u
      have hgL_s : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → gL.coeff k = 0 := supp_dirichletProjReal_no L g
      let S1 : Finset ℤ := Finset.Icc (-(L : ℤ)) (L : ℤ)
      refine continuous_of_finite_mode_support (2 * L) (fun t n hn ↦ ?_) (fun n ↦ ?_)
      · change (opGamma2Apply K M t uL gL).coeff n = 0
        rw [coeff_opGamma2Apply h.1 h.2, opGamma2Coeff_def]
        refine mul_tsum_eq_zero_of_forall_zero _ fun n₁ ↦ ?_
        rcases not_le_conv2_of_gt L le_rfl hn n₁ with h1 | h2
        · simp [huL_s n₁ h1]
        · simp [hgL_s (n - n₁) h2]
      · have heq : (fun t : ℝ ↦ (opGamma2Left K M t uL gL).coeff n) =
            fun t : ℝ ↦ opGamma2Coeff K M t uL.coeff gL.coeff n :=
          funext fun t ↦ coeff_opGamma2Apply h.1 h.2 M t uL gL n
        rw [heq]; simp only [opGamma2Coeff_def]
        refine continuous_const.mul (continuous_tsum_of_finite_supp S1
          (fun t n₁ hn₁ ↦ by simp [huL_s n₁ (not_mem_box1 hn₁)]) (fun n₁ _ ↦ ?_))
        split_ifs
        · exact (((continuous_oscPhase_no _).div_const _).mul continuous_const).mul
            continuous_const
        · exact continuous_const
    · let uL := dirichletProjRealZero s L u
      let gL := dirichletProjReal s L g
      have hsplit : opGamma2Left K M t u g - opGamma2Left K M t uL gL =
          opGamma2Left K M t (u - uL) g + opGamma2Left K M t uL (g - gL) := by
        rw [← opGamma2Left_sub, sub_apply, map_sub]
        abel
      rw [hsplit]
      have h1 : ‖opGamma2Left K M t (u - uL) g‖ ≤ constGamma2 * ‖u - uL‖ * ‖g‖ :=
        norm_opGamma2Apply_le K M t (u - uL) g
      have h2 : ‖opGamma2Left K M t uL (g - gL)‖ ≤ constGamma2 * ‖u‖ * ‖g - gL‖ :=
        (norm_opGamma2Apply_le K M t uL (g - gL)).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_dirichletProjRealZero_le L u) constGamma2_pos.le)
            (norm_nonneg _))
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
  · have hz : (fun t : ℝ ↦ opGamma2Left K M t u g) = fun _ ↦ 0 := by
      funext t; change opGamma2Apply K M t u g = 0; unfold opGamma2Apply; simp [h]
    rw [hz]; exact continuous_const

theorem continuous_opGamma2_time {s : ℝ} (K : ℝ) (M : Option ℕ) (u : RealHSpaceZero s)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    Continuous (fun t : ℝ ↦ opGamma2 K M t u Φ) :=
  continuous_comp_of_sot_continuous_of_isHilbertSchmidt
    (continuous_opGamma2Left_sot K M u)
    (mul_nonneg constGamma2_pos.le (norm_nonneg u))
    (fun t ↦ norm_opGamma2Left_le K M t u) hΦ

private lemma continuous_opGamma2TruncLeft_sot (N : ℕ) (K : ℝ) (M : Option ℕ)
    (u : RealHSpaceZero 0) (g : RealHSpace 0) :
    Continuous (fun t : ℝ ↦ opGamma2TruncLeft N K M t u g) := by
  by_cases hK : 0 ≤ K
  · let S1 : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    refine continuous_of_finite_mode_support (2 * N) (fun t n hn ↦ ?_) (fun n ↦ ?_)
    · change (opGamma2TruncApply N K M t u g).coeff n = 0
      rw [coeff_opGamma2TruncApply N hK, opGamma2TruncCoeff_def]
      refine mul_tsum_eq_zero_of_forall_zero _ fun n₁ ↦ ?_
      rcases not_le_conv2_of_gt N le_rfl hn n₁ with h1 | h2
      · simp [h1]
      · simp [h2]
    · have heq : (fun t : ℝ ↦ (opGamma2TruncLeft N K M t u g).coeff n) =
          fun t : ℝ ↦ opGamma2TruncCoeff N K M t u.coeff g.coeff n :=
        funext fun t ↦ coeff_opGamma2TruncApply N hK M t u g n
      rw [heq]; simp only [opGamma2TruncCoeff_def]
      refine continuous_const.mul (continuous_tsum_of_finite_supp S1
        (fun t n₁ hn₁ ↦ by simp [not_mem_box1 hn₁]) (fun n₁ _ ↦ ?_))
      split_ifs
      · exact (((continuous_oscPhase_no _).div_const _).mul continuous_const).mul continuous_const
      · exact continuous_const
  · have hz : (fun t : ℝ ↦ opGamma2TruncLeft N K M t u g) = fun _ ↦ 0 := by
      funext t; change opGamma2TruncApply N K M t u g = 0; unfold opGamma2TruncApply; simp [hK]
    rw [hz]; exact continuous_const

theorem continuous_opGamma2Trunc_time (N : ℕ) (K : ℝ) (M : Option ℕ) (u : RealHSpaceZero 0)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpace 0} (hΦ : Φ.IsHilbertSchmidt) :
    Continuous (fun t : ℝ ↦ opGamma2Trunc N K M t u Φ) :=
  continuous_comp_of_sot_continuous_of_isHilbertSchmidt
    (continuous_opGamma2TruncLeft_sot N K M u)
    (mul_nonneg (add_nonneg constGamma2_pos.le constGamma2Tail_pos.le) (norm_nonneg u))
    (fun t ↦ norm_opGamma2TruncLeft_le N K M t u) hΦ

private lemma continuous_opGamma31Left_diag_sot {s : ℝ} (K : ℝ) (M : Option ℕ)
    (u : RealHSpaceZero s) (g : RealHSpace s) :
    Continuous (fun t : ℝ ↦ opGamma31Left K M t u u g) := by
  by_cases h : 0 ≤ s ∧ 0 ≤ K
  · have hlim_u : Tendsto (fun L : ℕ ↦ ‖u - dirichletProjRealZero s L u‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := u)).sub (tendsto_dirichletProjRealZero u)).norm
    have hlim_g : Tendsto (fun L : ℕ ↦ ‖g - dirichletProjReal s L g‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := g)).sub (tendsto_dirichletProjReal g)).norm
    have herr : Tendsto (fun L : ℕ ↦
        (2 * constGamma31 * ‖u‖ * ‖g‖) * ‖u - dirichletProjRealZero s L u‖ +
          (constGamma31 * ‖u‖ ^ 2) * ‖g - dirichletProjReal s L g‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun L : ℕ ↦ (2 * constGamma31 * ‖u‖ * ‖g‖) *
          ‖u - dirichletProjRealZero s L u‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using hlim_u.const_mul (2 * constGamma31 * ‖u‖ * ‖g‖)
      have h2 : Tendsto (fun L : ℕ ↦ (constGamma31 * ‖u‖ ^ 2) *
          ‖g - dirichletProjReal s L g‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using hlim_g.const_mul (constGamma31 * ‖u‖ ^ 2)
      simpa only [add_zero] using h1.add h2
    refine continuous_of_uniform_approx
      (FL := fun L t ↦ opGamma31Left K M t (dirichletProjRealZero s L u)
        (dirichletProjRealZero s L u) (dirichletProjReal s L g))
      (fun L ↦ ?_) herr (fun L t ↦ ?_)
    · let uL := dirichletProjRealZero s L u
      let gL := dirichletProjReal s L g
      have huL_s : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → uL.coeff k = 0 := supp_dirichletProjRealZero L u
      have hgL_s : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → gL.coeff k = 0 := supp_dirichletProjReal_no L g
      let S2 : Finset (ℤ × ℤ) :=
        Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)
      refine continuous_of_finite_mode_support (3 * L) (fun t n hn ↦ ?_) (fun n ↦ ?_)
      · change (opGamma31Apply K M t uL uL gL).coeff n = 0
        rw [coeff_opGamma31Apply h.1 h.2, opGamma31Coeff_def]
        refine mul_tsum_eq_zero_of_forall_zero _ fun p ↦ ?_
        rcases not_le_conv3_of_gt L le_rfl hn p with h1 | h2 | h3
        · simp [huL_s p.1 h1]
        · simp [hgL_s p.2 h2]
        · simp [huL_s (n - p.1 - p.2) h3]
      · have heq : (fun t : ℝ ↦ (opGamma31Left K M t uL uL gL).coeff n) =
            fun t : ℝ ↦ opGamma31Coeff K M t uL.coeff uL.coeff gL.coeff n :=
          funext fun t ↦ coeff_opGamma31Apply h.1 h.2 M t uL uL gL n
        rw [heq]; simp only [opGamma31Coeff_def]
        refine continuous_const.mul (continuous_tsum_of_finite_supp S2 (fun t p hp ↦ ?_)
          (fun p _ ↦ ?_))
        · rcases not_mem_box2 hp with h1 | h2
          · simp [huL_s p.1 h1]
          · simp [hgL_s p.2 h2]
        · split_ifs
          · exact ((((continuous_oscPhase_no _).div_const _).mul continuous_const).mul
              continuous_const).mul continuous_const
          · exact continuous_const
    · let uL := dirichletProjRealZero s L u
      let gL := dirichletProjReal s L g
      have huL_le : ‖uL‖ ≤ ‖u‖ := norm_dirichletProjRealZero_le L u
      have hsplit : opGamma31Left K M t u u g - opGamma31Left K M t uL uL gL =
          (opGamma31Left K M t (u - uL) u g + opGamma31Left K M t uL (u - uL) g) +
            opGamma31Left K M t uL uL (g - gL) := by
        have hd := congr_arg (fun T : RealHSpace s →L[ℝ] RealHSpaceZero s ↦ T g)
          (opGamma31Left_diag_sub K M t u uL)
        simp only [sub_apply, add_apply] at hd
        rw [← hd, map_sub]
        abel
      rw [hsplit]
      have h1a : ‖opGamma31Left K M t (u - uL) u g‖ ≤ constGamma31 * ‖u - uL‖ * ‖u‖ * ‖g‖ :=
        norm_opGamma31Apply_le K M t (u - uL) u g
      have h1b : ‖opGamma31Left K M t uL (u - uL) g‖ ≤ constGamma31 * ‖u‖ * ‖u - uL‖ * ‖g‖ :=
        (norm_opGamma31Apply_le K M t uL (u - uL) g).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left huL_le constGamma31_pos.le) (norm_nonneg _))
            (norm_nonneg _))
      have h2 : ‖opGamma31Left K M t uL uL (g - gL)‖ ≤
          constGamma31 * ‖u‖ ^ 2 * ‖g - gL‖ := by
        refine (norm_opGamma31Apply_le K M t uL uL (g - gL)).trans ?_
        have hsq : ‖uL‖ * ‖uL‖ ≤ ‖u‖ ^ 2 := by
          simpa [sq] using mul_le_mul huL_le huL_le (norm_nonneg _) (norm_nonneg _)
        calc constGamma31 * ‖uL‖ * ‖uL‖ * ‖g - gL‖
            = constGamma31 * (‖uL‖ * ‖uL‖) * ‖g - gL‖ := by ring
          _ ≤ constGamma31 * ‖u‖ ^ 2 * ‖g - gL‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsq constGamma31_pos.le) (norm_nonneg _)
      have ht1 := norm_add_le
        (opGamma31Left K M t (u - uL) u g + opGamma31Left K M t uL (u - uL) g)
        (opGamma31Left K M t uL uL (g - gL))
      have ht2 := norm_add_le (opGamma31Left K M t (u - uL) u g)
        (opGamma31Left K M t uL (u - uL) g)
      linarith [show constGamma31 * ‖u - uL‖ * ‖u‖ * ‖g‖ +
          constGamma31 * ‖u‖ * ‖u - uL‖ * ‖g‖ =
        (2 * constGamma31 * ‖u‖ * ‖g‖) * ‖u - uL‖ by ring,
        show constGamma31 * ‖u‖ ^ 2 * ‖g - gL‖ =
          (constGamma31 * ‖u‖ ^ 2) * ‖g - gL‖ by ring]
  · have hz : (fun t : ℝ ↦ opGamma31Left K M t u u g) = fun _ ↦ 0 := by
      funext t; change opGamma31Apply K M t u u g = 0; unfold opGamma31Apply; simp [h]
    rw [hz]; exact continuous_const

theorem continuous_opGamma31_diag_time {s : ℝ} (K : ℝ) (M : Option ℕ) (u : RealHSpaceZero s)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    Continuous (fun t : ℝ ↦ opGamma31 K M t u u Φ) :=
  continuous_comp_of_sot_continuous_of_isHilbertSchmidt
    (continuous_opGamma31Left_diag_sot K M u)
    (mul_nonneg (mul_nonneg constGamma31_pos.le (norm_nonneg u)) (norm_nonneg u))
    (fun t ↦ norm_opGamma31Left_le K M t u u) hΦ

private lemma continuous_opGamma32Left_diag_sot {s : ℝ} (K : ℝ) (M : Option ℕ)
    (u : RealHSpaceZero s) (g : RealHSpace s) :
    Continuous (fun t : ℝ ↦ opGamma32Left K M t u u g) := by
  by_cases h : 0 ≤ s ∧ 0 ≤ K
  · have hlim_u : Tendsto (fun L : ℕ ↦ ‖u - dirichletProjRealZero s L u‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := u)).sub (tendsto_dirichletProjRealZero u)).norm
    have hlim_g : Tendsto (fun L : ℕ ↦ ‖g - dirichletProjReal s L g‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := g)).sub (tendsto_dirichletProjReal g)).norm
    have herr : Tendsto (fun L : ℕ ↦
        (2 * constGamma32 * ‖u‖ * ‖g‖) * ‖u - dirichletProjRealZero s L u‖ +
          (constGamma32 * ‖u‖ ^ 2) * ‖g - dirichletProjReal s L g‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun L : ℕ ↦ (2 * constGamma32 * ‖u‖ * ‖g‖) *
          ‖u - dirichletProjRealZero s L u‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using hlim_u.const_mul (2 * constGamma32 * ‖u‖ * ‖g‖)
      have h2 : Tendsto (fun L : ℕ ↦ (constGamma32 * ‖u‖ ^ 2) *
          ‖g - dirichletProjReal s L g‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using hlim_g.const_mul (constGamma32 * ‖u‖ ^ 2)
      simpa only [add_zero] using h1.add h2
    refine continuous_of_uniform_approx
      (FL := fun L t ↦ opGamma32Left K M t (dirichletProjRealZero s L u)
        (dirichletProjRealZero s L u) (dirichletProjReal s L g))
      (fun L ↦ ?_) herr (fun L t ↦ ?_)
    · let uL := dirichletProjRealZero s L u
      let gL := dirichletProjReal s L g
      have huL_s : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → uL.coeff k = 0 := supp_dirichletProjRealZero L u
      have hgL_s : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → gL.coeff k = 0 := supp_dirichletProjReal_no L g
      let S2 : Finset (ℤ × ℤ) :=
        Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)
      refine continuous_of_finite_mode_support (3 * L) (fun t n hn ↦ ?_) (fun n ↦ ?_)
      · change (opGamma32Apply K M t uL uL gL).coeff n = 0
        rw [coeff_opGamma32Apply h.1 h.2, opGamma32Coeff_def]
        refine mul_tsum_eq_zero_of_forall_zero _ fun p ↦ ?_
        rcases not_le_conv3_of_gt L le_rfl hn p with h1 | h2 | h3
        · simp [huL_s p.1 h1]
        · simp [huL_s p.2 h2]
        · simp [hgL_s (n - p.1 - p.2) h3]
      · have heq : (fun t : ℝ ↦ (opGamma32Left K M t uL uL gL).coeff n) =
            fun t : ℝ ↦ opGamma32Coeff K M t uL.coeff uL.coeff gL.coeff n :=
          funext fun t ↦ coeff_opGamma32Apply h.1 h.2 M t uL uL gL n
        rw [heq]; simp only [opGamma32Coeff_def]
        refine continuous_const.mul (continuous_tsum_of_finite_supp S2 (fun t p hp ↦ ?_)
          (fun p _ ↦ ?_))
        · rcases not_mem_box2 hp with h1 | h2
          · simp [huL_s p.1 h1]
          · simp [huL_s p.2 h2]
        · split_ifs
          · exact ((((continuous_oscPhase_no _).div_const _).mul continuous_const).mul
              continuous_const).mul continuous_const
          · exact continuous_const
    · let uL := dirichletProjRealZero s L u
      let gL := dirichletProjReal s L g
      have huL_le : ‖uL‖ ≤ ‖u‖ := norm_dirichletProjRealZero_le L u
      have hsplit : opGamma32Left K M t u u g - opGamma32Left K M t uL uL gL =
          (opGamma32Left K M t (u - uL) u g + opGamma32Left K M t uL (u - uL) g) +
            opGamma32Left K M t uL uL (g - gL) := by
        have hd := congr_arg (fun T : RealHSpace s →L[ℝ] RealHSpaceZero s ↦ T g)
          (opGamma32Left_diag_sub K M t u uL)
        simp only [sub_apply, add_apply] at hd
        rw [← hd, map_sub]
        abel
      rw [hsplit]
      have h1a : ‖opGamma32Left K M t (u - uL) u g‖ ≤ constGamma32 * ‖u - uL‖ * ‖u‖ * ‖g‖ :=
        norm_opGamma32Apply_le K M t (u - uL) u g
      have h1b : ‖opGamma32Left K M t uL (u - uL) g‖ ≤ constGamma32 * ‖u‖ * ‖u - uL‖ * ‖g‖ :=
        (norm_opGamma32Apply_le K M t uL (u - uL) g).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left huL_le constGamma32_pos.le) (norm_nonneg _))
            (norm_nonneg _))
      have h2 : ‖opGamma32Left K M t uL uL (g - gL)‖ ≤
          constGamma32 * ‖u‖ ^ 2 * ‖g - gL‖ := by
        refine (norm_opGamma32Apply_le K M t uL uL (g - gL)).trans ?_
        have hsq : ‖uL‖ * ‖uL‖ ≤ ‖u‖ ^ 2 := by
          simpa [sq] using mul_le_mul huL_le huL_le (norm_nonneg _) (norm_nonneg _)
        calc constGamma32 * ‖uL‖ * ‖uL‖ * ‖g - gL‖
            = constGamma32 * (‖uL‖ * ‖uL‖) * ‖g - gL‖ := by ring
          _ ≤ constGamma32 * ‖u‖ ^ 2 * ‖g - gL‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsq constGamma32_pos.le) (norm_nonneg _)
      have ht1 := norm_add_le
        (opGamma32Left K M t (u - uL) u g + opGamma32Left K M t uL (u - uL) g)
        (opGamma32Left K M t uL uL (g - gL))
      have ht2 := norm_add_le (opGamma32Left K M t (u - uL) u g)
        (opGamma32Left K M t uL (u - uL) g)
      linarith [show constGamma32 * ‖u - uL‖ * ‖u‖ * ‖g‖ +
          constGamma32 * ‖u‖ * ‖u - uL‖ * ‖g‖ =
        (2 * constGamma32 * ‖u‖ * ‖g‖) * ‖u - uL‖ by ring,
        show constGamma32 * ‖u‖ ^ 2 * ‖g - gL‖ =
          (constGamma32 * ‖u‖ ^ 2) * ‖g - gL‖ by ring]
  · have hz : (fun t : ℝ ↦ opGamma32Left K M t u u g) = fun _ ↦ 0 := by
      funext t; change opGamma32Apply K M t u u g = 0; unfold opGamma32Apply; simp [h]
    rw [hz]; exact continuous_const

theorem continuous_opGamma32_diag_time {s : ℝ} (K : ℝ) (M : Option ℕ) (u : RealHSpaceZero s)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) :
    Continuous (fun t : ℝ ↦ opGamma32 K M t u u Φ) :=
  continuous_comp_of_sot_continuous_of_isHilbertSchmidt
    (continuous_opGamma32Left_diag_sot K M u)
    (mul_nonneg (mul_nonneg constGamma32_pos.le (norm_nonneg u)) (norm_nonneg u))
    (fun t ↦ norm_opGamma32Left_le K M t u u) hΦ

/-- Joint continuity on `ℝ × RealHSpace s` (factored via `projNonzeroReal s`) for any operator
family with fixed-state time continuity and bounded-ball Lipschitzness. -/
theorem continuous_joint_clm_of_time_and_lip {s : ℝ} {E : Type*} [NormedAddCommGroup E]
    {G : ℝ → RealHSpaceZero s → E}
    (htime : ∀ u : RealHSpaceZero s, Continuous (fun t : ℝ ↦ G t u))
    (hlip : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : ℝ) (u v : RealHSpaceZero s), ‖u‖ ≤ R → ‖v‖ ≤ R → ‖G t u - G t v‖ ≤ C * ‖u - v‖) :
    Continuous (fun q : ℝ × RealHSpace s ↦ G q.1 (projNonzeroReal s q.2)) := by
  rw [Metric.continuous_iff]
  intro q₀ ε hε
  obtain ⟨C, hC, hC_bd⟩ := hlip (‖q₀.2‖ + 1) (by positivity)
  obtain ⟨δ₂, hδ₂, ht_cl⟩ :=
    Metric.continuousAt_iff.1 (htime (projNonzeroReal s q₀.2)).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min (min 1 (ε / (2 * (C + 1)))) δ₂,
    lt_min (lt_min zero_lt_one (by positivity)) hδ₂, fun q hdist ↦ ?_⟩
  have hd_fst : dist q.1 q₀.1 < δ₂ :=
    (le_max_left (dist q.1 q₀.1) (dist q.2 q₀.2)).trans_lt (hdist.trans_le (min_le_right _ _))
  have hd_snd_min : dist q.2 q₀.2 < min 1 (ε / (2 * (C + 1))) :=
    (le_max_right (dist q.1 q₀.1) (dist q.2 q₀.2)).trans_lt (hdist.trans_le (min_le_left _ _))
  have hd_snd1 : ‖q.2 - q₀.2‖ < 1 := by
    simpa only [dist_eq_norm] using hd_snd_min.trans_le (min_le_left _ _)
  have hd_snd2 : ‖q.2 - q₀.2‖ < ε / (2 * (C + 1)) := by
    simpa only [dist_eq_norm] using hd_snd_min.trans_le (min_le_right _ _)
  have hq_le : ‖projNonzeroReal s q.2‖ ≤ ‖q₀.2‖ + 1 := by
    have htri := norm_add_le q₀.2 (q.2 - q₀.2)
    rw [add_sub_cancel] at htri
    exact (norm_projNonzeroReal_le q.2).trans (by linarith)
  have hq₀_le : ‖projNonzeroReal s q₀.2‖ ≤ ‖q₀.2‖ + 1 :=
    (norm_projNonzeroReal_le q₀.2).trans (by linarith)
  have hdiff_proj : ‖projNonzeroReal s q.2 - projNonzeroReal s q₀.2‖ ≤ ‖q.2 - q₀.2‖ := by
    rw [← map_sub]; exact norm_projNonzeroReal_le (q.2 - q₀.2)
  have hd1 : dist (G q.1 (projNonzeroReal s q.2)) (G q.1 (projNonzeroReal s q₀.2)) < ε / 2 := by
    rw [dist_eq_norm]
    calc ‖G q.1 (projNonzeroReal s q.2) - G q.1 (projNonzeroReal s q₀.2)‖
        ≤ C * ‖projNonzeroReal s q.2 - projNonzeroReal s q₀.2‖ :=
          hC_bd q.1 _ _ hq_le hq₀_le
      _ ≤ (C + 1) * ‖q.2 - q₀.2‖ := by
          have hm := mul_le_mul_of_nonneg_left hdiff_proj hC
          nlinarith [norm_nonneg (q.2 - q₀.2)]
      _ < (C + 1) * (ε / (2 * (C + 1))) := mul_lt_mul_of_pos_left hd_snd2 (by positivity)
      _ = ε / 2 := by field_simp [show C + 1 ≠ 0 by positivity]
  have hd2 : dist (G q.1 (projNonzeroReal s q₀.2)) (G q₀.1 (projNonzeroReal s q₀.2)) < ε / 2 :=
    ht_cl hd_fst
  exact (dist_triangle _ (G q.1 (projNonzeroReal s q₀.2)) _).trans_lt
    ((add_lt_add hd1 hd2).trans_eq (add_halves ε))

/-- Strong progressivity of `(r, ω) ↦ G r (u r ω)` for any adapted pathwise-continuous
`RealHSpaceZero s` process `u` and operator family `G` with fixed-state time continuity and
bounded-ball Lipschitzness. -/
theorem isStronglyProgressiveOn_clm_of_time_and_lip {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) [IsFiniteMeasure P] {s : ℝ} {T : ℝ≥0}
    {E : Type*} [NormedAddCommGroup E]
    {G : ℝ → RealHSpaceZero s → E}
    (htime : ∀ u : RealHSpaceZero s, Continuous (fun t : ℝ ↦ G t u))
    (hlip : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : ℝ) (u v : RealHSpaceZero s), ‖u‖ ≤ R → ‖v‖ ≤ R → ‖G t u - G t v‖ ≤ C * ‖u - v‖)
    {u : ℝ≥0 → Ω → RealHSpaceZero s}
    (hadapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t))
    (hcont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T)) :
    IsStronglyProgressiveOn ℱ T (fun r ω ↦ G (r : ℝ) (u r ω)) := by
  have hjoint := continuous_joint_clm_of_time_and_lip htime hlip
  have huR_prog : IsStronglyProgressiveOn ℱ T
      (fun r ω ↦ zeroMeanInclusion s (u r ω)) :=
    (isStronglyProgressiveOn_of_adapted_continuous P hadapt hcont).comp_continuous
      (zeroMeanInclusion s).continuous
  intro t ht
  let mP : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  have hm_fst : StronglyMeasurable[mP] (fun p : Iic t × Ω ↦ (p.1.1 : ℝ)) :=
    (NNReal.continuous_coe.comp continuous_subtype_val).stronglyMeasurable.comp_measurable
      (@measurable_fst (Iic t) Ω Subtype.instMeasurableSpace (ℱ t))
  have hm_pair : StronglyMeasurable[mP]
      (fun p : Iic t × Ω ↦ ((p.1.1 : ℝ), zeroMeanInclusion s (u p.1 p.2))) :=
    hm_fst.prodMk (huR_prog t ht)
  have heq : (fun p : Iic t × Ω ↦ G (p.1.1 : ℝ) (u p.1 p.2)) =
      (fun q : ℝ × RealHSpace s ↦ G q.1 (projNonzeroReal s q.2)) ∘
        fun p : Iic t × Ω ↦ ((p.1.1 : ℝ), zeroMeanInclusion s (u p.1 p.2)) := by
    funext p; dsimp only [Function.comp_apply]
    rw [projNonzeroReal_zeroMeanInclusion]
  rw [heq]
  exact hjoint.comp_stronglyMeasurable hm_pair

theorem isStronglyProgressiveOn_opGamma2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) [IsFiniteMeasure P] {s : ℝ} (K : ℝ)
    (M : Option ℕ) {T : ℝ≥0} {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt)
    {u : ℝ≥0 → Ω → RealHSpaceZero s}
    (hadapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t))
    (hcont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T)) :
    IsStronglyProgressiveOn ℱ T (fun r ω ↦ opGamma2 K M (r : ℝ) (u r ω) Φ) :=
  isStronglyProgressiveOn_clm_of_time_and_lip P
    (fun w ↦ continuous_opGamma2_time K M w hΦ)
    (fun _ _ ↦ ⟨constGamma2 * Φ.hilbertSchmidtNorm,
      mul_nonneg constGamma2_pos.le (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ),
      fun r w₁ w₂ _ _ ↦ norm_opGamma2_sub_u_le K M r w₁ w₂ hΦ⟩)
    hadapt hcont

theorem isStronglyProgressiveOn_opGamma2Trunc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) [IsFiniteMeasure P] (N : ℕ) (K : ℝ)
    (M : Option ℕ) {T : ℝ≥0} {Φ : RealHSpace 0 →L[ℝ] RealHSpace 0} (hΦ : Φ.IsHilbertSchmidt)
    {u : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hadapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t))
    (hcont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T)) :
    IsStronglyProgressiveOn ℱ T (fun r ω ↦ opGamma2Trunc N K M (r : ℝ) (u r ω) Φ) :=
  isStronglyProgressiveOn_clm_of_time_and_lip P
    (fun w ↦ continuous_opGamma2Trunc_time N K M w hΦ)
    (fun _ _ ↦ ⟨(constGamma2 + constGamma2Tail) * Φ.hilbertSchmidtNorm,
      mul_nonneg (add_nonneg constGamma2_pos.le constGamma2Tail_pos.le)
        (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ),
      fun r w₁ w₂ _ _ ↦ norm_opGamma2Trunc_sub_u_le N K M r w₁ w₂ hΦ⟩)
    hadapt hcont

theorem isStronglyProgressiveOn_opGamma31_diag {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) [IsFiniteMeasure P] {s : ℝ} (K : ℝ)
    (M : Option ℕ) {T : ℝ≥0} {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt)
    {u : ℝ≥0 → Ω → RealHSpaceZero s}
    (hadapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t))
    (hcont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T)) :
    IsStronglyProgressiveOn ℱ T (fun r ω ↦ opGamma31 K M (r : ℝ) (u r ω) (u r ω) Φ) :=
  isStronglyProgressiveOn_clm_of_time_and_lip P
    (fun w ↦ continuous_opGamma31_diag_time K M w hΦ)
    (fun R hR ↦ ⟨2 * constGamma31 * Φ.hilbertSchmidtNorm * R,
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) constGamma31_pos.le)
        (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)) hR,
      fun r w₁ w₂ hw₁ hw₂ ↦ (norm_opGamma31_diag_sub_le K M r w₁ w₂ hΦ).trans <| by
        have hsum : ‖w₁‖ + ‖w₂‖ ≤ 2 * R := by linarith
        have hc : 0 ≤ constGamma31 * Φ.hilbertSchmidtNorm :=
          mul_nonneg constGamma31_pos.le (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
        calc constGamma31 * Φ.hilbertSchmidtNorm * (‖w₁‖ + ‖w₂‖) * ‖w₁ - w₂‖
            ≤ constGamma31 * Φ.hilbertSchmidtNorm * (2 * R) * ‖w₁ - w₂‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hc) (norm_nonneg _)
          _ = 2 * constGamma31 * Φ.hilbertSchmidtNorm * R * ‖w₁ - w₂‖ := by ring⟩)
    hadapt hcont

theorem isStronglyProgressiveOn_opGamma32_diag {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) [IsFiniteMeasure P] {s : ℝ} (K : ℝ)
    (M : Option ℕ) {T : ℝ≥0} {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt)
    {u : ℝ≥0 → Ω → RealHSpaceZero s}
    (hadapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t))
    (hcont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T)) :
    IsStronglyProgressiveOn ℱ T (fun r ω ↦ opGamma32 K M (r : ℝ) (u r ω) (u r ω) Φ) :=
  isStronglyProgressiveOn_clm_of_time_and_lip P
    (fun w ↦ continuous_opGamma32_diag_time K M w hΦ)
    (fun R hR ↦ ⟨2 * constGamma32 * Φ.hilbertSchmidtNorm * R,
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) constGamma32_pos.le)
        (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)) hR,
      fun r w₁ w₂ hw₁ hw₂ ↦ (norm_opGamma32_diag_sub_le K M r w₁ w₂ hΦ).trans <| by
        have hsum : ‖w₁‖ + ‖w₂‖ ≤ 2 * R := by linarith
        have hc : 0 ≤ constGamma32 * Φ.hilbertSchmidtNorm :=
          mul_nonneg constGamma32_pos.le (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
        calc constGamma32 * Φ.hilbertSchmidtNorm * (‖w₁‖ + ‖w₂‖) * ‖w₁ - w₂‖
            ≤ constGamma32 * Φ.hilbertSchmidtNorm * (2 * R) * ‖w₁ - w₂‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hc) (norm_nonneg _)
          _ = 2 * constGamma32 * Φ.hilbertSchmidtNorm * R * ‖w₁ - w₂‖ := by ring⟩)
    hadapt hcont

end ContinuityAndProgressivity

end Papers.arxiv_2610_29935
