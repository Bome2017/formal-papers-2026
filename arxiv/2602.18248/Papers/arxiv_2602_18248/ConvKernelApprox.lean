module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Sittoni, Emanuele Zangrando, Angelo
   A. Casulli, Nicola Guglielmi, Francesco Tudisco, "Neural-HSS: Hierarchical Semi-Separable
   Neural PDE Solver", arXiv:2602.18248 (v1), https://arxiv.org/abs/2602.18248. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2602_18248.KernelAdmissibility
public import Papers.arxiv_2602_18248.TaylorSeparability

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Polylogarithmic-Rank Approximation of Admissible Convolution Blocks (`arXiv:2602.18248v1`)

Dimension- and discretization-size-uniform (`K`-independent) as well as fixed-discretization
polylogarithmic-rank `O((log(1 / ε)) ^ D)` Frobenius approximation of Galerkin convolution
discretization blocks `projClusterBlock τ τ' (convMatrix D K Ω k ψ)` on admissible well-separated
clusters for *Neural-HSS: Hierarchical Semi-Separable Neural PDE Solver* (`arXiv:2602.18248v1`),
verified under standard Lean axioms.

## Main declarations

- **Discretization-uniform low-rank convolution block approximation**:
  `conv_is_hss_uniform_forall_pos`, `conv_is_hss_uniform`, and
  `conv_is_hss_uniform_of_isHausdorffAdmissible`.
- **Fixed-discretization low-rank convolution block approximation**:
  `conv_is_hss_forall_pos`, `conv_is_hss`, `conv_is_hss_continuousOn`, and
  `conv_is_hss_of_isHausdorffAdmissible`.
- **Non-degenerate singular Cauchy witnesses**: `exists_conv_is_hss_witness` and
  `exists_conv_is_hss_uniform_witness`.

## Source correspondence

From `arxiv_preprint.tex`:
- `\label{prop:conv_is_hss}` and `\label{proof:conv_is_hss}`: `conv_is_hss_uniform_forall_pos`,
  `conv_is_hss_uniform`, `conv_is_hss_uniform_of_isHausdorffAdmissible`,
  `conv_is_hss_forall_pos`, `conv_is_hss`, `conv_is_hss_continuousOn`,
  `conv_is_hss_of_isHausdorffAdmissible`, `exists_conv_is_hss_witness`, and
  `exists_conv_is_hss_uniform_witness`.
-/

public section

namespace Papers.arxiv_2602_18248

open MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius Pointwise Topology Nat

section LowRankApprox

private lemma exists_taylor_block_approx_uniform {D : ℕ} (hD : 1 ≤ D)
    {Ω Ω_τ Ω_τ' : Set (EuclideanSpace ℝ (Fin D))} (hΩ : IsCompact Ω)
    (hΩ_τ : Ω_τ ⊆ Ω) (hΩ_τ' : Ω_τ' ⊆ Ω) {k : EuclideanSpace ℝ (Fin D) → ℝ} {C₀ C₁ μ : ℝ}
    (hk : IsAsymptoticallySmoothOn D Set.univ k C₀ C₁ μ)
    {η : ℝ} (hη : 0 < η) (hadm : IsStrongAdmissible η Ω_τ' Ω_τ)
    (hsep : 0 < setMinDist Ω_τ' Ω_τ) {B_basis : ℝ} (hB : 0 ≤ B_basis) :
    ∃ (M : ℕ) (C_err : ℝ), 1 ≤ M ∧ 1 ≤ C_err ∧
      ∀ (K : ℕ) (ψ : Fin K → EuclideanSpace ℝ (Fin D) → ℝ) (τ τ' : Finset (Fin K)),
        (∀ j : Fin K, IntegrableOn (ψ j) Ω volume) →
        (∑ i ∈ τ', (∫ x in Ω, ‖ψ i x‖) ^ 2) ≤ B_basis →
        (∑ j ∈ τ, (∫ y in Ω, ‖ψ j y‖) ^ 2) ≤ B_basis →
        (∀ j ∈ τ, ∀ y ∈ Ω, y ∉ Ω_τ → ψ j y = 0) →
        (∀ i ∈ τ', ∀ x ∈ Ω, x ∉ Ω_τ' → ψ i x = 0) →
        ∀ m : ℕ, 1 ≤ m →
          ∃ B₀ : Matrix (Fin K) (Fin K) ℝ,
            B₀.rank ≤ M ^ (2 * D) * m ^ D ∧
            ‖projClusterBlock τ τ' (convMatrix D K Ω k ψ) - B₀‖ ≤ C_err * (1 / 2 : ℝ) ^ m := by
  classical
  rcases (isAsymptoticallySmoothOn_iff D Set.univ k C₀ C₁ μ).mp hk with ⟨hC₀, hC₁, hμ, hksmooth, _⟩
  rcases (isStrongAdmissible_iff η Ω_τ' Ω_τ).mp hadm with ⟨⟨c', hc'⟩, ⟨c, hc⟩, _, _, hdiam_le⟩
  let d₀ := setMinDist Ω_τ' Ω_τ
  have hd₀ : 0 < d₀ := hsep
  let Δ := (η + 1 / 8) * d₀
  have hΔ : 0 < Δ := mul_pos (by linarith) hd₀
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  let δ_step := min (d₀ / 2) (d₀ / (4 * (D : ℝ) * C₁))
  have hδ_step : 0 < δ_step := lt_min (half_pos hd₀) (div_pos hd₀ (by positivity))
  let M : ℕ := ⌈4 * √(D : ℝ) * Δ / δ_step⌉₊ + 1
  have hM : 1 ≤ M := Nat.le_add_left 1 _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hstep_le : 2 * (√(D : ℝ) * (2 * Δ / (M : ℝ))) ≤ δ_step := by
    have hceil : 4 * √(D : ℝ) * Δ / δ_step ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    exact (by ring : 2 * (√(D : ℝ) * (2 * Δ / (M : ℝ))) = 4 * √(D : ℝ) * Δ / (M : ℝ)).trans_le
      ((div_le_iff₀ hM_pos).mpr (by linarith [(div_le_iff₀ hδ_step).mp hceil]))
  let K_τ' := closure Ω_τ'; let K_τ := closure Ω_τ
  have hK_τ'_sub : K_τ' ⊆ Ω := closure_minimal hΩ_τ' hΩ.isClosed
  have hK_τ_sub : K_τ ⊆ Ω := closure_minimal hΩ_τ hΩ.isClosed
  have hK_τ'_comp : IsCompact K_τ' := hΩ.of_isClosed_subset isClosed_closure hK_τ'_sub
  have hK_τ_comp : IsCompact K_τ := hΩ.of_isClosed_subset isClosed_closure hK_τ_sub
  have hK_τ'_meas : MeasurableSet K_τ' := isClosed_closure.measurableSet
  have hK_τ_meas : MeasurableSet K_τ := isClosed_closure.measurableSet
  have hdist_K' : ∀ x ∈ K_τ', dist x c' ≤ Δ := fun x hx ↦ by
    have h1 := Metric.dist_le_diam_of_mem hK_τ'_comp.isBounded hx (subset_closure hc')
    rw [Metric.diam_closure] at h1
    have h2 := h1.trans ((le_max_left _ (Metric.diam Ω_τ)).trans hdiam_le)
    dsimp [Δ]; nlinarith
  have hdist_K : ∀ y ∈ K_τ, dist y c ≤ Δ := fun y hy ↦ by
    have h1 := Metric.dist_le_diam_of_mem hK_τ_comp.isBounded hy (subset_closure hc)
    rw [Metric.diam_closure] at h1
    have h2 := h1.trans ((le_max_right (Metric.diam Ω_τ') _).trans hdiam_le)
    dsimp [Δ]; nlinarith
  have hsep_K : ∀ x ∈ K_τ', ∀ y ∈ K_τ, d₀ ≤ ‖x - y‖ := fun x hx y hy ↦
    norm_sub_ge_of_mem_closure hx hy
  let S' : (Fin D → Fin M) → Set (EuclideanSpace ℝ (Fin D)) := fun p ↦ K_τ' ∩ subCube c' Δ p
  let S : (Fin D → Fin M) → Set (EuclideanSpace ℝ (Fin D)) := fun q ↦ K_τ ∩ subCube c Δ q
  have hS'_meas : ∀ p, MeasurableSet (S' p) := fun p ↦
    hK_τ'_meas.inter (measurableSet_subCube c' Δ p)
  have hS_meas : ∀ q, MeasurableSet (S q) := fun q ↦
    hK_τ_meas.inter (measurableSet_subCube c Δ q)
  let C_err : ℝ := B_basis * C₀ * 2 ^ μ * d₀ ^ (-μ) + 1
  refine ⟨M, C_err, hM, le_add_of_nonneg_left (by positivity),
    fun K ψ τ τ' hψ hB_τ' hB_τ hsupp_τ hsupp_τ' m hm ↦ ?_⟩
  let uVec : (Fin D → Fin M) × (Fin D → Fin M) → (Fin D → Fin m) → Fin K → ℝ := fun pq β i ↦
    if i ∈ τ' then if hpq : (S' pq.1).Nonempty ∧ (S pq.2).Nonempty then
      ∫ x in S' pq.1, taylorLeftFactor k (hpq.1.some - hpq.2.some) m hpq.1.some β x * ψ i x
    else 0 else 0
  let vVec : (Fin D → Fin M) × (Fin D → Fin M) → (Fin D → Fin m) → Fin K → ℝ := fun pq β j ↦
    if j ∈ τ then if hpq : (S' pq.1).Nonempty ∧ (S pq.2).Nonempty then
      ∫ y in S pq.2, taylorRightFactor m hpq.2.some β y * ψ j y
    else 0 else 0
  let B₀ : Matrix (Fin K) (Fin K) ℝ :=
    ∑ pq : (Fin D → Fin M) × (Fin D → Fin M),
      ∑ β : Fin D → Fin m, Matrix.vecMulVec (uVec pq β) (vVec pq β)
  refine ⟨B₀, ?_, ?_⟩
  · refine (rank_sum_le _ _).trans ((Finset.sum_le_sum fun pq _ ↦ (rank_sum_le _ _).trans
      (Finset.sum_le_sum fun β _ ↦ Matrix.rank_vecMulVec_le _ _)).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_pi,
      Fintype.card_fin, Finset.prod_const, smul_eq_mul, mul_one, two_mul, pow_add]
  · let R_m : ℝ := C₀ * 2 ^ μ * d₀ ^ (-μ) * (1 / 2 : ℝ) ^ m
    have hR_nonneg : 0 ≤ R_m := by positivity
    let a : Fin K → ℝ := fun i ↦ ∫ x in Ω, ‖ψ i x‖
    let b : Fin K → ℝ := fun j ↦ ∫ y in Ω, ‖ψ j y‖
    have hentry_in : ∀ i ∈ τ', ∀ j ∈ τ,
        ‖(projClusterBlock τ τ' (convMatrix D K Ω k ψ) - B₀) i j‖ ≤
          R_m * a i * b j := fun i hi j hj ↦ by
      rw [Matrix.sub_apply, projClusterBlock_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi, hj⟩ h]
      rw [convMatrix_eq_setIntegral_closure hΩ hΩ_τ hΩ_τ' hsupp_τ hsupp_τ' hi hj]
      have hint_K' := integrableOn_outer_kernel_integral hK_τ'_comp hK_τ_comp hK_τ_meas
        Set.Subset.rfl hk hd₀ hsep_K ((hψ i).mono_set hK_τ'_sub) ((hψ j).mono_set hK_τ_sub)
      have hkx_cont : ∀ x ∈ K_τ', ContinuousOn (fun y ↦ k (x - y) * ψ i x) K_τ := fun x hx y hy ↦
        (((hksmooth (x - y) trivial
          (norm_pos_iff.mp (hd₀.trans_le (hsep_K x hx y hy)))).continuousAt
          |>.comp_continuousWithinAt (continuous_const.sub continuous_id).continuousWithinAt)
          |>.mul continuousWithinAt_const)
      have hdecomp : (∫ x in K_τ', ∫ y in K_τ, k (x - y) * ψ i x * ψ j y) =
          ∑ p : Fin D → Fin M, ∑ q : Fin D → Fin M,
            ∫ x in S' p, ∫ y in S q, k (x - y) * ψ i x * ψ j y := by
        rw [setIntegral_subCube_sum hM c' hΔ hK_τ'_meas hdist_K' hint_K']
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [setIntegral_congr_fun (hS'_meas p) fun x hx ↦
          setIntegral_subCube_sum hM c hΔ hK_τ_meas hdist_K
            (IntegrableOn.continuousOn_mul (hkx_cont x hx.1) ((hψ j).mono_set hK_τ_sub)
              hK_τ_comp),
          setIntegral_sum_aux Finset.univ fun q _ ↦
            (integrableOn_outer_kernel_integral hK_τ'_comp hK_τ_comp (hS_meas q)
              Set.inter_subset_left hk hd₀ hsep_K ((hψ i).mono_set hK_τ'_sub)
              ((hψ j).mono_set (Set.inter_subset_left.trans hK_τ_sub))).mono_set
              Set.inter_subset_left]
      have hB₀_apply : B₀ i j = ∑ p : Fin D → Fin M, ∑ q : Fin D → Fin M,
          ∑ β : Fin D → Fin m, uVec (p, q) β i * vVec (p, q) β j := by
        simp only [B₀, Matrix.sum_apply, Matrix.vecMulVec_apply]; exact Fintype.sum_prod_type _
      rw [hdecomp, hB₀_apply, ← Finset.sum_sub_distrib]
      have hcell : ∀ p q : Fin D → Fin M,
          ‖(∫ x in S' p, ∫ y in S q, k (x - y) * ψ i x * ψ j y) -
            ∑ β : Fin D → Fin m, uVec (p, q) β i * vVec (p, q) β j‖ ≤
            R_m * (∫ x in S' p, ‖ψ i x‖) * (∫ y in S q, ‖ψ j y‖) := fun p q ↦ by
        by_cases hpq : (S' p).Nonempty ∧ (S q).Nonempty
        · let x_p := hpq.1.some; let y_q := hpq.2.some
          have hx_p : x_p ∈ S' p := hpq.1.some_mem; have hy_q : y_q ∈ S q := hpq.2.some_mem
          let z₀ := x_p - y_q
          have hint_L : ∀ β : Fin D → Fin m, IntegrableOn
              (fun x ↦ taylorLeftFactor k z₀ m x_p β x * ψ i x) (S' p) volume := fun β ↦
            IntegrableOn.continuousOn_mul_of_subset
              (continuous_taylorLeftFactor k z₀ m x_p β).continuousOn
              ((hψ i).mono_set (Set.inter_subset_left.trans hK_τ'_sub))
              hK_τ'_comp (hS'_meas p) Set.inter_subset_left
          have hint_R : ∀ β : Fin D → Fin m, IntegrableOn
              (fun y ↦ taylorRightFactor m y_q β y * ψ j y) (S q) volume := fun β ↦
            IntegrableOn.continuousOn_mul_of_subset
              (continuous_taylorRightFactor m y_q β).continuousOn
              ((hψ j).mono_set (Set.inter_subset_left.trans hK_τ_sub))
              hK_τ_comp (hS_meas q) Set.inter_subset_left
          have hT_pt : ∀ x : EuclideanSpace ℝ (Fin D),
              (∑ β : Fin D → Fin m, (taylorLeftFactor k z₀ m x_p β x * ψ i x) *
                (∫ y in S q, taylorRightFactor m y_q β y * ψ j y)) =
              ∫ y in S q, (∑ β : Fin D → Fin m,
                taylorLeftFactor k z₀ m x_p β x * taylorRightFactor m y_q β y) *
                ψ i x * ψ j y := fun x ↦ by
            have hinner : ∀ β : Fin D → Fin m,
                (taylorLeftFactor k z₀ m x_p β x * ψ i x) *
                  (∫ y in S q, taylorRightFactor m y_q β y * ψ j y) =
                  ∫ y in S q, taylorLeftFactor k z₀ m x_p β x * taylorRightFactor m y_q β y *
                    ψ i x * ψ j y := fun β ↦ by
              rw [← integral_const_mul]
              exact setIntegral_congr_fun (hS_meas q) fun y _ ↦ by ring
            simp_rw [hinner]
            rw [← setIntegral_sum_aux Finset.univ fun β _ ↦ IntegrableOn.congr_fun
              ((hint_R β).const_mul (taylorLeftFactor k z₀ m x_p β x * ψ i x))
              (fun y _ ↦ by ring) (hS_meas q)]
            exact setIntegral_congr_fun (hS_meas q) fun y _ ↦ by simp only [Finset.sum_mul]
          have hsum_uv : (∑ β : Fin D → Fin m, uVec (p, q) β i * vVec (p, q) β j) =
              ∫ x in S' p, ∫ y in S q, (∑ β : Fin D → Fin m,
                taylorLeftFactor k z₀ m x_p β x * taylorRightFactor m y_q β y) *
                ψ i x * ψ j y := by
            have huv_eq : ∀ β : Fin D → Fin m, uVec (p, q) β i * vVec (p, q) β j =
                ∫ x in S' p, (taylorLeftFactor k z₀ m x_p β x * ψ i x) *
                  (∫ y in S q, taylorRightFactor m y_q β y * ψ j y) := fun β ↦ by
              simp only [uVec, vVec, hi, hj, hpq, ↓reduceIte]
              exact (integral_mul_const _ _).symm
            simp_rw [huv_eq]
            rw [← setIntegral_sum_aux Finset.univ fun β _ ↦ (hint_L β).mul_const _]
            exact setIntegral_congr_fun (hS'_meas p) fun x _ ↦ hT_pt x
          have hint_k_pq :
              IntegrableOn (fun x ↦ ∫ y in S q, k (x - y) * ψ i x * ψ j y) (S' p) volume :=
            (integrableOn_outer_kernel_integral hK_τ'_comp hK_τ_comp (hS_meas q)
              (Set.inter_subset_left (t := subCube c Δ q)) hk hd₀ hsep_K
              ((hψ i).mono_set hK_τ'_sub)
              ((hψ j).mono_set ((Set.inter_subset_left (t := subCube c Δ q)).trans
                hK_τ_sub))).mono_set (Set.inter_subset_left (t := subCube c' Δ p))
          have hint_T_pq := IntegrableOn.congr_fun
            (integrableOn_finset_sum_aux Finset.univ fun β _ ↦ (hint_L β).mul_const _)
            (fun x _ ↦ hT_pt x) (hS'_meas p)
          rw [hsum_uv, ← integral_sub hint_k_pq hint_T_pq]
          refine (norm_integral_le_integral_norm _).trans
            ((integral_mono_ae (hint_k_pq.sub hint_T_pq).norm
              ((((hψ i).mono_set ((Set.inter_subset_left (t := subCube c' Δ p)).trans
                hK_τ'_sub)).norm.const_mul R_m).mul_const (∫ y in S q, ‖ψ j y‖)) ?_).trans_eq
              ?_)
          · filter_upwards [ae_restrict_mem (hS'_meas p)] with x hx
            have hint_ky :
                IntegrableOn (fun y ↦ k (x - y) * ψ i x * ψ j y) (S q) volume :=
              (IntegrableOn.continuousOn_mul (hkx_cont x hx.1)
                ((hψ j).mono_set hK_τ_sub) hK_τ_comp).mono_set
                (Set.inter_subset_left (t := subCube c Δ q))
            have hint_Ty : IntegrableOn
                (fun y ↦ (∑ β : Fin D → Fin m,
                  taylorLeftFactor k z₀ m x_p β x * taylorRightFactor m y_q β y) *
                  ψ i x * ψ j y)
                (S q) volume := by
              have hcont : ContinuousOn
                  (fun y ↦ (∑ β : Fin D → Fin m,
                    taylorLeftFactor k z₀ m x_p β x * taylorRightFactor m y_q β y) *
                    ψ i x) K_τ :=
                ((continuous_sum_aux Finset.univ
                  (fun β (y : EuclideanSpace ℝ (Fin D)) ↦
                    taylorLeftFactor k z₀ m x_p β x * taylorRightFactor m y_q β y)
                  fun β _ ↦ continuous_const.mul (continuous_taylorRightFactor m y_q β)).mul
                  continuous_const).continuousOn
              exact IntegrableOn.continuousOn_mul_of_subset hcont
                ((hψ j).mono_set ((Set.inter_subset_left (t := subCube c Δ q)).trans
                  hK_τ_sub))
                hK_τ_comp (hS_meas q) (Set.inter_subset_left (t := subCube c Δ q))
            dsimp only [Pi.sub_apply]
            rw [← integral_sub hint_ky hint_Ty]
            refine (norm_integral_le_integral_norm _).trans
              ((integral_mono_ae (hint_ky.sub hint_Ty).norm
                (((hψ j).mono_set ((Set.inter_subset_left (t := subCube c Δ q)).trans
                  hK_τ_sub)).norm.const_mul (R_m * ‖ψ i x‖)) ?_).trans_eq
                (integral_const_mul (R_m * ‖ψ i x‖) _))
            filter_upwards [ae_restrict_mem (hS_meas q)] with y hy
            dsimp only [Pi.sub_apply]
            rw [show k (x - y) * ψ i x * ψ j y - (∑ β : Fin D → Fin m,
                taylorLeftFactor k z₀ m x_p β x * taylorRightFactor m y_q β y) * ψ i x * ψ j y =
                (k (x - y) - ∑ β : Fin D → Fin m,
                  taylorLeftFactor k z₀ m x_p β x * taylorRightFactor m y_q β y) *
                  ψ i x * ψ j y by ring,
              norm_mul, norm_mul, Real.norm_eq_abs (k (x - y) - _)]
            let hvec := (x - x_p) - (y - y_q)
            have hh_norm : ‖hvec‖ ≤ δ_step := by
              have hx_n := norm_sub_le_of_mem_subCube c' hΔ.le hx.2 hx_p.2
              have hy_n := norm_sub_le_of_mem_subCube c hΔ.le hy.2 hy_q.2
              exact (norm_sub_le _ _).trans ((by linarith :
                ‖x - x_p‖ + ‖y - y_q‖ ≤ 2 * (√(D : ℝ) * (2 * Δ / (M : ℝ)))).trans hstep_le)
            have hh2 : (D : ℝ) * C₁ * ‖hvec‖ ≤ d₀ / 4 := by
              have hpos_den : 0 < 4 * (D : ℝ) * C₁ := by positivity
              have := (le_div_iff₀ hpos_den).mp (hh_norm.trans (min_le_right _ _))
              linarith
            rw [show x - y = z₀ + hvec by dsimp [z₀, hvec]; abel,
              ← taylor_sum_eq_sum_factors k z₀ x_p y_q x y m]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (abs_taylor_remainder_le hk hd₀ (hsep_K x_p hx_p.1 y_q hy_q.1)
                (hh_norm.trans (min_le_left _ _)) hh2 hm) (norm_nonneg _)) (norm_nonneg _)
          · rw [integral_mul_const, integral_const_mul, mul_assoc]
        · have huv0 : ∀ β : Fin D → Fin m, uVec (p, q) β i * vVec (p, q) β j = 0 := fun β ↦ by
            simp [uVec, vVec, hpq]
          have hint0 : (∫ x in S' p, ∫ y in S q, k (x - y) * ψ i x * ψ j y) = 0 := by
            rcases not_and_or.mp hpq with h1 | h2
            · rw [Set.not_nonempty_iff_eq_empty.mp h1, setIntegral_empty]
            · simp_rw [Set.not_nonempty_iff_eq_empty.mp h2, setIntegral_empty, integral_zero]
          simp only [huv0, Finset.sum_const_zero, hint0, sub_zero, norm_zero]
          exact mul_nonneg (mul_nonneg hR_nonneg (integral_nonneg fun _ ↦ norm_nonneg _))
            (integral_nonneg fun _ ↦ norm_nonneg _)
      calc
        ‖∑ p : Fin D → Fin M,
            ((∑ q : Fin D → Fin M, ∫ x in S' p, ∫ y in S q, k (x - y) * ψ i x * ψ j y) -
              ∑ q : Fin D → Fin M, ∑ β : Fin D → Fin m, uVec (p, q) β i * vVec (p, q) β j)‖
          ≤ ∑ p : Fin D → Fin M, ∑ q : Fin D → Fin M,
              R_m * (∫ x in S' p, ‖ψ i x‖) * (∫ y in S q, ‖ψ j y‖) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
            rw [← Finset.sum_sub_distrib]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ hcell p q)
        _ = R_m * (∫ x in K_τ', ‖ψ i x‖) * (∫ y in K_τ, ‖ψ j y‖) := by
            rw [setIntegral_subCube_sum hM c' hΔ hK_τ'_meas hdist_K'
              ((hψ i).mono_set hK_τ'_sub).norm,
              setIntegral_subCube_sum hM c hΔ hK_τ_meas hdist_K
              ((hψ j).mono_set hK_τ_sub).norm]
            simp_rw [mul_assoc, ← Finset.mul_sum]; rw [← Finset.sum_mul, ← mul_assoc]
        _ ≤ R_m * a i * b j := by
            have hi_le : ∫ x in K_τ', ‖ψ i x‖ ≤ a i :=
              setIntegral_mono_set (hψ i).norm
                (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                (Filter.Eventually.of_forall fun _ hx ↦ hK_τ'_sub hx)
            have hj_le : ∫ y in K_τ, ‖ψ j y‖ ≤ b j :=
              setIntegral_mono_set (hψ j).norm
                (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                (Filter.Eventually.of_forall fun _ hy ↦ hK_τ_sub hy)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hi_le hR_nonneg) hj_le
              (integral_nonneg fun _ ↦ norm_nonneg _)
              (mul_nonneg hR_nonneg (integral_nonneg fun _ ↦ norm_nonneg _))
    have hentry_out : ∀ i j : Fin K, ¬(i ∈ τ' ∧ j ∈ τ) →
        (projClusterBlock τ τ' (convMatrix D K Ω k ψ) - B₀) i j = 0 := fun i j hij ↦ by
      rw [Matrix.sub_apply, projClusterBlock_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      have hB0 : B₀ i j = 0 := by
        simp only [B₀, Matrix.sum_apply, Matrix.vecMulVec_apply]
        refine Finset.sum_eq_zero fun pq _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
        by_cases hi : i ∈ τ'
        · simp [vVec, show j ∉ τ from fun hj ↦ hij ⟨hi, hj⟩]
        · simp [uVec, hi]
      rw [hB0, sub_zero]
    exact (frobenius_norm_le_of_mul_bound _ hR_nonneg hB hB_τ' hB_τ hentry_in hentry_out).trans
      ((by dsimp [R_m]; ring :
        B_basis * R_m = (B_basis * C₀ * 2 ^ μ * d₀ ^ (-μ)) * (1 / 2 : ℝ) ^ m).trans_le
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)))

/-! ### 3. Discretization-Uniform and Fixed-Discretization Approximation Theorems -/

/-- Discretization-uniform polylogarithmic-rank Frobenius approximation of projected convolution
blocks `projClusterBlock τ τ' (convMatrix D K Ω k ψ)` for all tolerances `ε > 0`, with a single
constant `C > 0` independent of the discretization size `K`, basis `ψ`, and clusters `τ, τ'`,
subject to the `ℓ²(L¹(Ω))` normalization `∑ i ∈ τ', (∫ x in Ω, ‖ψ i x‖) ^ 2 ≤ B_basis` and
`∑ j ∈ τ, (∫ y in Ω, ‖ψ j y‖) ^ 2 ≤ B_basis`. -/
theorem conv_is_hss_uniform_forall_pos {D : ℕ} (hD : 1 ≤ D)
    {Ω Ω_τ Ω_τ' : Set (EuclideanSpace ℝ (Fin D))} (hΩ : IsCompact Ω)
    (hΩ_τ : Ω_τ ⊆ Ω) (hΩ_τ' : Ω_τ' ⊆ Ω) {k : EuclideanSpace ℝ (Fin D) → ℝ} {C₀ C₁ μ : ℝ}
    (hk : IsAsymptoticallySmoothOn D Set.univ k C₀ C₁ μ)
    {η : ℝ} (hη : 0 < η) (hadm : IsStrongAdmissible η Ω_τ' Ω_τ)
    (hsep : 0 < setMinDist Ω_τ' Ω_τ) {B_basis : ℝ} (hB : 0 ≤ B_basis) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : ℕ) (ψ : Fin K → EuclideanSpace ℝ (Fin D) → ℝ) (τ τ' : Finset (Fin K)),
        (∀ j : Fin K, IntegrableOn (ψ j) Ω volume) →
        (∑ i ∈ τ', (∫ x in Ω, ‖ψ i x‖) ^ 2) ≤ B_basis →
        (∑ j ∈ τ, (∫ y in Ω, ‖ψ j y‖) ^ 2) ≤ B_basis →
        (∀ j ∈ τ, ∀ y ∈ Ω, y ∉ Ω_τ → ψ j y = 0) →
        (∀ i ∈ τ', ∀ x ∈ Ω, x ∉ Ω_τ' → ψ i x = 0) →
        ∀ ε : ℝ, 0 < ε →
          ∃ r : ℕ, r ≤ K ∧ (r : ℝ) ≤ C * (1 + max 0 (Real.log (1 / ε))) ^ D ∧
            {B : Matrix (Fin K) (Fin K) ℝ | B.rank = r}.Nonempty ∧
            (∃ B : Matrix (Fin K) (Fin K) ℝ,
              B.rank = r ∧ ‖projClusterBlock τ τ' (convMatrix D K Ω k ψ) - B‖ ≤ ε) ∧
            sInf ((fun B : Matrix (Fin K) (Fin K) ℝ ↦
              ‖projClusterBlock τ τ' (convMatrix D K Ω k ψ) - B‖) '' {B | B.rank = r}) ≤ ε := by
  obtain ⟨M, C_err, hM, hC_err, happrox⟩ :=
    exists_taylor_block_approx_uniform hD hΩ hΩ_τ hΩ_τ' hk hη hadm hsep hB
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_Cerr : 0 < Real.log (2 * C_err) := Real.log_pos (by linarith)
  let κ : ℝ := max (Real.log (2 * C_err) / Real.log 2 + 2) (1 / Real.log 2)
  have hκ_pos : 0 < κ := lt_of_lt_of_le (div_pos zero_lt_one hlog2) (le_max_right _ _)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let C : ℝ := (M : ℝ) ^ (2 * D) * κ ^ D
  refine ⟨C, by positivity, fun K ψ τ τ' hψ hB_τ' hB_τ hsupp_τ hsupp_τ' ε hε ↦ ?_⟩
  let L_ε : ℝ := max 0 (Real.log (1 / ε))
  have hL_nonneg : 0 ≤ L_ε := le_max_left 0 _
  let t : ℝ := (Real.log (2 * C_err) + L_ε) / Real.log 2
  let m : ℕ := ⌈t⌉₊ + 1
  have hm_ge : t ≤ (m : ℝ) := (Nat.le_ceil t).trans (by exact_mod_cast Nat.le_succ _)
  have hm_le : (m : ℝ) ≤ κ * (1 + L_ε) := by
    have hceil_lt : (⌈t⌉₊ : ℝ) ≤ t + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg (by linarith) hlog2.le)).le
    have hm_cast : (m : ℝ) = (⌈t⌉₊ : ℝ) + 1 := by simp [m]
    have hsplit : t + 2 = (Real.log (2 * C_err) / Real.log 2 + 2) + (1 / Real.log 2) * L_ε := by
      dsimp [t]; ring
    nlinarith [le_max_left (Real.log (2 * C_err) / Real.log 2 + 2) (1 / Real.log 2),
      le_max_right (Real.log (2 * C_err) / Real.log 2 + 2) (1 / Real.log 2)]
  let r : ℕ := min (M ^ (2 * D) * m ^ D) K
  have hrK : r ≤ K := Nat.min_le_right _ _
  have hr_bound : (r : ℝ) ≤ C * (1 + L_ε) ^ D := by
    have hr_le_prod : (r : ℝ) ≤ (M : ℝ) ^ (2 * D) * (m : ℝ) ^ D := by
      exact_mod_cast Nat.min_le_left (M ^ (2 * D) * m ^ D) K
    refine hr_le_prod.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le D) (by positivity)).trans_eq ?_)
    dsimp [C]; rw [mul_pow]; ring
  let A_proj := projClusterBlock τ τ' (convMatrix D K Ω k ψ)
  have hexistsB : ∃ B : Matrix (Fin K) (Fin K) ℝ, B.rank = r ∧ ‖A_proj - B‖ ≤ ε := by
    by_cases hcase : M ^ (2 * D) * m ^ D ≤ K
    · obtain ⟨B₀, hB₀_rank, hB₀_err⟩ :=
        happrox K ψ τ τ' hψ hB_τ' hB_τ hsupp_τ hsupp_τ' m (Nat.le_add_left 1 _)
      have herr_half : C_err * (1 / 2 : ℝ) ^ m ≤ ε / 2 := by
        have hlog_le : Real.log (2 * C_err / ε) ≤ Real.log ((2 : ℝ) ^ m) := by
          rw [div_eq_mul_inv, Real.log_mul (by linarith) (inv_pos.mpr hε).ne', ← one_div,
            Real.log_pow]
          linarith [le_max_right 0 (Real.log (1 / ε)), (div_le_iff₀ hlog2).mp hm_ge]
        have hmul_le := (div_le_iff₀ hε).mp
          ((Real.log_le_log_iff (div_pos (by linarith) hε) (by positivity)).mp hlog_le)
        rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ m)]
        linarith
      have hB₀_r : B₀.rank ≤ r := hB₀_rank.trans_eq (Nat.min_eq_left hcase).symm
      obtain ⟨B, hBrank, hBdist⟩ := exists_matrix_rank_eq_of_rank_le B₀ hB₀_r hrK (half_pos hε)
      exact ⟨B, hBrank, (sub_add_sub_cancel A_proj B₀ B ▸ norm_add_le _ _).trans
        (by linarith [hB₀_err.trans herr_half])⟩
    · have hA_r : A_proj.rank ≤ r :=
        (Matrix.rank_le_width A_proj).trans_eq (Nat.min_eq_right (le_of_not_ge hcase)).symm
      exact exists_matrix_rank_eq_of_rank_le A_proj hA_r hrK hε
  obtain ⟨B, hBrank, hBnorm⟩ := hexistsB
  refine ⟨r, hrK, hr_bound, ⟨B, hBrank⟩, ⟨B, hBrank, hBnorm⟩, ?_⟩
  have hlb : BddBelow ((fun B : Matrix (Fin K) (Fin K) ℝ ↦ ‖A_proj - B‖) ''
      {B : Matrix (Fin K) (Fin K) ℝ | B.rank = r}) :=
    ⟨0, fun _ ⟨_, _, hd⟩ ↦ hd ▸ norm_nonneg _⟩
  exact (csInf_le hlb ⟨B, hBrank, rfl⟩).trans hBnorm

/-- Discretization-uniform polylogarithmic-rank `O((log(1 / ε)) ^ D)` Frobenius approximation of
projected convolution blocks `projClusterBlock τ τ' (convMatrix D K Ω k ψ)` for tolerances
`0 < ε ≤ (Real.exp 1)⁻¹`, with `C > 0` independent of `K`, `ψ`, `τ`, and `τ'`. -/
theorem conv_is_hss_uniform {D : ℕ} (hD : 1 ≤ D)
    {Ω Ω_τ Ω_τ' : Set (EuclideanSpace ℝ (Fin D))} (hΩ : IsCompact Ω)
    (hΩ_τ : Ω_τ ⊆ Ω) (hΩ_τ' : Ω_τ' ⊆ Ω) {k : EuclideanSpace ℝ (Fin D) → ℝ} {C₀ C₁ μ : ℝ}
    (hk : IsAsymptoticallySmoothOn D Set.univ k C₀ C₁ μ)
    {η : ℝ} (hη : 0 < η) (hadm : IsStrongAdmissible η Ω_τ' Ω_τ)
    (hsep : 0 < setMinDist Ω_τ' Ω_τ) {B_basis : ℝ} (hB : 0 ≤ B_basis) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : ℕ) (ψ : Fin K → EuclideanSpace ℝ (Fin D) → ℝ) (τ τ' : Finset (Fin K)),
        (∀ j : Fin K, IntegrableOn (ψ j) Ω volume) →
        (∑ i ∈ τ', (∫ x in Ω, ‖ψ i x‖) ^ 2) ≤ B_basis →
        (∑ j ∈ τ, (∫ y in Ω, ‖ψ j y‖) ^ 2) ≤ B_basis →
        (∀ j ∈ τ, ∀ y ∈ Ω, y ∉ Ω_τ → ψ j y = 0) →
        (∀ i ∈ τ', ∀ x ∈ Ω, x ∉ Ω_τ' → ψ i x = 0) →
        ∀ ε : ℝ, 0 < ε → ε ≤ (Real.exp 1)⁻¹ →
          ∃ r : ℕ, r ≤ K ∧ (r : ℝ) ≤ C * (Real.log (1 / ε)) ^ D ∧
            {B : Matrix (Fin K) (Fin K) ℝ | B.rank = r}.Nonempty ∧
            (∃ B : Matrix (Fin K) (Fin K) ℝ,
              B.rank = r ∧ ‖projClusterBlock τ τ' (convMatrix D K Ω k ψ) - B‖ ≤ ε) ∧
            sInf ((fun B : Matrix (Fin K) (Fin K) ℝ ↦
              ‖projClusterBlock τ τ' (convMatrix D K Ω k ψ) - B‖) '' {B | B.rank = r}) ≤ ε := by
  obtain ⟨C₀', hC₀', hall⟩ :=
    conv_is_hss_uniform_forall_pos hD hΩ hΩ_τ hΩ_τ' hk hη hadm hsep hB
  refine ⟨(2 : ℝ) ^ D * C₀', by positivity,
    fun K ψ τ τ' hψ hB_τ' hB_τ hsupp_τ hsupp_τ' ε hε₀ hε₁ ↦ ?_⟩
  obtain ⟨r, hrK, hr_le, hne, hexB, hinf⟩ :=
    hall K ψ τ τ' hψ hB_τ' hB_τ hsupp_τ hsupp_τ' ε hε₀
  have hlog_ge : 1 ≤ Real.log (1 / ε) := by
    have hexp_le : Real.exp 1 ≤ 1 / ε := by rw [one_div]; simpa using inv_anti₀ hε₀ hε₁
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp_le
  have h1_add_le : 1 + max 0 (Real.log (1 / ε)) ≤ 2 * Real.log (1 / ε) := by
    rw [max_eq_right (zero_le_one.trans hlog_ge)]; linarith
  refine ⟨r, hrK, hr_le.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h1_add_le D) hC₀'.le).trans_eq ?_), hne, hexB, hinf⟩
  rw [mul_pow]; ring

/-- Discretization-uniform polylogarithmic-rank convolution block approximation under
`IsHausdorffAdmissible η Ω_τ' Ω_τ` in the strict admissibility regime `0 < η < 1`. -/
theorem conv_is_hss_uniform_of_isHausdorffAdmissible {D : ℕ} (hD : 1 ≤ D)
    {Ω Ω_τ Ω_τ' : Set (EuclideanSpace ℝ (Fin D))} (hΩ : IsCompact Ω)
    (hΩ_τ : Ω_τ ⊆ Ω) (hΩ_τ' : Ω_τ' ⊆ Ω) {k : EuclideanSpace ℝ (Fin D) → ℝ} {C₀ C₁ μ : ℝ}
    (hk : IsAsymptoticallySmoothOn D Set.univ k C₀ C₁ μ)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) (hadm : IsHausdorffAdmissible η Ω_τ' Ω_τ)
    (hsep : 0 < setMinDist Ω_τ' Ω_τ) {B_basis : ℝ} (hB : 0 ≤ B_basis) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : ℕ) (ψ : Fin K → EuclideanSpace ℝ (Fin D) → ℝ) (τ τ' : Finset (Fin K)),
        (∀ j : Fin K, IntegrableOn (ψ j) Ω volume) →
        (∑ i ∈ τ', (∫ x in Ω, ‖ψ i x‖) ^ 2) ≤ B_basis →
        (∑ j ∈ τ, (∫ y in Ω, ‖ψ j y‖) ^ 2) ≤ B_basis →
        (∀ j ∈ τ, ∀ y ∈ Ω, y ∉ Ω_τ → ψ j y = 0) →
        (∀ i ∈ τ', ∀ x ∈ Ω, x ∉ Ω_τ' → ψ i x = 0) →
        ∀ ε : ℝ, 0 < ε → ε ≤ (Real.exp 1)⁻¹ →
          ∃ r : ℕ, r ≤ K ∧ (r : ℝ) ≤ C * (Real.log (1 / ε)) ^ D ∧
            {B : Matrix (Fin K) (Fin K) ℝ | B.rank = r}.Nonempty ∧
            (∃ B : Matrix (Fin K) (Fin K) ℝ,
              B.rank = r ∧ ‖projClusterBlock τ τ' (convMatrix D K Ω k ψ) - B‖ ≤ ε) ∧
            sInf ((fun B : Matrix (Fin K) (Fin K) ℝ ↦
              ‖projClusterBlock τ τ' (convMatrix D K Ω k ψ) - B‖) '' {B | B.rank = r}) ≤ ε :=
  conv_is_hss_uniform hD hΩ hΩ_τ hΩ_τ' hk
    (div_pos hη₀ (sub_pos.mpr hη₁)) (hadm.toStrongAdmissible hη₀ hη₁) hsep hB

/-- For an asymptotically smooth convolution kernel `k` on a compact domain `Ω ⊆ ℝ^D` (`D ≥ 1`)
and integrable basis functions `ψ` whose cluster subsets `τ` and `τ'` are supported on separated
`η`-strongly admissible subdomains `Ω_τ, Ω_τ' ⊆ Ω`, there exists an `ε`-independent constant
`C > 0` such that for every tolerance `ε > 0`, the projected discretization block
`projClusterBlock τ τ' (convMatrix D K Ω k ψ)` admits an exact rank-`r` Frobenius approximant with
`r ≤ K` and `(r : ℝ) ≤ C * (1 + max 0 (Real.log (1 / ε))) ^ D`. -/
theorem conv_is_hss_forall_pos {D K : ℕ} (hD : 1 ≤ D)
    {Ω Ω_τ Ω_τ' : Set (EuclideanSpace ℝ (Fin D))} (hΩ : IsCompact Ω)
    (hΩ_τ : Ω_τ ⊆ Ω) (hΩ_τ' : Ω_τ' ⊆ Ω) {k : EuclideanSpace ℝ (Fin D) → ℝ} {C₀ C₁ μ : ℝ}
    (hk : IsAsymptoticallySmoothOn D Set.univ k C₀ C₁ μ)
    {ψ : Fin K → EuclideanSpace ℝ (Fin D) → ℝ} (hψ : ∀ j : Fin K, IntegrableOn (ψ j) Ω volume)
    {τ τ' : Finset (Fin K)} (hsupp_τ : ∀ j ∈ τ, ∀ y ∈ Ω, y ∉ Ω_τ → ψ j y = 0)
    (hsupp_τ' : ∀ i ∈ τ', ∀ x ∈ Ω, x ∉ Ω_τ' → ψ i x = 0)
    {η : ℝ} (hη : 0 < η) (hadm : IsStrongAdmissible η Ω_τ' Ω_τ)
    (hsep : 0 < setMinDist Ω_τ' Ω_τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ r : ℕ, r ≤ K ∧ (r : ℝ) ≤ C * (1 + max 0 (Real.log (1 / ε))) ^ D ∧
        {B : Matrix (Fin K) (Fin K) ℝ | B.rank = r}.Nonempty ∧
        (∃ B : Matrix (Fin K) (Fin K) ℝ,
          B.rank = r ∧ ‖projClusterBlock τ τ' (convMatrix D K Ω k ψ) - B‖ ≤ ε) ∧
        sInf ((fun B : Matrix (Fin K) (Fin K) ℝ ↦
          ‖projClusterBlock τ τ' (convMatrix D K Ω k ψ) - B‖) '' {B | B.rank = r}) ≤ ε := by
  let B_basis : ℝ :=
    max (∑ i ∈ τ', (∫ x in Ω, ‖ψ i x‖) ^ 2) (∑ j ∈ τ, (∫ y in Ω, ‖ψ j y‖) ^ 2)
  have hB : 0 ≤ B_basis :=
    le_max_of_le_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  obtain ⟨C, hC, hall⟩ :=
    conv_is_hss_uniform_forall_pos hD hΩ hΩ_τ hΩ_τ' hk hη hadm hsep hB
  exact ⟨C, hC, hall K ψ τ τ' hψ (le_max_left _ _) (le_max_right _ _) hsupp_τ hsupp_τ'⟩

/-- Polylogarithmic-rank `O((log(1 / ε)) ^ D)` Frobenius approximation of the projected
discretization block `projClusterBlock τ τ' (convMatrix D K Ω k ψ)` for tolerances
`0 < ε ≤ (Real.exp 1)⁻¹` on strongly `η`-admissible separated clusters. -/
theorem conv_is_hss {D K : ℕ} (hD : 1 ≤ D)
    {Ω Ω_τ Ω_τ' : Set (EuclideanSpace ℝ (Fin D))} (hΩ : IsCompact Ω)
    (hΩ_τ : Ω_τ ⊆ Ω) (hΩ_τ' : Ω_τ' ⊆ Ω) {k : EuclideanSpace ℝ (Fin D) → ℝ} {C₀ C₁ μ : ℝ}
    (hk : IsAsymptoticallySmoothOn D Set.univ k C₀ C₁ μ)
    {ψ : Fin K → EuclideanSpace ℝ (Fin D) → ℝ} (hψ : ∀ j : Fin K, IntegrableOn (ψ j) Ω volume)
    {τ τ' : Finset (Fin K)} (hsupp_τ : ∀ j ∈ τ, ∀ y ∈ Ω, y ∉ Ω_τ → ψ j y = 0)
    (hsupp_τ' : ∀ i ∈ τ', ∀ x ∈ Ω, x ∉ Ω_τ' → ψ i x = 0)
    {η : ℝ} (hη : 0 < η) (hadm : IsStrongAdmissible η Ω_τ' Ω_τ)
    (hsep : 0 < setMinDist Ω_τ' Ω_τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ (Real.exp 1)⁻¹ →
      ∃ r : ℕ, r ≤ K ∧ (r : ℝ) ≤ C * (Real.log (1 / ε)) ^ D ∧
        {B : Matrix (Fin K) (Fin K) ℝ | B.rank = r}.Nonempty ∧
        (∃ B : Matrix (Fin K) (Fin K) ℝ,
          B.rank = r ∧ ‖projClusterBlock τ τ' (convMatrix D K Ω k ψ) - B‖ ≤ ε) ∧
        sInf ((fun B : Matrix (Fin K) (Fin K) ℝ ↦
          ‖projClusterBlock τ τ' (convMatrix D K Ω k ψ) - B‖) '' {B | B.rank = r}) ≤ ε := by
  let B_basis : ℝ :=
    max (∑ i ∈ τ', (∫ x in Ω, ‖ψ i x‖) ^ 2) (∑ j ∈ τ, (∫ y in Ω, ‖ψ j y‖) ^ 2)
  have hB : 0 ≤ B_basis :=
    le_max_of_le_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  obtain ⟨C, hC, hall⟩ :=
    conv_is_hss_uniform hD hΩ hΩ_τ hΩ_τ' hk hη hadm hsep hB
  exact ⟨C, hC, hall K ψ τ τ' hψ (le_max_left _ _) (le_max_right _ _) hsupp_τ hsupp_τ'⟩

/-- Continuous-basis specialization of `conv_is_hss` for basis functions `ψ j` continuous on the
compact domain `Ω`. -/
theorem conv_is_hss_continuousOn {D K : ℕ} (hD : 1 ≤ D)
    {Ω Ω_τ Ω_τ' : Set (EuclideanSpace ℝ (Fin D))} (hΩ : IsCompact Ω)
    (hΩ_τ : Ω_τ ⊆ Ω) (hΩ_τ' : Ω_τ' ⊆ Ω) {k : EuclideanSpace ℝ (Fin D) → ℝ} {C₀ C₁ μ : ℝ}
    (hk : IsAsymptoticallySmoothOn D Set.univ k C₀ C₁ μ)
    {ψ : Fin K → EuclideanSpace ℝ (Fin D) → ℝ} (hψ : ∀ j : Fin K, ContinuousOn (ψ j) Ω)
    {τ τ' : Finset (Fin K)} (hsupp_τ : ∀ j ∈ τ, ∀ y ∈ Ω, y ∉ Ω_τ → ψ j y = 0)
    (hsupp_τ' : ∀ i ∈ τ', ∀ x ∈ Ω, x ∉ Ω_τ' → ψ i x = 0)
    {η : ℝ} (hη : 0 < η) (hadm : IsStrongAdmissible η Ω_τ' Ω_τ)
    (hsep : 0 < setMinDist Ω_τ' Ω_τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ (Real.exp 1)⁻¹ →
      ∃ r : ℕ, r ≤ K ∧ (r : ℝ) ≤ C * (Real.log (1 / ε)) ^ D ∧
        {B : Matrix (Fin K) (Fin K) ℝ | B.rank = r}.Nonempty ∧
        (∃ B : Matrix (Fin K) (Fin K) ℝ,
          B.rank = r ∧ ‖projClusterBlock τ τ' (convMatrix D K Ω k ψ) - B‖ ≤ ε) ∧
        sInf ((fun B : Matrix (Fin K) (Fin K) ℝ ↦
          ‖projClusterBlock τ τ' (convMatrix D K Ω k ψ) - B‖) '' {B | B.rank = r}) ≤ ε :=
  conv_is_hss hD hΩ hΩ_τ hΩ_τ' hk (fun j ↦ (hψ j).integrableOn_compact hΩ)
    hsupp_τ hsupp_τ' hη hadm hsep

/-- Polylogarithmic-rank convolution block approximation under `IsHausdorffAdmissible η Ω_τ' Ω_τ`
in the strict admissibility regime `0 < η < 1`. -/
theorem conv_is_hss_of_isHausdorffAdmissible {D K : ℕ} (hD : 1 ≤ D)
    {Ω Ω_τ Ω_τ' : Set (EuclideanSpace ℝ (Fin D))} (hΩ : IsCompact Ω)
    (hΩ_τ : Ω_τ ⊆ Ω) (hΩ_τ' : Ω_τ' ⊆ Ω) {k : EuclideanSpace ℝ (Fin D) → ℝ} {C₀ C₁ μ : ℝ}
    (hk : IsAsymptoticallySmoothOn D Set.univ k C₀ C₁ μ)
    {ψ : Fin K → EuclideanSpace ℝ (Fin D) → ℝ} (hψ : ∀ j : Fin K, IntegrableOn (ψ j) Ω volume)
    {τ τ' : Finset (Fin K)} (hsupp_τ : ∀ j ∈ τ, ∀ y ∈ Ω, y ∉ Ω_τ → ψ j y = 0)
    (hsupp_τ' : ∀ i ∈ τ', ∀ x ∈ Ω, x ∉ Ω_τ' → ψ i x = 0)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) (hadm : IsHausdorffAdmissible η Ω_τ' Ω_τ)
    (hsep : 0 < setMinDist Ω_τ' Ω_τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ (Real.exp 1)⁻¹ →
      ∃ r : ℕ, r ≤ K ∧ (r : ℝ) ≤ C * (Real.log (1 / ε)) ^ D ∧
        {B : Matrix (Fin K) (Fin K) ℝ | B.rank = r}.Nonempty ∧
        (∃ B : Matrix (Fin K) (Fin K) ℝ,
          B.rank = r ∧ ‖projClusterBlock τ τ' (convMatrix D K Ω k ψ) - B‖ ≤ ε) ∧
        sInf ((fun B : Matrix (Fin K) (Fin K) ℝ ↦
          ‖projClusterBlock τ τ' (convMatrix D K Ω k ψ) - B‖) '' {B | B.rank = r}) ≤ ε :=
  conv_is_hss hD hΩ hΩ_τ hΩ_τ' hk hψ hsupp_τ hsupp_τ'
    (div_pos hη₀ (sub_pos.mpr hη₁)) (hadm.toStrongAdmissible hη₀ hη₁) hsep

private noncomputable def coord1Iso : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

private lemma dist_coord1_eq (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs]; rfl

private lemma le_setIntegral_of_ball_subset {S : Set (EuclideanSpace ℝ (Fin 1))}
    (hS : IsCompact S) (z₀ : EuclideanSpace ℝ (Fin 1)) (r c : ℝ) (hr : 0 < r) (hc : 0 < c)
    (hball : Metric.ball z₀ r ⊆ S) {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : IntegrableOn g S volume) (hge : ∀ z ∈ S, c ≤ g z) :
    volume.real (Metric.ball z₀ r) * c ≤ ∫ z in S, g z ∧
      0 < volume.real (Metric.ball z₀ r) * c := by
  have hfin := ((measure_mono hball).trans_lt (hS.measure_lt_top (μ := volume))).ne
  have hvol : 0 < volume.real (Metric.ball z₀ r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume z₀ hr).ne' hfin
  refine ⟨?_, mul_pos hvol hc⟩
  calc
    volume.real (Metric.ball z₀ r) * c = ∫ _ in Metric.ball z₀ r, c := by
      rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ z in Metric.ball z₀ r, g z := setIntegral_mono_on (integrableOn_const (C := c) hfin)
        (hg.mono_set hball) Metric.isOpen_ball.measurableSet fun z hz ↦ hge z (hball hz)
    _ ≤ ∫ z in S, g z := by
        refine setIntegral_mono_set hg ?_ (Filter.Eventually.of_forall fun _ hz ↦ hball hz)
        filter_upwards [ae_restrict_mem hS.isClosed.measurableSet] with z hz
        dsimp only [Pi.zero_apply]; linarith [hge z hz]

private lemma cauchy_interval_setup :
    let f : ℝ → EuclideanSpace ℝ (Fin 1) := coord1Iso.symm
    let Ω_τ' : Set (EuclideanSpace ℝ (Fin 1)) := f '' Set.Icc 0 1
    let Ω_τ : Set (EuclideanSpace ℝ (Fin 1)) := f '' Set.Icc 3 4
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := f '' (Set.Icc 0 1 ∪ Set.Icc 3 4)
    let ψ₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ max 0 (min 1 (2 - x 0))
    let ψ₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ max 0 (min 1 (y 0 - 2))
    IsCompact Ω ∧ Ω_τ ⊆ Ω ∧ Ω_τ' ⊆ Ω ∧
      ContinuousOn ψ₀ Ω ∧ ContinuousOn ψ₁ Ω ∧
      (∀ y ∈ Ω, y ∉ Ω_τ → ψ₁ y = 0) ∧
      (∀ x ∈ Ω, x ∉ Ω_τ' → ψ₀ x = 0) ∧
      (∫ x in Ω, ‖ψ₀ x‖) ≤ 1 ∧ (∫ y in Ω, ‖ψ₁ y‖) ≤ 1 ∧
      IsStrongAdmissible (1 / 2) Ω_τ' Ω_τ ∧
      IsHausdorffAdmissible (1 / 2) Ω_τ' Ω_τ ∧
      0 < setMinDist Ω_τ' Ω_τ ∧
      (∫ x in Ω, ∫ y in Ω, ((x - y) 0)⁻¹ * ψ₀ x * ψ₁ y) ≠ 0 := by
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := coord1Iso.symm
  have hf : ∀ t : ℝ, (f t) 0 = t := coord1Iso.apply_symm_apply
  let Ω_τ' : Set (EuclideanSpace ℝ (Fin 1)) := f '' Set.Icc 0 1
  let Ω_τ : Set (EuclideanSpace ℝ (Fin 1)) := f '' Set.Icc 3 4
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := f '' (Set.Icc 0 1 ∪ Set.Icc 3 4)
  let ψ₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ max 0 (min 1 (2 - x 0))
  let ψ₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ max 0 (min 1 (y 0 - 2))
  have hΩ_eq : Ω = Ω_τ' ∪ Ω_τ := Set.image_union f _ _
  have hΩ_τ'_comp : IsCompact Ω_τ' := isCompact_Icc.image coord1Iso.symm.continuous
  have hΩ_τ_comp : IsCompact Ω_τ := isCompact_Icc.image coord1Iso.symm.continuous
  have hΩ_comp : IsCompact Ω := hΩ_eq ▸ hΩ_τ'_comp.union hΩ_τ_comp
  have hΩ_τ_sub : Ω_τ ⊆ Ω := hΩ_eq ▸ Set.subset_union_right
  have hΩ_τ'_sub : Ω_τ' ⊆ Ω := hΩ_eq ▸ Set.subset_union_left
  have hψ₀_cont : ContinuousOn ψ₀ Ω :=
    (continuous_const.max (continuous_const.min
      (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous))).continuousOn
  have hψ₁_cont : ContinuousOn ψ₁ Ω :=
    (continuous_const.max (continuous_const.min
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.sub continuous_const))).continuousOn
  have hψ₀_on : ∀ x ∈ Ω_τ', ψ₀ x = 1 := by
    rintro _ ⟨s, hs, rfl⟩; rw [Set.mem_Icc] at hs
    simp only [ψ₀, hf, min_eq_left (by linarith : 1 ≤ 2 - s), max_eq_right zero_le_one]
  have hψ₁_on : ∀ y ∈ Ω_τ, ψ₁ y = 1 := by
    rintro _ ⟨t, ht, rfl⟩; rw [Set.mem_Icc] at ht
    simp only [ψ₁, hf, min_eq_left (by linarith : 1 ≤ t - 2), max_eq_right zero_le_one]
  have hsupp_τ : ∀ y ∈ Ω, y ∉ Ω_τ → ψ₁ y = 0 := by
    intro y hy hy_not
    rcases (hΩ_eq ▸ hy).resolve_right hy_not with ⟨s, hs, rfl⟩; rw [Set.mem_Icc] at hs
    simp only [ψ₁, hf]; exact max_eq_left ((min_le_right 1 _).trans (by linarith))
  have hsupp_τ' : ∀ x ∈ Ω, x ∉ Ω_τ' → ψ₀ x = 0 := by
    intro x hx hx_not
    rcases (hΩ_eq ▸ hx).resolve_left hx_not with ⟨t, ht, rfl⟩; rw [Set.mem_Icc] at ht
    simp only [ψ₀, hf]; exact max_eq_left ((min_le_right 1 _).trans (by linarith))
  have hvol_unit : ∀ a b : ℝ, volume.real (f '' Set.Icc a b) = max (b - a) 0 := fun a b ↦ by
    have hmp : MeasurePreserving f volume volume :=
      (PiLp.volume_preserving_toLp (Fin 1)).comp
        (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
    have hpre : f ⁻¹' (f '' Set.Icc a b) = Set.Icc a b :=
      coord1Iso.symm.injective.preimage_image _
    have hmeas : NullMeasurableSet (f '' Set.Icc a b) volume :=
      (isCompact_Icc.image coord1Iso.symm.continuous).isClosed.measurableSet.nullMeasurableSet
    rw [Measure.real_def, ← hmp.measure_preimage hmeas, hpre, Real.volume_Icc,
      ENNReal.toReal_ofReal']
  have hvol_τ' : volume.real Ω_τ' = 1 := by
    simpa [Ω_τ', f] using (hvol_unit 0 1).trans (by norm_num)
  have hvol_τ : volume.real Ω_τ = 1 := by
    simpa [Ω_τ, f] using (hvol_unit 3 4).trans (by norm_num)
  have hint_ψ₀_le : (∫ x in Ω, ‖ψ₀ x‖) ≤ 1 := by
    have hnull : NullMeasurableSet Ω volume := hΩ_comp.isClosed.measurableSet.nullMeasurableSet
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hnull hΩ_τ'_sub
      (Filter.Eventually.of_forall fun x hx ↦ by simp [hsupp_τ' x hx.1 hx.2])]
    refine (setIntegral_mono_on ((hψ₀_cont.mono hΩ_τ'_sub).integrableOn_compact hΩ_τ'_comp).norm
      (integrableOn_const (C := (1 : ℝ)) (hΩ_τ'_comp.measure_lt_top (μ := volume)).ne)
      hΩ_τ'_comp.isClosed.measurableSet fun x hx ↦ ?_).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, hvol_τ', mul_one])
    rw [hψ₀_on x hx, norm_one]
  have hint_ψ₁_le : (∫ y in Ω, ‖ψ₁ y‖) ≤ 1 := by
    have hnull : NullMeasurableSet Ω volume := hΩ_comp.isClosed.measurableSet.nullMeasurableSet
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hnull hΩ_τ_sub
      (Filter.Eventually.of_forall fun y hy ↦ by simp [hsupp_τ y hy.1 hy.2])]
    refine (setIntegral_mono_on ((hψ₁_cont.mono hΩ_τ_sub).integrableOn_compact hΩ_τ_comp).norm
      (integrableOn_const (C := (1 : ℝ)) (hΩ_τ_comp.measure_lt_top (μ := volume)).ne)
      hΩ_τ_comp.isClosed.measurableSet fun y hy ↦ ?_).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, hvol_τ, mul_one])
    rw [hψ₁_on y hy, norm_one]
  have hx0 : f 0 ∈ Ω_τ' := ⟨0, Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hy3 : f 3 ∈ Ω_τ := ⟨3, Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, rfl⟩
  have hne_τ' : Ω_τ'.Nonempty := ⟨f 0, hx0⟩
  have hne_τ : Ω_τ.Nonempty := ⟨f 3, hy3⟩
  have hmin_ge : 2 ≤ setMinDist Ω_τ' Ω_τ := by
    rw [setMinDist_def]; refine le_csInf (hne_τ'.image2 hne_τ) ?_
    rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩; rw [Set.mem_Icc] at hs ht
    rw [dist_coord1_eq, hf, hf, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have hdiam_le : ∀ a : ℝ, Metric.diam (f '' Set.Icc a (a + 1)) ≤ 1 := fun a ↦ by
    refine Metric.diam_le_of_forall_dist_le zero_le_one ?_
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩; rw [Set.mem_Icc] at hs ht
    rw [dist_coord1_eq, hf, hf, abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
  have hmax_diam : max (Metric.diam Ω_τ') (Metric.diam Ω_τ) ≤ 1 :=
    max_le (by simpa [Ω_τ'] using hdiam_le 0)
      (by simpa [Ω_τ, show (3 : ℝ) + 1 = 4 by norm_num] using hdiam_le 3)
  have hadm_strong : IsStrongAdmissible (1 / 2) Ω_τ' Ω_τ :=
    (isStrongAdmissible_iff _ _ _).mpr
      ⟨hne_τ', hne_τ, hΩ_τ'_comp.isBounded, hΩ_τ_comp.isBounded, by linarith⟩
  have hadm_haus : IsHausdorffAdmissible (1 / 2) Ω_τ' Ω_τ := by
    rw [isHausdorffAdmissible_iff]
    refine ⟨hne_τ', hne_τ, hΩ_τ'_comp.isBounded, hΩ_τ_comp.isBounded, ?_⟩
    have hbdd : BddAbove ((fun x ↦ Metric.infDist x Ω_τ) '' Ω_τ') := by
      refine ⟨4, ?_⟩; rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩; rw [Set.mem_Icc] at hs
      refine (Metric.infDist_le_dist_of_mem hy3).trans ?_
      rw [dist_coord1_eq, hf, hf, abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
    have hinf2 : 2 ≤ Metric.infDist (f 0) Ω_τ := by
      rw [Metric.le_infDist hne_τ]; rintro _ ⟨t, ht, rfl⟩; rw [Set.mem_Icc] at ht
      rw [dist_coord1_eq, hf, hf, zero_sub, abs_neg, abs_of_nonneg (by linarith)]; linarith
    have hhd_ge : 2 ≤ setHausdorffDist Ω_τ' Ω_τ := by
      rw [setHausdorffDist_def]
      exact hinf2.trans ((le_csSup hbdd ⟨f 0, hx0, rfl⟩).trans (le_max_left _ _))
    linarith
  have hint_ne : (∫ x in Ω, ∫ y in Ω, ((x - y) 0)⁻¹ * ψ₀ x * ψ₁ y) ≠ 0 := by
    intro hzero
    have hnull : NullMeasurableSet Ω volume := hΩ_comp.isClosed.measurableSet.nullMeasurableSet
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hnull hΩ_τ'_sub
      (Filter.Eventually.of_forall fun x hx ↦ by simp [hsupp_τ' x hx.1 hx.2])] at hzero
    have hzero' : (∫ x in Ω_τ', ∫ y in Ω_τ, ((x - y) 0)⁻¹ * ψ₀ x * ψ₁ y) = 0 := by
      rw [← hzero]
      refine setIntegral_congr_fun hΩ_τ'_comp.isClosed.measurableSet fun x _ ↦
        (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hnull hΩ_τ_sub
          (Filter.Eventually.of_forall fun y hy ↦ by simp [hsupp_τ y hy.1 hy.2])).symm
    have hcongr_int : (∫ x in Ω_τ', ∫ y in Ω_τ, ((x - y) 0)⁻¹ * ψ₀ x * ψ₁ y) =
        -(∫ x in Ω_τ', ∫ y in Ω_τ, (y 0 - x 0)⁻¹) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun hΩ_τ'_comp.isClosed.measurableSet fun x hx ↦ ?_
      rw [← integral_neg]
      refine setIntegral_congr_fun hΩ_τ_comp.isClosed.measurableSet fun y hy ↦ ?_
      have hsub0 : (x - y) 0 = x 0 - y 0 := rfl
      rw [hsub0, hψ₀_on x hx, hψ₁_on y hy, mul_one, mul_one, ← inv_neg, neg_sub]
    have hB_τ'_sub : Metric.ball (f (1 / 2)) (1 / 4) ⊆ Ω_τ' := fun x hx ↦ by
      rw [Metric.mem_ball, dist_coord1_eq, hf, abs_sub_lt_iff] at hx
      exact ⟨x 0, Set.mem_Icc.mpr ⟨by linarith, by linarith⟩, coord1Iso.symm_apply_apply x⟩
    have hB_τ_sub : Metric.ball (f (7 / 2)) (1 / 4) ⊆ Ω_τ := fun y hy ↦ by
      rw [Metric.mem_ball, dist_coord1_eq, hf, abs_sub_lt_iff] at hy
      exact ⟨y 0, Set.mem_Icc.mpr ⟨by linarith, by linarith⟩, coord1Iso.symm_apply_apply y⟩
    let c_in : ℝ := volume.real (Metric.ball (f (7 / 2)) (1 / 4)) * (1 / 4)
    have hc_in_pos : 0 < c_in := by
      have hfin := ((measure_mono hB_τ_sub).trans_lt (hΩ_τ_comp.measure_lt_top (μ := volume))).ne
      exact mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne' hfin)
        (by norm_num)
    have hinner_ge : ∀ x ∈ Ω_τ', c_in ≤ ∫ y in Ω_τ, (y 0 - x 0)⁻¹ := fun x ⟨s, hs, heq⟩ ↦ by
      subst heq; rw [Set.mem_Icc] at hs
      have hcont_y : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 - (f s) 0)⁻¹) Ω_τ :=
        fun y ⟨t, ht, heqy⟩ ↦ by
          subst heqy; rw [Set.mem_Icc] at ht
          have hne_ts : f t 0 - (f s) 0 ≠ 0 := by rw [hf, hf]; linarith
          exact (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.sub
            continuous_const).continuousAt.inv₀ hne_ts).continuousWithinAt
      exact (le_setIntegral_of_ball_subset hΩ_τ_comp (f (7 / 2)) (1 / 4) (1 / 4)
        (by norm_num) (by norm_num) hB_τ_sub (hcont_y.integrableOn_compact hΩ_τ_comp)
        fun y ⟨t, ht, heqy⟩ ↦ by
          subst heqy; rw [Set.mem_Icc] at ht; rw [hf, hf]
          have hdiv := one_div_le_one_div_of_le (a := t - s) (b := 4) (by linarith) (by linarith)
          simpa [one_div] using hdiv).1
    have hsep_pair : ∀ x ∈ Ω_τ', ∀ y ∈ Ω_τ, 2 ≤ ‖x - y‖ := fun x hx y hy ↦
      hmin_ge.trans (norm_sub_ge_of_mem_closure (subset_closure hx) (subset_closure hy))
    have hint_outer : IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ ∫ y in Ω_τ, (y 0 - x 0)⁻¹) Ω_τ' volume := by
      refine IntegrableOn.congr_fun (integrableOn_outer_kernel_integral hΩ_τ'_comp hΩ_τ_comp
        hΩ_τ_comp.isClosed.measurableSet Set.Subset.rfl isAsymptoticallySmoothOn_inv_coord
        zero_lt_two hsep_pair
        (integrableOn_const (C := (1 : ℝ)) (hΩ_τ'_comp.measure_lt_top (μ := volume)).ne)
        (integrableOn_const (C := (1 : ℝ)) (hΩ_τ_comp.measure_lt_top (μ := volume)).ne)).neg
        (fun x _ ↦ ?_) hΩ_τ'_comp.isClosed.measurableSet
      dsimp only [Pi.neg_apply]; rw [← integral_neg]
      exact setIntegral_congr_fun hΩ_τ_comp.isClosed.measurableSet fun y _ ↦ by
        have hsub0 : (x - y) 0 = x 0 - y 0 := rfl
        rw [hsub0, mul_one, mul_one, ← inv_neg, neg_sub]
    obtain ⟨houter_ge, houter_pos⟩ := le_setIntegral_of_ball_subset hΩ_τ'_comp (f (1 / 2))
      (1 / 4) c_in (by norm_num) hc_in_pos hB_τ'_sub hint_outer hinner_ge
    linarith [hzero', hcongr_int]
  exact ⟨hΩ_comp, hΩ_τ_sub, hΩ_τ'_sub, hψ₀_cont, hψ₁_cont, hsupp_τ, hsupp_τ',
    hint_ψ₀_le, hint_ψ₁_le, hadm_strong, hadm_haus, by linarith, hint_ne⟩

/-- Concrete singular one-dimensional convolution setup with `k z = (z 0)⁻¹` on separated compact
intervals `[0, 1] ∪ [3, 4]` satisfying all hypotheses of `conv_is_hss`,
`conv_is_hss_continuousOn`, and `conv_is_hss_of_isHausdorffAdmissible` with a nonzero projected
off-diagonal discretization block. -/
theorem exists_conv_is_hss_witness :
    ∃ (Ω Ω_τ Ω_τ' : Set (EuclideanSpace ℝ (Fin 1)))
      (ψ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ),
      IsCompact Ω ∧ Ω_τ ⊆ Ω ∧ Ω_τ' ⊆ Ω ∧
      IsAsymptoticallySmoothOn 1 Set.univ (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0)⁻¹) 1 1 1 ∧
      (∀ j : Fin 2, ContinuousOn (ψ j) Ω) ∧
      (∀ j : Fin 2, IntegrableOn (ψ j) Ω volume) ∧
      (∀ j ∈ ({1} : Finset (Fin 2)), ∀ y ∈ Ω, y ∉ Ω_τ → ψ j y = 0) ∧
      (∀ i ∈ ({0} : Finset (Fin 2)), ∀ x ∈ Ω, x ∉ Ω_τ' → ψ i x = 0) ∧
      IsStrongAdmissible (1 / 2) Ω_τ' Ω_τ ∧
      IsHausdorffAdmissible (1 / 2) Ω_τ' Ω_τ ∧
      0 < setMinDist Ω_τ' Ω_τ ∧
      projClusterBlock {1} {0}
        (convMatrix 1 2 Ω (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0)⁻¹) ψ) ≠ 0 := by
  obtain ⟨hΩ_comp, hΩ_τ_sub, hΩ_τ'_sub, hψ₀_cont, hψ₁_cont, hsupp_τ1, hsupp_τ'0,
    _, _, hadm_strong, hadm_haus, hsep, hint_ne⟩ := cauchy_interval_setup
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := coord1Iso.symm
  let Ω_τ' : Set (EuclideanSpace ℝ (Fin 1)) := f '' Set.Icc 0 1
  let Ω_τ : Set (EuclideanSpace ℝ (Fin 1)) := f '' Set.Icc 3 4
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := f '' (Set.Icc 0 1 ∪ Set.Icc 3 4)
  let ψ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    ![fun x ↦ max 0 (min 1 (2 - x 0)), fun y ↦ max 0 (min 1 (y 0 - 2))]
  have hψ_contOn : ∀ j : Fin 2, ContinuousOn (ψ j) Ω := fun j ↦ by
    fin_cases j <;> [exact hψ₀_cont; exact hψ₁_cont]
  have hψ_int : ∀ j : Fin 2, IntegrableOn (ψ j) Ω volume := fun j ↦
    (hψ_contOn j).integrableOn_compact hΩ_comp
  have hsupp_τ : ∀ j ∈ ({1} : Finset (Fin 2)), ∀ y ∈ Ω, y ∉ Ω_τ → ψ j y = 0 := by
    intro j hj y hy hy_not; rw [Finset.mem_singleton] at hj; subst hj
    exact hsupp_τ1 y hy hy_not
  have hsupp_τ' : ∀ i ∈ ({0} : Finset (Fin 2)), ∀ x ∈ Ω, x ∉ Ω_τ' → ψ i x = 0 := by
    intro i hi x hx hx_not; rw [Finset.mem_singleton] at hi; subst hi
    exact hsupp_τ'0 x hx hx_not
  have hblock_ne : projClusterBlock {1} {0}
      (convMatrix 1 2 Ω (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0)⁻¹) ψ) ≠ 0 := by
    intro hzero
    have h01 : projClusterBlock {1} {0}
        (convMatrix 1 2 Ω (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0)⁻¹) ψ) 0 1 = 0 := by
      rw [hzero]; rfl
    rw [projClusterBlock_apply] at h01
    simp only [Finset.mem_singleton, and_self, ↓reduceIte, convMatrix_apply, ψ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
    exact hint_ne h01
  exact ⟨Ω, Ω_τ, Ω_τ', ψ, hΩ_comp, hΩ_τ_sub, hΩ_τ'_sub, isAsymptoticallySmoothOn_inv_coord,
    hψ_contOn, hψ_int, hsupp_τ, hsupp_τ', hadm_strong, hadm_haus, hsep, hblock_ne⟩

/-- Discretization-uniform asymptotic non-degenerate witness on `[0, 1] ∪ [3, 4]` with
`B_basis = 1`: for every `n ≥ 1` (`K = 2 * n`) with `n` equal-weight scaled continuous basis
functions `(1 / n) • ψ₀` on `Ω_τ'` and `(1 / n) • ψ₁` on `Ω_τ`, a single constant `C > 0`
independent of `n` and `ε` governs the rank bound `r ≤ min (2 * n) (C * log(1 / ε))` (strictly
smaller than `2 * n` once `n` exceeds `C * log(1 / ε)`), while the projected off-diagonal
Cauchy block `projClusterBlock τ τ' (convMatrix 1 (2 * n) Ω k ψ)` is nonzero for every `n ≥ 1`. -/
theorem exists_conv_is_hss_uniform_witness :
    ∃ (Ω Ω_τ Ω_τ' : Set (EuclideanSpace ℝ (Fin 1))) (C : ℝ),
      IsCompact Ω ∧ Ω_τ ⊆ Ω ∧ Ω_τ' ⊆ Ω ∧
      IsAsymptoticallySmoothOn 1 Set.univ (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0)⁻¹) 1 1 1 ∧
      IsStrongAdmissible (1 / 2) Ω_τ' Ω_τ ∧
      IsHausdorffAdmissible (1 / 2) Ω_τ' Ω_τ ∧
      0 < setMinDist Ω_τ' Ω_τ ∧
      0 < C ∧
      ∀ n : ℕ, 1 ≤ n →
        let K := 2 * n
        let ψ : Fin K → EuclideanSpace ℝ (Fin 1) → ℝ := fun idx z ↦
          if idx.1 < n then (1 / (n : ℝ)) * max 0 (min 1 (2 - z 0))
          else (1 / (n : ℝ)) * max 0 (min 1 (z 0 - 2))
        let τ' : Finset (Fin K) := Finset.univ.filter fun idx : Fin K ↦ idx.1 < n
        let τ : Finset (Fin K) := Finset.univ.filter fun idx : Fin K ↦ n ≤ idx.1
        (∀ j : Fin K, ContinuousOn (ψ j) Ω) ∧
        (∀ j : Fin K, IntegrableOn (ψ j) Ω volume) ∧
        (∑ i ∈ τ', (∫ x in Ω, ‖ψ i x‖) ^ 2) ≤ 1 ∧
        (∑ j ∈ τ, (∫ y in Ω, ‖ψ j y‖) ^ 2) ≤ 1 ∧
        (∀ j ∈ τ, ∀ y ∈ Ω, y ∉ Ω_τ → ψ j y = 0) ∧
        (∀ i ∈ τ', ∀ x ∈ Ω, x ∉ Ω_τ' → ψ i x = 0) ∧
        projClusterBlock τ τ'
          (convMatrix 1 K Ω (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0)⁻¹) ψ) ≠ 0 ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ (Real.exp 1)⁻¹ →
          ∃ r : ℕ, r ≤ K ∧ (r : ℝ) ≤ C * Real.log (1 / ε) ∧
            (C * Real.log (1 / ε) < (K : ℝ) → r < K) ∧
            {B : Matrix (Fin K) (Fin K) ℝ | B.rank = r}.Nonempty ∧
            (∃ B : Matrix (Fin K) (Fin K) ℝ,
              B.rank = r ∧
              ‖projClusterBlock τ τ'
                (convMatrix 1 K Ω (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0)⁻¹) ψ) - B‖ ≤ ε) ∧
            sInf ((fun B : Matrix (Fin K) (Fin K) ℝ ↦
              ‖projClusterBlock τ τ'
                (convMatrix 1 K Ω (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0)⁻¹) ψ) - B‖) ''
              {B | B.rank = r}) ≤ ε := by
  obtain ⟨hΩ_comp, hΩ_τ_sub, hΩ_τ'_sub, hψ₀_cont, hψ₁_cont, hsupp_τ1, hsupp_τ'0,
    hint_ψ₀_le, hint_ψ₁_le, hadm_strong, hadm_haus, hsep, hint_ne⟩ := cauchy_interval_setup
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := coord1Iso.symm
  let Ω_τ' : Set (EuclideanSpace ℝ (Fin 1)) := f '' Set.Icc 0 1
  let Ω_τ : Set (EuclideanSpace ℝ (Fin 1)) := f '' Set.Icc 3 4
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := f '' (Set.Icc 0 1 ∪ Set.Icc 3 4)
  let ψ₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ max 0 (min 1 (2 - x 0))
  let ψ₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ max 0 (min 1 (y 0 - 2))
  obtain ⟨C, hC_pos, hall⟩ :=
    conv_is_hss_uniform (D := 1) le_rfl hΩ_comp hΩ_τ_sub hΩ_τ'_sub
      isAsymptoticallySmoothOn_inv_coord (by norm_num : (0 : ℝ) < 1 / 2)
      hadm_strong hsep (B_basis := 1) zero_le_one
  refine ⟨Ω, Ω_τ, Ω_τ', C, hΩ_comp, hΩ_τ_sub, hΩ_τ'_sub, isAsymptoticallySmoothOn_inv_coord,
    hadm_strong, hadm_haus, hsep, hC_pos, fun n hn ↦ ?_⟩
  dsimp only
  set K := 2 * n
  let ψ : Fin K → EuclideanSpace ℝ (Fin 1) → ℝ := fun idx z ↦
    if idx.1 < n then (1 / (n : ℝ)) * ψ₀ z else (1 / (n : ℝ)) * ψ₁ z
  let τ' : Finset (Fin K) := Finset.univ.filter fun idx : Fin K ↦ idx.1 < n
  let τ : Finset (Fin K) := Finset.univ.filter fun idx : Fin K ↦ n ≤ idx.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hψ_contOn : ∀ j : Fin K, ContinuousOn (ψ j) Ω := fun j ↦ by
    by_cases hj : j.1 < n
    · have hfun : ψ j = fun z ↦ (1 / (n : ℝ)) * ψ₀ z := funext fun z ↦ by simp [ψ, hj]
      rw [hfun]; exact continuousOn_const.mul hψ₀_cont
    · have hfun : ψ j = fun z ↦ (1 / (n : ℝ)) * ψ₁ z := funext fun z ↦ by simp [ψ, hj]
      rw [hfun]; exact continuousOn_const.mul hψ₁_cont
  have hψ_int : ∀ j : Fin K, IntegrableOn (ψ j) Ω volume := fun j ↦
    (hψ_contOn j).integrableOn_compact hΩ_comp
  have hcard_τ' : τ'.card ≤ n := by
    let emb : Fin K ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    calc τ'.card = (τ'.map emb).card := (Finset.card_map emb).symm
      _ ≤ (Finset.range n).card := Finset.card_le_card fun m hm ↦ by
          rw [Finset.mem_map] at hm
          rcases hm with ⟨idx, hidx, rfl⟩
          rw [Finset.mem_filter] at hidx
          exact Finset.mem_range.mpr hidx.2
      _ = n := Finset.card_range n
  have hcard_τ : τ.card ≤ n := by
    let emb : Fin K ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    calc τ.card = (τ.map emb).card := (Finset.card_map emb).symm
      _ ≤ (Finset.Ico n (2 * n)).card := Finset.card_le_card fun m hm ↦ by
          rw [Finset.mem_map] at hm
          rcases hm with ⟨idx, hidx, rfl⟩
          rw [Finset.mem_filter] at hidx
          exact Finset.mem_Ico.mpr ⟨hidx.2, idx.2⟩
      _ = n := by rw [Nat.card_Ico]; omega
  have hnorm_τ' : (∑ i ∈ τ', (∫ x in Ω, ‖ψ i x‖) ^ 2) ≤ 1 := by
    have hterm : ∀ i ∈ τ', (∫ x in Ω, ‖ψ i x‖) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := fun i hi ↦ by
      rw [Finset.mem_filter] at hi
      have hint_eq : (∫ x in Ω, ‖ψ i x‖) = (1 / (n : ℝ)) * ∫ x in Ω, ‖ψ₀ x‖ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hΩ_comp.isClosed.measurableSet fun x _ ↦ ?_
        simp only [ψ, hi.2, ↓reduceIte, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
      rw [hint_eq]
      have hle1 : (1 / (n : ℝ)) * (∫ x in Ω, ‖ψ₀ x‖) ≤ 1 / (n : ℝ) :=
        mul_le_of_le_one_right (by positivity) hint_ψ₀_le
      exact pow_le_pow_left₀ (by positivity) hle1 2
    calc (∑ i ∈ τ', (∫ x in Ω, ‖ψ i x‖) ^ 2)
        ≤ ∑ _ ∈ τ', (1 / (n : ℝ)) ^ 2 := Finset.sum_le_sum hterm
      _ = (τ'.card : ℝ) * (1 / (n : ℝ)) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ (n : ℝ) * (1 / (n : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_τ') (by positivity)
      _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) hn_pos.le
  have hnorm_τ : (∑ j ∈ τ, (∫ y in Ω, ‖ψ j y‖) ^ 2) ≤ 1 := by
    have hterm : ∀ j ∈ τ, (∫ y in Ω, ‖ψ j y‖) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := fun j hj ↦ by
      rw [Finset.mem_filter] at hj
      have hj_not : ¬ (j.1 < n) := not_lt.mpr hj.2
      have hint_eq : (∫ y in Ω, ‖ψ j y‖) = (1 / (n : ℝ)) * ∫ y in Ω, ‖ψ₁ y‖ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hΩ_comp.isClosed.measurableSet fun y _ ↦ ?_
        simp only [ψ, hj_not, ↓reduceIte, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
      rw [hint_eq]
      have hle1 : (1 / (n : ℝ)) * (∫ y in Ω, ‖ψ₁ y‖) ≤ 1 / (n : ℝ) :=
        mul_le_of_le_one_right (by positivity) hint_ψ₁_le
      exact pow_le_pow_left₀ (by positivity) hle1 2
    calc (∑ j ∈ τ, (∫ y in Ω, ‖ψ j y‖) ^ 2)
        ≤ ∑ _ ∈ τ, (1 / (n : ℝ)) ^ 2 := Finset.sum_le_sum hterm
      _ = (τ.card : ℝ) * (1 / (n : ℝ)) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ (n : ℝ) * (1 / (n : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_τ) (by positivity)
      _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) hn_pos.le
  have hsupp_τ : ∀ j ∈ τ, ∀ y ∈ Ω, y ∉ Ω_τ → ψ j y = 0 := by
    intro j hj y hy hy_not; rw [Finset.mem_filter] at hj
    simp only [ψ, not_lt.mpr hj.2, ↓reduceIte]
    have h0 : ψ₁ y = 0 := hsupp_τ1 y hy hy_not
    rw [h0, mul_zero]
  have hsupp_τ' : ∀ i ∈ τ', ∀ x ∈ Ω, x ∉ Ω_τ' → ψ i x = 0 := by
    intro i hi x hx hx_not; rw [Finset.mem_filter] at hi
    simp only [ψ, hi.2, ↓reduceIte]
    have h0 : ψ₀ x = 0 := hsupp_τ'0 x hx hx_not
    rw [h0, mul_zero]
  have hblock_ne : projClusterBlock τ τ'
      (convMatrix 1 K Ω (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0)⁻¹) ψ) ≠ 0 := by
    intro hzero
    let i₀ : Fin K := ⟨0, by omega⟩
    let j₀ : Fin K := ⟨n, by omega⟩
    have hi₀ : i₀ ∈ τ' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
    have hj₀ : j₀ ∈ τ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    have hij_val : projClusterBlock τ τ'
        (convMatrix 1 K Ω (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0)⁻¹) ψ) i₀ j₀ = 0 := by
      rw [hzero]; rfl
    rw [projClusterBlock_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi₀, hj₀⟩ h,
      convMatrix_apply] at hij_val
    have hn0 : 0 < n := hn
    have hscaled : (∫ x in Ω, ∫ y in Ω, ((x - y) 0)⁻¹ * ψ i₀ x * ψ j₀ y) =
        (1 / (n : ℝ)) ^ 2 * (∫ x in Ω, ∫ y in Ω, ((x - y) 0)⁻¹ * ψ₀ x * ψ₁ y) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hΩ_comp.isClosed.measurableSet fun x _ ↦ ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hΩ_comp.isClosed.measurableSet fun y _ ↦ ?_
      simp only [ψ, i₀, j₀, hn0, ↓reduceIte, lt_self_iff_false]; ring
    rw [hscaled, mul_eq_zero] at hij_val
    rcases hij_val with hpow | hint0
    · exact pow_ne_zero 2 (one_div_ne_zero hn_pos.ne') hpow
    · exact hint_ne hint0
  refine ⟨hψ_contOn, hψ_int, hnorm_τ', hnorm_τ, hsupp_τ, hsupp_τ', hblock_ne,
    fun ε hε₀ hε₁ ↦ ?_⟩
  obtain ⟨r, hrK, hr_le, hne, hexB, hinf⟩ :=
    hall K ψ τ τ' hψ_int hnorm_τ' hnorm_τ hsupp_τ hsupp_τ' ε hε₀ hε₁
  rw [pow_one] at hr_le
  refine ⟨r, hrK, hr_le, fun hlt ↦ ?_, hne, hexB, hinf⟩
  exact_mod_cast hr_le.trans_lt hlt

end LowRankApprox

end Papers.arxiv_2602_18248
