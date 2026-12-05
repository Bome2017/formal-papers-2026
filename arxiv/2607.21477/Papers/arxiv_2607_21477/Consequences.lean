module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Beckey, Fernando Granha Jeronimo, Pei
   Wu, "An Optimal Analysis of the Product Test", arXiv:2607.21477,
   https://arxiv.org/abs/2607.21477. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import Papers.arxiv_2607_21477.MainCurve

import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trace-Distance Soundness and Reciprocal Points

Formalization of Section 8 (`sec:consequences`) of *An Optimal Analysis of the Product Test*
(`arXiv:2607.21477`): pure-state trace-distance soundness of the product test, the
high-overlap quadratic simplification `1 - δ² + δ⁴`, and the exact evaluation at reciprocal
points `ω = 1 / d` realized by maximally entangled states.

## Main results

* `Papers.arxiv_2607_21477.traceDistance_pureState_eq`:
  `traceDistance (pureState ψ) (pureState φ) = √(1 - |⟨ψ|φ⟩|²)` for unit pure states.
* `Papers.arxiv_2607_21477.productTestProb_le_of_traceDistance_ge`:
  trace-distance soundness `PT_n(|ψ⟩) ≤ (1 + s(1 - δ²)) / 2`.
* `Papers.arxiv_2607_21477.half_one_add_cappedCollisionProb_traceDistance_small`:
  for `0 ≤ δ ≤ 1 / √2`, `(1 + s(1 - δ²)) / 2 = 1 - δ² + δ⁴`.
* `Papers.arxiv_2607_21477.ptWorstCase_inv_nat`:
  `PT_n(1 / d) = (1 + 1 / d) / 2` for all `n ≥ 2` and `d ≥ 1`.
* `Papers.arxiv_2607_21477.maxEntangled_overlap_and_productTestProb`:
  `Cslib.Quantum.maxEntangled (Fin d)` realizes overlap `1 / d` and acceptance `(1 + 1 / d) / 2`.
-/

public section

namespace Papers.arxiv_2607_21477

open Finset Matrix Cslib.Quantum
open scoped MatrixOrder ComplexOrder

/-- **Pure-state trace distance formula** (Section 8, `sec:consequences`): for any two unit
vectors `ψ, φ ∈ ℂ^ι`, `traceDistance (pureState ψ) (pureState φ) = √(1 - |⟨ψ|φ⟩|²)`. -/
theorem traceDistance_pureState_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    traceDistance (pureState ψ) (pureState φ) = Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
  have hfid : rootFidelity (pureState ψ) (pureState φ) = ‖inner ℂ ψ φ‖ := by
    have hsqrt_pure (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) :
        CFC.sqrt (pureState v) = pureState v :=
      CFC.sqrt_unique (pureState_mul_self_of_norm_eq_one v hv) (posSemidef_pureState v).nonneg
    rw [rootFidelity, hsqrt_pure ψ hψ, hsqrt_pure φ hφ]
    have hmul : pureState ψ * pureState φ =
        inner ℂ ψ φ • vecMulVec ψ.ofLp (star φ.ofLp) := by
      ext i j
      simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, vecMulVec_apply,
        Pi.star_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      calc
        ∑ k : ι, ψ.ofLp i * star (ψ.ofLp k) * (φ.ofLp k * star (φ.ofLp j))
          = (∑ k : ι, φ.ofLp k * star (ψ.ofLp k)) * (ψ.ofLp i * star (φ.ofLp j)) := by
              rw [sum_mul]
              refine sum_congr rfl fun k _ => by ring
        _ = _ := rfl
    rw [hmul, traceNorm_smul]
    have hv_tn : (vecMulVec ψ.ofLp (star φ.ofLp)).traceNorm = 1 := by
      let B : Matrix ι ι ℂ := vecMulVec ψ.ofLp (star φ.ofLp)
      have hgram : Bᴴ * B = pureState φ := by
        ext i j
        simp only [B, Matrix.mul_apply, conjTranspose_apply, vecMulVec_apply, pureState_apply,
          Pi.star_apply, star_mul', star_star]
        have hnormψ : ∑ k : ι, ψ.ofLp k * star (ψ.ofLp k) = 1 := by
          simpa only [Matrix.trace, diag_apply, pureState_apply] using
            (isDensityMatrix_pureState hψ).trace_eq_one
        calc
          ∑ k : ι, star (ψ.ofLp k) * φ.ofLp i * (ψ.ofLp k * star (φ.ofLp j))
            = (φ.ofLp i * star (φ.ofLp j)) * ∑ k : ι, ψ.ofLp k * star (ψ.ofLp k) := by
                rw [mul_sum]
                refine sum_congr rfl fun k _ => by ring
          _ = φ.ofLp i * star (φ.ofLp j) := by rw [hnormψ, mul_one]
      change (CFC.sqrt (Bᴴ * B)).trace.re = 1
      rw [hgram, hsqrt_pure φ hφ, (isDensityMatrix_pureState hφ).trace_eq_one, Complex.one_re]
    rw [hv_tn, mul_one]
  -- Upper bound via Fuchs–van de Graaf (`CslibFrontier`).
  have hub : traceDistance (pureState ψ) (pureState φ) ≤ Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
    rw [← hfid]
    exact traceDistance_le_sqrt_one_sub_rootFidelity_sq
      (isDensityMatrix_pureState hψ) (isDensityMatrix_pureState hφ)
  apply le_antisymm hub
  let s : ℝ := Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2)
  have hs_nn : 0 ≤ 1 - ‖inner ℂ ψ φ‖ ^ 2 := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) ψ φ
    rw [hψ, hφ, mul_one] at hcs
    nlinarith [norm_nonneg (inner ℂ ψ φ)]
  by_cases hs0 : s = 0
  · rw [show Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) = 0 from hs0]
    exact traceDistance_nonneg _ _
  have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
  -- Orthonormal basis `{ψ, e₂}` of `span {ψ, φ}` with `φ = c • ψ + s • e₂`.
  let c : ℂ := inner ℂ ψ φ
  have hc_sq : 1 - ‖c‖ ^ 2 = s ^ 2 := (Real.sq_sqrt hs_nn).symm
  let w : EuclideanSpace ℂ ι := φ - c • ψ
  have hinner_ψw : inner ℂ ψ w = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
    simp [c]
  have hnorm_w_sq : ‖w‖ ^ 2 = s ^ 2 := by
    apply Complex.ofReal_injective
    have hself : ((‖w‖ ^ 2 : ℝ) : ℂ) = inner ℂ w w := by
      rw [Complex.ofReal_pow]
      simpa only [Complex.coe_algebraMap] using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w).symm
    rw [hself, ← hc_sq]
    dsimp only [w]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      hψ, hφ]
    have hcc : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    have hinner_φψ : inner ℂ φ ψ = starRingEnd ℂ c := (inner_conj_symm φ ψ).symm
    rw [hinner_φψ, show inner ℂ ψ φ = c from rfl, hcc]
    simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one]
    push_cast
    ring
  have hnorm_w : ‖w‖ = s := (sq_eq_sq₀ (norm_nonneg _) hs_pos.le).mp hnorm_w_sq
  let e₂ : EuclideanSpace ℂ ι := ((s⁻¹ : ℝ) : ℂ) • w
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), hnorm_w,
      inv_mul_cancel₀ hs_pos.ne']
  have he_orth : inner ℂ ψ e₂ = 0 := by
    rw [inner_smul_right, hinner_ψw, mul_zero]
  have he_orth' : inner ℂ e₂ ψ = 0 := by
    rw [← inner_conj_symm, he_orth, map_zero]
  -- Top eigenvector `v = ((1 + s) ψ - c̄ e₂) / √(2 (1 + s))` of `|ψ⟩⟨ψ| - |φ⟩⟨φ|`.
  let α : ℝ := Real.sqrt (2 * (1 + s))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by linarith)
  let v : EuclideanSpace ℂ ι :=
    ((α⁻¹ : ℝ) : ℂ) • (((1 + s : ℝ) : ℂ) • ψ - (starRingEnd ℂ c) • e₂)
  have hα2 : α ^ 2 = 2 * (1 + s) := Real.sq_sqrt (by linarith)
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      apply Complex.ofReal_injective
      have hself : ((‖v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v v := by
        rw [Complex.ofReal_pow]
        simpa only [Complex.coe_algebraMap] using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).symm
      rw [hself]
      dsimp only [v]
      rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, hψ, norm_smul, he₂_norm, mul_one, RCLike.norm_conj,
        hinner_ψw, he_orth']
      simp only [Complex.conj_ofReal, Complex.coe_algebraMap, Complex.ofReal_one, one_pow,
        mul_one, mul_zero, sub_zero, zero_sub]
      have hαinv : (((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ)) = ((2 * (1 + s) : ℝ) : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by linarith), Complex.ofReal_inv]
      have hcsq : ((‖c‖ : ℂ) ^ 2) = 1 - ((s : ℂ) ^ 2) := by
        have : ‖c‖ ^ 2 = 1 - s ^ 2 := by linarith
        rw [← Complex.ofReal_pow, this]
        push_cast
        rfl
      have hden : ((2 * (1 + s) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (by linarith : 2 * (1 + s) ≠ 0)
      calc
        ((α⁻¹ : ℝ) : ℂ) * (((α⁻¹ : ℝ) : ℂ) *
            (((1 + s : ℝ) : ℂ) * ((1 + s : ℝ) : ℂ) - -((‖c‖ : ℂ) ^ 2)))
          = (((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ)) *
              (((1 + s : ℝ) : ℂ) * ((1 + s : ℝ) : ℂ) + ((‖c‖ : ℂ) ^ 2)) := by ring
        _ = ((2 * (1 + s) : ℝ) : ℂ)⁻¹ * ((2 * (1 + s) : ℝ) : ℂ) := by
              rw [hαinv, hcsq]
              congr 1
              push_cast
              ring
        _ = 1 := inv_mul_cancel₀ hden
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg v])
  -- Two-outcome POVM `{|v⟩⟨v|, I - |v⟩⟨v|}` witnesses the lower bound `s ≤ D(|ψ⟩⟨ψ|, |φ⟩⟨φ|)`.
  let P : Matrix ι ι ℂ := pureState v
  have hP_herm : P.IsHermitian := (posSemidef_pureState v).isHermitian
  have hP_sq : P * P = P := pureState_mul_self_of_norm_eq_one v hv_norm
  have h1subP : (1 - P).PosSemidef := by
    have h : 1 - P = (1 - P)ᴴ * (1 - P) := by
      rw [conjTranspose_sub, conjTranspose_one, hP_herm.eq, sub_mul, mul_sub, mul_sub,
        Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hP_sq]
      abel
    rw [h]
    exact posSemidef_conjTranspose_mul_self _
  let M : POVM Bool ι :=
    { effect := fun b => bif b then 1 - P else P
      posSemidef := fun b => by
        cases b with
        | false => exact posSemidef_pureState v
        | true => exact h1subP
      sum_effect := by rw [Fintype.sum_bool]; simp }
  have hbound := M.abs_sum_densityProb_sub_le_traceDistance {false}
    (isDensityMatrix_pureState hψ) (isDensityMatrix_pureState hφ)
  simp only [sum_singleton, POVM.densityProb_pureState] at hbound
  have hprob (u : EuclideanSpace ℂ ι) : M.prob u false = ‖inner ℂ v u‖ ^ 2 := by
    rw [POVM.prob]
    change (star u.ofLp ⬝ᵥ (pureState v *ᵥ u.ofLp)).re = ‖inner ℂ v u‖ ^ 2
    have hdot : star u.ofLp ⬝ᵥ (pureState v *ᵥ u.ofLp) = ((‖inner ℂ v u‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : star u.ofLp ⬝ᵥ (pureState v *ᵥ u.ofLp) = inner ℂ u v * inner ℂ v u := by
        simp only [dotProduct, mulVec, pureState_apply, EuclideanSpace.inner_eq_star_dotProduct,
          Pi.star_apply]
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun j _ => by ring
      rw [h1, ← inner_conj_symm u v, Complex.conj_mul', Complex.ofReal_pow]
    rw [hdot, Complex.ofReal_re]
  rw [hprob ψ, hprob φ] at hbound
  have hinner_vψ : inner ℂ v ψ = ((α⁻¹ * (1 + s) : ℝ) : ℂ) := by
    simp only [v, inner_smul_left, inner_sub_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
      hψ, he_orth', mul_zero, sub_zero, Complex.coe_algebraMap, Complex.ofReal_one, one_pow,
      mul_one, Complex.ofReal_mul]
  have hinner_vφ : inner ℂ v φ = ((α⁻¹ : ℝ) : ℂ) * c := by
    have hφ_eq : φ = c • ψ + ((s : ℝ) : ℂ) • e₂ := by
      ext i
      simp only [e₂, w, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hs_nz : (s : ℂ) ≠ 0 := by exact_mod_cast hs_pos.ne'
      calc
        φ.ofLp i = c * ψ.ofLp i + ((s : ℂ) * (s : ℂ)⁻¹) * (φ.ofLp i - c * ψ.ofLp i) := by
            rw [mul_inv_cancel₀ hs_nz]
            ring
        _ = _ := by push_cast; ring
    rw [hφ_eq]
    simp only [v, inner_smul_left, inner_smul_right, inner_add_right, inner_sub_left,
      Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply,
      inner_self_eq_norm_sq_to_K, hψ, he₂_norm, he_orth, he_orth', Complex.coe_algebraMap,
      Complex.ofReal_one, one_pow, mul_one, mul_zero]
    push_cast
    ring
  have hpψ : ‖inner ℂ v ψ‖ ^ 2 = (1 + s) / 2 := by
    rw [hinner_vψ, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hα_pos.le) (by linarith)), mul_pow,
      inv_pow, hα2]
    field_simp [show (1 + s : ℝ) ≠ 0 by linarith]
  have hpφ : ‖inner ℂ v φ‖ ^ 2 = (1 - s) / 2 := by
    rw [hinner_vφ, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le), inv_pow, hα2]
    have hc2 : ‖c‖ ^ 2 = (1 - s) * (1 + s) := by nlinarith
    rw [hc2]
    field_simp [show (1 + s : ℝ) ≠ 0 by linarith]
  rw [hpψ, hpφ] at hbound
  have hdiff : |(1 + s) / 2 - (1 - s) / 2| = s := by
    have hsub : (1 + s) / 2 - (1 - s) / 2 = s := by ring
    rw [hsub, abs_of_nonneg hs_pos.le]
  rwa [hdiff] at hbound

/-- **Trace-distance soundness** (Section 8, `sec:consequences`): if a unit `n`-partite state `ψ`
is at trace distance at least `δ ∈ [0, 1)` from every product state, then
`PT_n(|ψ⟩) ≤ (1 + s(1 - δ²)) / 2`. When `δ ≤ 1 / √2`, this equals `1 - δ² + δ⁴`. -/
theorem productTestProb_le_of_traceDistance_ge {n : ℕ} (hn : 1 ≤ n) {ι : Fin n → Type*}
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    {ψ : EuclideanSpace ℂ (∀ i : Fin n, ι i)} (hψ : ‖ψ‖ = 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hfar : ∀ v : ∀ i : Fin n, EuclideanSpace ℂ (ι i),
      (∀ i, ‖v i‖ = 1) → δ ≤ traceDistance (pureState ψ) (pureState (multiProdState v))) :
    productTestProb ψ ≤ (1 + cappedCollisionProb (1 - δ ^ 2)) / 2 := by
  have hov : productOverlap ψ ≤ 1 - δ ^ 2 := by
    have hι := nonempty_of_norm_multi_eq_one hψ
    obtain ⟨v, hv, heq⟩ := exists_productOverlap_eq hι ψ
    rw [← heq]
    have htd := hfar v hv
    rw [traceDistance_pureState_eq hψ (norm_multiProdState_of_unit hv)] at htd
    have hsq := (sq_le_sq₀ hδ0 (Real.sqrt_nonneg _)).mpr htd
    have hnn : 0 ≤ 1 - ‖inner ℂ ψ (multiProdState v)‖ ^ 2 := by
      have hcs := norm_inner_le_norm (𝕜 := ℂ) ψ (multiProdState v)
      rw [hψ, norm_multiProdState_of_unit hv, mul_one] at hcs
      nlinarith [norm_nonneg (inner ℂ ψ (multiProdState v))]
    rw [Real.sq_sqrt hnn] at hsq
    linarith
  exact productTestProb_le_of_overlap_le hn hψ hov

/-- In the high-overlap trace-distance regime `0 ≤ δ ≤ 1 / √2`, the bound
`(1 + s(1 - δ²)) / 2` simplifies to `1 - δ² + δ⁴` (rejection probability `≥ δ² (1 - δ²)`). -/
theorem half_one_add_cappedCollisionProb_traceDistance_small {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / Real.sqrt 2) :
    (1 + cappedCollisionProb (1 - δ ^ 2)) / 2 = 1 - δ ^ 2 + δ ^ 4 := by
  have hsq : δ ^ 2 ≤ 1 / 2 := by
    have h := (sq_le_sq₀ hδ0 (by positivity)).mpr hδ_le
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h
    exact h
  by_cases heq : δ ^ 2 = 1 / 2
  · have hhalf : 1 - δ ^ 2 = 1 / ((2 : ℕ) : ℝ) := by norm_num; linarith
    rw [hhalf, cappedCollisionProb_inv_nat (by omega)]
    have h4 : δ ^ 4 = (δ ^ 2) ^ 2 := by ring
    rw [h4, heq]
    norm_num
  · have hlo : (1 : ℝ) / ((1 : ℕ) + 1) < 1 - δ ^ 2 := by
      push_cast
      linarith [lt_of_le_of_ne hsq heq]
    have hhi : 1 - δ ^ 2 ≤ 1 / (1 : ℕ) := by
      push_cast
      linarith [sq_nonneg δ]
    rw [half_one_add_cappedCollisionProb_piece le_rfl hlo hhi]
    push_cast
    ring

/-- **Reciprocal points** (Section 8, `sec:consequences`): for every `n ≥ 2` and `d ≥ 1`,
`PT_n(1 / d) = (1 + 1 / d) / 2`, realized by `Cslib.Quantum.maxEntangled (Fin d)` tensored with
product states on any additional registers. -/
theorem ptWorstCase_inv_nat {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    ptWorstCase n (1 / (d : ℝ)) = (1 + 1 / (d : ℝ)) / 2 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  have hω0 : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hω1 : 1 / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd)
  rw [exact_product_test_curve hn hω0 hω1, cappedCollisionProb_inv_nat hd]

/-- The `d`-dimensional maximally entangled state `Cslib.Quantum.maxEntangled (Fin d)` attains
overlap `1 / d` and product-test acceptance `(1 + 1 / d) / 2`. -/
theorem maxEntangled_overlap_and_productTestProb {d : ℕ} (hd : 1 ≤ d) :
    productOverlap (ofBipartiteState (maxEntangled (Fin d))) = 1 / (d : ℝ) ∧
    productTestProb (ofBipartiteState (maxEntangled (Fin d))) = (1 + 1 / (d : ℝ)) / 2 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  have hket : Orthonormal ℂ (fun j : Fin d => ket j) := by
    rw [orthonormal_iff_ite]
    intro i j
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply]
  have hdecomp : maxEntangled (Fin d) =
      ∑ j : Fin d, ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) • prodState (ket j) (ket j) := by
    ext ⟨a, b⟩
    rw [maxEntangled_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, prodState_apply, ket_apply,
      Fintype.card_fin]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, sum_eq_single a]
      · rw [ite_eq_left rfl, mul_one, mul_one, one_div, Real.sqrt_inv]
      · intro j _ hja
        rw [ite_eq_right hja.symm, mul_zero, mul_zero]
      · intro h
        exact (h (mem_univ _)).elim
    · rw [ite_eq_right hab]
      refine (sum_eq_zero fun j _ => ?_).symm
      by_cases hja : a = j
      · subst hja
        rw [ite_eq_right (Ne.symm hab), mul_zero, mul_zero]
      · rw [ite_eq_right hja, zero_mul, mul_zero]
  have hlam_pos : ∀ _ : Fin d, (0 : ℝ) < 1 / (d : ℝ) := fun _ => by positivity
  have hlam_sum : ∑ _ : Fin d, (1 / (d : ℝ)) = 1 := by
    simp [hd_pos.ne']
  constructor
  · obtain ⟨j₀, hj₀_eq, _⟩ := bipartite_overlap_eq_max hket hket hlam_pos hlam_sum hdecomp
    exact hj₀_eq.symm
  · rw [bipartite_productTestProb_eq hket hket hlam_pos hlam_sum hdecomp]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

end Papers.arxiv_2607_21477

end
