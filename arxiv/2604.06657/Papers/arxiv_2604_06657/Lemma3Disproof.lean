module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanxi Zhang, Mingwu Yao, Qinghai Yang, Muyu
   Mei, "Network-Wide PAoI Guarantee in CF-mMIMO Networks with S&C Coexistence: A Unified
   Framework for Spatial Partitioning Toward xURLLC", arXiv:2604.06657 (v1),
   https://arxiv.org/abs/2604.06657. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2604_06657.ChannelModel
public import Papers.arxiv_2604_06657.DownlinkSinr

/-!
# Refutation of Lemma 3 (Downlink Deterministic Equivalent SINR, Eq. (15))

Machine-checked refutation under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of **Lemma 3** (`bare_jrnl.tex:971–976`, Eq. (15); Appendix C,
`bare_jrnl.tex:1511–1558`, Eqs. (23)–(28)) in `arXiv:2604.06657v1`:

- `deSinrFormula` and `deSinrFormula_eq_scalar` (matching `Eq. (29)`,
  `bare_jrnl.tex:1565`).
- `lemma3_false_pilot_contamination`: `M = 1`, `K = 2`, `τ_tr = 1` shared-pilot regime where
  `uatfSinr → 1 / 64` while `deSinrFormula → 8 / 1105` as `N → ∞`, because `Eq. (28)` omits the
  `O(N^2)` coherent pilot-contamination cross-term.
- `lemma3_false_single_user`: `M = 1`, `K = 1` single-user regime (where `D_i = D_k`
  unconditionally and there is zero pilot contamination), where `uatfSinr = Θ(N) → ∞` while
  `deSinrFormula ≤ 1` for all `N ≥ 1` due to `N`-scaling errors on the noise and variance terms.
- `lemma3_false_orthogonal_pilots`: `M = 1`, `K = 2`, `τ_tr = 2` orthonormal-pilot regime where
  `uatfSinr → ∞` while `deSinrFormula ≤ 1`.
-/

namespace Papers.arxiv_2604_06657

public section

open Filter

open scoped Topology

/-- Claimed downlink deterministic equivalent (DE) SINR formula from Lemma 3
(`bare_jrnl.tex:974`, Eq. (15)):
`ℵ / (1 / ℵ ∑_i Re(tr(D_i Λ_i⁻² (Λ_k + (ℵ / P) I))) - 1)`. -/
noncomputable def deSinrFormula (M K N τ_tr : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr P : ℝ) (k : Fin K) : ℝ :=
  ((M * N : ℕ) : ℝ) /
    ((1 / ((M * N : ℕ) : ℝ)) *
      ∑ i : Fin K,
        (Matrix.trace
          (lmmseDenomMat N l ψ ρ_tr i * (covChannelMat N l i)⁻¹ ^ 2 *
            (covChannelMat N l k +
              (((M * N : ℕ) : ℂ) / (P : ℂ)) •
                (1 : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)))).re
      - 1)

/-- Defining equation for `deSinrFormula`. -/
theorem deSinrFormula_def (M K N τ_tr : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr P : ℝ) (k : Fin K) :
    deSinrFormula M K N τ_tr l ψ ρ_tr P k =
      ((M * N : ℕ) : ℝ) /
        ((1 / ((M * N : ℕ) : ℝ)) *
          ∑ i : Fin K,
            (Matrix.trace
              (lmmseDenomMat N l ψ ρ_tr i * (covChannelMat N l i)⁻¹ ^ 2 *
                (covChannelMat N l k +
                  (((M * N : ℕ) : ℂ) / (P : ℂ)) •
                    (1 : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)))).re - 1) := (rfl)

/-- Closed-form scalar expansion of `deSinrFormula` matching Eq. (29) (`\label{p32}`,
`bare_jrnl.tex:1565`). -/
theorem deSinrFormula_eq_scalar {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    {ψ : Fin K → Fin τ_tr → ℂ} {ρ_tr P : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hl : ∀ m j, 0 < l m j) (k : Fin K) :
    deSinrFormula M K N τ_tr l ψ ρ_tr P k =
      ((M : ℝ) * (N : ℝ)) /
        ((1 / (M : ℝ)) * ∑ i : Fin K, ∑ m : Fin M,
            (lmmseDenom l ψ ρ_tr m i / (l m i) ^ 2) * (l m k + (M : ℝ) * (N : ℝ) / P) - 1) := by
  have hM0 : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have htrace (i : Fin K) :
      (Matrix.trace
        (lmmseDenomMat N l ψ ρ_tr i * (covChannelMat N l i)⁻¹ ^ 2 *
          (covChannelMat N l k +
            (((M * N : ℕ) : ℂ) / (P : ℂ)) •
              (1 : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)))).re =
        (N : ℝ) * ∑ m : Fin M,
          (lmmseDenom l ψ ρ_tr m i / (l m i) ^ 2) * (l m k + (M : ℝ) * (N : ℝ) / P) := by
    have hinv : (covChannelMat N l i)⁻¹ = Matrix.diagonal (fun p ↦ (l p.1 i : ℂ)⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [covChannelMat_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext p; exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hl p.1 i).ne')
    have hsum_mat :
        covChannelMat N l k +
            (((M * N : ℕ) : ℂ) / (P : ℂ)) •
              (1 : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) =
          Matrix.diagonal (fun p : Fin M × Fin N ↦
            ((l p.1 k + (M : ℝ) * (N : ℝ) / P : ℝ) : ℂ)) := by
      ext p q
      simp only [covChannelMat_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    rw [lmmseDenomMat_def, hinv, sq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      hsum_mat, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp only [Complex.re_sum]
    have hterm (p : Fin M × Fin N) :
        ((lmmseDenom l ψ ρ_tr p.1 i : ℂ) * ((l p.1 i : ℂ)⁻¹ * (l p.1 i : ℂ)⁻¹) *
          ((l p.1 k + (M : ℝ) * (N : ℝ) / P : ℝ) : ℂ)).re =
          (lmmseDenom l ψ ρ_tr p.1 i / (l p.1 i) ^ 2) * (l p.1 k + (M : ℝ) * (N : ℝ) / P) := by
      have hc : (lmmseDenom l ψ ρ_tr p.1 i : ℂ) * ((l p.1 i : ℂ)⁻¹ * (l p.1 i : ℂ)⁻¹) *
          ((l p.1 k + (M : ℝ) * (N : ℝ) / P : ℝ) : ℂ) =
          (((lmmseDenom l ψ ρ_tr p.1 i / (l p.1 i) ^ 2) *
            (l p.1 k + (M : ℝ) * (N : ℝ) / P) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hc, Complex.ofReal_re]
    simp_rw [hterm, Fintype.sum_prod_type]
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, mul_comm]
  rw [deSinrFormula_def]
  simp_rw [htrace]
  push_cast
  have hfac : (1 / ((M : ℝ) * (N : ℝ))) *
      ∑ i : Fin K, (N : ℝ) * ∑ m : Fin M,
        (lmmseDenom l ψ ρ_tr m i / (l m i) ^ 2) * (l m k + (M : ℝ) * (N : ℝ) / P) =
      (1 / (M : ℝ)) * ∑ i : Fin K, ∑ m : Fin M,
        (lmmseDenom l ψ ρ_tr m i / (l m i) ^ 2) * (l m k + (M : ℝ) * (N : ℝ) / P) := by
    simp_rw [← Finset.mul_sum]
    rw [← mul_assoc]
    congr 1
    field_simp [hM0, hN0]
  rw [hfac]

private lemma norm_vec2_one_zero : ‖!₂[(1 : ℝ), 0]‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

private lemma norm_vec2_two_zero : ‖!₂[(2 : ℝ), 0]‖ = 2 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
  rw [show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Disproof of Lemma 3 (`bare_jrnl.tex:971`, Eq. (15)) under pilot
contamination.** In a concrete `M = 1` AP, `K = 2` distinct-position users (`x₁ = (1, 0)`,
`x₂ = (2, 0)`), `τ_tr = 1` shared-pilot CF-mMIMO network with bounded path loss
`l_{mi} = min 1 ‖y_i‖⁻³` (`α = 3`), `P = 1`, `ρ_tr = 1`, as `N → ∞` (`ℵ = M * N → ∞`),
the true UatF SINR converges to `1 / 64` whereas Lemma 3's claimed deterministic equivalent
converges to `8 / 1105`, so their difference does not tend to `0`. -/
theorem lemma3_false_pilot_contamination :
    let M : ℕ := 1
    let K : ℕ := 2
    let τ_tr : ℕ := 1
    let α : ℝ := 3
    let ρ_tr : ℝ := 1
    let P : ℝ := 1
    let apPos : EuclideanSpace ℝ (Fin 2) := 0
    let uePos : Fin K → EuclideanSpace ℝ (Fin 2) := ![!₂[(1 : ℝ), 0], !₂[(2 : ℝ), 0]]
    let l : Fin M → Fin K → ℝ := fun _ i ↦ commPathLoss α ‖uePos i - apPos‖
    let ψ : Fin K → Fin τ_tr → ℂ := fun _ _ ↦ 1
    (2 < α ∧ 0 < P ∧ 0 < ρ_tr ∧ uePos 0 ≠ uePos 1 ∧ (∀ m i, 0 < l m i) ∧
      (∀ i, ∑ t : Fin τ_tr, ‖ψ i t‖ ^ 2 = 1)) ∧
    ¬ Tendsto (fun N : ℕ ↦
        uatfSinr M K N τ_tr l ψ ρ_tr P 0 - deSinrFormula M K N τ_tr l ψ ρ_tr P 0)
      atTop (nhds 0) := by
  intro M K τ_tr α ρ_tr P apPos uePos l ψ
  have hneq : uePos 0 ≠ uePos 1 := by
    intro h
    have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v : Fin 2 → ℝ)) h) 0
    simp [uePos] at h0
  have hl0 : l 0 0 = 1 := by
    simp only [l, uePos, apPos, sub_zero, Matrix.cons_val_zero, commPathLoss_def]
    rw [norm_vec2_one_zero]; norm_num
  have hl1 : l 0 1 = 1 / 8 := by
    simp only [l, uePos, apPos, sub_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      commPathLoss_def, α]
    rw [norm_vec2_two_zero]; norm_num
  have hl_pos : ∀ m i, 0 < l m i := by
    intro m i
    fin_cases m; fin_cases i
    · change 0 < l 0 0; rw [hl0]; norm_num
    · change 0 < l 0 1; rw [hl1]; norm_num
  have hψ_unit : ∀ i, ∑ t : Fin τ_tr, ‖ψ i t‖ ^ 2 = 1 := fun _ ↦ by simp [ψ, τ_tr]
  refine ⟨⟨by norm_num, by norm_num, by norm_num, hneq, hl_pos, hψ_unit⟩, ?_⟩
  have hpi : ∀ a b : Fin K, pilotInner ψ a b = 1 := fun _ _ ↦ by simp [pilotInner_def, ψ, τ_tr]
  have hd0 : lmmseDenom l ψ ρ_tr 0 0 = 17 / 8 := by
    rw [lmmseDenom_def]
    simp only [K, τ_tr, ρ_tr, Fin.sum_univ_two, hpi, norm_one, one_pow, mul_one, Nat.cast_one]
    rw [hl0, hl1]; norm_num
  have hd1 : lmmseDenom l ψ ρ_tr 0 1 = 17 / 8 := by
    rw [lmmseDenom_def]
    simp only [K, τ_tr, ρ_tr, Fin.sum_univ_two, hpi, norm_one, one_pow, mul_one, Nat.cast_one]
    rw [hl0, hl1]; norm_num
  have huatf (N : ℕ) (hN : 1 ≤ N) :
      uatfSinr M K N τ_tr l ψ ρ_tr P 0 =
        (N : ℝ) ^ 2 / ((64 : ℝ) * (N : ℝ) ^ 2 + (1105 / 8 : ℝ) * (N : ℝ) + 1105 / 8) := by
    rw [uatfSinr_eq_closedForm 0 hN (le_refl 1) one_pos hl_pos hψ_unit]
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    simp only [M, K, P, Nat.cast_one, one_mul, div_one, Fin.sum_univ_one, herase,
      Finset.sum_singleton, Fin.sum_univ_two, hpi, norm_one, one_pow]
    rw [hd0, hd1, hl0, hl1]
    ring
  have hde (N : ℕ) (hN : 1 ≤ N) :
      deSinrFormula M K N τ_tr l ψ ρ_tr P 0 =
        (N : ℝ) / ((1105 / 8 : ℝ) * (N : ℝ) + 1097 / 8) := by
    rw [deSinrFormula_eq_scalar (le_refl 1) hN hl_pos 0]
    simp only [K, Nat.cast_one, one_mul, div_one, Fin.sum_univ_two, Fin.sum_univ_one]
    rw [hd0, hd1, hl0, hl1]
    ring
  have hlim_uatf : Tendsto (fun N : ℕ ↦ uatfSinr M K N τ_tr l ψ ρ_tr P 0)
      atTop (nhds (1 / 64 : ℝ)) := by
    have hev : (fun N : ℕ ↦ uatfSinr M K N τ_tr l ψ ρ_tr P 0) =ᶠ[atTop]
        fun N : ℕ ↦ 1 / ((64 : ℝ) + (1105 / 8 : ℝ) * (N : ℝ)⁻¹ +
          (1105 / 8 : ℝ) * ((N : ℝ) ^ 2)⁻¹) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [huatf N hN]
      have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
      field_simp [hN0]
    refine Tendsto.congr' hev.symm ?_
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹) atTop (nhds 0) := by
      have := h1.mul h1
      simpa [sq, mul_inv] using this
    have hden : Tendsto (fun N : ℕ ↦
        (64 : ℝ) + (1105 / 8 : ℝ) * (N : ℝ)⁻¹ + (1105 / 8 : ℝ) * ((N : ℝ) ^ 2)⁻¹)
        atTop (nhds 64) := by
      simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul h1)).add
        (tendsto_const_nhds.mul h2)
    exact (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)
  have hlim_de : Tendsto (fun N : ℕ ↦ deSinrFormula M K N τ_tr l ψ ρ_tr P 0)
      atTop (nhds (8 / 1105 : ℝ)) := by
    have hev : (fun N : ℕ ↦ deSinrFormula M K N τ_tr l ψ ρ_tr P 0) =ᶠ[atTop]
        fun N : ℕ ↦ 1 / ((1105 / 8 : ℝ) + (1097 / 8 : ℝ) * (N : ℝ)⁻¹) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [hde N hN]
      have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
      field_simp [hN0]
    refine Tendsto.congr' hev.symm ?_
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hden : Tendsto (fun N : ℕ ↦ (1105 / 8 : ℝ) + (1097 / 8 : ℝ) * (N : ℝ)⁻¹)
        atTop (nhds (1105 / 8)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h1)
    rw [show (8 / 1105 : ℝ) = 1 / (1105 / 8) by norm_num]
    exact (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)
  intro hzero
  have hdiff := hlim_uatf.sub hlim_de
  have heq : (1 / 64 : ℝ) - 8 / 1105 = 0 := tendsto_nhds_unique hdiff hzero
  norm_num at heq

/-- **Disproof of Lemma 3 (`bare_jrnl.tex:971`, Eq. (15)) even with a single user
(`K = 1`),** where `D_i = D_k` unconditionally (no user-subscript ambiguity) and there is zero
pilot contamination: the true UatF SINR grows linearly (`Θ(N) → ∞`) whereas `deSinrFormula`
stays bounded above by `1`. -/
theorem lemma3_false_single_user :
    let M : ℕ := 1
    let K : ℕ := 1
    let τ_tr : ℕ := 1
    let α : ℝ := 3
    let ρ_tr : ℝ := 1
    let P : ℝ := 1
    let l : Fin M → Fin K → ℝ := fun _ _ ↦ commPathLoss α 1
    let ψ : Fin K → Fin τ_tr → ℂ := fun _ _ ↦ 1
    (2 < α ∧ 0 < P ∧ 0 < ρ_tr ∧ (∀ m i, 0 < l m i) ∧
      (∀ i, ∑ t : Fin τ_tr, ‖ψ i t‖ ^ 2 = 1)) ∧
    ¬ Tendsto (fun N : ℕ ↦
        uatfSinr M K N τ_tr l ψ ρ_tr P 0 - deSinrFormula M K N τ_tr l ψ ρ_tr P 0)
      atTop (nhds 0) := by
  intro M K τ_tr α ρ_tr P l ψ
  have hl0 : l 0 0 = 1 := by simp [l, commPathLoss_def]
  have hl_pos : ∀ m i, 0 < l m i := fun _ _ ↦ by rw [hl0]; norm_num
  have hψ_unit : ∀ i, ∑ t : Fin τ_tr, ‖ψ i t‖ ^ 2 = 1 := fun _ ↦ by simp [ψ, τ_tr]
  refine ⟨⟨by norm_num, by norm_num, by norm_num, hl_pos, hψ_unit⟩, ?_⟩
  have hpi : pilotInner ψ 0 0 = 1 := by simp [ψ, τ_tr]
  have hd0 : lmmseDenom l ψ ρ_tr 0 0 = 2 := by
    rw [lmmseDenom_def]
    simp only [K, τ_tr, ρ_tr, Fin.sum_univ_one, hpi, norm_one, one_pow, mul_one, Nat.cast_one]
    rw [hl0]; norm_num
  have huatf (N : ℕ) (hN : 1 ≤ N) :
      uatfSinr M K N τ_tr l ψ ρ_tr P 0 = (N : ℝ) ^ 2 / (2 * (N : ℝ) + 2) := by
    rw [uatfSinr_eq_closedForm 0 hN (le_refl 1) one_pos hl_pos hψ_unit]
    have herase : Finset.univ.erase (0 : Fin 1) = ∅ := by decide
    simp only [M, K, P, Nat.cast_one, one_mul, div_one, Fin.sum_univ_one, herase,
      Finset.sum_empty, add_zero]
    rw [hd0, hl0]
    ring
  have hde_le (N : ℕ) (hN : 1 ≤ N) : deSinrFormula M K N τ_tr l ψ ρ_tr P 0 ≤ 1 := by
    rw [deSinrFormula_eq_scalar (le_refl 1) hN hl_pos 0]
    simp only [K, Nat.cast_one, one_mul, div_one, Fin.sum_univ_one]
    rw [hd0, hl0]
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    rw [div_le_one (by linarith)]
    linarith
  have hge (N : ℕ) (hN : 8 ≤ N) :
      1 ≤ uatfSinr M K N τ_tr l ψ ρ_tr P 0 - deSinrFormula M K N τ_tr l ψ ρ_tr P 0 := by
    have hN1 : 1 ≤ N := by omega
    have hN8 : (8 : ℝ) ≤ N := Nat.cast_le.mpr hN
    have hu2 : (2 : ℝ) ≤ uatfSinr M K N τ_tr l ψ ρ_tr P 0 := by
      rw [huatf N hN1, le_div_iff₀ (by linarith)]
      nlinarith
    linarith [hde_le N hN1]
  intro hzero
  have hlt : ∀ᶠ N : ℕ in atTop,
      uatfSinr M K N τ_tr l ψ ρ_tr P 0 - deSinrFormula M K N τ_tr l ψ ρ_tr P 0 < 1 :=
    (hzero.eventually (eventually_lt_nhds one_pos))
  obtain ⟨N, hN⟩ := (hlt.and (eventually_ge_atTop 8)).exists
  linarith [hN.1, hge N hN.2]

/-- **Disproof of Lemma 3 (`bare_jrnl.tex:971`, Eq. (15)) under orthogonal
pilots** (`M = 1, K = 2, τ_tr = 2` with orthonormal pilots `ψ 0 = (1, 0), ψ 1 = (0, 1)`): there
is zero pilot contamination, so `uatfSinr → ∞` while `deSinrFormula` remains bounded. -/
theorem lemma3_false_orthogonal_pilots :
    let M : ℕ := 1
    let K : ℕ := 2
    let τ_tr : ℕ := 2
    let α : ℝ := 3
    let ρ_tr : ℝ := 1
    let P : ℝ := 1
    let apPos : EuclideanSpace ℝ (Fin 2) := 0
    let uePos : Fin K → EuclideanSpace ℝ (Fin 2) := ![!₂[(1 : ℝ), 0], !₂[(2 : ℝ), 0]]
    let l : Fin M → Fin K → ℝ := fun _ i ↦ commPathLoss α ‖uePos i - apPos‖
    let ψ : Fin K → Fin τ_tr → ℂ := ![ ![1, 0], ![0, 1] ]
    (2 < α ∧ 0 < P ∧ 0 < ρ_tr ∧ uePos 0 ≠ uePos 1 ∧ (∀ m i, 0 < l m i) ∧
      (∀ i, ∑ t : Fin τ_tr, ‖ψ i t‖ ^ 2 = 1) ∧ pilotInner ψ 0 1 = 0) ∧
    ¬ Tendsto (fun N : ℕ ↦
        uatfSinr M K N τ_tr l ψ ρ_tr P 0 - deSinrFormula M K N τ_tr l ψ ρ_tr P 0)
      atTop (nhds 0) := by
  intro M K τ_tr α ρ_tr P apPos uePos l ψ
  have hneq : uePos 0 ≠ uePos 1 := by
    intro h
    have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v : Fin 2 → ℝ)) h) 0
    simp [uePos] at h0
  have hl0 : l 0 0 = 1 := by
    simp only [l, uePos, apPos, sub_zero, Matrix.cons_val_zero, commPathLoss_def]
    rw [norm_vec2_one_zero]; norm_num
  have hl1 : l 0 1 = 1 / 8 := by
    simp only [l, uePos, apPos, sub_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      commPathLoss_def, α]
    rw [norm_vec2_two_zero]; norm_num
  have hl_pos : ∀ m i, 0 < l m i := by
    intro m i; fin_cases m; fin_cases i
    · change 0 < l 0 0; rw [hl0]; norm_num
    · change 0 < l 0 1; rw [hl1]; norm_num
  have hψ_unit : ∀ i, ∑ t : Fin τ_tr, ‖ψ i t‖ ^ 2 = 1 := by
    intro i; fin_cases i <;> simp [ψ, τ_tr, Fin.sum_univ_two]
  have hpi01 : pilotInner ψ 0 1 = 0 := by
    simp [pilotInner_def, ψ, τ_tr, Fin.sum_univ_two]
  have hpi10 : pilotInner ψ 1 0 = 0 := by
    simp [pilotInner_def, ψ, τ_tr, Fin.sum_univ_two]
  have hpi00 : pilotInner ψ 0 0 = 1 := pilotInner_self (hψ_unit 0)
  have hpi11 : pilotInner ψ 1 1 = 1 := pilotInner_self (hψ_unit 1)
  refine ⟨⟨by norm_num, by norm_num, by norm_num, hneq, hl_pos, hψ_unit, hpi01⟩, ?_⟩
  have hd0 : lmmseDenom l ψ ρ_tr 0 0 = 3 / 2 := by
    rw [lmmseDenom_def]
    simp only [K, τ_tr, ρ_tr, Fin.sum_univ_two, hpi00, hpi10]
    rw [hl0]
    norm_num
  have hd1 : lmmseDenom l ψ ρ_tr 0 1 = 5 / 8 := by
    rw [lmmseDenom_def]
    simp only [K, τ_tr, ρ_tr, Fin.sum_univ_two, hpi01, hpi11]
    rw [hl1]
    norm_num
  have huatf (N : ℕ) (hN : 1 ≤ N) :
      uatfSinr M K N τ_tr l ψ ρ_tr P 0 = (N : ℝ) ^ 2 / ((83 / 2 : ℝ) * (N : ℝ) + 83 / 2) := by
    rw [uatfSinr_eq_closedForm 0 hN (by norm_num) one_pos hl_pos hψ_unit]
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    simp only [M, K, P, Nat.cast_one, one_mul, div_one, Fin.sum_univ_one, herase,
      Finset.sum_singleton, Fin.sum_univ_two, hpi01, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, zero_add]
    rw [hd0, hd1, hl0, hl1]
    ring
  have hde_le (N : ℕ) (hN : 1 ≤ N) : deSinrFormula M K N τ_tr l ψ ρ_tr P 0 ≤ 1 := by
    rw [deSinrFormula_eq_scalar (le_refl 1) hN hl_pos 0]
    simp only [K, Nat.cast_one, one_mul, div_one, Fin.sum_univ_two, Fin.sum_univ_one]
    rw [hd0, hd1, hl0, hl1]
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    rw [div_le_one (by linarith)]
    linarith
  have hge (N : ℕ) (hN : 100 ≤ N) :
      1 ≤ uatfSinr M K N τ_tr l ψ ρ_tr P 0 - deSinrFormula M K N τ_tr l ψ ρ_tr P 0 := by
    have hN1 : 1 ≤ N := by omega
    have hN100 : (100 : ℝ) ≤ N := Nat.cast_le.mpr hN
    have hu2 : (2 : ℝ) ≤ uatfSinr M K N τ_tr l ψ ρ_tr P 0 := by
      rw [huatf N hN1, le_div_iff₀ (by linarith)]
      nlinarith
    linarith [hde_le N hN1]
  intro hzero
  have hlt : ∀ᶠ N : ℕ in atTop,
      uatfSinr M K N τ_tr l ψ ρ_tr P 0 - deSinrFormula M K N τ_tr l ψ ρ_tr P 0 < 1 :=
    (hzero.eventually (eventually_lt_nhds one_pos))
  obtain ⟨N, hN⟩ := (hlt.and (eventually_ge_atTop 100)).exists
  linarith [hN.1, hge N hN.2]

end

end Papers.arxiv_2604_06657
