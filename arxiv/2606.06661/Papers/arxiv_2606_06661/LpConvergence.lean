module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey A. Denisov, "Convergence of sparse
   square-summable NLFT", arXiv:2606.06661 (2026-06-08), https://arxiv.org/abs/2606.06661.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06661.AeConvergence
public import Papers.arxiv_2606_06661.SubBlockLpBounds

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# $L^p(\mathbb{T}, m)$ Convergence for Sparse Square-Summable $\mathrm{SU}(1,1)$ NLFT

Formalization of Theorem `\label{t1}` (both on `UnitAddCircle` and on `Circle`) and the
two-sided bilateral sparse extension (`lines 213–214`) from Sergey A. Denisov,
*Convergence of sparse square-summable NLFT* (`arXiv:2606.06661`,
`NLFT-sparse-corrected.tex`).

## Main declarations

* `unnormAStar_unnormB_tendsto_eLpNorm`: $L^p(\mathrm{UnitAddCircle}, \mathrm{haarAddCircle})$
  convergence (`2 ≤ p < ∞`) of the unnormalized sparse transfer entries.
* `su11Nlft_tendsto_eLpNorm`, `su11Nlft_tendsto_eLpNorm_circle`: Theorem `\label{t1}` on
  `UnitAddCircle` and on `Circle` (`circleHaar`).
* `su11Nlft_bilateral_tendsto_eLpNorm`: bilateral two-sided sparse remark (`lines 213–214`).

## Source correspondence

* `NLFT-sparse-corrected.tex`:
  - Theorem `\label{t1}` (`lines 193–211`, proved `lines 362–443`):
    `unnormAStar_unnormB_tendsto_eLpNorm`, `su11Nlft_tendsto_eLpNorm`,
    `su11Nlft_tendsto_eLpNorm_circle`.
  - Bilateral sparse remark (`lines 213–214`): `su11Nlft_bilateral_tendsto_eLpNorm`.
-/

public section

namespace Papers.arxiv_2606_06661

open Filter MeasureTheory Polynomial
open scoped ComplexConjugate ENNReal Finset NNReal Real Topology

variable {n : ℕ → ℕ} {q : ℝ}

private theorem memLp_two_mul_of_ae_tendsto {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {f : ℕ → UnitAddCircle → ℂ} {g : UnitAddCircle → ℂ}
    (hf_meas : ∀ j, AEStronglyMeasurable (f j) AddCircle.haarAddCircle)
    (hf_int : ∀ j, Integrable (fun x : UnitAddCircle ↦ ‖f j x‖ ^ (2 * ℓ)) AddCircle.haarAddCircle)
    (hg_meas : AEStronglyMeasurable g AddCircle.haarAddCircle)
    (hae : ∀ᵐ x : UnitAddCircle ∂AddCircle.haarAddCircle, Tendsto (fun j ↦ f j x) atTop (𝓝 (g x)))
    {M : ℝ}
    (hbdd : ∀ j, (∫ x : UnitAddCircle, ‖f j x‖ ^ (2 * ℓ) ∂AddCircle.haarAddCircle) ≤ M) :
    MemLp g ((2 * ℓ : ℕ) : ℝ≥0∞) AddCircle.haarAddCircle := by
  have hp_pos : (2 * ℓ : ℕ) ≠ 0 := by omega
  have hp_toReal : (((2 * ℓ : ℕ) : ℝ≥0∞)).toReal = (2 * ℓ : ℕ) := ENNReal.toReal_natCast _
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (Nat.cast_ne_zero.mpr hp_pos)
    (ENNReal.natCast_ne_top _), hp_toReal]
  · simp_rw [ENNReal.rpow_natCast]
    have hliminf : ∀ᵐ x : UnitAddCircle ∂AddCircle.haarAddCircle,
        ‖g x‖ₑ ^ (2 * ℓ) ≤ Filter.liminf (fun j ↦ ‖f j x‖ₑ ^ (2 * ℓ)) atTop := by
      filter_upwards [hae] with x hx
      have heq_f : (fun j ↦ ‖f j x‖ₑ ^ (2 * ℓ)) =
          fun j ↦ ENNReal.ofReal (‖f j x‖ ^ (2 * ℓ)) := by
        ext j
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      have heq_g : ‖g x‖ₑ ^ (2 * ℓ) = ENNReal.ofReal (‖g x‖ ^ (2 * ℓ)) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      have hcont : Continuous (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ (2 * ℓ))) :=
        ENNReal.continuous_ofReal.comp (continuous_norm.pow (2 * ℓ))
      rw [heq_f, heq_g]
      exact ((hcont.tendsto (g x)).comp hx).liminf_eq.ge
    have hfatou : (∫⁻ x : UnitAddCircle, ‖g x‖ₑ ^ (2 * ℓ) ∂AddCircle.haarAddCircle) ≤
        Filter.liminf (fun j ↦ ∫⁻ x : UnitAddCircle, ‖f j x‖ₑ ^ (2 * ℓ) ∂AddCircle.haarAddCircle)
          atTop := by
      calc (∫⁻ x : UnitAddCircle, ‖g x‖ₑ ^ (2 * ℓ) ∂AddCircle.haarAddCircle)
          ≤ ∫⁻ x : UnitAddCircle, Filter.liminf (fun j ↦ ‖f j x‖ₑ ^ (2 * ℓ)) atTop
              ∂AddCircle.haarAddCircle := lintegral_mono_ae hliminf
        _ ≤ Filter.liminf
              (fun j ↦ ∫⁻ x : UnitAddCircle, ‖f j x‖ₑ ^ (2 * ℓ) ∂AddCircle.haarAddCircle)
              atTop := lintegral_liminf_le' fun j ↦ (hf_meas j).eNorm.pow_const _
    have hint_j (j : ℕ) :
        (∫⁻ x : UnitAddCircle, ‖f j x‖ₑ ^ (2 * ℓ) ∂AddCircle.haarAddCircle) ≤ ENNReal.ofReal M := by
      have hofReal : (fun x : UnitAddCircle ↦ ‖f j x‖ₑ ^ (2 * ℓ)) =
          fun x : UnitAddCircle ↦ ENNReal.ofReal (‖f j x‖ ^ (2 * ℓ)) := by
        ext x
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [hofReal, ← ofReal_integral_eq_lintegral_ofReal (hf_int j)
        (Filter.Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _)]
      exact ENNReal.ofReal_le_ofReal (hbdd j)
    have hliminf_le :
        Filter.liminf (fun j ↦ ∫⁻ x : UnitAddCircle, ‖f j x‖ₑ ^ (2 * ℓ) ∂AddCircle.haarAddCircle)
          atTop ≤ ENNReal.ofReal M :=
      Filter.liminf_le_of_frequently_le' (Filter.Eventually.of_forall hint_j).frequently
    exact (hfatou.trans hliminf_le).trans_lt ENNReal.ofReal_lt_top
  · exact hg_meas

/-- Convergence in `L^p(UnitAddCircle, haarAddCircle)` (`2 ≤ p < ∞`) of the unnormalized
sparse NLFT entries `unnormAStar` and `unnormB` to `limFunA` and `limFunB` when `ε ^ 2 = 1`,
`n` is lacunary, `δ ∈ ℓ²`, and `‖δ j‖ ≤ 1`. -/
theorem unnormAStar_unnormB_tendsto_eLpNorm {ε : ℝ} (hε : ε ^ 2 = 1) (hn : IsLacunarySeq n q)
    {δ : ℕ → ℂ} (hδ_l2 : Summable (fun j ↦ ‖δ j‖ ^ 2)) (hδ_le_one : ∀ j, ‖δ j‖ ≤ 1)
    {p : ℝ} (hp : 2 ≤ p) :
    MemLp (limFunA (ε : ℂ) n δ) (ENNReal.ofReal p) AddCircle.haarAddCircle ∧
      MemLp (limFunB (ε : ℂ) n δ) (ENNReal.ofReal p) AddCircle.haarAddCircle ∧
      Tendsto (fun m : ℕ ↦ eLpNorm
          (fun x : UnitAddCircle ↦
            unnormAStar (ε : ℂ) (sparseSeq n δ) m (AddCircle.toCircle x : ℂ) -
              limFunA (ε : ℂ) n δ x)
          (ENNReal.ofReal p) AddCircle.haarAddCircle)
        atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦ eLpNorm
          (fun x : UnitAddCircle ↦
            unnormB (ε : ℂ) (sparseSeq n δ) m (AddCircle.toCircle x : ℂ) -
              limFunB (ε : ℂ) n δ x)
          (ENNReal.ofReal p) AddCircle.haarAddCircle)
        atTop (𝓝 0) := by
  have _ := hp
  have hε_norm : ‖(ε : ℂ)‖ = 1 := by
    have hsq : |ε| ^ 2 = 1 := by simpa [sq_abs] using hε
    simpa [Complex.norm_real] using (show |ε| = 1 by nlinarith [abs_nonneg ε])
  let ℓ := Nat.ceil (p / 2) + 1
  have hℓ : 1 ≤ ℓ := by omega
  have hp_le_2ℓ : p ≤ ((2 * ℓ : ℕ) : ℝ) := by
    have hceil : p / 2 ≤ (Nat.ceil (p / 2) : ℝ) := Nat.le_ceil (p / 2)
    push_cast [ℓ]
    linarith
  have hp_enn_le : ENNReal.ofReal p ≤ ((2 * ℓ : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hp_le_2ℓ
  obtain ⟨M, _, hM_bdd⟩ :=
    sup_integral_norm_pow_alphaPoly_betaPoly_le hn hε_norm hδ_l2 hδ_le_one hℓ
  have hae := ae_tendsto_unnormAStar_unnormB_sparseSeq hε hn hδ_l2
  have hae_subseq : ∀ᵐ x : UnitAddCircle ∂AddCircle.haarAddCircle,
      Tendsto (fun j : ℕ ↦ polyOnCircle (alphaPoly (ε : ℂ) n δ j) x)
        atTop (𝓝 (limFunA (ε : ℂ) n δ x)) ∧
      Tendsto (fun j : ℕ ↦ polyOnCircle (betaPoly (ε : ℂ) n δ j) x)
        atTop (𝓝 (limFunB (ε : ℂ) n δ x)) := by
    filter_upwards [hae] with x ⟨hxA, hxB⟩
    refine ⟨(hxA.comp hn.strictMono.tendsto_atTop).congr fun j ↦ ?_,
      (hxB.comp hn.strictMono.tendsto_atTop).congr fun j ↦ ?_⟩
    · dsimp [Function.comp_def]
      rw [polyOnCircle_def, eval_alphaPoly_circle hε hn δ j (AddCircle.toCircle x)]
    · dsimp [Function.comp_def]
      rw [polyOnCircle_def, eval_betaPoly_circle hε hn δ j (AddCircle.toCircle x)]
  have hmemA_2ℓ : MemLp (limFunA (ε : ℂ) n δ) ((2 * ℓ : ℕ) : ℝ≥0∞) AddCircle.haarAddCircle :=
    memLp_two_mul_of_ae_tendsto hℓ
      (fun j ↦ (continuous_polyOnCircle _).aestronglyMeasurable)
      (fun j ↦ ((continuous_polyOnCircle _).norm.pow (2 * ℓ)).integrable_of_hasCompactSupport
        (.of_compactSpace _))
      (Lp.aestronglyMeasurable _)
      (hae_subseq.mono fun _ h ↦ h.1) fun j ↦ (hM_bdd j).1
  have hmemB_2ℓ : MemLp (limFunB (ε : ℂ) n δ) ((2 * ℓ : ℕ) : ℝ≥0∞) AddCircle.haarAddCircle :=
    memLp_two_mul_of_ae_tendsto hℓ
      (fun j ↦ (continuous_polyOnCircle _).aestronglyMeasurable)
      (fun j ↦ ((continuous_polyOnCircle _).norm.pow (2 * ℓ)).integrable_of_hasCompactSupport
        (.of_compactSpace _))
      (Lp.aestronglyMeasurable _)
      (hae_subseq.mono fun _ h ↦ h.2) fun j ↦ (hM_bdd j).2
  have hp_gt1 : (1 : ℝ≥0∞) < ((2 * ℓ : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_natCast]
    have hℓ_real : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr (by push_cast; linarith)
  have hcarlA := AddCircle.carleson_hunt_tendsto_eLpNorm_circlePartialSum hp_gt1
    (ENNReal.natCast_ne_top _) hmemA_2ℓ
  have hcarlB := AddCircle.carleson_hunt_tendsto_eLpNorm_circlePartialSum hp_gt1
    (ENNReal.natCast_ne_top _) hmemB_2ℓ
  have htendB : Tendsto (fun m : ℕ ↦ n (lacunaryIdx n m)) atTop atTop :=
    hn.strictMono.tendsto_atTop.comp (tendsto_lacunaryIdx_atTop hn)
  have htendA : Tendsto (fun m : ℕ ↦ n (lacunaryIdx n m) - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦ by
      obtain ⟨M₀, hM₀⟩ := tendsto_atTop_atTop.mp htendB (K + 1)
      exact ⟨M₀, fun m hm ↦ by have hle : K + 1 ≤ n (lacunaryIdx n m) := hM₀ m hm; omega⟩
  have hconvA_2ℓ : Tendsto (fun m : ℕ ↦ eLpNorm
      (fun x : UnitAddCircle ↦
        unnormAStar (ε : ℂ) (sparseSeq n δ) m (AddCircle.toCircle x : ℂ) -
          limFunA (ε : ℂ) n δ x)
      ((2 * ℓ : ℕ) : ℝ≥0∞) AddCircle.haarAddCircle) atTop (𝓝 0) := by
    refine (hcarlA.comp htendA).congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    dsimp [Function.comp_def]
    congr 1; ext x
    let j := lacunaryIdx n m; have := hn.pos j; have := hn.two_mul_le_succ j
    have htr := unnormTransfer_sparseSeq_eq_lacunaryIdx hn (ε : ℂ) δ hm (AddCircle.toCircle x : ℂ)
    have hA : unnormAStar (ε : ℂ) (sparseSeq n δ) (m : ℤ) (AddCircle.toCircle x : ℂ) =
        unnormAStar (ε : ℂ) (sparseSeq n δ) (n j) (AddCircle.toCircle x : ℂ) := by
      rw [unnormAStar_circle, unnormAStar_circle, unnormA_def, unnormA_def, htr]
    rw [circlePartialSum_limFunA_eq_polyOnCircle hn hε_norm hδ_l2 j le_rfl (by omega) x,
      polyOnCircle_def, eval_alphaPoly_circle hε hn δ j (AddCircle.toCircle x), ← hA]
  have hconvB_2ℓ : Tendsto (fun m : ℕ ↦ eLpNorm
      (fun x : UnitAddCircle ↦
        unnormB (ε : ℂ) (sparseSeq n δ) m (AddCircle.toCircle x : ℂ) -
          limFunB (ε : ℂ) n δ x)
      ((2 * ℓ : ℕ) : ℝ≥0∞) AddCircle.haarAddCircle) atTop (𝓝 0) := by
    refine (hcarlB.comp htendB).congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    dsimp [Function.comp_def]
    congr 1; ext x
    let j := lacunaryIdx n m; have := hn.two_mul_le_succ j
    have htr := unnormTransfer_sparseSeq_eq_lacunaryIdx hn (ε : ℂ) δ hm (AddCircle.toCircle x : ℂ)
    have hB : unnormB (ε : ℂ) (sparseSeq n δ) (m : ℤ) (AddCircle.toCircle x : ℂ) =
        unnormB (ε : ℂ) (sparseSeq n δ) (n j) (AddCircle.toCircle x : ℂ) := by
      rw [unnormB_def, unnormB_def, htr]
    rw [circlePartialSum_limFunB_eq_polyOnCircle hn hε_norm hδ_l2 j le_rfl (by omega) x,
      polyOnCircle_def, eval_betaPoly_circle hε hn δ j (AddCircle.toCircle x), ← hB]
  refine ⟨hmemA_2ℓ.mono_exponent hp_enn_le, hmemB_2ℓ.mono_exponent hp_enn_le, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconvA_2ℓ
      (Filter.Eventually.of_forall fun _ ↦ zero_le)
      (Filter.Eventually.of_forall fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le hp_enn_le)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconvB_2ℓ
      (Filter.Eventually.of_forall fun _ ↦ zero_le)
      (Filter.Eventually.of_forall fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le hp_enn_le)

private theorem eLpNorm_const_mul_sub_tendsto_zero {c : ℕ → ℂ} {c₀ : ℂ}
    (hc : Tendsto c atTop (𝓝 c₀)) {f : ℕ → UnitAddCircle → ℂ} {g : UnitAddCircle → ℂ}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hf_meas : ∀ N, AEStronglyMeasurable (f N) AddCircle.haarAddCircle)
    (hg : MemLp g p AddCircle.haarAddCircle)
    (hf : Tendsto (fun N ↦ eLpNorm (fun x ↦ f N x - g x) p AddCircle.haarAddCircle) atTop (𝓝 0)) :
    Tendsto (fun N ↦ eLpNorm (fun x ↦ c N * f N x - c₀ * g x) p AddCircle.haarAddCircle)
      atTop (𝓝 0) := by
  have _ := hf_meas
  have h_eq (N : ℕ) (x : UnitAddCircle) :
      c N * f N x - c₀ * g x = c N • (f N x - g x) + (c N - c₀) • g x := by
    rw [smul_eq_mul, smul_eq_mul]
    ring
  have hbound (N : ℕ) :
      eLpNorm (fun x ↦ c N * f N x - c₀ * g x) p AddCircle.haarAddCircle ≤
        ‖c N‖ₑ * eLpNorm (fun x ↦ f N x - g x) p AddCircle.haarAddCircle +
          ‖c N - c₀‖ₑ * eLpNorm g p AddCircle.haarAddCircle := by
    have h1 : (fun x ↦ c N * f N x - c₀ * g x) =
        (c N • fun x ↦ f N x - g x) + (c N - c₀) • g := funext (h_eq N)
    rw [h1]
    calc eLpNorm ((c N • fun x ↦ f N x - g x) + (c N - c₀) • g) p AddCircle.haarAddCircle
        ≤ eLpNorm (c N • fun x ↦ f N x - g x) p AddCircle.haarAddCircle +
            eLpNorm ((c N - c₀) • g) p AddCircle.haarAddCircle :=
          eLpNorm_add_le hp1
      _ = ‖c N‖ₑ * eLpNorm (fun x ↦ f N x - g x) p AddCircle.haarAddCircle +
            ‖c N - c₀‖ₑ * eLpNorm g p AddCircle.haarAddCircle := by
          rw [eLpNorm_const_smul, eLpNorm_const_smul]
  have hlim1 : Tendsto (fun N ↦ ‖c N‖ₑ * eLpNorm (fun x ↦ f N x - g x) p AddCircle.haarAddCircle)
      atTop (𝓝 (‖c₀‖ₑ * 0)) :=
    ENNReal.Tendsto.mul ((continuous_eNorm.tendsto c₀).comp hc) (Or.inr ENNReal.zero_ne_top) hf
      (Or.inr eNorm_ne_top)
  have hlim2 : Tendsto (fun N ↦ ‖c N - c₀‖ₑ * eLpNorm g p AddCircle.haarAddCircle)
      atTop (𝓝 (0 * eLpNorm g p AddCircle.haarAddCircle)) := by
    have hdiff : Tendsto (fun N ↦ ‖c N - c₀‖ₑ) atTop (𝓝 0) := by
      have hsub : Tendsto (fun N ↦ c N - c₀) atTop (𝓝 0) := by
        simpa using hc.sub (tendsto_const_nhds (x := c₀))
      simpa only [Function.comp_def, eNorm_zero] using (continuous_eNorm.tendsto (0 : ℂ)).comp hsub
    exact ENNReal.Tendsto.mul hdiff (Or.inr hg.eLpNorm_ne_top) tendsto_const_nhds
      (Or.inr ENNReal.zero_ne_top)
  have hsum : Tendsto (fun N ↦
      ‖c N‖ₑ * eLpNorm (fun x ↦ f N x - g x) p AddCircle.haarAddCircle +
        ‖c N - c₀‖ₑ * eLpNorm g p AddCircle.haarAddCircle) atTop (𝓝 0) := by
    simpa using hlim1.add hlim2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun _ ↦ zero_le) (Filter.Eventually.of_forall hbound)

/-- **Theorem `\label{t1}` (`lines 193–211`, proved `lines 362–443`)**: suppose `n` is a
lacunary sequence (`q ≥ 2`, `n 0 = 1`, `n (j + 1) / n j ≥ q`) and `δ ∈ ℓ²(ℕ)` satisfies
`‖δ j‖ < 1` for all `j`. Then for every `p ∈ [2, ∞)`, the truncated $\mathrm{SU}(1,1)$ NLFT
`su11Nlft (sparseSeq n δ) N` converges in `L^p(𝕋, m)` as `N → ∞`. -/
theorem su11Nlft_tendsto_eLpNorm (hn : IsLacunarySeq n q) {δ : ℕ → ℂ}
    (hδ_l2 : Summable (fun j ↦ ‖δ j‖ ^ 2)) (hδ_lt : ∀ j, ‖δ j‖ < 1) {p : ℝ} (hp : 2 ≤ p) :
    ∃ aLim bLim : UnitAddCircle → ℂ,
      MemLp aLim (ENNReal.ofReal p) AddCircle.haarAddCircle ∧
      MemLp bLim (ENNReal.ofReal p) AddCircle.haarAddCircle ∧
      Tendsto (fun N : ℕ ↦ eLpNorm
          (fun x : UnitAddCircle ↦
            (su11Nlft (sparseSeq n δ) N (AddCircle.toCircle x : ℂ)).1 - aLim x)
          (ENNReal.ofReal p) AddCircle.haarAddCircle)
        atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ eLpNorm
          (fun x : UnitAddCircle ↦
            (su11Nlft (sparseSeq n δ) N (AddCircle.toCircle x : ℂ)).2 - bLim x)
          (ENNReal.ofReal p) AddCircle.haarAddCircle)
        atTop (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨C, _, hC⟩ := tendsto_su11NormProd hn hδ_l2 hδ_lt
  have hC_complex : Tendsto (fun N ↦ (su11NormProd (sparseSeq n δ) N : ℂ)) atTop (𝓝 (C : ℂ)) :=
    (Complex.continuous_ofReal.tendsto C).comp hC
  obtain ⟨hmemA, hmemB, hconvA, hconvB⟩ :=
    unnormAStar_unnormB_tendsto_eLpNorm (ε := 1) (by norm_num) hn hδ_l2
      (fun j ↦ (hδ_lt j).le) hp
  simp only [Complex.ofReal_one] at hmemA hmemB hconvA hconvB
  have h1_sq : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hmemA_conj :
      MemLp (fun x ↦ starRingEnd ℂ (limFunA 1 n δ x)) (ENNReal.ofReal p)
        AddCircle.haarAddCircle := by
    rw [MemLp]
    have heq : eLpNorm (fun x ↦ starRingEnd ℂ (limFunA 1 n δ x)) (ENNReal.ofReal p)
        AddCircle.haarAddCircle =
        eLpNorm (limFunA 1 n δ) (ENNReal.ofReal p) AddCircle.haarAddCircle :=
      eLpNorm_congr_norm_ae (Complex.continuous_conj.comp_aestronglyMeasurable
        hmemA.aestronglyMeasurable) hmemA.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by simp)
    rw [heq]
    exact hmemA.eLpNorm_lt_top
  refine ⟨fun x ↦ (C : ℂ) * starRingEnd ℂ (limFunA 1 n δ x),
    fun x ↦ (C : ℂ) * limFunB 1 n δ x,
    hmemA_conj.const_mul _, hmemB.const_mul _, ?_, ?_⟩
  · have hmeasA (N : ℕ) : AEStronglyMeasurable
        (fun x : UnitAddCircle ↦ unnormAStar 1 (sparseSeq n δ) (N : ℤ) (AddCircle.toCircle x : ℂ))
        AddCircle.haarAddCircle := by
      rcases eq_or_ne N 0 with rfl | hN0
      · have hconst :
            (fun x : UnitAddCircle ↦
              unnormAStar 1 (sparseSeq n δ) ((0 : ℕ) : ℤ) (AddCircle.toCircle x : ℂ)) =
            fun _ ↦ (1 : ℂ) := by
          ext x
          rw [Nat.cast_zero, unnormAStar_circle, unnormA_def, unnormTransfer_le_zero _ _ le_rfl]
          simp
        rw [hconst]
        exact aestronglyMeasurable_const
      · let j := lacunaryIdx n N
        have heq :
            (fun x : UnitAddCircle ↦
              unnormAStar 1 (sparseSeq n δ) (N : ℤ) (AddCircle.toCircle x : ℂ)) =
            fun x ↦ polyOnCircle (alphaPoly 1 n δ j) x := by
          ext x
          have htr := unnormTransfer_sparseSeq_eq_lacunaryIdx hn 1 δ (Nat.pos_of_ne_zero hN0)
            (AddCircle.toCircle x : ℂ)
          have hA : unnormAStar 1 (sparseSeq n δ) (N : ℤ) (AddCircle.toCircle x : ℂ) =
              unnormAStar 1 (sparseSeq n δ) (n j) (AddCircle.toCircle x : ℂ) := by
            rw [unnormAStar_circle, unnormAStar_circle, unnormA_def, unnormA_def, htr]
          have heval := eval_alphaPoly_circle h1_sq hn δ j (AddCircle.toCircle x)
          simp only [Complex.ofReal_one] at heval
          rw [hA, polyOnCircle_def, heval]
        rw [heq]
        exact (continuous_polyOnCircle _).aestronglyMeasurable
    have hmeasA_conj (N : ℕ) : AEStronglyMeasurable
        (fun x : UnitAddCircle ↦
          starRingEnd ℂ (unnormAStar 1 (sparseSeq n δ) (N : ℤ) (AddCircle.toCircle x : ℂ)))
        AddCircle.haarAddCircle :=
      Complex.continuous_conj.comp_aestronglyMeasurable (hmeasA N)
    have hconvA_conj : Tendsto (fun N : ℕ ↦ eLpNorm
        (fun x : UnitAddCircle ↦
          starRingEnd ℂ (unnormAStar 1 (sparseSeq n δ) N (AddCircle.toCircle x : ℂ)) -
            starRingEnd ℂ (limFunA 1 n δ x))
        (ENNReal.ofReal p) AddCircle.haarAddCircle) atTop (𝓝 0) := by
      refine hconvA.congr fun N ↦ eLpNorm_congr_norm_ae
        ((hmeasA N).sub hmemA.aestronglyMeasurable)
        ((hmeasA_conj N).sub hmemA_conj.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [← map_sub, Complex.norm_conj]
      rfl
    have hmulA :=
      eLpNorm_const_mul_sub_tendsto_zero hC_complex hp1 hmeasA_conj hmemA_conj hconvA_conj
    refine hmulA.congr fun N ↦ ?_
    congr 1; ext x
    have hrel := su11Transfer_eq_prod_smul_unnormTransfer
      (fun k hk ↦ sparseSeq_nonpos n hn.pos δ hk) (N := N) (n := (N : ℤ)) (Nat.cast_nonneg N) le_rfl
      (AddCircle.toCircle x : ℂ)
    have hprod_cast :
        (∏ k ∈ Finset.Icc (0 : ℤ) (N : ℤ), ((Real.sqrt (1 - ‖sparseSeq n δ k‖ ^ 2))⁻¹ : ℂ)) =
          (su11NormProd (sparseSeq n δ) N : ℂ) := by
      rw [su11NormProd_def, Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun k _ ↦ (Complex.ofReal_inv _).symm
    have h00 := congr_fun (congr_fun hrel 0) 0
    simp only [Matrix.smul_apply, smul_eq_mul, hprod_cast] at h00
    rw [su11Nlft_def, su11A_def, h00, unnormAStar_circle, unnormA_def,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  · have hmeasB (N : ℕ) : AEStronglyMeasurable
        (fun x : UnitAddCircle ↦ unnormB 1 (sparseSeq n δ) (N : ℤ) (AddCircle.toCircle x : ℂ))
        AddCircle.haarAddCircle := by
      rcases eq_or_ne N 0 with rfl | hN0
      · have hconst :
            (fun x : UnitAddCircle ↦
              unnormB 1 (sparseSeq n δ) ((0 : ℕ) : ℤ) (AddCircle.toCircle x : ℂ)) =
            fun _ ↦ (0 : ℂ) := by
          ext x
          rw [Nat.cast_zero, unnormB_def, unnormTransfer_le_zero _ _ le_rfl]
          simp
        rw [hconst]
        exact aestronglyMeasurable_const
      · let j := lacunaryIdx n N
        have heq :
            (fun x : UnitAddCircle ↦ unnormB 1 (sparseSeq n δ) (N : ℤ) (AddCircle.toCircle x : ℂ)) =
            fun x ↦ polyOnCircle (betaPoly 1 n δ j) x := by
          ext x
          have htr := unnormTransfer_sparseSeq_eq_lacunaryIdx hn 1 δ (Nat.pos_of_ne_zero hN0)
            (AddCircle.toCircle x : ℂ)
          have hB : unnormB 1 (sparseSeq n δ) (N : ℤ) (AddCircle.toCircle x : ℂ) =
              unnormB 1 (sparseSeq n δ) (n j) (AddCircle.toCircle x : ℂ) := by
            rw [unnormB_def, unnormB_def, htr]
          have heval := eval_betaPoly_circle h1_sq hn δ j (AddCircle.toCircle x)
          simp only [Complex.ofReal_one] at heval
          rw [hB, polyOnCircle_def, heval]
        rw [heq]
        exact (continuous_polyOnCircle _).aestronglyMeasurable
    have hmulB := eLpNorm_const_mul_sub_tendsto_zero hC_complex hp1 hmeasB hmemB hconvB
    refine hmulB.congr fun N ↦ ?_
    congr 1; ext x
    have hrel := su11Transfer_eq_prod_smul_unnormTransfer
      (fun k hk ↦ sparseSeq_nonpos n hn.pos δ hk) (N := N) (n := (N : ℤ)) (Nat.cast_nonneg N) le_rfl
      (AddCircle.toCircle x : ℂ)
    have hprod_cast :
        (∏ k ∈ Finset.Icc (0 : ℤ) (N : ℤ), ((Real.sqrt (1 - ‖sparseSeq n δ k‖ ^ 2))⁻¹ : ℂ)) =
          (su11NormProd (sparseSeq n δ) N : ℂ) := by
      rw [su11NormProd_def, Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun k _ ↦ (Complex.ofReal_inv _).symm
    have h10 := congr_fun (congr_fun hrel 1) 0
    simp only [Matrix.smul_apply, smul_eq_mul, hprod_cast] at h10
    rw [su11Nlft_def, su11B_def, h10, unnormB_def]

private theorem aestronglyMeasurable_su11Transfer_circle (G : ℤ → ℂ) (N : ℕ) (r s : Fin 2) :
    AEStronglyMeasurable
      (fun x : UnitAddCircle ↦ su11Transfer G N N (AddCircle.toCircle x : ℂ) r s)
      AddCircle.haarAddCircle := by
  have hzpow (m : ℤ) : Continuous (fun z : Circle ↦ (z : ℂ) ^ m) :=
    (continuous_subtype_val.comp (continuous_zpow (G := Circle) m)).congr
      fun z ↦ Circle.coe_zpow z m
  have hstep (c : ℂ) (k : ℤ) (i j : Fin 2) :
      Continuous (fun z : Circle ↦ su11Step c k (z : ℂ) i j) := by
    fin_cases i <;> fin_cases j
    · simp only [su11Step_def, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, mul_one]
      exact continuous_const
    · simp only [su11Step_def, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      exact continuous_const.mul (continuous_const.mul (hzpow _))
    · simp only [su11Step_def, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      exact continuous_const.mul (continuous_const.mul (hzpow _))
    · simp only [su11Step_def, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, mul_one]
      exact continuous_const
  have htr : ∀ a d (m : ℤ), (m + 1 - a).toNat = d → ∀ i j : Fin 2,
      Continuous (fun z : Circle ↦
        transferProd (fun k ↦ su11Step (truncSeq G N k) k (z : ℂ)) a m i j) := by
    intro a d
    induction d with
    | zero =>
        intro m hd i j
        have hm : m < a := by
          have : m + 1 - a ≤ 0 := Int.toNat_eq_zero.mp hd; linarith
        simp [transferProd_lt _ hm, continuous_const]
    | succ d ih =>
        intro m hd i j
        have hm : a ≤ m := by omega
        simp only [transferProd_rec _ hm, Matrix.mul_apply, Fin.sum_univ_two]
        refine Continuous.add
          ((hstep _ m i 0).mul (ih (m - 1) (by omega) 0 j))
          ((hstep _ m i 1).mul (ih (m - 1) (by omega) 1 j))
  have hcont : Continuous (fun z : Circle ↦ su11Transfer G N N (z : ℂ) r s) :=
    htr (-(N : ℤ)) _ N rfl r s
  exact (hcont.comp AddCircle.continuous_toCircle).aestronglyMeasurable

/-- **Theorem `\label{t1}` on `Circle`**: $L^p(\mathrm{Circle}, \mathrm{circleHaar})$ convergence
(`2 ≤ p < ∞`) of `su11Nlft (sparseSeq n δ) N`. -/
theorem su11Nlft_tendsto_eLpNorm_circle (hn : IsLacunarySeq n q) {δ : ℕ → ℂ}
    (hδ_l2 : Summable (fun j ↦ ‖δ j‖ ^ 2)) (hδ_lt : ∀ j, ‖δ j‖ < 1) {p : ℝ} (hp : 2 ≤ p) :
    ∃ aLim bLim : Circle → ℂ,
      MemLp aLim (ENNReal.ofReal p) circleHaar ∧
      MemLp bLim (ENNReal.ofReal p) circleHaar ∧
      Tendsto (fun N : ℕ ↦ eLpNorm
          (fun z : Circle ↦ (su11Nlft (sparseSeq n δ) N (z : ℂ)).1 - aLim z)
          (ENNReal.ofReal p) circleHaar)
        atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ eLpNorm
          (fun z : Circle ↦ (su11Nlft (sparseSeq n δ) N (z : ℂ)).2 - bLim z)
          (ENNReal.ofReal p) circleHaar)
        atTop (𝓝 0) := by
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  have he_eq : (e : UnitAddCircle → Circle) = AddCircle.toCircle :=
    funext fun x ↦ AddCircle.homeomorphCircle_apply one_ne_zero x
  have hemb : MeasurableEmbedding (AddCircle.toCircle (T := 1)) := by
    rw [← he_eq]
    exact e.toMeasurableEquiv.measurableEmbedding
  have hmp := measurePreserving_toCircle_circleHaar
  obtain ⟨aLim, bLim, ha_mem, hb_mem, ha_conv, hb_conv⟩ :=
    su11Nlft_tendsto_eLpNorm hn hδ_l2 hδ_lt hp
  have hsymm (x : UnitAddCircle) : e.symm (AddCircle.toCircle x) = x := by
    rw [← he_eq]
    exact e.symm_apply_apply x
  have hmem_circle {f : UnitAddCircle → ℂ}
      (hf : MemLp f (ENNReal.ofReal p) AddCircle.haarAddCircle) :
      MemLp (fun z : Circle ↦ f (e.symm z)) (ENNReal.ofReal p) circleHaar := by
    have hcomp : ((fun z : Circle ↦ f (e.symm z)) ∘ AddCircle.toCircle (T := 1)) = f :=
      funext fun x ↦ by simp [hsymm]
    rw [← hmp.map_eq, hemb.memLp_map_measure_iff, hcomp]
    exact hf
  have hnorm_circle (g : Circle → ℂ) (f : UnitAddCircle → ℂ)
      (hg_meas : AEStronglyMeasurable (g ∘ AddCircle.toCircle (T := 1)) AddCircle.haarAddCircle)
      (hfg : ∀ x : UnitAddCircle, g (AddCircle.toCircle x) = f x) :
      eLpNorm g (ENNReal.ofReal p) circleHaar =
        eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle := by
    rw [← hmp.map_eq,
      eLpNorm_map_measure (hemb.aestronglyMeasurable_map_iff.mpr hg_meas)
        hemb.measurable.aemeasurable]
    congr 1; exact funext hfg
  have ha_lim_meas :
      AEStronglyMeasurable (fun x : UnitAddCircle ↦ aLim (e.symm (AddCircle.toCircle x)))
        AddCircle.haarAddCircle :=
    ha_mem.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun x ↦ by simp [hsymm])
  have hb_lim_meas :
      AEStronglyMeasurable (fun x : UnitAddCircle ↦ bLim (e.symm (AddCircle.toCircle x)))
        AddCircle.haarAddCircle :=
    hb_mem.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun x ↦ by simp [hsymm])
  refine ⟨fun z ↦ aLim (e.symm z), fun z ↦ bLim (e.symm z),
    hmem_circle ha_mem, hmem_circle hb_mem, ?_, ?_⟩
  · refine ha_conv.congr fun N ↦ ?_
    symm
    exact hnorm_circle _ _
      ((aestronglyMeasurable_su11Transfer_circle (sparseSeq n δ) N 0 0).sub ha_lim_meas)
      fun x ↦ by simp [su11Nlft_def, su11A_def, hsymm]
  · refine hb_conv.congr fun N ↦ ?_
    symm
    exact hnorm_circle _ _
      ((aestronglyMeasurable_su11Transfer_circle (sparseSeq n δ) N 1 0).sub hb_lim_meas)
      fun x ↦ by simp [su11Nlft_def, su11B_def, hsymm]

private theorem eLpNorm_prod_sub_tendsto_zero {f₁ f₂ : ℕ → UnitAddCircle → ℂ}
    {g₁ g₂ : UnitAddCircle → ℂ} {p : ℝ} (hp : 2 ≤ p)
    (hf₁_meas : ∀ N, AEStronglyMeasurable (f₁ N) AddCircle.haarAddCircle)
    (hf₂_meas : ∀ N, AEStronglyMeasurable (f₂ N) AddCircle.haarAddCircle)
    (hg₁ : MemLp g₁ (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle)
    (hg₂ : MemLp g₂ (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle)
    (hf₁ : Tendsto (fun N ↦ eLpNorm (fun x ↦ f₁ N x - g₁ x) (ENNReal.ofReal (2 * p))
      AddCircle.haarAddCircle) atTop (𝓝 0))
    (hf₂ : Tendsto (fun N ↦ eLpNorm (fun x ↦ f₂ N x - g₂ x) (ENNReal.ofReal (2 * p))
      AddCircle.haarAddCircle) atTop (𝓝 0)) :
    MemLp (fun x ↦ g₁ x * g₂ x) (ENNReal.ofReal p) AddCircle.haarAddCircle ∧
      Tendsto (fun N ↦ eLpNorm (fun x ↦ f₁ N x * f₂ N x - g₁ x * g₂ x) (ENNReal.ofReal p)
        AddCircle.haarAddCircle) atTop (𝓝 0) := by
  have _ := hf₁_meas; have _ := hf₂_meas
  have hp_pos : 0 < p := by linarith
  have h2p_pos : 0 < 2 * p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let pnn : ℝ≥0 := ⟨p, hp_pos.le⟩
  let qnn : ℝ≥0 := ⟨2 * p, h2p_pos.le⟩
  have hpnn_eq : (pnn : ℝ≥0∞) = ENNReal.ofReal p := (ENNReal.ofReal_eq_coe_nnreal hp_pos.le).symm
  have hqnn_eq : (qnn : ℝ≥0∞) = ENNReal.ofReal (2 * p) :=
    (ENNReal.ofReal_eq_coe_nnreal h2p_pos.le).symm
  have hht : ENNReal.HolderTriple (qnn : ℝ≥0∞) (qnn : ℝ≥0∞) (pnn : ℝ≥0∞) := by
    rw [hpnn_eq, hqnn_eq]
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos h2p_pos, ← ENNReal.ofReal_inv_of_pos hp_pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr h2p_pos.le) (inv_nonneg.mpr h2p_pos.le)]
    congr 1; field_simp; ring
  have hp_pos_enn : (0 : ℝ≥0∞) < (pnn : ℝ≥0∞) := by
    rw [hpnn_eq]
    exact ENNReal.ofReal_pos.mpr hp_pos
  have hmul_mem : MemLp (fun x ↦ g₁ x * g₂ x) (ENNReal.ofReal p) AddCircle.haarAddCircle := by
    rw [← hpnn_eq]
    have hg₁' : MemLp g₁ (qnn : ℝ≥0∞) AddCircle.haarAddCircle := by rwa [hqnn_eq]
    have hg₂' : MemLp g₂ (qnn : ℝ≥0∞) AddCircle.haarAddCircle := by rwa [hqnn_eq]
    exact hg₁'.mul hg₂'
  refine ⟨hmul_mem, ?_⟩
  have h_eq (N : ℕ) (x : UnitAddCircle) :
      f₁ N x * f₂ N x - g₁ x * g₂ x =
        (f₁ N x - g₁ x) * (f₂ N x - g₂ x) + (f₁ N x - g₁ x) * g₂ x +
          g₁ x * (f₂ N x - g₂ x) := by ring
  have hmul_bound (u v : UnitAddCircle → ℂ) :
      eLpNorm (fun x ↦ u x * v x) (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
        eLpNorm u (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle *
          eLpNorm v (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle := by
    rw [← hpnn_eq, ← hqnn_eq]
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_pos (μ := AddCircle.haarAddCircle)
      (p := qnn) (q := qnn) (r := pnn) (f := u) (g := v) (fun a b : ℂ ↦ a * b) 1
      continuous_mul (Filter.Eventually.of_forall fun x ↦ by simp [nnNorm_mul])
      hp_pos_enn
  have hbound (N : ℕ) :
      eLpNorm (fun x ↦ f₁ N x * f₂ N x - g₁ x * g₂ x) (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
        eLpNorm (fun x ↦ f₁ N x - g₁ x) (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle *
          eLpNorm (fun x ↦ f₂ N x - g₂ x) (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle +
        eLpNorm (fun x ↦ f₁ N x - g₁ x) (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle *
          eLpNorm g₂ (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle +
        eLpNorm g₁ (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle *
          eLpNorm (fun x ↦ f₂ N x - g₂ x) (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle := by
    let t₁ : UnitAddCircle → ℂ := fun x ↦ (f₁ N x - g₁ x) * (f₂ N x - g₂ x)
    let t₂ : UnitAddCircle → ℂ := fun x ↦ (f₁ N x - g₁ x) * g₂ x
    let t₃ : UnitAddCircle → ℂ := fun x ↦ g₁ x * (f₂ N x - g₂ x)
    have hfun : (fun x ↦ f₁ N x * f₂ N x - g₁ x * g₂ x) = (t₁ + t₂) + t₃ := funext (h_eq N)
    have h12 : eLpNorm (t₁ + t₂) (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
        eLpNorm t₁ (ENNReal.ofReal p) AddCircle.haarAddCircle +
          eLpNorm t₂ (ENNReal.ofReal p) AddCircle.haarAddCircle :=
      eLpNorm_add_le hp1
    have h123 : eLpNorm ((t₁ + t₂) + t₃) (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
        eLpNorm (t₁ + t₂) (ENNReal.ofReal p) AddCircle.haarAddCircle +
          eLpNorm t₃ (ENNReal.ofReal p) AddCircle.haarAddCircle :=
      eLpNorm_add_le hp1
    rw [hfun]
    calc eLpNorm ((t₁ + t₂) + t₃) (ENNReal.ofReal p) AddCircle.haarAddCircle
        ≤ eLpNorm (t₁ + t₂) (ENNReal.ofReal p) AddCircle.haarAddCircle +
            eLpNorm t₃ (ENNReal.ofReal p) AddCircle.haarAddCircle := h123
      _ ≤ (eLpNorm t₁ (ENNReal.ofReal p) AddCircle.haarAddCircle +
            eLpNorm t₂ (ENNReal.ofReal p) AddCircle.haarAddCircle) +
            eLpNorm t₃ (ENNReal.ofReal p) AddCircle.haarAddCircle := by
          gcongr
      _ ≤ _ := by
          gcongr
          · exact hmul_bound _ _
          · exact hmul_bound _ _
          · exact hmul_bound _ _
  have ht1 : Tendsto (fun N ↦
      eLpNorm (fun x ↦ f₁ N x - g₁ x) (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle *
        eLpNorm (fun x ↦ f₂ N x - g₂ x) (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul hf₁ (Or.inr ENNReal.zero_ne_top) hf₂
      (Or.inr ENNReal.zero_ne_top)
  have ht2 : Tendsto (fun N ↦
      eLpNorm (fun x ↦ f₁ N x - g₁ x) (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle *
        eLpNorm g₂ (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul hf₁ (Or.inr hg₂.eLpNorm_ne_top) tendsto_const_nhds
      (Or.inr ENNReal.zero_ne_top)
  have ht3 : Tendsto (fun N ↦
      eLpNorm g₁ (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle *
        eLpNorm (fun x ↦ f₂ N x - g₂ x) (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.zero_ne_top) hf₂
      (Or.inr hg₁.eLpNorm_ne_top)
  have hsum : Tendsto (fun N ↦
      eLpNorm (fun x ↦ f₁ N x - g₁ x) (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle *
        eLpNorm (fun x ↦ f₂ N x - g₂ x) (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle +
      eLpNorm (fun x ↦ f₁ N x - g₁ x) (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle *
        eLpNorm g₂ (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle +
      eLpNorm g₁ (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle *
        eLpNorm (fun x ↦ f₂ N x - g₂ x) (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle)
      atTop (𝓝 0) := by
    simpa only [zero_add] using (ht1.add ht2).add ht3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun _ ↦ zero_le) (Filter.Eventually.of_forall hbound)

/-- **Bilateral sparse remark (`lines 213–214`)**: if `F : ℤ → ℂ` has `‖F 0‖ < 1` and its
positive and negative parts are lacunary sparse sequences with `ℓ²` coefficients bounded by `< 1`,
then `su11Nlft F N` converges in `L^p(𝕋, m)` for every `p ∈ [2, ∞)`. -/
theorem su11Nlft_bilateral_tendsto_eLpNorm {nPlus nMinus : ℕ → ℕ} {qPlus qMinus : ℝ}
    (hnPlus : IsLacunarySeq nPlus qPlus) (hnMinus : IsLacunarySeq nMinus qMinus)
    {δPlus δMinus : ℕ → ℂ} (hδPlus_l2 : Summable (fun j ↦ ‖δPlus j‖ ^ 2))
    (hδMinus_l2 : Summable (fun j ↦ ‖δMinus j‖ ^ 2))
    (hδPlus_lt : ∀ j, ‖δPlus j‖ < 1) (hδMinus_lt : ∀ j, ‖δMinus j‖ < 1)
    {F : ℤ → ℂ} (hF0 : ‖F 0‖ < 1)
    (hF_pos : ∀ k : ℤ, 0 < k → F k = sparseSeq nPlus δPlus k)
    (hF_neg : ∀ k : ℤ, 0 < k → starRingEnd ℂ (F (-k)) = sparseSeq nMinus δMinus k)
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ aLim bLim : UnitAddCircle → ℂ,
      MemLp aLim (ENNReal.ofReal p) AddCircle.haarAddCircle ∧
      MemLp bLim (ENNReal.ofReal p) AddCircle.haarAddCircle ∧
      Tendsto (fun N : ℕ ↦ eLpNorm
          (fun x : UnitAddCircle ↦ (su11Nlft F N (AddCircle.toCircle x : ℂ)).1 - aLim x)
          (ENNReal.ofReal p) AddCircle.haarAddCircle)
        atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ eLpNorm
          (fun x : UnitAddCircle ↦ (su11Nlft F N (AddCircle.toCircle x : ℂ)).2 - bLim x)
          (ENNReal.ofReal p) AddCircle.haarAddCircle)
        atTop (𝓝 0) := by
  have _ := hF0
  obtain ⟨aP, bP, haP_mem, hbP_mem, haP_conv, hbP_conv⟩ :=
    su11Nlft_tendsto_eLpNorm hnPlus hδPlus_l2 hδPlus_lt (p := 2 * p) (by linarith)
  obtain ⟨aM, bM, haM_mem, hbM_mem, haM_conv, hbM_conv⟩ :=
    su11Nlft_tendsto_eLpNorm hnMinus hδMinus_l2 hδMinus_lt (p := 2 * p) (by linarith)
  let c₀ : ℂ := ((Real.sqrt (1 - ‖F 0‖ ^ 2))⁻¹ : ℂ)
  have hpos_eq : (fun k : ℤ ↦ if 0 < k then F k else 0) = sparseSeq nPlus δPlus := by
    ext k
    by_cases hk : 0 < k
    · simp [hk, hF_pos k hk]
    · simp [hk, sparseSeq_nonpos nPlus hnPlus.pos δPlus (not_lt.mp hk)]
  have hneg_eq :
      (fun k : ℤ ↦ if 0 < k then starRingEnd ℂ (F (-k)) else 0) = sparseSeq nMinus δMinus := by
    ext k
    by_cases hk : 0 < k
    · simp [hk, hF_neg k hk]
    · simp [hk, sparseSeq_nonpos nMinus hnMinus.pos δMinus (not_lt.mp hk)]
  have hconj_mem {f : UnitAddCircle → ℂ}
      (hf : MemLp f (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle) :
      MemLp (fun x ↦ starRingEnd ℂ (f x)) (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle := by
    rw [MemLp]
    rw [eLpNorm_congr_norm_ae
      (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by simp)]
    exact hf.eLpNorm_lt_top
  have hconj_conv {f : ℕ → UnitAddCircle → ℂ} {g : UnitAddCircle → ℂ}
      (hf_meas : ∀ N, AEStronglyMeasurable (f N) AddCircle.haarAddCircle)
      (hg_mem : MemLp g (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle)
      (hf : Tendsto (fun N ↦ eLpNorm (fun x ↦ f N x - g x) (ENNReal.ofReal (2 * p))
        AddCircle.haarAddCircle) atTop (𝓝 0)) :
      Tendsto (fun N ↦ eLpNorm (fun x ↦ starRingEnd ℂ (f N x) - starRingEnd ℂ (g x))
        (ENNReal.ofReal (2 * p)) AddCircle.haarAddCircle) atTop (𝓝 0) := by
    refine hf.congr fun N ↦ eLpNorm_congr_norm_ae
      ((hf_meas N).sub hg_mem.aestronglyMeasurable)
      ((Complex.continuous_conj.comp_aestronglyMeasurable (hf_meas N)).sub
        (Complex.continuous_conj.comp_aestronglyMeasurable hg_mem.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [← map_sub, Complex.norm_conj]
    rfl
  have haP_meas := fun N ↦ aestronglyMeasurable_su11Transfer_circle (sparseSeq nPlus δPlus) N 0 0
  have hbP_meas := fun N ↦ aestronglyMeasurable_su11Transfer_circle (sparseSeq nPlus δPlus) N 1 0
  have haM_meas := fun N ↦ aestronglyMeasurable_su11Transfer_circle (sparseSeq nMinus δMinus) N 0 0
  have hbM_meas := fun N ↦ aestronglyMeasurable_su11Transfer_circle (sparseSeq nMinus δMinus) N 1 0
  have haP_conj_meas := fun N ↦ Complex.continuous_conj.comp_aestronglyMeasurable (haP_meas N)
  have hbP_conj_meas := fun N ↦ Complex.continuous_conj.comp_aestronglyMeasurable (hbP_meas N)
  have hbM_conj_meas := fun N ↦ Complex.continuous_conj.comp_aestronglyMeasurable (hbM_meas N)
  have h1 := eLpNorm_prod_sub_tendsto_zero hp haP_meas haM_meas haP_mem haM_mem haP_conv haM_conv
  have h2 := eLpNorm_prod_sub_tendsto_zero hp hbP_conj_meas hbM_conj_meas
    (hconj_mem hbP_mem) (hconj_mem hbM_mem)
    (hconj_conv hbP_meas hbP_mem hbP_conv) (hconj_conv hbM_meas hbM_mem hbM_conv)
  have h3 := eLpNorm_prod_sub_tendsto_zero hp haP_meas hbM_conj_meas
    haP_mem (hconj_mem hbM_mem) haP_conv (hconj_conv hbM_meas hbM_mem hbM_conv)
  have h4 := eLpNorm_prod_sub_tendsto_zero hp hbP_conj_meas haM_meas
    (hconj_mem hbP_mem) haM_mem (hconj_conv hbP_meas hbP_mem hbP_conv) haM_conv
  have h5 := eLpNorm_prod_sub_tendsto_zero hp hbP_meas haM_meas hbP_mem haM_mem hbP_conv haM_conv
  have h6 := eLpNorm_prod_sub_tendsto_zero hp haP_conj_meas hbM_conj_meas
    (hconj_mem haP_mem) (hconj_mem hbM_mem)
    (hconj_conv haP_meas haP_mem haP_conv) (hconj_conv hbM_meas hbM_mem hbM_conv)
  have h7 := eLpNorm_prod_sub_tendsto_zero hp hbP_meas hbM_conj_meas
    hbP_mem (hconj_mem hbM_mem) hbP_conv (hconj_conv hbM_meas hbM_mem hbM_conv)
  have h8 := eLpNorm_prod_sub_tendsto_zero hp haP_conj_meas haM_meas
    (hconj_mem haP_mem) haM_mem (hconj_conv haP_meas haP_mem haP_conv) haM_conv
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have heLp_cmul (c : ℂ) (f : UnitAddCircle → ℂ) :
      eLpNorm (fun x ↦ c * f x) (ENNReal.ofReal p) AddCircle.haarAddCircle =
        ‖c‖ₑ * eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle := by
    have h : (fun x ↦ c * f x) = c • f := funext fun x ↦ (smul_eq_mul c (f x)).symm
    rw [h, eLpNorm_const_smul]
  have hcomb {u₁ u₂ u₃ u₄ : ℕ → UnitAddCircle → ℂ} {v₁ v₂ v₃ v₄ : UnitAddCircle → ℂ}
      (c₁ c₂ c₃ c₄ : ℂ)
      (hu₁ : Tendsto (fun N ↦ eLpNorm (fun x ↦ u₁ N x - v₁ x) (ENNReal.ofReal p)
        AddCircle.haarAddCircle) atTop (𝓝 0))
      (hu₂ : Tendsto (fun N ↦ eLpNorm (fun x ↦ u₂ N x - v₂ x) (ENNReal.ofReal p)
        AddCircle.haarAddCircle) atTop (𝓝 0))
      (hu₃ : Tendsto (fun N ↦ eLpNorm (fun x ↦ u₃ N x - v₃ x) (ENNReal.ofReal p)
        AddCircle.haarAddCircle) atTop (𝓝 0))
      (hu₄ : Tendsto (fun N ↦ eLpNorm (fun x ↦ u₄ N x - v₄ x) (ENNReal.ofReal p)
        AddCircle.haarAddCircle) atTop (𝓝 0)) :
      Tendsto (fun N ↦ eLpNorm
          (fun x ↦ c₁ * (u₁ N x - v₁ x) + c₂ * (u₂ N x - v₂ x) +
            c₃ * (u₃ N x - v₃ x) + c₄ * (u₄ N x - v₄ x))
          (ENNReal.ofReal p) AddCircle.haarAddCircle) atTop (𝓝 0) := by
    have hm (c : ℂ) {u : ℕ → UnitAddCircle → ℂ} {v : UnitAddCircle → ℂ}
        (hu : Tendsto (fun N ↦ eLpNorm (fun x ↦ u N x - v x) (ENNReal.ofReal p)
          AddCircle.haarAddCircle) atTop (𝓝 0)) :
        Tendsto (fun N ↦ eLpNorm (fun x ↦ c * (u N x - v x)) (ENNReal.ofReal p)
          AddCircle.haarAddCircle) atTop (𝓝 0) := by
      simp_rw [heLp_cmul]
      simpa using ENNReal.Tendsto.mul (tendsto_const_nhds (x := ‖c‖ₑ))
        (Or.inr ENNReal.zero_ne_top) hu (Or.inr eNorm_ne_top)
    have hsum : Tendsto (fun N ↦
        eLpNorm (fun x ↦ c₁ * (u₁ N x - v₁ x)) (ENNReal.ofReal p) AddCircle.haarAddCircle +
        eLpNorm (fun x ↦ c₂ * (u₂ N x - v₂ x)) (ENNReal.ofReal p) AddCircle.haarAddCircle +
        eLpNorm (fun x ↦ c₃ * (u₃ N x - v₃ x)) (ENNReal.ofReal p) AddCircle.haarAddCircle +
        eLpNorm (fun x ↦ c₄ * (u₄ N x - v₄ x)) (ENNReal.ofReal p) AddCircle.haarAddCircle)
        atTop (𝓝 0) := by
      simpa only [zero_add] using (((hm c₁ hu₁).add (hm c₂ hu₂)).add (hm c₃ hu₃)).add (hm c₄ hu₄)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Filter.Eventually.of_forall fun _ ↦ zero_le) (Filter.Eventually.of_forall fun N ↦ ?_)
    let s₁ : UnitAddCircle → ℂ := fun x ↦ c₁ * (u₁ N x - v₁ x)
    let s₂ : UnitAddCircle → ℂ := fun x ↦ c₂ * (u₂ N x - v₂ x)
    let s₃ : UnitAddCircle → ℂ := fun x ↦ c₃ * (u₃ N x - v₃ x)
    let s₄ : UnitAddCircle → ℂ := fun x ↦ c₄ * (u₄ N x - v₄ x)
    have b12 : eLpNorm (s₁ + s₂) (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
        eLpNorm s₁ (ENNReal.ofReal p) AddCircle.haarAddCircle +
          eLpNorm s₂ (ENNReal.ofReal p) AddCircle.haarAddCircle := eLpNorm_add_le hp_ge1
    have b123 : eLpNorm ((s₁ + s₂) + s₃) (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
        eLpNorm (s₁ + s₂) (ENNReal.ofReal p) AddCircle.haarAddCircle +
          eLpNorm s₃ (ENNReal.ofReal p) AddCircle.haarAddCircle := eLpNorm_add_le hp_ge1
    have b1234 : eLpNorm (((s₁ + s₂) + s₃) + s₄) (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
        eLpNorm ((s₁ + s₂) + s₃) (ENNReal.ofReal p) AddCircle.haarAddCircle +
          eLpNorm s₄ (ENNReal.ofReal p) AddCircle.haarAddCircle := eLpNorm_add_le hp_ge1
    change eLpNorm (((s₁ + s₂) + s₃) + s₄) (ENNReal.ofReal p) AddCircle.haarAddCircle ≤ _
    calc eLpNorm (((s₁ + s₂) + s₃) + s₄) (ENNReal.ofReal p) AddCircle.haarAddCircle
        ≤ eLpNorm ((s₁ + s₂) + s₃) (ENNReal.ofReal p) AddCircle.haarAddCircle +
            eLpNorm s₄ (ENNReal.ofReal p) AddCircle.haarAddCircle := b1234
      _ ≤ (eLpNorm (s₁ + s₂) (ENNReal.ofReal p) AddCircle.haarAddCircle +
            eLpNorm s₃ (ENNReal.ofReal p) AddCircle.haarAddCircle) +
            eLpNorm s₄ (ENNReal.ofReal p) AddCircle.haarAddCircle := by gcongr
      _ ≤ _ := by gcongr
  refine ⟨fun x ↦ c₀ * (aP x * aM x) +
      c₀ * (starRingEnd ℂ (bP x) * starRingEnd ℂ (bM x)) +
      (c₀ * starRingEnd ℂ (F 0)) * (aP x * starRingEnd ℂ (bM x)) +
      (c₀ * F 0) * (starRingEnd ℂ (bP x) * aM x),
    fun x ↦ c₀ * (bP x * aM x) +
      c₀ * (starRingEnd ℂ (aP x) * starRingEnd ℂ (bM x)) +
      (c₀ * starRingEnd ℂ (F 0)) * (bP x * starRingEnd ℂ (bM x)) +
      (c₀ * F 0) * (starRingEnd ℂ (aP x) * aM x),
    (((h1.1.const_mul _).add (h2.1.const_mul _)).add (h3.1.const_mul _)).add (h4.1.const_mul _),
    (((h5.1.const_mul _).add (h6.1.const_mul _)).add (h7.1.const_mul _)).add (h8.1.const_mul _),
    ?_, ?_⟩
  · refine (hcomb c₀ c₀ (c₀ * starRingEnd ℂ (F 0)) (c₀ * F 0) h1.2 h2.2 h3.2 h4.2).congr fun N ↦ ?_
    congr 1; ext x
    have hsp := congr_fun (congr_fun
      (su11Transfer_bilateral_split F N (AddCircle.toCircle x)) 0) 0
    have h01P := su11Transfer_entry_01 (sparseSeq nPlus δPlus) N N
      (AddCircle.toCircle x).coe_ne_zero
    have h01M := su11Transfer_entry_01 (sparseSeq nMinus δMinus) N N
      (AddCircle.toCircle x).coe_ne_zero
    rw [starInvolution_circle] at h01P h01M
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, hpos_eq, hneg_eq, su11Step_def, Matrix.of_apply,
      neg_zero, zpow_zero, mul_one] at hsp
    simp only [su11Nlft_def, su11A_def, su11B_def]
    rw [hsp, h01P, h01M]
    dsimp only [c₀]
    simp only [su11B_def]
    ring
  · refine (hcomb c₀ c₀ (c₀ * starRingEnd ℂ (F 0)) (c₀ * F 0) h5.2 h6.2 h7.2 h8.2).congr fun N ↦ ?_
    congr 1; ext x
    have hsp := congr_fun (congr_fun
      (su11Transfer_bilateral_split F N (AddCircle.toCircle x)) 1) 0
    have h11P := su11Transfer_entry_11 (sparseSeq nPlus δPlus) N N
      (AddCircle.toCircle x).coe_ne_zero
    have h01M := su11Transfer_entry_01 (sparseSeq nMinus δMinus) N N
      (AddCircle.toCircle x).coe_ne_zero
    rw [starInvolution_circle] at h11P h01M
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, hpos_eq, hneg_eq, su11Step_def, Matrix.of_apply,
      neg_zero, zpow_zero, mul_one] at hsp
    simp only [su11Nlft_def, su11A_def, su11B_def]
    rw [hsp, h11P, h01M]
    dsimp only [c₀]
    simp only [su11A_def, su11B_def]
    ring

end Papers.arxiv_2606_06661
