module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorina Barza, Martin Lind, "A variation on
   the Pólya-Segő principle in one dimension", arXiv:2607.03450,
   https://arxiv.org/abs/2607.03450. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03450.PolyaSzego
public import Papers.arxiv_2607_03450.RiemannAnalysis

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Riemann's Function in Riesz $(p, \alpha)$-Variation Spaces

Formalizes the variational and Hölder regularity applications of the one-dimensional fractional
Pólya–Szegő principle to Riemann's function `riemannFunc` on `[0, 2]`:

## Main declarations

- `memRieszBV_zero_riemannFunc_of_gt`, `not_memRieszBV_zero_riemannFunc_of_lt`,
  `memHolderOn_half_riemannFunc`: Wiener $p$-variation dichotomy around $p = 4 / 3$ and
  $(1 / 2)$-Hölder regularity on `[0, 2]`.
- `memRieszBV_riemannFunc_of_lt`, `eRieszVariation_nonincRearr_riemannFunc_le`,
  `rieszVariation_nonincRearr_riemannFunc_le`, `riemannFunc_nonincRearr_memRieszBV`:
  membership in $\mathcal{BV}_p^\alpha([0, 2])$ and fractional Pólya–Szegő inequality for
  $p > 4 / 3$ and $0 \le \alpha < 1 / 2 - 2 / (3 p)$.
- `eRieszVariation_mono_alpha`, `MemRieszBV.mono_alpha`,
  `not_memRieszBV_four_thirds_riemannFunc`: monotonicity of Riesz variation in the smoothness
  parameter $\alpha$ and non-membership of `riemannFunc` on the critical line $p = 4 / 3$ for
  every $\beta > 0$.

## Source correspondence

Corresponds to `PolyaSzegoNew.tex`, Section 4.1 (Riemann's
function in Riesz $(p, \alpha)$-variation spaces). All results are proved under standard Lean
axioms.
-/

public section

open Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_03450

/-! ### Private helpers -/

private lemma alpha_le_one_sub_inv {p α : ℝ} (hp : 4 / 3 < p) (hα1 : α < 1 / 2 - 2 / (3 * p)) :
    α ≤ 1 - 1 / p := by
  have hp0 : 0 < p := by linarith
  have h1 : 1 / (3 * p) < 1 / 2 := by
    rw [one_div_lt_one_div (by positivity) (by norm_num)]
    linarith
  have h2 : 1 / 2 - 2 / (3 * p) < 1 - 1 / p := by
    have hdiff : (1 - 1 / p) - (1 / 2 - 2 / (3 * p)) = 1 / 2 - 1 / (3 * p) := by
      field_simp [hp0.ne']
      ring
    linarith
  exact (hα1.trans h2).le

/-! ### Wiener $p$-variation and $(1 / 2)$-Hölder regularity -/

/-- Riemann's function belongs to $\mathcal{BV}_p([0, 2])$ for every $p > 4 / 3$. -/
theorem memRieszBV_zero_riemannFunc_of_gt {p : ℝ} (hp : 4 / 3 < p) :
    MemRieszBV p 0 riemannFunc 0 2 := by
  have hp1 : 1 ≤ p := by linarith
  exact (memRieszBV_zero_iff_hasFinitePVariationOn hp1 riemannFunc (by norm_num)).mpr
    (hasFinitePVariationOn_riemannFunc_of_gt hp)

/-- Riemann's function does not belong to $\mathcal{BV}_p([0, 2])$ for $1 \le p < 4 / 3$. -/
theorem not_memRieszBV_zero_riemannFunc_of_lt {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 4 / 3) :
    ¬ MemRieszBV p 0 riemannFunc 0 2 := by
  rw [memRieszBV_zero_iff_hasFinitePVariationOn hp1 riemannFunc (by norm_num)]
  exact not_hasFinitePVariationOn_riemannFunc_of_lt (zero_lt_one.trans_le hp1) hp2

/-- Riemann's function belongs to $\mathrm{Lip}_{1/2}([0, 2])$. -/
theorem memHolderOn_half_riemannFunc : MemHolderOn (1 / 2) riemannFunc 0 2 := by
  obtain ⟨C, hC⟩ := riemannFunc_holderWith
  have hle : eHolderSeminorm (1 / 2 : ℝ) riemannFunc 0 2 ≤ C := by
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      HolderOnWith.eHolderSeminorm_le (hC.holderOnWith (Icc 0 2))
  exact memHolderOn_iff.mpr (ne_top_of_le_ne_top ENNReal.coe_ne_top hle)

/-! ### Parameter range for $\mathcal{BV}_p^\alpha([0, 2])$ and rearrangement inequality -/

/-- Riemann's function belongs to $\mathcal{BV}_p^\alpha([0, 2])$ whenever $p > 4 / 3$ and
$0 \le \alpha < 1 / 2 - 2 / (3 p)$. -/
theorem memRieszBV_riemannFunc_of_lt {p α : ℝ} (hp : 4 / 3 < p) (hα0 : 0 ≤ α)
    (hα1 : α < 1 / 2 - 2 / (3 * p)) :
    MemRieszBV p α riemannFunc 0 2 := by
  rcases hα0.eq_or_lt with rfl | hα_pos
  · exact memRieszBV_zero_riemannFunc_of_gt hp
  have hp0 : 0 < p := by linarith
  let p₀ : ℝ := p - 2 * p * α
  have hp₀_gt : 4 / 3 < p₀ := by
    have hmul : 2 * p * α < 2 * p * (1 / 2 - 2 / (3 * p)) :=
      mul_lt_mul_of_pos_left hα1 (by positivity)
    have hEq : 2 * p * (1 / 2 - 2 / (3 * p)) = p - 4 / 3 := by
      field_simp [hp0.ne']
      ring
    dsimp only [p₀]
    linarith
  have hp₀_pos : 0 < p₀ := by linarith
  have hBV₀ : MemRieszBV p₀ 0 riemannFunc 0 2 := memRieszBV_zero_riemannFunc_of_gt hp₀_gt
  obtain ⟨C, hC⟩ := riemannFunc_holderWith
  let B : ℝ≥0∞ := (C : ℝ≥0∞) ^ (2 * p * α) * eRieszVariation p₀ 0 riemannFunc 0 2 ^ p₀
  have hB_ne_top : B ≠ ⊤ := by
    refine ENNReal.mul_ne_top ?_ ?_
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg hp₀_pos.le (memRieszBV_iff.mp hBV₀)
  have hpow_le : eRieszVariation p α riemannFunc 0 2 ^ p ≤ B := by
    rw [eRieszVariation_rpow hp0]
    refine iSup_le fun n ↦ iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun hfam ↦ ?_
    have hterm : ∀ j : Fin n,
        (eOsc riemannFunc (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α)) ^ p ≤
          (C : ℝ≥0∞) ^ (2 * p * α) * eOsc riemannFunc (Icc (u j) (v j)) ^ p₀ := fun j ↦ by
      set L : ℝ := v j - u j
      have hL : 0 < L := sub_pos.mpr (hfam.lt j)
      set O : ℝ≥0∞ := eOsc riemannFunc (Icc (u j) (v j))
      have hO_le : O ≤ (C : ℝ≥0∞) * ENNReal.ofReal (L ^ (1 / 2 : ℝ)) := by
        refine eOsc_le_iff.mpr fun x hx y hy ↦ ?_
        have hxy : |x - y| ≤ L := abs_sub_le_iff.mpr
          ⟨sub_le_sub hx.2 hy.1, sub_le_sub hy.2 hx.1⟩
        have hdist : edist (riemannFunc x) (riemannFunc y) ≤
            (C : ℝ≥0∞) * ENNReal.ofReal (|x - y| ^ (1 / 2 : ℝ)) := by
          have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
          calc edist (riemannFunc x) (riemannFunc y)
              ≤ (C : ℝ≥0∞) * edist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := hC x y
            _ = (C : ℝ≥0∞) * ENNReal.ofReal (|x - y| ^ (1 / 2 : ℝ)) := by
                rw [edist_dist, Real.dist_eq, hcoe,
                  ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
        exact hdist.trans (mul_le_mul_of_nonneg_left
          (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) hxy (by norm_num)))
          zero_le)
      have hO_ne_top : O ≠ ⊤ := ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hO_le
      have hsplit : O ^ p = O ^ (2 * p * α) * O ^ p₀ := by
        rcases eq_or_ne O 0 with hO0 | hO0
        · rw [hO0, ENNReal.zero_rpow_of_pos hp0,
            ENNReal.zero_rpow_of_pos (by positivity : 0 < 2 * p * α), zero_mul]
        · rw [← ENNReal.rpow_add _ _ hO0 hO_ne_top]
          congr 1
          dsimp only [p₀]
          ring
      have hO_2pa : O ^ (2 * p * α) ≤
          (C : ℝ≥0∞) ^ (2 * p * α) * ENNReal.ofReal (L ^ (p * α)) := by
        calc O ^ (2 * p * α)
            ≤ ((C : ℝ≥0∞) * ENNReal.ofReal (L ^ (1 / 2 : ℝ))) ^ (2 * p * α) :=
              ENNReal.rpow_le_rpow hO_le (by positivity)
          _ = (C : ℝ≥0∞) ^ (2 * p * α) * ENNReal.ofReal (L ^ (1 / 2 : ℝ)) ^ (2 * p * α) :=
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
          _ = (C : ℝ≥0∞) ^ (2 * p * α) * ENNReal.ofReal (L ^ (p * α)) := by
              congr 1
              rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hL.le _) (by positivity),
                ← Real.rpow_mul hL.le]
              congr 2
              ring
      have hden_eq : ENNReal.ofReal (L ^ α) ^ p = ENNReal.ofReal (L ^ (p * α)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hL.le _) hp0.le,
          ← Real.rpow_mul hL.le, mul_comm α p]
      have hden_pos : 0 < ENNReal.ofReal (L ^ (p * α)) :=
        ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hL _)
      rw [ENNReal.div_rpow_of_nonneg _ _ hp0.le, hden_eq,
        ENNReal.div_le_iff hden_pos.ne' ENNReal.ofReal_ne_top]
      calc O ^ p = O ^ (2 * p * α) * O ^ p₀ := hsplit
        _ ≤ ((C : ℝ≥0∞) ^ (2 * p * α) * ENNReal.ofReal (L ^ (p * α))) * O ^ p₀ := by gcongr
        _ = ((C : ℝ≥0∞) ^ (2 * p * α) * O ^ p₀) * ENNReal.ofReal (L ^ (p * α)) := by ring
    calc ∑ j : Fin n,
          (eOsc riemannFunc (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α)) ^ p
        ≤ ∑ j : Fin n, (C : ℝ≥0∞) ^ (2 * p * α) * eOsc riemannFunc (Icc (u j) (v j)) ^ p₀ :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (C : ℝ≥0∞) ^ (2 * p * α) * ∑ j : Fin n, eOsc riemannFunc (Icc (u j) (v j)) ^ p₀ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C : ℝ≥0∞) ^ (2 * p * α) * eRieszVariation p₀ 0 riemannFunc 0 2 ^ p₀ := by
          gcongr
          simpa only [Real.rpow_zero, ENNReal.ofReal_one, div_one] using
            sum_le_eRieszVariation_rpow hp₀_pos 0 riemannFunc hfam
  refine memRieszBV_iff.mpr ?_
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos hp0] at hpow_le
  exact hB_ne_top (top_unique hpow_le)

/-- Fractional Pólya–Szegő inequality for Riemann's function on `[0, 2]` in `ℝ≥0∞`:
for $p > 4 / 3$ and $0 \le \alpha < 1 / 2 - 2 / (3 p)$,
$\mathcal{V}_p^\alpha(R^*; [0, 2]) \le \mathcal{V}_p^\alpha(R; [0, 2])$. -/
theorem eRieszVariation_nonincRearr_riemannFunc_le {p α : ℝ} (hp : 4 / 3 < p) (hα0 : 0 ≤ α)
    (hα1 : α < 1 / 2 - 2 / (3 * p)) :
    eRieszVariation p α (nonincRearr riemannFunc 0 2) 0 2 ≤
      eRieszVariation p α riemannFunc 0 2 := by
  have hp1 : 1 ≤ p := by linarith
  simpa only [sub_zero] using
    eRieszVariation_nonincRearr_le hp1 hα0 (alpha_le_one_sub_inv hp hα1) riemannFunc
      (by norm_num : (0 : ℝ) ≤ 2)

/-- Real-valued fractional Pólya–Szegő inequality for Riemann's function on `[0, 2]` when
$p > 4 / 3$ and $0 \le \alpha < 1 / 2 - 2 / (3 p)$. -/
theorem rieszVariation_nonincRearr_riemannFunc_le {p α : ℝ} (hp : 4 / 3 < p) (hα0 : 0 ≤ α)
    (hα1 : α < 1 / 2 - 2 / (3 * p)) :
    rieszVariation p α (nonincRearr riemannFunc 0 2) 0 2 ≤
      rieszVariation p α riemannFunc 0 2 := by
  have hp1 : 1 ≤ p := by linarith
  simpa only [sub_zero] using
    rieszVariation_nonincRearr_le hp1 hα0 (alpha_le_one_sub_inv hp hα1)
      (by norm_num : (0 : ℝ) ≤ 2) (memRieszBV_riemannFunc_of_lt hp hα0 hα1)

/-- The non-increasing rearrangement of Riemann's function belongs to
$\mathcal{BV}_p^\alpha([0, 2])$ whenever $p > 4 / 3$ and $0 \le \alpha < 1 / 2 - 2 / (3 p)$. -/
theorem riemannFunc_nonincRearr_memRieszBV {p α : ℝ} (hp : 4 / 3 < p) (hα0 : 0 ≤ α)
    (hα1 : α < 1 / 2 - 2 / (3 * p)) :
    MemRieszBV p α (nonincRearr riemannFunc 0 2) 0 2 := by
  have hp1 : 1 ≤ p := by linarith
  simpa only [sub_zero] using
    (memRieszBV_riemannFunc_of_lt hp hα0 hα1).nonincRearr hp1 hα0
      (alpha_le_one_sub_inv hp hα1) (by norm_num : (0 : ℝ) ≤ 2)

/-! ### Critical line $p = 4 / 3$ -/

/-- Monotonicity of `eRieszVariation` in the smoothness parameter $\alpha$: for $0 < p$,
$\alpha_1 \le \alpha_2$, and $a \le b$,
$\mathcal{V}_p^{\alpha_1}(f; [a, b]) \le (b - a)^{\alpha_2 - \alpha_1}
\mathcal{V}_p^{\alpha_2}(f; [a, b])$. -/
theorem eRieszVariation_mono_alpha {p α₁ α₂ : ℝ} (hp : 0 < p) (hα : α₁ ≤ α₂)
    (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    eRieszVariation p α₁ f a b ≤
      ENNReal.ofReal ((b - a) ^ (α₂ - α₁)) * eRieszVariation p α₂ f a b := by
  rcases hab.eq_or_lt with rfl | _
  · rw [eRieszVariation_def]
    have hsup :
        (⨆ (n : ℕ) (u : Fin n → ℝ) (v : Fin n → ℝ) (_ : IsIntervalFamily a a u v),
          ∑ j : Fin n, (eOsc f (Icc (u j) (v j)) /
            ENNReal.ofReal ((v j - u j) ^ α₁)) ^ p) = 0 := by
      refine le_antisymm
        (iSup_le fun n ↦ iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun h ↦ ?_) bot_le
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exfalso
        have h0 := ((isIntervalFamily_def a a u v).mp h).1 ⟨0, hn⟩
        linarith
    rw [hsup, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]
    exact bot_le
  have hα_diff : 0 ≤ α₂ - α₁ := sub_nonneg.mpr hα
  rw [eRieszVariation_def, one_div, ENNReal.rpow_inv_le_iff hp]
  refine iSup_le fun n ↦ iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun hfam ↦ ?_
  have hterm : ∀ j : Fin n,
      (eOsc f (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α₁)) ^ p ≤
        ENNReal.ofReal ((b - a) ^ (α₂ - α₁)) ^ p *
          (eOsc f (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α₂)) ^ p := fun j ↦ by
    set L : ℝ := v j - u j
    have hL : 0 < L := sub_pos.mpr (hfam.lt j)
    have hL_le : L ≤ b - a := by
      have hbd := ((isIntervalFamily_def a b u v).mp hfam).1 j
      dsimp only [L]
      linarith
    have hpow_le : ENNReal.ofReal (L ^ (α₂ - α₁)) ≤ ENNReal.ofReal ((b - a) ^ (α₂ - α₁)) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hL.le hL_le hα_diff)
    have h1_pos : 0 < ENNReal.ofReal (L ^ α₁) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hL α₁)
    have hd_pos : 0 < ENNReal.ofReal (L ^ (α₂ - α₁)) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hL (α₂ - α₁))
    have hsplit : ENNReal.ofReal (L ^ α₂) =
        ENNReal.ofReal (L ^ α₁) * ENNReal.ofReal (L ^ (α₂ - α₁)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hL.le α₁), ← Real.rpow_add hL,
        add_sub_cancel]
    have hosc_le : eOsc f (Icc (u j) (v j)) / ENNReal.ofReal (L ^ α₁) ≤
        ENNReal.ofReal ((b - a) ^ (α₂ - α₁)) *
          (eOsc f (Icc (u j) (v j)) / ENNReal.ofReal (L ^ α₂)) := by
      calc eOsc f (Icc (u j) (v j)) / ENNReal.ofReal (L ^ α₁)
          = ENNReal.ofReal (L ^ (α₂ - α₁)) *
              (eOsc f (Icc (u j) (v j)) / ENNReal.ofReal (L ^ α₂)) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, hsplit,
              ENNReal.mul_inv (Or.inl h1_pos.ne') (Or.inl ENNReal.ofReal_ne_top)]
            rw [show ENNReal.ofReal (L ^ (α₂ - α₁)) *
                  (eOsc f (Icc (u j) (v j)) *
                    ((ENNReal.ofReal (L ^ α₁))⁻¹ * (ENNReal.ofReal (L ^ (α₂ - α₁)))⁻¹)) =
                  eOsc f (Icc (u j) (v j)) * (ENNReal.ofReal (L ^ α₁))⁻¹ *
                    (ENNReal.ofReal (L ^ (α₂ - α₁)) * (ENNReal.ofReal (L ^ (α₂ - α₁)))⁻¹) by ring,
              ENNReal.mul_inv_cancel hd_pos.ne' ENNReal.ofReal_ne_top, mul_one]
        _ ≤ ENNReal.ofReal ((b - a) ^ (α₂ - α₁)) *
              (eOsc f (Icc (u j) (v j)) / ENNReal.ofReal (L ^ α₂)) := by
            gcongr
    refine (ENNReal.rpow_le_rpow hosc_le hp.le).trans_eq ?_
    exact ENNReal.mul_rpow_of_nonneg _ _ hp.le
  calc ∑ j : Fin n,
        (eOsc f (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α₁)) ^ p
      ≤ ∑ j : Fin n, ENNReal.ofReal ((b - a) ^ (α₂ - α₁)) ^ p *
          (eOsc f (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α₂)) ^ p :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ENNReal.ofReal ((b - a) ^ (α₂ - α₁)) ^ p * ∑ j : Fin n,
          (eOsc f (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α₂)) ^ p :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal ((b - a) ^ (α₂ - α₁)) ^ p * eRieszVariation p α₂ f a b ^ p := by
        gcongr
        exact sum_le_eRieszVariation_rpow hp α₂ f hfam
    _ = (ENNReal.ofReal ((b - a) ^ (α₂ - α₁)) * eRieszVariation p α₂ f a b) ^ p :=
        (ENNReal.mul_rpow_of_nonneg _ _ hp.le).symm

/-- Decreasing the smoothness parameter preserves $\mathcal{BV}_p^\alpha([a, b])$ membership
for $0 < p$ and $a \le b$. -/
theorem MemRieszBV.mono_alpha {p α₁ α₂ : ℝ} (hp : 0 < p) (hα : α₁ ≤ α₂) {f : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hf : MemRieszBV p α₂ f a b) :
    MemRieszBV p α₁ f a b :=
  memRieszBV_iff.mpr <| ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memRieszBV_iff.mp hf))
    (eRieszVariation_mono_alpha hp hα f hab)

/-- On the critical line $p = 4 / 3$, Riemann's function does not belong to
$\mathcal{BV}_{4/3}^\beta([0, 2])$ for any $\beta > 0$. -/
theorem not_memRieszBV_four_thirds_riemannFunc {β : ℝ} (hβ : 0 < β) :
    ¬ MemRieszBV (4 / 3) β riemannFunc 0 2 := by
  have hlt : ∀ {γ : ℝ}, 0 < γ → γ < 1 / 4 → ¬ MemRieszBV (4 / 3) γ riemannFunc 0 2 := by
    intro γ hγ0 hγ4 hmem
    let p : ℝ := (γ + 3 / 4)⁻¹
    have hp_gt : 1 < p := by
      dsimp only [p]
      exact (one_lt_inv₀ (by linarith)).mpr (by linarith)
    have hp_lt : p < 4 / 3 := by
      dsimp only [p]
      rw [show (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by norm_num) (by linarith)
    have hγ_eq : γ = 1 / p - 1 / (4 / 3 : ℝ) := by
      dsimp only [p]
      rw [one_div, inv_inv]
      norm_num
    rw [hγ_eq] at hmem
    exact not_memRieszBV_zero_riemannFunc_of_lt hp_gt.le hp_lt
      (hmem.of_embedding hp_gt hp_lt (by norm_num : (0 : ℝ) ≤ 2))
  by_cases hβ4 : β < 1 / 4
  · exact hlt hβ hβ4
  · intro hmem
    exact hlt (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1 / 4)
      (hmem.mono_alpha (by norm_num : (0 : ℝ) < 4 / 3) (by linarith : (1 / 8 : ℝ) ≤ β)
        (by norm_num : (0 : ℝ) ≤ 2))

end Papers.arxiv_2607_03450
