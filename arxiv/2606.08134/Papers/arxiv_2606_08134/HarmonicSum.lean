/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Abdilaziz Zoir Ugli
   Komilov, "Homogenization in fractional phase transitions at the critical scale",
   arXiv:2606.08134, https://arxiv.org/abs/2606.08134v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08134.Discretization

import PaperLib.Analysis.Sobolev.FractionalInterval.Rearrangement
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Discrete Rearrangement, Egorov Well Measures, and Asymptotic Harmonic Sums

Discrete opposite-endpoint rearrangement for antitone interaction kernels, local Egorov measure
convergence of well sublevel/superlevel sets around an isolated jump point, asymptotic pure-cell
density bounds, and logarithmic lower bounds for the shifted harmonic double sum in the
critical-scale phase-transition `Γ`-liminf argument of Braides–Komilov (`arXiv:2606.08134`,
Section 4.1).

## Main declarations

* `Papers.arxiv_2606_08134.rearrangement_lemma`,
  `Papers.arxiv_2606_08134.antitoneOn_inv_add_one_sq`,
  `Papers.arxiv_2606_08134.rearrangement_tilde_sum_ge`: discrete opposite-endpoint rearrangement
  on `Finset.Icc` and reduction of pure-cell interaction sums to the positive-octant shifted box.
* `Papers.arxiv_2606_08134.tendsto_well_measure_around_jump`,
  `Papers.arxiv_2606_08134.tendsto_well_measure_toReal_around_jump`: Egorov convergence of the
  `-1`-well and `+1`-well measures on `(t₁ - ρ, t₁ + ρ)` to `ρ` around a jump point `t₁`.
* `Papers.arxiv_2606_08134.tendsto_centeredGridCount_mul`,
  `Papers.arxiv_2606_08134.tendsto_centeredGridCount_atTop`,
  `Papers.arxiv_2606_08134.tendsto_nhdsGT_zero_of_log_ratio`: grid-count and logarithmic-scale
  asymptotics as the mesh size tends to `0⁺`.
* `Papers.arxiv_2606_08134.harmonic_sum_density`,
  `Papers.arxiv_2606_08134.harmonic_sum_density_ereal`: asymptotic pure-cell density bounds
  `(1 - 4 τ) / (1 - 2 τ) ≤ liminf (#P̃''₁ / n'') ≤ limsup (#P̃''₁ / n'') ≤ 1 / (1 - 2 τ)`.
* `Papers.arxiv_2606_08134.harmonic_sum_double_bound_of_density`,
  `Papers.arxiv_2606_08134.harmonic_sum_double_bound`,
  `Papers.arxiv_2606_08134.harmonic_sum_double_bound_ereal`,
  `Papers.arxiv_2606_08134.harmonic_sum_interaction_bound`,
  `Papers.arxiv_2606_08134.harmonic_sum_interaction_bound_ereal`: logarithmic lower bound `θ''`
  for the normalized harmonic double sum and pure-cell interaction sum.

## Source correspondence

* `2026BK.tex`:
  * Section 4.1, Step 1 (lines 626–657): `tendsto_well_measure_around_jump`,
    `tendsto_well_measure_toReal_around_jump`.
  * Section 4.1, Step 2 (`\ref{rearrangement lemma}`, `\eqref{harmonic sum l.b}`, lines 758–786):
    `rearrangement_lemma`, `antitoneOn_inv_add_one_sq`, `rearrangement_tilde_sum_ge`,
    `harmonic_sum_interaction_bound`, `harmonic_sum_interaction_bound_ereal`.
  * Section 4.1, Step 2 (Proposition `\ref{harmonic sum}`(i)–(ii), lines 787–836):
    `harmonic_sum_density`, `harmonic_sum_density_ereal`, `harmonic_sum_double_bound_of_density`,
    `harmonic_sum_double_bound`, `harmonic_sum_double_bound_ereal`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08134

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Discrete rearrangement and shifted-box reduction -/

section DiscreteRearrangement

/-- Discrete opposite-endpoint rearrangement on integer intervals `[N₁, N₂]`: for any antitone
kernel `φ : ℝ → ℝ` on `(0, ∞)` and disjoint subsets `P₁, P₂ ⊆ [N₁, N₂]`, the interaction sum
`∑ k ∈ P₁, ∑ m ∈ P₂, φ |k - m|` is bounded below by placing `P₁` at the left endpoint
`[N₁, N₁ + #P₁ - 1]` and `P₂` at the right endpoint `[N₂ - #P₂ + 1, N₂]`. -/
theorem rearrangement_lemma {φ : ℝ → ℝ} (hφ : AntitoneOn φ (Ioi 0))
    {N₁ N₂ : ℤ} {P₁ P₂ : Finset ℤ}
    (hdisj : Disjoint P₁ P₂)
    (hP₁ : (P₁ : Set ℤ) ⊆ Icc N₁ N₂) (hP₂ : (P₂ : Set ℤ) ⊆ Icc N₁ N₂) :
    ∑ k ∈ Finset.Icc N₁ (N₁ + (P₁.card : ℤ) - 1),
      ∑ m ∈ Finset.Icc (N₂ - (P₂.card : ℤ) + 1) N₂, φ |(k - m : ℝ)| ≤
      ∑ k ∈ P₁, ∑ m ∈ P₂, φ |(k - m : ℝ)| := by
  have h1 : Finset.Icc N₁ (N₁ + (P₁.card : ℤ) - 1) = Finset.Ico N₁ (N₁ + (P₁.card : ℤ)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have h2 : Finset.Icc (N₂ - (P₂.card : ℤ) + 1) N₂ = Finset.Ioc (N₂ - (P₂.card : ℤ)) N₂ := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [h1, h2]
  exact MeasureTheory.sum_sum_antitoneOn_Ico_Ioc_le_Icc hφ hdisj hP₁ hP₂

/-- The discrete interaction kernel `t ↦ 1 / (t + 1)²` is antitone on `(0, ∞)`. -/
theorem antitoneOn_inv_add_one_sq : AntitoneOn (fun t : ℝ ↦ 1 / (t + 1) ^ 2) (Ioi 0) := by
  intro x hx y hy hxy
  rw [mem_Ioi] at hx hy
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)

/-- Deterministic reduction of the discrete interaction sum over disjoint subsets
`P̃₁, P̃₂ ⊆ centeredGridIdx ρ h` covering all but at most `N''` (`N'' ≥ 1`) cells to the shifted
positive-index double sum over `[N'', #P̃₁ + N'' - 1] × [N'', 2 n'' - #P̃₁ - N'']`. -/
theorem rearrangement_tilde_sum_ge {ρ h : ℝ} {Ptilde₁ Ptilde₂ : Finset ℤ} {N'' : ℕ}
    (hN'' : 1 ≤ N'')
    (hdisj : Disjoint Ptilde₁ Ptilde₂)
    (hP₁ : Ptilde₁ ⊆ centeredGridIdx ρ h) (hP₂ : Ptilde₂ ⊆ centeredGridIdx ρ h)
    (hcard : 2 * centeredGridCount ρ h ≤ Ptilde₁.card + Ptilde₂.card + N'') :
    ∑ k ∈ Finset.Icc (N'' : ℤ) ((Ptilde₁.card + N'' - 1 : ℕ) : ℤ),
      ∑ m ∈ Finset.Icc (N'' : ℤ) ((2 * centeredGridCount ρ h - Ptilde₁.card - N'' : ℕ) : ℤ),
        1 / ((m + k + 1 : ℝ) ^ 2) ≤
      ∑ k ∈ Ptilde₁, ∑ m ∈ Ptilde₂, 1 / (|(m - k : ℝ)| + 1) ^ 2 := by
  set n := centeredGridCount ρ h
  have hsub₁ : (Ptilde₁ : Set ℤ) ⊆ Icc (-(n : ℤ)) ((n : ℤ) - 1) := by
    intro k hk
    have hk' := mem_centeredGridIdx.mp (hP₁ hk)
    exact ⟨hk'.1, by omega⟩
  have hsub₂ : (Ptilde₂ : Set ℤ) ⊆ Icc (-(n : ℤ)) ((n : ℤ) - 1) := by
    intro k hk
    have hk' := mem_centeredGridIdx.mp (hP₂ hk)
    exact ⟨hk'.1, by omega⟩
  have hrearr := rearrangement_lemma antitoneOn_inv_add_one_sq hdisj hsub₁ hsub₂
  have hsymm :
      (∑ k ∈ Ptilde₁, ∑ m ∈ Ptilde₂, 1 / (|(k - m : ℝ)| + 1) ^ 2) =
        ∑ k ∈ Ptilde₁, ∑ m ∈ Ptilde₂, 1 / (|(m - k : ℝ)| + 1) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by
      rw [show (k - m : ℝ) = (k : ℝ) - (m : ℝ) by rfl,
        show (m - k : ℝ) = (m : ℝ) - (k : ℝ) by rfl, abs_sub_comm]
  rw [hsymm] at hrearr
  refine le_trans ?_ hrearr
  let k₀ : ℤ := -(n : ℤ) + (Ptilde₁.card : ℤ) - 1
  let m₀ : ℤ := (n : ℤ) - 1 - (Ptilde₂.card : ℤ) + 1
  have hm₀_le : m₀ ≤ k₀ + 2 * (N'' : ℤ) := by
    dsimp [k₀, m₀]
    omega
  have hsub_inner : Finset.Icc (k₀ + 2 * (N'' : ℤ)) ((n : ℤ) - 1) ⊆ Finset.Icc m₀ ((n : ℤ) - 1) :=
    Finset.Icc_subset_Icc_left hm₀_le
  have hdrop :
      (∑ k ∈ Finset.Icc (-(n : ℤ)) k₀,
        ∑ m ∈ Finset.Icc (k₀ + 2 * (N'' : ℤ)) ((n : ℤ) - 1), 1 / (|(k - m : ℝ)| + 1) ^ 2) ≤
      ∑ k ∈ Finset.Icc (-(n : ℤ)) k₀,
        ∑ m ∈ Finset.Icc m₀ ((n : ℤ) - 1), 1 / (|(k - m : ℝ)| + 1) ^ 2 :=
    Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hsub_inner
      fun _ _ _ ↦ by positivity
  refine le_trans ?_ hdrop
  by_cases hN₂ : Ptilde₁.card + N'' ≤ 2 * n
  · refine le_of_eq ?_
    let c : ℤ := k₀ + (N'' : ℤ)
    have houter :
        (∑ k ∈ Finset.Icc (N'' : ℤ) ((Ptilde₁.card + N'' - 1 : ℕ) : ℤ),
          ∑ m ∈ Finset.Icc (N'' : ℤ) ((2 * n - Ptilde₁.card - N'' : ℕ) : ℤ),
            1 / ((m + k + 1 : ℝ) ^ 2)) =
        ∑ k' ∈ Finset.Icc (-(n : ℤ)) k₀,
          ∑ m' ∈ Finset.Icc (k₀ + 2 * (N'' : ℤ)) ((n : ℤ) - 1),
            1 / (|(k' - m' : ℝ)| + 1) ^ 2 := by
      refine Finset.sum_bij (fun k _ ↦ c - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        dsimp [c, k₀]; omega
      · intro k₁ _ k₂ _ h; dsimp [c] at h; omega
      · intro k' hk'
        refine ⟨c - k', ?_, by dsimp [c]; ring⟩
        rw [Finset.mem_Icc] at hk' ⊢
        dsimp [c, k₀]; omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        refine Finset.sum_bij (fun m _ ↦ c + m) ?_ ?_ ?_ ?_
        · intro m hm
          rw [Finset.mem_Icc] at hm ⊢
          dsimp [c, k₀]; omega
        · intro m₁ _ m₂ _ h; dsimp [c] at h; omega
        · intro m' hm'
          refine ⟨m' - c, ?_, by dsimp [c]; ring⟩
          rw [Finset.mem_Icc] at hm' ⊢
          dsimp [c, k₀]; omega
        · intro m hm
          rw [Finset.mem_Icc] at hm
          have hpos : 0 ≤ (m : ℝ) + (k : ℝ) := by
            have : 0 ≤ m + k := by omega
            exact_mod_cast this
          have hdiff : ((c - k : ℤ) - (c + m : ℤ) : ℝ) = -((m : ℝ) + (k : ℝ)) := by
            push_cast; ring
          rw [hdiff, abs_neg, abs_of_nonneg hpos]
    exact houter
  · have hzero : 2 * n - Ptilde₁.card - N'' = 0 := by omega
    have hempty : Finset.Icc (N'' : ℤ) ((0 : ℕ) : ℤ) = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hzero, hempty]
    simp only [Finset.sum_empty, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

end DiscreteRearrangement

/-! ### Local jump-well measure convergence via Egorov -/

section EgorovJumpWells

private lemma ae_eq_set_restrict {S : Set ℝ} (hS : MeasurableSet S)
    {u v : ℝ → ℝ} (h : u =ᵐ[volume.restrict S] v) (P : ℝ → Prop) :
    ({t ∈ S | P (u t)} : Set ℝ) =ᵐ[volume] ({t ∈ S | P (v t)} : Set ℝ) := by
  refine Filter.eventuallyEqSet_iff.mpr ?_
  filter_upwards [(ae_restrict_iff' hS).mp h] with t ht
  exact and_congr_right fun htS ↦ by rw [ht htS]

/-- Local Egorov lower bound: if `u_n → -1` a.e. on `J = (a, b) ⊆ I = (l, r)`, then for every
`τ > 0` and `κ > 0`, eventually `volume {t ∈ I | u_n t ≤ τ - 1} ≥ (b - a) - κ`. -/
private lemma eventually_le_volume_sublevel_of_ae_neg_one {l r a b τ κ : ℝ} {u : ℕ → ℝ → ℝ}
    (hJI : Ioo a b ⊆ Ioo l r) (hτ : 0 < τ) (hκ : 0 < κ)
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Ioo l r)))
    (hu_ae : ∀ᵐ t ∂volume.restrict (Ioo a b), Tendsto (fun n ↦ u n t) atTop (𝓝 (-1 : ℝ))) :
    ∀ᶠ n in atTop, ENNReal.ofReal ((b - a) - κ) ≤ volume {t ∈ Ioo l r | u n t ≤ τ - 1} := by
  let u' : ℕ → ℝ → ℝ := fun n ↦ (hu_meas n).mk (u n)
  have hu'_sm : ∀ n, StronglyMeasurable (u' n) := fun n ↦ (hu_meas n).stronglyMeasurable_mk
  have hae_all : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ n, u n t = u' n t :=
    ae_all_iff.mpr fun n ↦ ae_restrict_of_ae_restrict_of_subset hJI (hu_meas n).ae_eq_mk
  have hfg : ∀ᵐ t ∂volume, t ∈ Ioo a b → Tendsto (fun n ↦ u' n t) atTop (𝓝 (-1 : ℝ)) := by
    rw [← ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hu_ae, hae_all] with t ht heq
    simpa only [heq] using ht
  have hJ_fin : volume (Ioo a b) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  obtain ⟨E, hEJ, hE_meas, hE_vol, hunif⟩ :=
    MeasureTheory.tendstoUniformlyOn_of_ae_tendsto hu'_sm stronglyMeasurable_const
      measurableSet_Ioo hJ_fin hfg (ENNReal.ofReal_pos.mpr hκ)
  let G := Ioo a b \ E
  have hE_fin : volume E ≠ ⊤ := ne_top_of_le_ne_top hJ_fin (measure_mono hEJ)
  have hG_vol : ENNReal.ofReal ((b - a) - κ) ≤ volume G := by
    have hdiff : volume G = ENNReal.ofReal (b - a) - volume E := by
      rw [measure_sdiff hEJ hE_meas.nullMeasurableSet hE_fin, Real.volume_Ioo]
    rw [hdiff, ENNReal.ofReal_sub _ hκ.le]
    exact tsub_le_tsub_left hE_vol _
  have hunif_τ := (Metric.tendstoUniformlyOn_iff.mp hunif) τ hτ
  filter_upwards [hunif_τ] with n hn
  have hG_sub : G ⊆ {t ∈ Ioo l r | u' n t ≤ τ - 1} := fun t ht ↦ by
    have hdist : dist (-1 : ℝ) (u' n t) < τ := hn t ht
    rw [Real.dist_eq] at hdist
    exact ⟨hJI ht.1, by linarith [(abs_lt.mp hdist).1]⟩
  have hvol_eq :
      volume {t ∈ Ioo l r | u' n t ≤ τ - 1} = volume {t ∈ Ioo l r | u n t ≤ τ - 1} :=
    measure_congr (ae_eq_set_restrict measurableSet_Ioo (hu_meas n).ae_eq_mk.symm (· ≤ τ - 1))
  exact hG_vol.trans ((measure_mono hG_sub).trans_eq hvol_eq)

/-- Disjointness sum bound on `(l, r)` for `τ < 1`: the `-1`-well sublevel set and `+1`-well
superlevel set have total measure at most `r - l`. -/
private lemma volume_sublevel_add_superlevel_le {l r τ : ℝ} {u : ℝ → ℝ}
    (hlr : l ≤ r) (hτ : τ < 1)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Ioo l r))) :
    (volume {t ∈ Ioo l r | u t ≤ τ - 1}).toReal +
      (volume {t ∈ Ioo l r | 1 - τ ≤ u t}).toReal ≤ r - l := by
  let u' := hu_meas.mk u
  have hu'_meas : Measurable u' := hu_meas.stronglyMeasurable_mk.measurable
  let A' := {t ∈ Ioo l r | u' t ≤ τ - 1}
  let B' := {t ∈ Ioo l r | 1 - τ ≤ u' t}
  have hA_eq : volume {t ∈ Ioo l r | u t ≤ τ - 1} = volume A' :=
    measure_congr (ae_eq_set_restrict measurableSet_Ioo hu_meas.ae_eq_mk (· ≤ τ - 1))
  have hB_eq : volume {t ∈ Ioo l r | 1 - τ ≤ u t} = volume B' :=
    measure_congr (ae_eq_set_restrict measurableSet_Ioo hu_meas.ae_eq_mk (1 - τ ≤ ·))
  have hB'_meas : MeasurableSet B' := measurableSet_Ioo.inter (hu'_meas measurableSet_Ici)
  have hdisj : Disjoint A' B' := Set.disjoint_left.mpr fun _ htA htB ↦ by linarith [htA.2, htB.2]
  have hsum : volume A' + volume B' ≤ ENNReal.ofReal (r - l) := by
    rw [← measure_union hdisj hB'_meas, ← Real.volume_Ioo]
    exact measure_mono (union_subset (fun _ ht ↦ ht.1) (fun _ ht ↦ ht.1))
  have hA_ne : volume A' ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hsum)
  have hB_ne : volume B' ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans hsum)
  rw [hA_eq, hB_eq, ← ENNReal.toReal_add hA_ne hB_ne,
    ← ENNReal.toReal_ofReal (sub_nonneg.mpr hlr)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum

/-- Around an isolated jump point `t₁` where `u_n → u₀` a.e. on `(t₁ - ρ, t₁ + ρ)` and `u₀`
takes opposite values `s, -s ∈ {-1, 1}` on `(t₁ - ρ, t₁)` and `(t₁, t₁ + ρ)`, both well
preimages `{u_n ≤ τ - 1}` and `{1 - τ ≤ u_n}` inside `(t₁ - ρ, t₁ + ρ)` have Lebesgue measure
converging to `ρ` for every `τ ∈ (0, 1)`. -/
theorem tendsto_well_measure_toReal_around_jump {t₁ ρ s : ℝ} {u : ℕ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hρ : 0 < ρ)
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ))))
    (hu_ae : ∀ᵐ t ∂volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ)),
      Tendsto (fun n ↦ u n t) atTop (𝓝 (u₀ t)))
    (hs : s = -1 ∨ s = 1)
    (hu_left : u₀ =ᵐ[volume.restrict (Ioo (t₁ - ρ) t₁)] fun _ ↦ s)
    (hu_right : u₀ =ᵐ[volume.restrict (Ioo t₁ (t₁ + ρ))] fun _ ↦ -s)
    {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ (volume {t ∈ Ioo (t₁ - ρ) (t₁ + ρ) | u n t ≤ τ - 1}).toReal)
        atTop (𝓝 ρ) ∧
      Tendsto (fun n ↦ (volume {t ∈ Ioo (t₁ - ρ) (t₁ + ρ) | 1 - τ ≤ u n t}).toReal)
        atTop (𝓝 ρ) := by
  let I := Ioo (t₁ - ρ) (t₁ + ρ)
  let J_L := Ioo (t₁ - ρ) t₁
  let J_R := Ioo t₁ (t₁ + ρ)
  have hJL_sub : J_L ⊆ I := Ioo_subset_Ioo le_rfl (by linarith)
  have hJR_sub : J_R ⊆ I := Ioo_subset_Ioo (by linarith) le_rfl
  have hae_L : ∀ᵐ t ∂volume.restrict J_L, Tendsto (fun n ↦ u n t) atTop (𝓝 s) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hJL_sub hu_ae, hu_left] with t ht hs_eq
    rwa [hs_eq] at ht
  have hae_R : ∀ᵐ t ∂volume.restrict J_R, Tendsto (fun n ↦ u n t) atTop (𝓝 (-s)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hJR_sub hu_ae, hu_right] with t ht hs_eq
    rwa [hs_eq] at ht
  have hneg_meas : ∀ n, AEStronglyMeasurable (fun t ↦ -u n t) (volume.restrict I) :=
    fun n ↦ (hu_meas n).neg
  have hB_eq : ∀ n,
      {t ∈ Ioo (t₁ - ρ) (t₁ + ρ) | -u n t ≤ τ - 1} =
        {t ∈ Ioo (t₁ - ρ) (t₁ + ρ) | 1 - τ ≤ u n t} := fun n ↦ by
    ext t
    simp only [mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
  have hlb : ∀ κ > 0,
      (∀ᶠ n in atTop, ENNReal.ofReal (ρ - κ) ≤ volume {t ∈ I | u n t ≤ τ - 1}) ∧
        (∀ᶠ n in atTop, ENNReal.ofReal (ρ - κ) ≤ volume {t ∈ I | 1 - τ ≤ u n t}) := by
    intro κ hκ
    rcases hs with rfl | rfl
    · refine ⟨?_, ?_⟩
      · have h := eventually_le_volume_sublevel_of_ae_neg_one hJL_sub hτ.1 hκ hu_meas hae_L
        rwa [show t₁ - (t₁ - ρ) = ρ by ring] at h
      · have hae_R' : ∀ᵐ t ∂volume.restrict J_R, Tendsto (fun n ↦ -u n t) atTop (𝓝 (-1 : ℝ)) := by
          filter_upwards [hae_R] with t ht
          simpa using ht.neg
        have h := eventually_le_volume_sublevel_of_ae_neg_one hJR_sub hτ.1 hκ hneg_meas hae_R'
        rw [show t₁ + ρ - t₁ = ρ by ring] at h
        dsimp only [I]
        simpa only [hB_eq] using h
    · refine ⟨?_, ?_⟩
      · have h := eventually_le_volume_sublevel_of_ae_neg_one hJR_sub hτ.1 hκ hu_meas hae_R
        rwa [show t₁ + ρ - t₁ = ρ by ring] at h
      · have hae_L' : ∀ᵐ t ∂volume.restrict J_L, Tendsto (fun n ↦ -u n t) atTop (𝓝 (-1 : ℝ)) := by
          filter_upwards [hae_L] with t ht
          simpa using ht.neg
        have h := eventually_le_volume_sublevel_of_ae_neg_one hJL_sub hτ.1 hκ hneg_meas hae_L'
        rw [show t₁ - (t₁ - ρ) = ρ by ring] at h
        dsimp only [I]
        simpa only [hB_eq] using h
  have hI_ne : ∀ (S : Set ℝ), S ⊆ I → volume S ≠ ⊤ := fun S hS ↦
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono hS)
  have hboth : ∀ ε > 0, ∀ᶠ n in atTop,
      |(volume {t ∈ I | u n t ≤ τ - 1}).toReal - ρ| < ε ∧
        |(volume {t ∈ I | 1 - τ ≤ u n t}).toReal - ρ| < ε := by
    intro ε hε
    let κ := min (ε / 2) ρ
    have hκ_pos : 0 < κ := lt_min (half_pos hε) hρ
    have hκ_le_ρ : κ ≤ ρ := min_le_right _ _
    have hκ_lt_ε : κ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    obtain ⟨hA_lb, hB_lb⟩ := hlb κ hκ_pos
    filter_upwards [hA_lb, hB_lb] with n hAn hBn
    have hA_ge : ρ - κ ≤ (volume {t ∈ I | u n t ≤ τ - 1}).toReal := by
      have := ENNReal.toReal_mono (hI_ne _ (sep_subset _ _)) hAn
      rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hκ_le_ρ)] at this
    have hB_ge : ρ - κ ≤ (volume {t ∈ I | 1 - τ ≤ u n t}).toReal := by
      have := ENNReal.toReal_mono (hI_ne _ (sep_subset _ _)) hBn
      rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hκ_le_ρ)] at this
    have hsum := volume_sublevel_add_superlevel_le (by linarith : t₁ - ρ ≤ t₁ + ρ) hτ.2 (hu_meas n)
    rw [show t₁ + ρ - (t₁ - ρ) = 2 * ρ by ring] at hsum
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  · filter_upwards [hboth ε hε] with n hn; simpa only [Real.dist_eq] using hn.1
  · filter_upwards [hboth ε hε] with n hn; simpa only [Real.dist_eq] using hn.2

/-- Egorov measure convergence (`ℝ≥0∞`-valued) of both well preimages `{u_n ≤ τ - 1}` and
`{1 - τ ≤ u_n}` on `(t₁ - ρ, t₁ + ρ)` toward `ENNReal.ofReal ρ` around an isolated jump `t₁`. -/
theorem tendsto_well_measure_around_jump {t₁ ρ s : ℝ} {u : ℕ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hρ : 0 < ρ)
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ))))
    (hu_ae : ∀ᵐ t ∂volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ)),
      Tendsto (fun n ↦ u n t) atTop (𝓝 (u₀ t)))
    (hs : s = -1 ∨ s = 1)
    (hu_left : u₀ =ᵐ[volume.restrict (Ioo (t₁ - ρ) t₁)] fun _ ↦ s)
    (hu_right : u₀ =ᵐ[volume.restrict (Ioo t₁ (t₁ + ρ))] fun _ ↦ -s)
    {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ volume {t ∈ Ioo (t₁ - ρ) (t₁ + ρ) | u n t ≤ τ - 1})
        atTop (𝓝 (ENNReal.ofReal ρ)) ∧
      Tendsto (fun n ↦ volume {t ∈ Ioo (t₁ - ρ) (t₁ + ρ) | 1 - τ ≤ u n t})
        atTop (𝓝 (ENNReal.ofReal ρ)) := by
  obtain ⟨hA, hB⟩ :=
    tendsto_well_measure_toReal_around_jump hρ hu_meas hu_ae hs hu_left hu_right hτ
  have hI_fin : volume (Ioo (t₁ - ρ) (t₁ + ρ)) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  refine ⟨(ENNReal.tendsto_ofReal hA).congr fun n ↦ ?_,
    (ENNReal.tendsto_ofReal hB).congr fun n ↦ ?_⟩
  · exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top hI_fin (measure_mono (sep_subset _ _)))
  · exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top hI_fin (measure_mono (sep_subset _ _)))

end EgorovJumpWells

/-! ### Grid-count asymptotics and pure-cell density bounds -/

section HarmonicSumDensity

/-- As `h → 0⁺`, `centeredGridCount ρ h * h = ⌊ρ / h⌋₊ * h → ρ`. -/
theorem tendsto_centeredGridCount_mul {ι : Type*} {l' : Filter ι} {ρ : ℝ} {h : ι → ℝ}
    (hρ : 0 < ρ) (hh : Tendsto h l' (𝓝[>] (0 : ℝ))) :
    Tendsto (fun i ↦ (centeredGridCount ρ (h i) : ℝ) * h i) l' (𝓝 ρ) := by
  have hh0 : Tendsto h l' (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hh
  have hh_pos : ∀ᶠ i in l', 0 < h i := hh.eventually eventually_mem_nhdsWithin
  have hlow : Tendsto (fun i ↦ ρ - h i) l' (𝓝 ρ) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hh0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hh_pos] with i hhi
    rw [centeredGridCount_def]
    have hlt : ρ / h i - 1 < (⌊ρ / h i⌋₊ : ℝ) :=
      sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one (ρ / h i))
    have hmul := mul_lt_mul_of_pos_right hlt hhi
    rw [sub_mul, div_mul_cancel₀ _ hhi.ne', one_mul] at hmul
    exact hmul.le
  · filter_upwards [hh_pos] with i hhi
    rw [centeredGridCount_def]
    have hle : (⌊ρ / h i⌋₊ : ℝ) ≤ ρ / h i := Nat.floor_le (div_nonneg hρ.le hhi.le)
    have hmul := mul_le_mul_of_nonneg_right hle hhi.le
    rwa [div_mul_cancel₀ _ hhi.ne'] at hmul

/-- As `h → 0⁺` (`ρ > 0`), `centeredGridCount ρ h = ⌊ρ / h⌋₊ → +∞`. -/
theorem tendsto_centeredGridCount_atTop {ι : Type*} {l' : Filter ι} {ρ : ℝ} {h : ι → ℝ}
    (hρ : 0 < ρ) (hh : Tendsto h l' (𝓝[>] (0 : ℝ))) :
    Tendsto (fun i ↦ centeredGridCount ρ (h i)) l' atTop := by
  have hinv : Tendsto (fun i ↦ ρ * (h i)⁻¹) l' atTop :=
    Tendsto.const_mul_atTop hρ (tendsto_inv_nhdsGT_zero.comp hh)
  have hdiv : Tendsto (fun i ↦ ρ / h i) l' atTop := by
    simpa only [div_eq_mul_inv] using hinv
  exact tendsto_nat_floor_atTop.comp hdiv

/-- If `ε → 0⁺`, `0 < h` eventually, and `log h / log ε → θ > 0`, then `h → 0⁺`. -/
theorem tendsto_nhdsGT_zero_of_log_ratio {ι : Type*} {l' : Filter ι} {ε h : ι → ℝ} {θ : ℝ}
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ))) (hh_pos : ∀ᶠ i in l', 0 < h i)
    (hlog : Tendsto (fun i ↦ Real.log (h i) / Real.log (ε i)) l' (𝓝 θ))
    (hθ : 0 < θ) :
    Tendsto h l' (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, hh_pos⟩
  have hlogε : Tendsto (fun i ↦ Real.log (ε i)) l' atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hε
  have hmul : Tendsto (fun i ↦ (θ / 2) * Real.log (ε i)) l' atBot :=
    Tendsto.const_mul_atBot (half_pos hθ) hlogε
  have hlogh : Tendsto (fun i ↦ Real.log (h i)) l' atBot := by
    refine tendsto_atBot_mono' l' ?_ hmul
    filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one),
      hlog (Ioi_mem_nhds (half_lt_self hθ))] with i hi hgt
    have hneg : Real.log (ε i) < 0 := Real.log_neg hi.1 hi.2
    exact ((lt_div_iff_of_neg hneg).mp hgt).le
  refine (Real.tendsto_exp_atBot.comp hlogh).congr' ?_
  filter_upwards [hh_pos] with i hhi
  exact Real.exp_log hhi

private lemma sum_card_mul_le_volume_filter {l r t₁ h c : ℝ} {u : ℝ → ℝ} {P : ℝ → Prop}
    {S : Finset ℤ}
    (hP : MeasurableSet {x : ℝ | P x}) (hc : 0 ≤ c)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Ioo l r)))
    (hS_sub : ∀ k ∈ S, gridOpenCell t₁ h k ⊆ Ioo l r)
    (hS_vol : ∀ k ∈ S, c ≤ (volume {t ∈ gridCell t₁ h k | P (u t)}).toReal) :
    (S.card : ℝ) * c ≤ (volume {t ∈ Ioo l r | P (u t)}).toReal := by
  let u' := hu_meas.mk u
  have hu'_meas : Measurable u' := hu_meas.stronglyMeasurable_mk.measurable
  let Q : Set ℝ := {t ∈ Ioo l r | P (u' t)}
  have hQ_eq : volume {t ∈ Ioo l r | P (u t)} = volume Q :=
    measure_congr (ae_eq_set_restrict measurableSet_Ioo hu_meas.ae_eq_mk P)
  have hQ_fin : volume Q ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono (sep_subset _ _))
  let Qk : ℤ → Set ℝ := fun k ↦ {t ∈ gridOpenCell t₁ h k | P (u' t)}
  have hQk_meas : ∀ k ∈ S, MeasurableSet (Qk k) :=
    fun _ _ ↦ measurableSet_Ioo.inter (hu'_meas hP)
  have hQk_disj : (S : Set ℤ).PairwiseDisjoint Qk :=
    fun j _ k _ hjk ↦ (pairwise_disjoint_gridOpenCell t₁ h hjk).mono
      (sep_subset _ _) (sep_subset _ _)
  have hQk_sub : (⋃ k ∈ S, Qk k) ⊆ Q :=
    iUnion₂_subset fun k hk t ht ↦ ⟨hS_sub k hk ht.1, ht.2⟩
  have hQk_vol : ∀ k ∈ S, ENNReal.ofReal c ≤ volume (Qk k) := by
    intro k hk
    have hae_open : u =ᵐ[volume.restrict (gridOpenCell t₁ h k)] u' :=
      ae_restrict_of_ae_restrict_of_subset (hS_sub k hk) hu_meas.ae_eq_mk
    have hae_cell : u =ᵐ[volume.restrict (gridCell t₁ h k)] u' := by
      rwa [gridCell_def, ← Measure.restrict_congr_set Ioo_ae_eq_Ico]
    have h1 : ({t ∈ gridCell t₁ h k | P (u t)} : Set ℝ) =ᵐ[volume]
        {t ∈ gridCell t₁ h k | P (u' t)} :=
      ae_eq_set_restrict measurableSet_Ico hae_cell P
    have h2 : ({t ∈ gridCell t₁ h k | P (u' t)} : Set ℝ) =ᵐ[volume] Qk k :=
      Filter.eventuallyEqSet_iff.mpr <| by
        filter_upwards [Filter.eventuallyEqSet_iff.mp (Ioo_ae_eq_Ico (μ := volume)
          (a := t₁ + (k : ℝ) * h) (b := t₁ + ((k : ℝ) + 1) * h)).symm] with t ht
        exact and_congr_left fun _ ↦ ht
    have hveq : volume {t ∈ gridCell t₁ h k | P (u t)} = volume (Qk k) :=
      measure_congr (h1.trans h2)
    have hfin : volume (Qk k) ≠ ⊤ :=
      ne_top_of_le_ne_top hQ_fin (measure_mono fun t ht ↦ ⟨hS_sub k hk ht.1, ht.2⟩)
    calc ENNReal.ofReal c
        ≤ ENNReal.ofReal (volume {t ∈ gridCell t₁ h k | P (u t)}).toReal :=
          ENNReal.ofReal_le_ofReal (hS_vol k hk)
      _ = volume (Qk k) := by rw [hveq, ENNReal.ofReal_toReal hfin]
  have hsum : ENNReal.ofReal ((S.card : ℝ) * c) ≤ volume Q := by
    calc ENNReal.ofReal ((S.card : ℝ) * c)
        = ∑ _k ∈ S, ENNReal.ofReal c := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ∑ k ∈ S, volume (Qk k) := Finset.sum_le_sum hQk_vol
      _ = volume (⋃ k ∈ S, Qk k) := (measure_biUnion_finset hQk_disj hQk_meas).symm
      _ ≤ volume Q := measure_mono hQk_sub
  rw [hQ_eq, ← ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hc)]
  exact ENNReal.toReal_mono hQ_fin hsum

private lemma tendsto_wrong_well_half_zero {a b τ : ℝ} {u : ℕ → ℝ → ℝ}
    (hab : a < b) (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Ioo a b)))
    (hu_ae : ∀ᵐ t ∂volume.restrict (Ioo a b), Tendsto (fun n ↦ u n t) atTop (𝓝 (-1 : ℝ))) :
    Tendsto (fun n ↦ (volume {t ∈ Ioo a b | 1 - τ ≤ u n t}).toReal) atTop (𝓝 0) := by
  have hJ_ne : ∀ (S : Set ℝ), S ⊆ Ioo a b → volume S ≠ ⊤ := fun S hS ↦
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono hS)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let κ := min (ε / 2) (b - a)
  have hκ_pos : 0 < κ := lt_min (half_pos hε) (sub_pos.mpr hab)
  have hκ_le : κ ≤ b - a := min_le_right _ _
  have hκ_lt : κ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hlb := eventually_le_volume_sublevel_of_ae_neg_one Subset.rfl hτ.1 hκ_pos hu_meas hu_ae
  filter_upwards [hlb] with n hn
  have hA_ge : (b - a) - κ ≤ (volume {t ∈ Ioo a b | u n t ≤ τ - 1}).toReal := by
    have := ENNReal.toReal_mono (hJ_ne _ (sep_subset _ _)) hn
    rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hκ_le)] at this
  have hsum := volume_sublevel_add_superlevel_le hab.le hτ.2 (hu_meas n)
  have hB_nn : 0 ≤ (volume {t ∈ Ioo a b | 1 - τ ≤ u n t}).toReal := ENNReal.toReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hB_nn]
  linarith

private lemma tendsto_card_indexSetP3_div_zero {t₁ ρ s τ : ℝ} {h : ℕ → ℝ}
    {u : ℕ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hρ : 0 < ρ)
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ))))
    (hu_ae : ∀ᵐ t ∂volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ)),
      Tendsto (fun n ↦ u n t) atTop (𝓝 (u₀ t)))
    (hs : s = -1 ∨ s = 1)
    (hu_left : u₀ =ᵐ[volume.restrict (Ioo (t₁ - ρ) t₁)] fun _ ↦ s)
    (hu_right : u₀ =ᵐ[volume.restrict (Ioo t₁ (t₁ + ρ))] fun _ ↦ -s)
    (hh : Tendsto h atTop (𝓝[>] (0 : ℝ)))
    (hτ : τ ∈ Ioo (0 : ℝ) (1 / 8)) :
    Tendsto
      (fun n ↦ ((indexSetP3 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n))).card : ℝ) /
        (centeredGridCount ρ (h n) : ℝ))
      atTop (𝓝 0) := by
  let J_L := Ioo (t₁ - ρ) t₁
  let J_R := Ioo t₁ (t₁ + ρ)
  have hτ01 : τ ∈ Ioo (0 : ℝ) 1 := ⟨hτ.1, by linarith [hτ.2]⟩
  have hJL_sub : J_L ⊆ Ioo (t₁ - ρ) (t₁ + ρ) := Ioo_subset_Ioo le_rfl (by linarith)
  have hJR_sub : J_R ⊆ Ioo (t₁ - ρ) (t₁ + ρ) := Ioo_subset_Ioo (by linarith) le_rfl
  have huL_meas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict J_L) :=
    fun n ↦ (hu_meas n).mono_measure (Measure.restrict_mono hJL_sub le_rfl)
  have huR_meas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict J_R) :=
    fun n ↦ (hu_meas n).mono_measure (Measure.restrict_mono hJR_sub le_rfl)
  have hae_L : ∀ᵐ t ∂volume.restrict J_L, Tendsto (fun n ↦ u n t) atTop (𝓝 s) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hJL_sub hu_ae, hu_left] with t ht h1
    rwa [h1] at ht
  have hae_R : ∀ᵐ t ∂volume.restrict J_R, Tendsto (fun n ↦ u n t) atTop (𝓝 (-s)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hJR_sub hu_ae, hu_right] with t ht h1
    rwa [h1] at ht
  have hsub_L : ∀ {n : ℕ}, 0 < h n →
      ∀ k ∈ (indexSetP3 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n))).filter (· < 0),
        gridOpenCell t₁ (h n) k ⊆ J_L := by
    intro n hhn k hk
    have hk_mem := Finset.mem_filter.mp hk
    have hcell := gridOpenCell_subset_Ioo_centeredGridIdx (t₁ := t₁) hρ.le hhn
      (mem_indexSetP3.mp hk_mem.1).1
    have hk1 : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : k + 1 ≤ 0)
    intro t ht
    exact ⟨(hcell ht).1, (mem_gridOpenCell.mp ht).2.trans_le (by nlinarith)⟩
  have hsub_R : ∀ {n : ℕ}, 0 < h n →
      ∀ k ∈ (indexSetP3 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n))).filter (¬ · < 0),
        gridOpenCell t₁ (h n) k ⊆ J_R := by
    intro n hhn k hk
    have hk_mem := Finset.mem_filter.mp hk
    have hcell := gridOpenCell_subset_Ioo_centeredGridIdx (t₁ := t₁) hρ.le hhn
      (mem_indexSetP3.mp hk_mem.1).1
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 0 ≤ k)
    intro t ht
    exact ⟨lt_of_le_of_lt (by nlinarith) (mem_gridOpenCell.mp ht).1, (hcell ht).2⟩
  have hh_pos : ∀ᶠ n in atTop, 0 < h n := hh.eventually eventually_mem_nhdsWithin
  obtain ⟨err, herr_tendsto, herr_bound⟩ : ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        ((indexSetP3 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n))).card : ℝ) * (τ * h n) ≤
          err n := by
    rcases hs with rfl | rfl
    · refine ⟨fun n ↦ (volume {t ∈ J_L | 1 - τ ≤ u n t}).toReal +
          (volume {t ∈ J_R | u n t ≤ τ - 1}).toReal, ?_, ?_⟩
      · have h1 := tendsto_wrong_well_half_zero (by linarith) hτ01 huL_meas hae_L
        have hae_R' : ∀ᵐ t ∂volume.restrict J_R, Tendsto (fun n ↦ -u n t) atTop (𝓝 (-1 : ℝ)) := by
          filter_upwards [hae_R] with t ht; simpa using ht.neg
        have h2 := tendsto_wrong_well_half_zero (u := fun n t ↦ -u n t) (by linarith) hτ01
          (fun n ↦ (huR_meas n).neg) hae_R'
        have h2' : Tendsto (fun n ↦ (volume {t ∈ J_R | u n t ≤ τ - 1}).toReal) atTop (𝓝 0) :=
          h2.congr fun n ↦ by
            dsimp only [J_R]
            congr 2; ext t; simp only [mem_ofPred_eq]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
        have hadd := h1.add h2'
        rwa [zero_add] at hadd
      · filter_upwards [hh_pos] with n hhn
        let P3 := indexSetP3 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n))
        have hcard_eq : P3.card = (P3.filter (· < 0)).card + (P3.filter (¬ · < 0)).card :=
          (Finset.card_filter_add_card_filter_not (s := P3) (p := (· < 0))).symm
        have hbL := sum_card_mul_le_volume_filter (P := (1 - τ ≤ ·)) measurableSet_Ici
          (mul_nonneg hτ.1.le hhn.le) (huL_meas n) (hsub_L hhn) fun k hk ↦
            (le_min_iff.mp (mem_indexSetP3.mp (Finset.mem_filter.mp hk).1).2.2.2).2
        have hbR := sum_card_mul_le_volume_filter (P := (· ≤ τ - 1)) measurableSet_Iic
          (mul_nonneg hτ.1.le hhn.le) (huR_meas n) (hsub_R hhn) fun k hk ↦
            (le_min_iff.mp (mem_indexSetP3.mp (Finset.mem_filter.mp hk).1).2.2.2).1
        rw [hcard_eq, Nat.cast_add, add_mul]
        exact add_le_add hbL hbR
    · refine ⟨fun n ↦ (volume {t ∈ J_L | u n t ≤ τ - 1}).toReal +
          (volume {t ∈ J_R | 1 - τ ≤ u n t}).toReal, ?_, ?_⟩
      · have hae_L' : ∀ᵐ t ∂volume.restrict J_L, Tendsto (fun n ↦ -u n t) atTop (𝓝 (-1 : ℝ)) := by
          filter_upwards [hae_L] with t ht; simpa using ht.neg
        have h1 := tendsto_wrong_well_half_zero (u := fun n t ↦ -u n t) (by linarith) hτ01
          (fun n ↦ (huL_meas n).neg) hae_L'
        have h1' : Tendsto (fun n ↦ (volume {t ∈ J_L | u n t ≤ τ - 1}).toReal) atTop (𝓝 0) :=
          h1.congr fun n ↦ by
            dsimp only [J_L]
            congr 2; ext t; simp only [mem_ofPred_eq]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
        have h2 := tendsto_wrong_well_half_zero (by linarith) hτ01 huR_meas hae_R
        have hadd := h1'.add h2
        rwa [zero_add] at hadd
      · filter_upwards [hh_pos] with n hhn
        let P3 := indexSetP3 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n))
        have hcard_eq : P3.card = (P3.filter (· < 0)).card + (P3.filter (¬ · < 0)).card :=
          (Finset.card_filter_add_card_filter_not (s := P3) (p := (· < 0))).symm
        have hbL := sum_card_mul_le_volume_filter (P := (· ≤ τ - 1)) measurableSet_Iic
          (mul_nonneg hτ.1.le hhn.le) (huL_meas n) (hsub_L hhn) fun k hk ↦
            (le_min_iff.mp (mem_indexSetP3.mp (Finset.mem_filter.mp hk).1).2.2.2).1
        have hbR := sum_card_mul_le_volume_filter (P := (1 - τ ≤ ·)) measurableSet_Ici
          (mul_nonneg hτ.1.le hhn.le) (huR_meas n) (hsub_R hhn) fun k hk ↦
            (le_min_iff.mp (mem_indexSetP3.mp (Finset.mem_filter.mp hk).1).2.2.2).2
        rw [hcard_eq, Nat.cast_add, add_mul]
        exact add_le_add hbL hbR
  have hnh := tendsto_centeredGridCount_mul hρ hh
  have hden_pos : 0 < τ * ρ := mul_pos hτ.1 hρ
  have hquot : Tendsto (fun n ↦ err n / (τ * ((centeredGridCount ρ (h n) : ℝ) * h n)))
      atTop (𝓝 0) := by
    have hq := herr_tendsto.div (tendsto_const_nhds.mul hnh) hden_pos.ne'
    rwa [zero_div] at hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hquot
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  have hn_pos : ∀ᶠ n in atTop, 1 ≤ centeredGridCount ρ (h n) :=
    (tendsto_centeredGridCount_atTop hρ hh).eventually (eventually_ge_atTop 1)
  filter_upwards [herr_bound, hh_pos, hn_pos] with n hbn hhn hnn
  have hn_pos_r : 0 < (centeredGridCount ρ (h n) : ℝ) := by exact_mod_cast hnn
  have hden : 0 < τ * ((centeredGridCount ρ (h n) : ℝ) * h n) :=
    mul_pos hτ.1 (mul_pos hn_pos_r hhn)
  calc ((indexSetP3 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n))).card : ℝ) /
        (centeredGridCount ρ (h n) : ℝ)
      = (((indexSetP3 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n))).card : ℝ) * (τ * h n)) /
          (τ * ((centeredGridCount ρ (h n) : ℝ) * h n)) := by
        field_simp [hτ.1.ne', hhn.ne', hn_pos_r.ne']
    _ ≤ err n / (τ * ((centeredGridCount ρ (h n) : ℝ) * h n)) :=
        div_le_div_of_nonneg_right hbn hden.le

/-- Asymptotic pure-cell density bounds around an isolated jump point `t₁`:
for `P̃''₁(n) := indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) \ P₀ n` with
`#(P₀ n) ≤ N''`, the ratio `#P̃''₁(n) / n''(n)` is eventually bounded between
`(1 - 4 τ) / (1 - 2 τ) - η` and `1 / (1 - 2 τ) + η` for every `η > 0`. -/
theorem harmonic_sum_density {t₁ ρ s τ : ℝ} {h : ℕ → ℝ} {u : ℕ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {P₀ : ℕ → Finset ℤ} {N'' : ℕ}
    (hρ : 0 < ρ)
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ))))
    (hu_ae : ∀ᵐ t ∂volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ)),
      Tendsto (fun n ↦ u n t) atTop (𝓝 (u₀ t)))
    (hs : s = -1 ∨ s = 1)
    (hu_left : u₀ =ᵐ[volume.restrict (Ioo (t₁ - ρ) t₁)] fun _ ↦ s)
    (hu_right : u₀ =ᵐ[volume.restrict (Ioo t₁ (t₁ + ρ))] fun _ ↦ -s)
    (hh : Tendsto h atTop (𝓝[>] (0 : ℝ)))
    (hτ : τ ∈ Ioo (0 : ℝ) (1 / 8))
    (hP₀ : ∀ᶠ n in atTop, (P₀ n).card ≤ N'')
    (hpart : ∀ᶠ n in atTop,
      indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) ∪
        indexSetP2 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) ∪
        indexSetP3 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) =
        centeredGridIdx ρ (h n)) :
    (∀ η > 0, ∀ᶠ n in atTop,
      (1 - 4 * τ) / (1 - 2 * τ) - η ≤
        (((indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) \ P₀ n).card : ℝ) /
          (centeredGridCount ρ (h n) : ℝ))) ∧
      (∀ η > 0, ∀ᶠ n in atTop,
        (((indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) \ P₀ n).card : ℝ) /
          (centeredGridCount ρ (h n) : ℝ)) ≤
          1 / (1 - 2 * τ) + η) := by
  have hτ01 : τ ∈ Ioo (0 : ℝ) 1 := ⟨hτ.1, by linarith [hτ.2]⟩
  have h12τ : 0 < 1 - 2 * τ := by linarith [hτ.2]
  obtain ⟨hA_lim, hB_lim⟩ :=
    tendsto_well_measure_toReal_around_jump hρ hu_meas hu_ae hs hu_left hu_right hτ01
  have hnh := tendsto_centeredGridCount_mul hρ hh
  have hn_top := tendsto_centeredGridCount_atTop hρ hh
  have hh_pos : ∀ᶠ n in atTop, 0 < h n := hh.eventually eventually_mem_nhdsWithin
  have hn_ge1 : ∀ᶠ n in atTop, 1 ≤ centeredGridCount ρ (h n) :=
    hn_top.eventually (eventually_ge_atTop 1)
  have hden_lim : Tendsto (fun n ↦ (1 - 2 * τ) * ((centeredGridCount ρ (h n) : ℝ) * h n))
      atTop (𝓝 ((1 - 2 * τ) * ρ)) :=
    tendsto_const_nhds.mul hnh
  have hden_ne : (1 - 2 * τ) * ρ ≠ 0 := (mul_pos h12τ hρ).ne'
  have hA_quot : Tendsto
      (fun n ↦ (volume {t ∈ Ioo (t₁ - ρ) (t₁ + ρ) | u n t ≤ τ - 1}).toReal /
        ((1 - 2 * τ) * ((centeredGridCount ρ (h n) : ℝ) * h n)))
      atTop (𝓝 (1 / (1 - 2 * τ))) := by
    have hq := hA_lim.div hden_lim hden_ne
    rwa [show ρ / ((1 - 2 * τ) * ρ) = 1 / (1 - 2 * τ) by field_simp [hρ.ne', h12τ.ne']] at hq
  have hB_quot : Tendsto
      (fun n ↦ (volume {t ∈ Ioo (t₁ - ρ) (t₁ + ρ) | 1 - τ ≤ u n t}).toReal /
        ((1 - 2 * τ) * ((centeredGridCount ρ (h n) : ℝ) * h n)))
      atTop (𝓝 (1 / (1 - 2 * τ))) := by
    have hq := hB_lim.div hden_lim hden_ne
    rwa [show ρ / ((1 - 2 * τ) * ρ) = 1 / (1 - 2 * τ) by field_simp [hρ.ne', h12τ.ne']] at hq
  have hP1_le : ∀ᶠ n in atTop,
      ((indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n))).card : ℝ) /
        (centeredGridCount ρ (h n) : ℝ) ≤
      (volume {t ∈ Ioo (t₁ - ρ) (t₁ + ρ) | u n t ≤ τ - 1}).toReal /
        ((1 - 2 * τ) * ((centeredGridCount ρ (h n) : ℝ) * h n)) := by
    filter_upwards [hh_pos, hn_ge1] with n hhn hnn
    have hn_pos : 0 < (centeredGridCount ρ (h n) : ℝ) := by exact_mod_cast hnn
    have hvol := sum_card_mul_le_volume_filter (P := (· ≤ τ - 1)) measurableSet_Iic
      (mul_nonneg h12τ.le hhn.le) (hu_meas n)
      (fun k hk ↦ gridOpenCell_subset_Ioo_centeredGridIdx hρ.le hhn (mem_indexSetP1.mp hk).1)
      (fun k hk ↦ (mem_indexSetP1.mp hk).2)
    have hden : 0 < (1 - 2 * τ) * ((centeredGridCount ρ (h n) : ℝ) * h n) :=
      mul_pos h12τ (mul_pos hn_pos hhn)
    calc ((indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n))).card : ℝ) /
          (centeredGridCount ρ (h n) : ℝ)
        = (((indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n))).card : ℝ) *
            ((1 - 2 * τ) * h n)) /
            ((1 - 2 * τ) * ((centeredGridCount ρ (h n) : ℝ) * h n)) := by
          field_simp [h12τ.ne', hhn.ne', hn_pos.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hvol hden.le
  have hP2_le : ∀ᶠ n in atTop,
      ((indexSetP2 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n))).card : ℝ) /
        (centeredGridCount ρ (h n) : ℝ) ≤
      (volume {t ∈ Ioo (t₁ - ρ) (t₁ + ρ) | 1 - τ ≤ u n t}).toReal /
        ((1 - 2 * τ) * ((centeredGridCount ρ (h n) : ℝ) * h n)) := by
    filter_upwards [hh_pos, hn_ge1] with n hhn hnn
    have hn_pos : 0 < (centeredGridCount ρ (h n) : ℝ) := by exact_mod_cast hnn
    have hvol := sum_card_mul_le_volume_filter (P := (1 - τ ≤ ·)) measurableSet_Ici
      (mul_nonneg h12τ.le hhn.le) (hu_meas n)
      (fun k hk ↦ gridOpenCell_subset_Ioo_centeredGridIdx hρ.le hhn (mem_indexSetP2.mp hk).1)
      (fun k hk ↦ (mem_indexSetP2.mp hk).2)
    have hden : 0 < (1 - 2 * τ) * ((centeredGridCount ρ (h n) : ℝ) * h n) :=
      mul_pos h12τ (mul_pos hn_pos hhn)
    calc ((indexSetP2 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n))).card : ℝ) /
          (centeredGridCount ρ (h n) : ℝ)
        = (((indexSetP2 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n))).card : ℝ) *
            ((1 - 2 * τ) * h n)) /
            ((1 - 2 * τ) * ((centeredGridCount ρ (h n) : ℝ) * h n)) := by
          field_simp [h12τ.ne', hhn.ne', hn_pos.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hvol hden.le
  have hP3_zero :=
    tendsto_card_indexSetP3_div_zero hρ hu_meas hu_ae hs hu_left hu_right hh hτ
  have hN_zero : Tendsto (fun n ↦ (N'' : ℝ) / (centeredGridCount ρ (h n) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn_top)
  refine ⟨fun η hη ↦ ?_, fun η hη ↦ ?_⟩
  · have hlow_lim : Tendsto
        (fun n ↦ 2 -
          (volume {t ∈ Ioo (t₁ - ρ) (t₁ + ρ) | 1 - τ ≤ u n t}).toReal /
            ((1 - 2 * τ) * ((centeredGridCount ρ (h n) : ℝ) * h n)) -
          ((indexSetP3 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n))).card : ℝ) /
            (centeredGridCount ρ (h n) : ℝ) -
          (N'' : ℝ) / (centeredGridCount ρ (h n) : ℝ))
        atTop (𝓝 ((1 - 4 * τ) / (1 - 2 * τ))) := by
      have hc2 : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 (2 : ℝ)) := tendsto_const_nhds
      have h1 := ((hc2.sub hB_quot).sub hP3_zero).sub hN_zero
      have hval : (2 : ℝ) - 1 / (1 - 2 * τ) - 0 - 0 = (1 - 4 * τ) / (1 - 2 * τ) := by
        field_simp [h12τ.ne']; ring
      rwa [hval] at h1
    filter_upwards [hn_ge1, hP₀, hpart, hP2_le,
      hlow_lim (Ioi_mem_nhds (sub_lt_self _ hη))] with n hnn hP0n hpartn hP2n hlt
    have hn_pos : 0 < (centeredGridCount ρ (h n) : ℝ) := by exact_mod_cast hnn
    set K := centeredGridIdx ρ (h n)
    set P1 := indexSetP1 τ t₁ (h n) (u n) K
    set P2 := indexSetP2 τ t₁ (h n) (u n) K
    set P3 := indexSetP3 τ t₁ (h n) (u n) K
    have hcard_K : 2 * centeredGridCount ρ (h n) ≤ P1.card + P2.card + P3.card := by
      have hc : K.card ≤ (P1 ∪ P2).card + P3.card := by
        rw [← hpartn]; exact Finset.card_union_le _ _
      rw [card_centeredGridIdx] at hc
      exact hc.trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hsdiff : P1.card ≤ (P1 \ P₀ n).card + N'' := by
      have hsub : P1 ⊆ (P1 \ P₀ n) ∪ P₀ n := fun k hk ↦ by
        by_cases hk0 : k ∈ P₀ n
        · exact Finset.mem_union_right _ hk0
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hk, hk0⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    have hnat : 2 * centeredGridCount ρ (h n) ≤ (P1 \ P₀ n).card + P2.card + P3.card + N'' := by
      omega
    have hreal : 2 * (centeredGridCount ρ (h n) : ℝ) ≤
        ((P1 \ P₀ n).card : ℝ) + (P2.card : ℝ) + (P3.card : ℝ) + (N'' : ℝ) := by
      exact_mod_cast hnat
    have hdiv : 2 - (P2.card : ℝ) / (centeredGridCount ρ (h n) : ℝ) -
          (P3.card : ℝ) / (centeredGridCount ρ (h n) : ℝ) -
          (N'' : ℝ) / (centeredGridCount ρ (h n) : ℝ) ≤
        ((P1 \ P₀ n).card : ℝ) / (centeredGridCount ρ (h n) : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have : (2 - (P2.card : ℝ) / (centeredGridCount ρ (h n) : ℝ) -
            (P3.card : ℝ) / (centeredGridCount ρ (h n) : ℝ) -
            (N'' : ℝ) / (centeredGridCount ρ (h n) : ℝ)) * (centeredGridCount ρ (h n) : ℝ) =
          2 * (centeredGridCount ρ (h n) : ℝ) - (P2.card : ℝ) - (P3.card : ℝ) - (N'' : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
    linarith [Set.mem_Ioi.mp hlt]
  · filter_upwards [hP1_le, hA_quot (Iio_mem_nhds (lt_add_of_pos_right _ hη))] with n hP1n hlt
    have hsub : ((indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) \ P₀ n).card : ℝ) /
          (centeredGridCount ρ (h n) : ℝ) ≤
        ((indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n))).card : ℝ) /
          (centeredGridCount ρ (h n) : ℝ) := by
      gcongr
      exact Finset.sdiff_subset
    exact hsub.trans (hP1n.trans (Set.mem_Iio.mp hlt).le)

private lemma ereal_le_liminf_of_forall_lt {ι : Type*} {l' : Filter ι}
    {f : ι → ℝ} {c : ℝ} (h : ∀ η < c, ∀ᶠ i in l', η ≤ f i) :
    (c : EReal) ≤ liminf (fun i ↦ (f i : EReal)) l' := by
  have hle : ∀ η < c, (η : EReal) ≤ liminf (fun i ↦ (f i : EReal)) l' := fun η hη ↦
    le_liminf_of_le (by isBoundedDefault) ((h η hη).mono fun _ hi ↦ EReal.coe_le_coe_iff.mpr hi)
  generalize liminf (fun i ↦ (f i : EReal)) l' = L at hle ⊢
  induction L using EReal.rec with
  | bot => exact absurd (hle (c - 1) (by linarith)) (not_le.mpr (EReal.bot_lt_coe _))
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    have hm := EReal.coe_le_coe_iff.mp (hle ((r + c) / 2) (by linarith))
    linarith
  | top => exact le_top

private lemma ereal_limsup_le_of_forall_gt {ι : Type*} {l' : Filter ι}
    {f : ι → ℝ} {c : ℝ} (h : ∀ η > 0, ∀ᶠ i in l', f i ≤ c + η) :
    limsup (fun i ↦ (f i : EReal)) l' ≤ (c : EReal) := by
  have hle : ∀ η > 0, limsup (fun i ↦ (f i : EReal)) l' ≤ ((c + η : ℝ) : EReal) := fun η hη ↦
    limsup_le_of_le (by isBoundedDefault) ((h η hη).mono fun _ hi ↦ EReal.coe_le_coe_iff.mpr hi)
  generalize limsup (fun i ↦ (f i : EReal)) l' = U at hle ⊢
  induction U using EReal.rec with
  | bot => exact bot_le
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    by_contra hgt
    push Not at hgt
    have hm := EReal.coe_le_coe_iff.mp (hle ((r - c) / 2) (by linarith))
    linarith
  | top => exact absurd (hle 1 zero_lt_one) (not_le.mpr (EReal.coe_lt_top _))

/-- Extended-real `liminf`/`limsup` formulation of the asymptotic pure-cell density bounds around
an isolated jump point `t₁`. -/
theorem harmonic_sum_density_ereal {t₁ ρ s τ : ℝ} {h : ℕ → ℝ} {u : ℕ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {P₀ : ℕ → Finset ℤ} {N'' : ℕ}
    (hρ : 0 < ρ)
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ))))
    (hu_ae : ∀ᵐ t ∂volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ)),
      Tendsto (fun n ↦ u n t) atTop (𝓝 (u₀ t)))
    (hs : s = -1 ∨ s = 1)
    (hu_left : u₀ =ᵐ[volume.restrict (Ioo (t₁ - ρ) t₁)] fun _ ↦ s)
    (hu_right : u₀ =ᵐ[volume.restrict (Ioo t₁ (t₁ + ρ))] fun _ ↦ -s)
    (hh : Tendsto h atTop (𝓝[>] (0 : ℝ)))
    (hτ : τ ∈ Ioo (0 : ℝ) (1 / 8))
    (hP₀ : ∀ᶠ n in atTop, (P₀ n).card ≤ N'')
    (hpart : ∀ᶠ n in atTop,
      indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) ∪
        indexSetP2 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) ∪
        indexSetP3 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) =
        centeredGridIdx ρ (h n)) :
    (((1 - 4 * τ) / (1 - 2 * τ) : ℝ) : EReal) ≤
        liminf
          (fun n ↦
            ((((indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) \ P₀ n).card : ℝ) /
              (centeredGridCount ρ (h n) : ℝ) : ℝ) : EReal))
          atTop ∧
      liminf
          (fun n ↦
            ((((indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) \ P₀ n).card : ℝ) /
              (centeredGridCount ρ (h n) : ℝ) : ℝ) : EReal))
          atTop ≤
        limsup
          (fun n ↦
            ((((indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) \ P₀ n).card : ℝ) /
              (centeredGridCount ρ (h n) : ℝ) : ℝ) : EReal))
          atTop ∧
      limsup
          (fun n ↦
            ((((indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) \ P₀ n).card : ℝ) /
              (centeredGridCount ρ (h n) : ℝ) : ℝ) : EReal))
          atTop ≤
        ((1 / (1 - 2 * τ) : ℝ) : EReal) := by
  obtain ⟨hl, hu⟩ :=
    harmonic_sum_density hρ hu_meas hu_ae hs hu_left hu_right hh hτ hP₀ hpart
  refine ⟨ereal_le_liminf_of_forall_lt fun η hη ↦ ?_,
    liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault),
    ereal_limsup_le_of_forall_gt hu⟩
  filter_upwards [hl ((1 - 4 * τ) / (1 - 2 * τ) - η) (sub_pos.mpr hη)] with n hn
  linarith

end HarmonicSumDensity

/-! ### Asymptotic lower bound for the harmonic double sum -/

section HarmonicDoubleSum

private lemma sum_Icc_nat_to_int (a b : ℕ) (f : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc (a : ℤ) (b : ℤ), f k = ∑ k ∈ Finset.Icc a b, f (k : ℤ) := by
  symm
  refine Finset.sum_bij (fun k _ ↦ (k : ℤ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
  · intro k₁ _ k₂ _ h; exact Int.ofNat.inj h
  · intro z hz
    rw [Finset.mem_Icc] at hz
    refine ⟨z.toNat, ?_, Int.toNat_of_nonneg (by omega)⟩
    rw [Finset.mem_Icc]; omega

private lemma sum_Icc_telescoping_inv {N'' N₂ : ℕ} (k : ℕ) (hN₂ : N'' ≤ N₂) :
    1 / ((k + N'' + 1 : ℕ) : ℝ) - 1 / ((k + N₂ + 2 : ℕ) : ℝ) ≤
      ∑ m ∈ Finset.Icc N'' N₂, 1 / (((m : ℝ) + (k : ℝ) + 1) ^ 2) := by
  have htel :
      ∑ m ∈ Finset.Icc N'' N₂,
          (1 / (((m : ℝ) + (k : ℝ) + 1)) - 1 / ((((m + 1 : ℕ) : ℝ) + (k : ℝ) + 1))) =
        1 / ((k + N'' + 1 : ℕ) : ℝ) - 1 / ((k + N₂ + 2 : ℕ) : ℝ) := by
    induction N₂, hN₂ using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton]
      push_cast; ring_nf
    | succ d hd ih =>
      have hsplit : Finset.Icc N'' (d + 1) = insert (d + 1) (Finset.Icc N'' d) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : d + 1 ∉ Finset.Icc N'' d := by simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnot, ih]
      push_cast; ring
  rw [← htel]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have h1 : 0 < (m : ℝ) + (k : ℝ) + 1 := by positivity
  have h2 : 0 < ((m + 1 : ℕ) : ℝ) + (k : ℝ) + 1 := by positivity
  have hdiff :
      1 / ((m : ℝ) + (k : ℝ) + 1) - 1 / (((m + 1 : ℕ) : ℝ) + (k : ℝ) + 1) =
        1 / (((m : ℝ) + (k : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + (k : ℝ) + 1)) := by
    push_cast
    field_simp [h1.ne', (by linarith : (m : ℝ) + 1 + (k : ℝ) + 1 ≠ 0)]
    ring
  rw [hdiff]
  refine one_div_le_one_div_of_le (sq_pos_of_pos h1) ?_
  push_cast
  nlinarith

private lemma sum_Icc_inv_shift_eq_harmonic {N'' N₁ : ℕ} (hN₁ : N'' ≤ N₁) :
    ∑ k ∈ Finset.Icc N'' N₁, (1 / ((k + N'' + 1 : ℕ) : ℝ)) =
      (harmonic (N₁ + N'' + 1) : ℝ) - (harmonic (2 * N'') : ℝ) := by
  have hbij :
      ∑ k ∈ Finset.Icc N'' N₁, (1 / ((k + N'' + 1 : ℕ) : ℝ)) =
        ∑ j ∈ Finset.Ico (2 * N'') (N₁ + N'' + 1), (((j + 1 : ℕ) : ℝ))⁻¹ := by
    refine Finset.sum_bij (fun k _ ↦ k + N'') ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]; omega
    · intro k₁ _ k₂ _ h; omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      exact ⟨j - N'', Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _; simp [one_div]
  rw [hbij]
  have hrange :
      ∑ j ∈ Finset.range (2 * N''), (((j + 1 : ℕ) : ℝ))⁻¹ +
        ∑ j ∈ Finset.Ico (2 * N'') (N₁ + N'' + 1), (((j + 1 : ℕ) : ℝ))⁻¹ =
      ∑ j ∈ Finset.range (N₁ + N'' + 1), (((j + 1 : ℕ) : ℝ))⁻¹ :=
    Finset.sum_range_add_sum_Ico _ (by omega)
  have hharm : ∀ m : ℕ, (harmonic m : ℝ) = ∑ j ∈ Finset.range m, (((j + 1 : ℕ) : ℝ))⁻¹ := by
    intro m
    rw [harmonic]
    push_cast
    rfl
  rw [hharm, hharm]
  linarith

private lemma log_add_one_le_harmonic (m : ℕ) : Real.log ((m : ℝ) + 1) ≤ (harmonic m : ℝ) := by
  have h0 : Real.eulerMascheroniSeq 0 ≤ Real.eulerMascheroniSeq m :=
    Real.strictMono_eulerMascheroniSeq.monotone (Nat.zero_le m)
  rw [Real.eulerMascheroniSeq_zero, Real.eulerMascheroniSeq] at h0
  linarith

private lemma double_sum_harmonic_lower {N'' N₁ N₂ : ℕ} (hN₁ : N'' ≤ N₁) (hN₂ : N'' ≤ N₂) :
    Real.log ((N₁ + N'' + 1 : ℕ) : ℝ) - (harmonic (2 * N'') : ℝ) -
        ((N₁ + 1 : ℕ) : ℝ) / ((N₂ + 2 : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.Icc (N'' : ℤ) (N₁ : ℤ),
        ∑ m ∈ Finset.Icc (N'' : ℤ) (N₂ : ℤ), 1 / ((m + k + 1 : ℝ) ^ 2) := by
  have hgoal_eq :
      (∑ k ∈ Finset.Icc (N'' : ℤ) (N₁ : ℤ),
        ∑ m ∈ Finset.Icc (N'' : ℤ) (N₂ : ℤ), 1 / ((m + k + 1 : ℝ) ^ 2)) =
      ∑ k ∈ Finset.Icc N'' N₁, ∑ m ∈ Finset.Icc N'' N₂, 1 / (((m : ℝ) + (k : ℝ) + 1) ^ 2) := by
    rw [sum_Icc_nat_to_int]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sum_Icc_nat_to_int]
    simp only [Int.cast_natCast]
  rw [hgoal_eq]
  have hstep1 :
      ∑ k ∈ Finset.Icc N'' N₁,
          (1 / ((k + N'' + 1 : ℕ) : ℝ) - 1 / ((k + N₂ + 2 : ℕ) : ℝ)) ≤
        ∑ k ∈ Finset.Icc N'' N₁, ∑ m ∈ Finset.Icc N'' N₂, 1 / (((m : ℝ) + (k : ℝ) + 1) ^ 2) :=
    Finset.sum_le_sum fun k _ ↦ sum_Icc_telescoping_inv k hN₂
  rw [Finset.sum_sub_distrib, sum_Icc_inv_shift_eq_harmonic hN₁] at hstep1
  have htail :
      ∑ k ∈ Finset.Icc N'' N₁, (1 / ((k + N₂ + 2 : ℕ) : ℝ)) ≤
        ((N₁ + 1 : ℕ) : ℝ) / ((N₂ + 2 : ℕ) : ℝ) := by
    calc ∑ k ∈ Finset.Icc N'' N₁, (1 / ((k + N₂ + 2 : ℕ) : ℝ))
        ≤ ∑ _k ∈ Finset.Icc N'' N₁, (1 / ((N₂ + 2 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun k _ ↦ one_div_le_one_div_of_le (by positivity) ?_
          exact_mod_cast (by omega : N₂ + 2 ≤ k + N₂ + 2)
      _ = ((Finset.Icc N'' N₁).card : ℝ) * (1 / ((N₂ + 2 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N₁ + 1 : ℕ) : ℝ) * (1 / ((N₂ + 2 : ℕ) : ℝ)) := by
          gcongr
          rw [Nat.card_Icc]
          exact_mod_cast (by omega : N₁ + 1 - N'' ≤ N₁ + 1)
      _ = ((N₁ + 1 : ℕ) : ℝ) / ((N₂ + 2 : ℕ) : ℝ) := mul_one_div _ _
  have hlog : Real.log ((N₁ + N'' + 1 : ℕ) : ℝ) ≤ (harmonic (N₁ + N'' + 1) : ℝ) := by
    refine (Real.log_le_log (by positivity) ?_).trans (log_add_one_le_harmonic (N₁ + N'' + 1))
    linarith
  linarith

/-- Filter-general logarithmic lower bound for the harmonic double sum given asymptotic density
bounds on `p(i) / n''(i)`. -/
theorem harmonic_sum_double_bound_of_density {ι : Type*} {l' : Filter ι}
    {ρ τ θ'' : ℝ} {ε h : ι → ℝ} {p : ι → ℕ} {N'' : ℕ}
    (hρ : 0 < ρ) (hτ : τ ∈ Ioo (0 : ℝ) (1 / 8)) (hN'' : 1 ≤ N'')
    (hε : Tendsto ε l' (𝓝[>] (0 : ℝ)))
    (hh : Tendsto h l' (𝓝[>] (0 : ℝ)))
    (hlog : Tendsto (fun i ↦ Real.log (h i) / Real.log (ε i)) l' (𝓝 θ''))
    (hp_le_two : ∀ᶠ i in l', p i ≤ 2 * centeredGridCount ρ (h i))
    (hp_low : ∀ η > 0, ∀ᶠ i in l',
      (1 - 4 * τ) / (1 - 2 * τ) - η ≤ (p i : ℝ) / (centeredGridCount ρ (h i) : ℝ))
    (hp_high : ∀ η > 0, ∀ᶠ i in l',
      (p i : ℝ) / (centeredGridCount ρ (h i) : ℝ) ≤ 1 / (1 - 2 * τ) + η) :
    ∀ η < θ'', ∀ᶠ i in l',
      η ≤ (1 / |Real.log (ε i)|) *
        ∑ k ∈ Finset.Icc (N'' : ℤ) ((p i + N'' - 1 : ℕ) : ℤ),
          ∑ m ∈ Finset.Icc (N'' : ℤ) ((2 * centeredGridCount ρ (h i) - p i - N'' : ℕ) : ℤ),
            1 / ((m + k + 1 : ℝ) ^ 2) := by
  let c₀ : ℝ := (1 - 4 * τ) / (2 * (1 - 2 * τ))
  have h12τ : 0 < 1 - 2 * τ := by linarith [hτ.2]
  have h14τ : 0 < 1 - 4 * τ := by linarith [hτ.2]
  have hc₀ : 0 < c₀ := div_pos h14τ (mul_pos zero_lt_two h12τ)
  have hlow_ev := hp_low c₀ hc₀
  have hhigh_ev := hp_high c₀ hc₀
  have hn_top := tendsto_centeredGridCount_atTop hρ hh
  have hn_large : ∀ᶠ i in l', ⌈4 * ((N'' + 1 : ℕ) : ℝ) / c₀⌉₊ + 1 ≤ centeredGridCount ρ (h i) :=
    hn_top.eventually (eventually_ge_atTop _)
  have hh_small : ∀ᶠ i in l', h i ∈ Ioo 0 (ρ / 2) := hh (Ioo_mem_nhdsGT (half_pos hρ))
  have habs_top := tendsto_abs_log_atTop hε
  have hlog_ratio := tendsto_log_div_abs_log hε hlog
  let C_num : ℝ := Real.log (c₀ * ρ / 2) - (harmonic (2 * N'') : ℝ) - 6 / c₀
  have hlb_lim : Tendsto
      (fun i ↦ C_num / |Real.log (ε i)| - Real.log (h i) / |Real.log (ε i)|)
      l' (𝓝 θ'') := by
    have hconst : Tendsto (fun _ : ι ↦ C_num) l' (𝓝 C_num) := tendsto_const_nhds
    have h1 := (hconst.div_atTop habs_top).sub hlog_ratio
    rwa [show (0 : ℝ) - -θ'' = θ'' by ring] at h1
  intro η hη
  filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one), hh_small, hn_large, hp_le_two,
    hlow_ev, hhigh_ev, hlb_lim (Ioi_mem_nhds hη)] with
      i hεi hhi hni hp2 hpl hph hlim_gt
  set n := centeredGridCount ρ (h i)
  have hn_pos : 0 < (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hc₀_n : 4 * ((N'' + 1 : ℕ) : ℝ) ≤ c₀ * (n : ℝ) := by
    have hceil : 4 * ((N'' + 1 : ℕ) : ℝ) / c₀ ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈4 * ((N'' + 1 : ℕ) : ℝ) / c₀⌉₊ ≤ n))
    have hm := (div_le_iff₀ hc₀).mp hceil
    linarith
  have hp_ge : c₀ * (n : ℝ) ≤ (p i : ℝ) := by
    have hsub : (1 - 4 * τ) / (1 - 2 * τ) - c₀ = c₀ := by
      dsimp [c₀]; field_simp [h12τ.ne']; ring
    rw [hsub] at hpl
    exact (le_div_iff₀ hn_pos).mp hpl
  have h2p_ge : c₀ * (n : ℝ) ≤ 2 * (n : ℝ) - (p i : ℝ) := by
    have hmul := (div_le_iff₀ hn_pos).mp hph
    have hid : (2 - (1 / (1 - 2 * τ) + c₀)) * (n : ℝ) = c₀ * (n : ℝ) := by
      dsimp [c₀]; field_simp [h12τ.ne']; ring
    linarith
  let N₁ : ℕ := p i + N'' - 1
  let N₂ : ℕ := 2 * n - p i - N''
  have hN₁_ge : N'' ≤ N₁ := by
    have hp1 : 1 ≤ p i := by
      have : (4 : ℝ) ≤ (p i : ℝ) := by
        have hN1 : (1 : ℝ) ≤ ((N'' + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N'' + 1)
        linarith
      exact_mod_cast (by linarith : (1 : ℝ) ≤ (p i : ℝ))
    dsimp [N₁]; omega
  have hN₂_ge : N'' ≤ N₂ := by
    have hdiff : 2 * (N'' : ℝ) ≤ 2 * (n : ℝ) - (p i : ℝ) := by
      have : (N'' : ℝ) ≤ ((N'' + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    have hnat : p i + 2 * N'' ≤ 2 * n := by
      exact_mod_cast (by linarith : (p i : ℝ) + 2 * N'' ≤ 2 * n)
    dsimp [N₂]; omega
  have hsum_lb := double_sum_harmonic_lower hN₁_ge hN₂_ge
  have hn_half : ρ / (2 * h i) ≤ (n : ℝ) := by
    have hlt : ρ / h i - 1 < (n : ℝ) :=
      sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one (ρ / h i))
    have h1_le : 1 ≤ ρ / (2 * h i) := by
      rw [one_le_div (mul_pos zero_lt_two hhi.1)]
      linarith [hhi.2]
    have hsplit : ρ / h i = 2 * (ρ / (2 * h i)) := by field_simp [hhi.1.ne']
    linarith
  have hM_ge : (c₀ * ρ / 2) / h i ≤ ((N₁ + N'' + 1 : ℕ) : ℝ) := by
    have hN1_r : (p i : ℝ) ≤ ((N₁ + N'' + 1 : ℕ) : ℝ) := by
      have : p i ≤ N₁ + N'' + 1 := by dsimp [N₁]; omega
      exact_mod_cast this
    calc (c₀ * ρ / 2) / h i
        = c₀ * (ρ / (2 * h i)) := by ring
      _ ≤ c₀ * (n : ℝ) := mul_le_mul_of_nonneg_left hn_half hc₀.le
      _ ≤ (p i : ℝ) := hp_ge
      _ ≤ ((N₁ + N'' + 1 : ℕ) : ℝ) := hN1_r
  have hlogM_ge : Real.log (c₀ * ρ / 2) - Real.log (h i) ≤ Real.log ((N₁ + N'' + 1 : ℕ) : ℝ) := by
    have hpos : 0 < c₀ * ρ / 2 := by positivity
    rw [← Real.log_div hpos.ne' hhi.1.ne']
    exact Real.log_le_log (div_pos hpos hhi.1) hM_ge
  have htail_le : ((N₁ + 1 : ℕ) : ℝ) / ((N₂ + 2 : ℕ) : ℝ) ≤ 6 / c₀ := by
    have hnum : ((N₁ + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
      have h1 : N₁ + 1 = p i + N'' := by dsimp [N₁]; omega
      have h2 : (p i : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hp2
      have h3 : (N'' : ℝ) ≤ (n : ℝ) := by
        have hc₀_le : c₀ ≤ 1 / 2 := by
          dsimp [c₀]
          rw [div_le_div_iff₀ (mul_pos zero_lt_two h12τ) zero_lt_two]
          linarith [hτ.1]
        have : (N'' : ℝ) ≤ ((N'' + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      rw [h1, Nat.cast_add]
      linarith
    have hden : (c₀ / 2) * (n : ℝ) ≤ ((N₂ + 2 : ℕ) : ℝ) := by
      have h1 : p i + N'' ≤ 2 * n := by omega
      have hN2_eq : (N₂ : ℝ) = 2 * (n : ℝ) - (p i : ℝ) - (N'' : ℝ) := by
        dsimp [N₂]
        have : 2 * n - p i - N'' + (p i + N'') = 2 * n := by omega
        have hr : ((2 * n - p i - N'' : ℕ) : ℝ) + ((p i + N'' : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) := by
          exact_mod_cast this
        push_cast at hr
        linarith
      have hN_small : (N'' : ℝ) ≤ (c₀ / 2) * (n : ℝ) := by
        have : (N'' : ℝ) ≤ ((N'' + 1 : ℕ) : ℝ) := by push_cast; linarith
        linarith
      have : ((N₂ : ℕ) : ℝ) ≤ ((N₂ + 2 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    have hden_pos : 0 < (c₀ / 2) * (n : ℝ) := mul_pos (half_pos hc₀) hn_pos
    calc ((N₁ + 1 : ℕ) : ℝ) / ((N₂ + 2 : ℕ) : ℝ)
        ≤ (3 * (n : ℝ)) / ((c₀ / 2) * (n : ℝ)) :=
          div_le_div₀ (by positivity) hnum hden_pos hden
      _ = 6 / c₀ := by field_simp [hc₀.ne', hn_pos.ne']; ring
  have habs_pos : 0 < |Real.log (ε i)| :=
    abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hεi.1 hεi.2.ne)
  have hcomb :
      C_num / |Real.log (ε i)| - Real.log (h i) / |Real.log (ε i)| ≤
      (1 / |Real.log (ε i)|) *
        ∑ k ∈ Finset.Icc (N'' : ℤ) (N₁ : ℤ),
          ∑ m ∈ Finset.Icc (N'' : ℤ) (N₂ : ℤ), 1 / ((m + k + 1 : ℝ) ^ 2) := by
    have hnum_le :
        C_num - Real.log (h i) ≤
          ∑ k ∈ Finset.Icc (N'' : ℤ) (N₁ : ℤ),
            ∑ m ∈ Finset.Icc (N'' : ℤ) (N₂ : ℤ), 1 / ((m + k + 1 : ℝ) ^ 2) := by
      dsimp [C_num]; linarith
    calc C_num / |Real.log (ε i)| - Real.log (h i) / |Real.log (ε i)|
        = (1 / |Real.log (ε i)|) * (C_num - Real.log (h i)) := by
          field_simp [habs_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hnum_le (by positivity)
  exact (Set.mem_Ioi.mp hlim_gt).le.trans hcomb

/-- Logarithmic lower bound `θ''` for the normalized harmonic double sum around an isolated jump
point `t₁`, with `N₁(n) := #P̃''₁(n) + N'' - 1` and `N₂(n) := 2 n''(n) - #P̃''₁(n) - N''`. -/
theorem harmonic_sum_double_bound {t₁ ρ s τ θ'' : ℝ} {ε h : ℕ → ℝ} {u : ℕ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {P₀ : ℕ → Finset ℤ} {N'' : ℕ}
    (hρ : 0 < ρ)
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ))))
    (hu_ae : ∀ᵐ t ∂volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ)),
      Tendsto (fun n ↦ u n t) atTop (𝓝 (u₀ t)))
    (hs : s = -1 ∨ s = 1)
    (hu_left : u₀ =ᵐ[volume.restrict (Ioo (t₁ - ρ) t₁)] fun _ ↦ s)
    (hu_right : u₀ =ᵐ[volume.restrict (Ioo t₁ (t₁ + ρ))] fun _ ↦ -s)
    (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    (hh : Tendsto h atTop (𝓝[>] (0 : ℝ)))
    (hlog : Tendsto (fun n ↦ Real.log (h n) / Real.log (ε n)) atTop (𝓝 θ''))
    (hτ : τ ∈ Ioo (0 : ℝ) (1 / 8))
    (hN'' : 1 ≤ N'')
    (hP₀ : ∀ᶠ n in atTop, (P₀ n).card ≤ N'')
    (hpart : ∀ᶠ n in atTop,
      indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) ∪
        indexSetP2 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) ∪
        indexSetP3 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) =
        centeredGridIdx ρ (h n)) :
    ∀ η < θ'', ∀ᶠ n in atTop,
      η ≤ (1 / |Real.log (ε n)|) *
        ∑ k ∈ Finset.Icc (N'' : ℤ)
            (((indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) \ P₀ n).card + N'' - 1 : ℕ) :
              ℤ),
          ∑ m ∈ Finset.Icc (N'' : ℤ)
              ((2 * centeredGridCount ρ (h n) -
                (indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) \ P₀ n).card - N'' : ℕ) :
                ℤ),
            1 / ((m + k + 1 : ℝ) ^ 2) := by
  obtain ⟨hl, hu⟩ :=
    harmonic_sum_density hρ hu_meas hu_ae hs hu_left hu_right hh hτ hP₀ hpart
  refine harmonic_sum_double_bound_of_density hρ hτ hN'' hε hh hlog ?_ hl hu
  refine Eventually.of_forall fun n ↦ ?_
  calc (indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) \ P₀ n).card
      ≤ (centeredGridIdx ρ (h n)).card :=
        Finset.card_le_card (Finset.sdiff_subset.trans (indexSetP1_subset _ _ _ _ _))
    _ = 2 * centeredGridCount ρ (h n) := card_centeredGridIdx ρ (h n)

/-- Extended-real `liminf` formulation of the logarithmic harmonic double-sum lower bound. -/
theorem harmonic_sum_double_bound_ereal {t₁ ρ s τ θ'' : ℝ} {ε h : ℕ → ℝ}
    {u : ℕ → ℝ → ℝ} {u₀ : ℝ → ℝ} {P₀ : ℕ → Finset ℤ} {N'' : ℕ}
    (hρ : 0 < ρ)
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ))))
    (hu_ae : ∀ᵐ t ∂volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ)),
      Tendsto (fun n ↦ u n t) atTop (𝓝 (u₀ t)))
    (hs : s = -1 ∨ s = 1)
    (hu_left : u₀ =ᵐ[volume.restrict (Ioo (t₁ - ρ) t₁)] fun _ ↦ s)
    (hu_right : u₀ =ᵐ[volume.restrict (Ioo t₁ (t₁ + ρ))] fun _ ↦ -s)
    (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    (hh : Tendsto h atTop (𝓝[>] (0 : ℝ)))
    (hlog : Tendsto (fun n ↦ Real.log (h n) / Real.log (ε n)) atTop (𝓝 θ''))
    (hτ : τ ∈ Ioo (0 : ℝ) (1 / 8))
    (hN'' : 1 ≤ N'')
    (hP₀ : ∀ᶠ n in atTop, (P₀ n).card ≤ N'')
    (hpart : ∀ᶠ n in atTop,
      indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) ∪
        indexSetP2 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) ∪
        indexSetP3 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) =
        centeredGridIdx ρ (h n)) :
    (θ'' : EReal) ≤
      liminf
        (fun n ↦
          (((1 / |Real.log (ε n)|) *
            ∑ k ∈ Finset.Icc (N'' : ℤ)
                (((indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) \ P₀ n).card +
                  N'' - 1 : ℕ) : ℤ),
              ∑ m ∈ Finset.Icc (N'' : ℤ)
                  ((2 * centeredGridCount ρ (h n) -
                    (indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) \ P₀ n).card -
                    N'' : ℕ) : ℤ),
                1 / ((m + k + 1 : ℝ) ^ 2) : ℝ) : EReal))
        atTop :=
  ereal_le_liminf_of_forall_lt
    (harmonic_sum_double_bound hρ hu_meas hu_ae hs hu_left hu_right hε hh hlog hτ hN'' hP₀ hpart)

/-- Combined rearrangement and harmonic-sum lower bound `θ''` directly for the normalized
interaction sum `∑ k ∈ P̃''₁(n), ∑ m ∈ P̃''₂(n), 1 / (|m - k| + 1)²` when `P''₃(n) ⊆ P₀(n)`. -/
theorem harmonic_sum_interaction_bound {t₁ ρ s τ θ'' : ℝ} {ε h : ℕ → ℝ}
    {u : ℕ → ℝ → ℝ} {u₀ : ℝ → ℝ} {P₀ : ℕ → Finset ℤ} {N'' : ℕ}
    (hρ : 0 < ρ)
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ))))
    (hu_ae : ∀ᵐ t ∂volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ)),
      Tendsto (fun n ↦ u n t) atTop (𝓝 (u₀ t)))
    (hs : s = -1 ∨ s = 1)
    (hu_left : u₀ =ᵐ[volume.restrict (Ioo (t₁ - ρ) t₁)] fun _ ↦ s)
    (hu_right : u₀ =ᵐ[volume.restrict (Ioo t₁ (t₁ + ρ))] fun _ ↦ -s)
    (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    (hh : Tendsto h atTop (𝓝[>] (0 : ℝ)))
    (hlog : Tendsto (fun n ↦ Real.log (h n) / Real.log (ε n)) atTop (𝓝 θ''))
    (hτ : τ ∈ Ioo (0 : ℝ) (1 / 8))
    (hN'' : 1 ≤ N'')
    (hP₃_sub : ∀ᶠ n in atTop,
      indexSetP3 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) ⊆ P₀ n)
    (hP₀ : ∀ᶠ n in atTop, (P₀ n).card ≤ N'')
    (hpart : ∀ᶠ n in atTop,
      indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) ∪
        indexSetP2 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) ∪
        indexSetP3 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) =
        centeredGridIdx ρ (h n)) :
    ∀ η < θ'', ∀ᶠ n in atTop,
      η ≤ (1 / |Real.log (ε n)|) *
        ∑ k ∈ indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) \ P₀ n,
          ∑ m ∈ indexSetP2 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) \ P₀ n,
            1 / (|(m - k : ℝ)| + 1) ^ 2 := by
  have hdbl :=
    harmonic_sum_double_bound hρ hu_meas hu_ae hs hu_left hu_right hε hh hlog hτ hN'' hP₀ hpart
  have hh_pos : ∀ᶠ n in atTop, 0 < h n := hh.eventually eventually_mem_nhdsWithin
  intro η hη
  filter_upwards [hdbl η hη, hh_pos, hP₃_sub, hP₀, hpart] with n hdn hhn hP3n hP0n hpartn
  set K := centeredGridIdx ρ (h n)
  set P1 := indexSetP1 τ t₁ (h n) (u n) K
  set P2 := indexSetP2 τ t₁ (h n) (u n) K
  let Ptilde₁ := P1 \ P₀ n
  let Ptilde₂ := P2 \ P₀ n
  have hdisj12 : Disjoint P1 P2 :=
    disjoint_indexSetP1_indexSetP2 (by linarith [hτ.2]) hhn
      (fun k hk ↦ gridOpenCell_subset_Ioo_centeredGridIdx hρ.le hhn hk)
      (hu_meas n).aemeasurable
  have hdisj : Disjoint Ptilde₁ Ptilde₂ := hdisj12.mono Finset.sdiff_subset Finset.sdiff_subset
  have hcov : K ⊆ Ptilde₁ ∪ Ptilde₂ ∪ P₀ n := by
    intro k hk
    by_cases hk0 : k ∈ P₀ n
    · exact Finset.mem_union_right _ hk0
    · rw [← hpartn, Finset.mem_union, Finset.mem_union] at hk
      rcases hk with (hk1 | hk2) | hk3
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hk1, hk0⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hk2, hk0⟩))
      · exact absurd (hP3n hk3) hk0
  have hcard : 2 * centeredGridCount ρ (h n) ≤ Ptilde₁.card + Ptilde₂.card + N'' := by
    have hc := Finset.card_le_card hcov
    rw [card_centeredGridIdx] at hc
    exact hc.trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_union_le _ _) hP0n))
  have hrearr := rearrangement_tilde_sum_ge hN'' hdisj
    (Finset.sdiff_subset.trans (indexSetP1_subset _ _ _ _ _))
    (Finset.sdiff_subset.trans (indexSetP2_subset _ _ _ _ _))
    hcard
  exact hdn.trans (mul_le_mul_of_nonneg_left hrearr (by positivity))

/-- Extended-real `liminf` formulation of `harmonic_sum_interaction_bound`. -/
theorem harmonic_sum_interaction_bound_ereal {t₁ ρ s τ θ'' : ℝ} {ε h : ℕ → ℝ}
    {u : ℕ → ℝ → ℝ} {u₀ : ℝ → ℝ} {P₀ : ℕ → Finset ℤ} {N'' : ℕ}
    (hρ : 0 < ρ)
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ))))
    (hu_ae : ∀ᵐ t ∂volume.restrict (Ioo (t₁ - ρ) (t₁ + ρ)),
      Tendsto (fun n ↦ u n t) atTop (𝓝 (u₀ t)))
    (hs : s = -1 ∨ s = 1)
    (hu_left : u₀ =ᵐ[volume.restrict (Ioo (t₁ - ρ) t₁)] fun _ ↦ s)
    (hu_right : u₀ =ᵐ[volume.restrict (Ioo t₁ (t₁ + ρ))] fun _ ↦ -s)
    (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    (hh : Tendsto h atTop (𝓝[>] (0 : ℝ)))
    (hlog : Tendsto (fun n ↦ Real.log (h n) / Real.log (ε n)) atTop (𝓝 θ''))
    (hτ : τ ∈ Ioo (0 : ℝ) (1 / 8))
    (hN'' : 1 ≤ N'')
    (hP₃_sub : ∀ᶠ n in atTop,
      indexSetP3 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) ⊆ P₀ n)
    (hP₀ : ∀ᶠ n in atTop, (P₀ n).card ≤ N'')
    (hpart : ∀ᶠ n in atTop,
      indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) ∪
        indexSetP2 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) ∪
        indexSetP3 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) =
        centeredGridIdx ρ (h n)) :
    (θ'' : EReal) ≤
      liminf
        (fun n ↦
          (((1 / |Real.log (ε n)|) *
            ∑ k ∈ indexSetP1 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) \ P₀ n,
              ∑ m ∈ indexSetP2 τ t₁ (h n) (u n) (centeredGridIdx ρ (h n)) \ P₀ n,
                1 / (|(m - k : ℝ)| + 1) ^ 2 : ℝ) : EReal))
        atTop :=
  ereal_le_liminf_of_forall_lt
    (harmonic_sum_interaction_bound hρ hu_meas hu_ae hs hu_left hu_right hε hh hlog hτ hN''
      hP₃_sub hP₀ hpart)

end HarmonicDoubleSum

end Papers.arxiv_2606_08134

end
