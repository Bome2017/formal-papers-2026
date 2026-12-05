module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Liqian Ma, Hongzhe Yu, Yongxin
   Chen, "Concentration of Stochastic System Trajectories with Time-varying Contraction
   Conditions", arXiv:2604.01403, https://arxiv.org/abs/2604.01403. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01403.SingleTimeCalculus
public import PaperLib.Probability.Martingale.ContinuousSupermartingale
public import PaperLib.Probability.StochasticCalculus.ItoFormula.FilteredMultiItoProcess.Formula

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time Affine Martingales (`def: CT AM`, `lemma: CT-AM`)

This module formalizes the continuous-time affine martingale (AM) framework in Section IV-A of
Zishun Liu, Liqian Ma, Hongzhe Yu, and Yongxin Chen,
*Concentration of Stochastic System Trajectories with Time-varying Contraction Conditions*
(`arXiv:2604.01403v1`):

1. **Continuous-time Affine Martingales (`affineMartingaleMultiplier`,
   `affineMartingaleTransformed`, `IsAffineMartingale`)**:
   a nonnegative, adapted, integrable, almost-surely path-continuous process `B(Y_t, t)` on
   `[0, T]` with continuous coefficients `a_t` and `b_t ≥ 0`, continuous set-integrals
   `t ↦ ∫_A B(Y_t, t) dP`, and the infinitesimal upper-right drift bound
   `lim sup_{h → 0⁺} (∫_A B(Y_{t+h}, t+h) dP - ∫_A B(Y_t, t) dP) / h`
   `≤ ∫_A (a_t B(Y_t, t) + b_t) dP`.
   From these hypotheses alone, `IsAffineMartingale.ae_rightContinuous` and
   `IsAffineMartingale.supermartingale` prove that the discounted functional
   `B̃(Y_t, t) = B(Y_t, t) exp(∫_t^T a_τ dτ) + ∫_t^T b_τ exp(∫_τ^T a_u du) dτ` stopped at `T` is a
   continuous-time `(ℱ, P)`-supermartingale.
2. **Sublevel-set trajectory concentration for Affine Martingales
   (`affineMartingale_sublevel_prob`, `affineMartingale_sublevel_prob_of_init_eq`,
   `affineMartingale_literal_psi_counterexample`)**:
   via the continuous-time Ville maximal inequality
   (`MeasureTheory.Supermartingale.mul_measure_exists_gt_le`),
   `P(∀ t ≤ T, B̃(Y_t, t) ≤ B̄) ≥ 1 - E[B̃(Y_0, 0)] / B̄`, accompanied by a genuine two-dimensional
   Wiener-space counterexample demonstrating why the typographical `\psi_\tau` in `main.tex` line
   268 must be `\xi_\tau`.

## Main declarations

* `Papers.arxiv_2604_01403.affineMartingaleMultiplier`,
  `Papers.arxiv_2604_01403.affineMartingaleMultiplier_def`,
  `Papers.arxiv_2604_01403.affineMartingaleTransformed`,
  `Papers.arxiv_2604_01403.affineMartingaleTransformed_def`,
  `Papers.arxiv_2604_01403.IsAffineMartingale`,
  `Papers.arxiv_2604_01403.IsAffineMartingale.ae_rightContinuous`,
  `Papers.arxiv_2604_01403.IsAffineMartingale.supermartingale`,
  `Papers.arxiv_2604_01403.IsAffineMartingale.transformed_nonneg`,
  `Papers.arxiv_2604_01403.affineMartingale_sublevel_prob`,
  `Papers.arxiv_2604_01403.affineMartingale_sublevel_prob_of_init_eq`,
  `Papers.arxiv_2604_01403.affineMartingale_literal_psi_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2604.01403v1`):
  `\label{def: CT AM}`, `\label{lemma: CT-AM}`.

## Formalization Notes

* In `main.tex` Lemma 2 (`\label{lemma: CT-AM}`, line 268), the numerator of the failure
  probability writes `\int_0^T b_\tau \psi_\tau \, d\tau` instead of
  `\int_0^T b_\tau \xi_\tau \, d\tau` (where `\xi_t = e^{\int_t^T a_\tau \, d\tau}` is defined
  immediately before). `affineMartingale_sublevel_prob_of_init_eq` uses `\xi_\tau`, and
  `affineMartingale_literal_psi_counterexample` exhibits a two-dimensional Brownian trajectory
  where replacing `\xi_\tau` by `\psi_\tau` fails.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2604_01403

/-! ### 1. Continuous-Time Affine Martingales -/

/-- Backward exponential multiplier `ξ_t = exp(∫_t^T a_τ dτ)` of an affine martingale. -/
def affineMartingaleMultiplier (a : ℝ → ℝ) (T t : ℝ) : ℝ :=
  Real.exp (∫ τ in t..T, a τ)

/-- Definitional unfolding of `affineMartingaleMultiplier`. -/
lemma affineMartingaleMultiplier_def (a : ℝ → ℝ) (T t : ℝ) :
    affineMartingaleMultiplier a T t = Real.exp (∫ τ in t..T, a τ) := by
  rfl

/-- Transformed affine martingale functional
`B̃(y, t) = B(y, t) ξ_t + ∫_t^T b_τ ξ_τ dτ`. -/
def affineMartingaleTransformed {α : Type*} (B : α → ℝ → ℝ) (a b : ℝ → ℝ) (T : ℝ)
    (y : α) (t : ℝ) : ℝ :=
  B y t * affineMartingaleMultiplier a T t +
    ∫ τ in t..T, b τ * affineMartingaleMultiplier a T τ

/-- Definitional unfolding of `affineMartingaleTransformed`. -/
lemma affineMartingaleTransformed_def {α : Type*} (B : α → ℝ → ℝ) (a b : ℝ → ℝ) (T : ℝ)
    (y : α) (t : ℝ) :
    affineMartingaleTransformed B a b T y t =
      B y t * affineMartingaleMultiplier a T t +
        ∫ τ in t..T, b τ * affineMartingaleMultiplier a T τ := by
  rfl

/-- Continuous-time Affine Martingale (AM) predicate for `B(Y_t, t)` on
`[0, T]` with continuous coefficients `a_t ∈ ℝ` and `b_t ≥ 0`: `B(Y_t, t)` is nonnegative,
adapted, integrable, almost surely path-continuous on `[0, T]`, has continuous set-integrals
`t ↦ ∫_A B(Y_t, t) dP` on `[t₀, T]` for `A ∈ ℱ_{t₀}`, and satisfies the infinitesimal upper-right
drift bound
`lim sup_{h → 0⁺} (∫_A B(Y_{t+h}, t+h) dP - ∫_A B(Y_t, t) dP) / h ≤ ∫_A (a_t B(Y_t, t) + b_t) dP`
for every `t < T` and `A ∈ ℱ_t`. -/
structure IsAffineMartingale {α Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (Y : ℝ≥0 → Ω → α) (B : α → ℝ → ℝ) (a b : ℝ → ℝ) : Prop where
  /-- Nonnegativity of `B(Y_t, t)` on `[0, T]`. -/
  nonneg : ∀ t ≤ T, ∀ ω : Ω, 0 ≤ B (Y t ω) (t : ℝ)
  /-- Nonnegativity of the affine drift offset `b_t ≥ 0` on `[0, T]`. -/
  b_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), 0 ≤ b t
  /-- Continuity of the linear coefficient `a_t` on `[0, T]`. -/
  a_cont : ContinuousOn a (Set.Icc 0 (T : ℝ))
  /-- Continuity of the affine coefficient `b_t` on `[0, T]`. -/
  b_cont : ContinuousOn b (Set.Icc 0 (T : ℝ))
  /-- Adaptedness of `B(Y_t, t)` on `[0, T]`. -/
  adapted : ∀ t ≤ T, StronglyMeasurable[ℱ t] (fun ω ↦ B (Y t ω) (t : ℝ))
  /-- Integrability of `B(Y_t, t)` on `[0, T]`. -/
  integrable : ∀ t ≤ T, Integrable (fun ω ↦ B (Y t ω) (t : ℝ)) P
  /-- Almost-sure path continuity of `s ↦ B(Y_s, s)` on `[0, T]`. -/
  ae_continuous : ∀ᵐ ω ∂P, ContinuousOn (fun s : ℝ≥0 ↦ B (Y s ω) (s : ℝ)) (Set.Iic T)
  /-- Continuity of `t ↦ ∫_A B(Y_t, t) dP` on `[t₀, T]` for `A ∈ ℱ_{t₀}`. -/
  setIntegral_continuousOn : ∀ ⦃t₀ : ℝ≥0⦄, t₀ ≤ T → ∀ ⦃A : Set Ω⦄, MeasurableSet[ℱ t₀] A →
    ContinuousOn (fun t : ℝ ↦ ∫ ω in A, B (Y t.toNNReal ω) t ∂P) (Set.Icc (t₀ : ℝ) (T : ℝ))
  /-- Infinitesimal upper-right drift bound for `t < T` and `A ∈ ℱ_t`. -/
  rightDrift_le : ∀ ⦃t : ℝ≥0⦄, t < T → ∀ ⦃A : Set Ω⦄, MeasurableSet[ℱ t] A →
    ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → (t : ℝ) + h ≤ (T : ℝ) →
      (∫ ω in A, B (Y (t + h.toNNReal) ω) ((t : ℝ) + h) ∂P -
        ∫ ω in A, B (Y t ω) (t : ℝ) ∂P) / h ≤
          ∫ ω in A, (a (t : ℝ) * B (Y t ω) (t : ℝ) + b (t : ℝ)) ∂P + ε

section AffineMartingaleCalculus

private def affineMartingaleMultiplierExt (a : ℝ → ℝ) (T u : ℝ) : ℝ :=
  Real.exp (∫ τ in u..T, a (clampToIcc T τ))

private lemma hasDerivAt_affineMartingaleMultiplierExt {a : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (ha : ContinuousOn a (Set.Icc 0 T)) (u : ℝ) :
    HasDerivAt (affineMartingaleMultiplierExt a T)
      (-a (clampToIcc T u) * affineMartingaleMultiplierExt a T u) u := by
  have haExt : Continuous (fun τ ↦ a (clampToIcc T τ)) :=
    ha.comp_continuous (continuous_clampToIcc T) (clampToIcc_mem_Icc hT)
  have hint := intervalIntegral.integral_hasDerivAt_left (haExt.intervalIntegrable u T)
    (haExt.stronglyMeasurableAtFilter _ _) haExt.continuousAt
  have hexp := hint.exp
  rw [mul_comm] at hexp
  exact hexp

private lemma continuous_affineMartingaleMultiplierExt {a : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (ha : ContinuousOn a (Set.Icc 0 T)) :
    Continuous (affineMartingaleMultiplierExt a T) :=
  continuous_iff_continuousAt.mpr fun u ↦
    (hasDerivAt_affineMartingaleMultiplierExt hT ha u).continuousAt

private lemma affineMartingaleMultiplierExt_eq {a : ℝ → ℝ} {T u : ℝ}
    (hu : u ∈ Set.Icc 0 T) :
    affineMartingaleMultiplierExt a T u = affineMartingaleMultiplier a T u := by
  simp only [affineMartingaleMultiplierExt, affineMartingaleMultiplier_def]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [Set.uIcc_of_le hu.2] at hτ
  rw [clampToIcc_eq_self ⟨hu.1.trans hτ.1, hτ.2⟩]

private def affineMartingaleRemainderExt (a b : ℝ → ℝ) (T u : ℝ) : ℝ :=
  ∫ τ in u..T, b (clampToIcc T τ) * affineMartingaleMultiplierExt a T τ

private lemma hasDerivAt_affineMartingaleRemainderExt {a b : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (ha : ContinuousOn a (Set.Icc 0 T)) (hb : ContinuousOn b (Set.Icc 0 T)) (u : ℝ) :
    HasDerivAt (affineMartingaleRemainderExt a b T)
      (-b (clampToIcc T u) * affineMartingaleMultiplierExt a T u) u := by
  have hbExt : Continuous (fun τ ↦ b (clampToIcc T τ) * affineMartingaleMultiplierExt a T τ) :=
    (hb.comp_continuous (continuous_clampToIcc T) (clampToIcc_mem_Icc hT)).mul
      (continuous_affineMartingaleMultiplierExt hT ha)
  have hint := intervalIntegral.integral_hasDerivAt_left (hbExt.intervalIntegrable u T)
    (hbExt.stronglyMeasurableAtFilter _ _) hbExt.continuousAt
  rw [← neg_mul] at hint
  exact hint

private lemma continuous_affineMartingaleRemainderExt {a b : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (ha : ContinuousOn a (Set.Icc 0 T)) (hb : ContinuousOn b (Set.Icc 0 T)) :
    Continuous (affineMartingaleRemainderExt a b T) :=
  continuous_iff_continuousAt.mpr fun u ↦
    (hasDerivAt_affineMartingaleRemainderExt hT ha hb u).continuousAt

private lemma affineMartingaleRemainderExt_eq {a b : ℝ → ℝ} {T u : ℝ}
    (hu : u ∈ Set.Icc 0 T) :
    affineMartingaleRemainderExt a b T u =
      ∫ τ in u..T, b τ * affineMartingaleMultiplier a T τ := by
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [Set.uIcc_of_le hu.2] at hτ
  have hτ_mem : τ ∈ Set.Icc 0 T := ⟨hu.1.trans hτ.1, hτ.2⟩
  rw [clampToIcc_eq_self hτ_mem, affineMartingaleMultiplierExt_eq hτ_mem]

private lemma le_of_continuousOn_of_rightDini_nonpos {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg_dini : ∀ u ∈ Set.Ico a b, ∀ η > 0, ∃ δ > 0, ∀ h : ℝ,
      0 < h → h < δ → u + h ≤ b → (g (u + h) - g u) / h ≤ η) :
    g b ≤ g a := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · exact le_rfl
  by_contra hlt
  push Not at hlt
  let η : ℝ := (g b - g a) / (2 * (b - a))
  have hη : 0 < η := div_pos (sub_pos.mpr hlt) (mul_pos two_pos (sub_pos.mpr hab_lt))
  let φ : ℝ → ℝ := fun u ↦ g u - g a - η * (u - a)
  let K : Set ℝ := Set.Icc a b ∩ φ ⁻¹' Set.Iic 0
  have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
    (hg_cont.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hK_closed : IsClosed K := hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have ha_mem : a ∈ K := ⟨⟨le_rfl, hab⟩, by simp [φ]⟩
  have hK_bdd : BddAbove K := ⟨b, fun _ hx ↦ hx.1.2⟩
  have hu₀_mem : sSup K ∈ K := hK_closed.csSup_mem ⟨a, ha_mem⟩ hK_bdd
  have hu₀_le : sSup K ≤ b := hu₀_mem.1.2
  have hu₀_ge : a ≤ sSup K := hu₀_mem.1.1
  have hu₀_eq : sSup K = b := by
    by_contra hne
    have hu₀_lt : sSup K < b := lt_of_le_of_ne hu₀_le hne
    obtain ⟨δ, hδ_pos, hδ⟩ := hg_dini (sSup K) ⟨hu₀_ge, hu₀_lt⟩ η hη
    let h : ℝ := min (δ / 2) (b - sSup K)
    have hh_pos : 0 < h := lt_min (half_pos hδ_pos) (sub_pos.mpr hu₀_lt)
    have hh_lt : h < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hsum_le : sSup K + h ≤ b := by linarith [min_le_right (δ / 2) (b - sSup K)]
    have hinc : g (sSup K + h) - g (sSup K) ≤ η * h :=
      (div_le_iff₀ hh_pos).mp (hδ h hh_pos hh_lt hsum_le)
    have hu₀_val : g (sSup K) - g a ≤ η * (sSup K - a) := by
      have hm := hu₀_mem.2
      simp only [mem_preimage, mem_Iic, φ] at hm
      linarith
    have hnext_mem : sSup K + h ∈ K := by
      refine ⟨⟨by linarith, hsum_le⟩, ?_⟩
      simp only [mem_preimage, mem_Iic, φ]
      linarith
    have hcontr : sSup K + h ≤ sSup K := le_csSup hK_bdd hnext_mem
    linarith
  have hb_mem : b ∈ K := hu₀_eq ▸ hu₀_mem
  have hbm := hb_mem.2
  simp only [mem_preimage, mem_Iic, φ] at hbm
  have hη_mul : η * (b - a) = (g b - g a) / 2 := by
    dsimp only [η]
    field_simp [(sub_pos.mpr hab_lt).ne']
  linarith

end AffineMartingaleCalculus

/-! ### 2. Sublevel Probability Inequality -/

/-- Almost-sure right-continuity (in fact continuity) of the stopped transformed functional
`B̃(Y_{min t T}, min t T)` deduced from `IsAffineMartingale`. -/
theorem IsAffineMartingale.ae_rightContinuous {α Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {Y : ℝ≥0 → Ω → α} {B : α → ℝ → ℝ} {a b : ℝ → ℝ}
    (hAM : IsAffineMartingale ℱ P T Y B a b) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt
        (fun s : ℝ≥0 ↦
          affineMartingaleTransformed B a b (T : ℝ) (Y (min s T) ω) ((min s T : ℝ≥0) : ℝ))
        (Set.Ici t) t := by
  have hξ_cont := continuous_affineMartingaleMultiplierExt T.coe_nonneg hAM.a_cont
  have hR_cont := continuous_affineMartingaleRemainderExt T.coe_nonneg hAM.a_cont hAM.b_cont
  filter_upwards [hAM.ae_continuous] with ω hcB
  have hmin_cont : Continuous (fun s : ℝ≥0 ↦ min s T) := continuous_id.min continuous_const
  have hB_cont : Continuous (fun s : ℝ≥0 ↦ B (Y (min s T) ω) ((min s T : ℝ≥0) : ℝ)) :=
    hcB.comp_continuous hmin_cont fun s ↦ min_le_right s T
  have hcoe_cont : Continuous (fun s : ℝ≥0 ↦ ((min s T : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.comp hmin_cont
  have hV_cont : Continuous (fun s : ℝ≥0 ↦
      B (Y (min s T) ω) ((min s T : ℝ≥0) : ℝ) *
          affineMartingaleMultiplierExt a (T : ℝ) ((min s T : ℝ≥0) : ℝ) +
        affineMartingaleRemainderExt a b (T : ℝ) ((min s T : ℝ≥0) : ℝ)) :=
    (hB_cont.mul (hξ_cont.comp hcoe_cont)).add (hR_cont.comp hcoe_cont)
  have hV_eq : (fun s : ℝ≥0 ↦
      affineMartingaleTransformed B a b (T : ℝ) (Y (min s T) ω) ((min s T : ℝ≥0) : ℝ)) =
      fun s : ℝ≥0 ↦ B (Y (min s T) ω) ((min s T : ℝ≥0) : ℝ) *
          affineMartingaleMultiplierExt a (T : ℝ) ((min s T : ℝ≥0) : ℝ) +
        affineMartingaleRemainderExt a b (T : ℝ) ((min s T : ℝ≥0) : ℝ) := by
    ext s
    have hs_mem : ((min s T : ℝ≥0) : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
      ⟨(min s T).coe_nonneg, NNReal.coe_le_coe.mpr (min_le_right s T)⟩
    simp only [affineMartingaleTransformed_def, affineMartingaleMultiplierExt_eq hs_mem,
      affineMartingaleRemainderExt_eq hs_mem]
  rw [hV_eq]
  intro t
  exact hV_cont.continuousAt.continuousWithinAt

/-- **Lemma 2, supermartingale bridge**: under `IsAffineMartingale`, the
stopped discounted functional `B̃(Y_{min t T}, min t T)` is an `(ℱ, P)`-supermartingale. -/
theorem IsAffineMartingale.supermartingale {α Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {Y : ℝ≥0 → Ω → α} {B : α → ℝ → ℝ} {a b : ℝ → ℝ}
    (hAM : IsAffineMartingale ℱ P T Y B a b) :
    Supermartingale
      (fun t ω ↦
        affineMartingaleTransformed B a b (T : ℝ) (Y (min t T) ω) ((min t T : ℝ≥0) : ℝ))
      ℱ P := by
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦
    affineMartingaleTransformed B a b (T : ℝ) (Y (min t T) ω) ((min t T : ℝ≥0) : ℝ)
  have hadp : StronglyAdapted ℱ V := by
    intro t
    have hsm : StronglyMeasurable[ℱ t]
        (fun ω ↦ B (Y (min t T) ω) ((min t T : ℝ≥0) : ℝ)) :=
      (hAM.adapted (min t T) (min_le_right t T)).mono (ℱ.mono (min_le_left t T))
    simpa only [V, affineMartingaleTransformed_def] using (hsm.mul_const _).add_const _
  have hint : ∀ t : ℝ≥0, Integrable (V t) P := fun t ↦ by
    simpa only [Pi.add_def, V, affineMartingaleTransformed_def] using
      ((hAM.integrable (min t T) (min_le_right t T)).mul_const
        (affineMartingaleMultiplier a (T : ℝ) ((min t T : ℝ≥0) : ℝ))).add
        (integrable_const (∫ τ in ((min t T : ℝ≥0) : ℝ)..(T : ℝ),
          b τ * affineMartingaleMultiplier a (T : ℝ) τ))
  have hξ_cont := continuous_affineMartingaleMultiplierExt T.coe_nonneg hAM.a_cont
  have hR_cont := continuous_affineMartingaleRemainderExt T.coe_nonneg hAM.a_cont hAM.b_cont
  have hset_le : ∀ s t : ℝ≥0, s ≤ t → ∀ A : Set Ω, MeasurableSet[ℱ s] A →
      ∫ ω in A, V t ω ∂P ≤ ∫ ω in A, V s ω ∂P := by
    intro s t hst A hA
    rcases le_or_gt T s with hTs | hsT
    · have hTt : T ≤ t := hTs.trans hst
      have hV_eq : V t = V s := by
        ext ω
        simp only [V, min_eq_right hTs, min_eq_right hTt]
      rw [hV_eq]
    · let t' : ℝ≥0 := min t T
      have hst' : s ≤ t' := le_min hst hsT.le
      have ht'T : t' ≤ T := min_le_right t T
      have hVt_eq : V t = V t' := by
        ext ω
        simp only [V, t', min_eq_left ht'T]
      rw [hVt_eq]
      let I : ℝ → ℝ := fun u ↦ ∫ ω in A, B (Y u.toNNReal ω) u ∂P
      let g : ℝ → ℝ := fun u ↦
        affineMartingaleMultiplierExt a (T : ℝ) u * I u +
          P.real A * affineMartingaleRemainderExt a b (T : ℝ) u
      have hV_int_eq {u : ℝ≥0} (hu : u ≤ T) : ∫ ω in A, V u ω ∂P = g (u : ℝ) := by
        have hu_mem : (u : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
          ⟨u.coe_nonneg, NNReal.coe_le_coe.mpr hu⟩
        have hB_int : IntegrableOn (fun ω ↦ B (Y u ω) (u : ℝ)) A P :=
          (hAM.integrable u hu).integrableOn
        have hsum : (fun ω ↦ V u ω) =
            fun ω ↦ B (Y u ω) (u : ℝ) * affineMartingaleMultiplierExt a (T : ℝ) (u : ℝ) +
              affineMartingaleRemainderExt a b (T : ℝ) (u : ℝ) := by
          ext ω
          simp only [V, min_eq_left hu, affineMartingaleTransformed_def,
            affineMartingaleMultiplierExt_eq hu_mem, affineMartingaleRemainderExt_eq hu_mem]
        rw [hsum, integral_add (hB_int.mul_const _) (integrable_const _),
          integral_mul_const, setIntegral_const, smul_eq_mul]
        have hu_nn : (u : ℝ).toNNReal = u := Real.toNNReal_coe
        dsimp only [g, I]
        rw [hu_nn, mul_comm]
      rw [hV_int_eq hsT.le, hV_int_eq ht'T]
      refine le_of_continuousOn_of_rightDini_nonpos (NNReal.coe_le_coe.mpr hst') ?_ ?_
      · have hI_cont : ContinuousOn I (Set.Icc (s : ℝ) (t' : ℝ)) :=
          (hAM.setIntegral_continuousOn hsT.le hA).mono
            (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht'T))
        exact ((hξ_cont.continuousOn.mul hI_cont).add
          (continuousOn_const.mul hR_cont.continuousOn))
      · intro u hu η hη
        have hu_ge : (s : ℝ) ≤ u := hu.1
        have hu_lt_t' : u < (t' : ℝ) := hu.2
        have hu_lt_T : u < (T : ℝ) := hu_lt_t'.trans_le (NNReal.coe_le_coe.mpr ht'T)
        have hu_nn_eq : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u (s.coe_nonneg.trans hu_ge)
        have hu_mem : u ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨s.coe_nonneg.trans hu_ge, hu_lt_T.le⟩
        have hsu : s ≤ u.toNNReal := NNReal.coe_le_coe.mp (by rw [hu_nn_eq]; exact hu_ge)
        have huT : u.toNNReal < T := NNReal.coe_lt_coe.mp (by rw [hu_nn_eq]; exact hu_lt_T)
        have hAu : MeasurableSet[ℱ u.toNNReal] A := ℱ.mono hsu A hA
        have hξu_pos : 0 < affineMartingaleMultiplierExt a (T : ℝ) u := Real.exp_pos _
        let ε : ℝ := η / (2 * affineMartingaleMultiplierExt a (T : ℝ) u)
        have hε : 0 < ε := div_pos hη (mul_pos two_pos hξu_pos)
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hAM.rightDrift_le huT hAu ε hε
        let err : ℝ → ℝ := fun h ↦
          affineMartingaleMultiplierExt a (T : ℝ) (u + h) * (a u * I u + P.real A * b u + ε) +
            (h⁻¹ * (affineMartingaleMultiplierExt a (T : ℝ) (u + h) -
              affineMartingaleMultiplierExt a (T : ℝ) u)) * I u +
            P.real A * (h⁻¹ * (affineMartingaleRemainderExt a b (T : ℝ) (u + h) -
              affineMartingaleRemainderExt a b (T : ℝ) u))
        have herr_lim : Tendsto err (𝓝[>] (0 : ℝ)) (𝓝 (η / 2)) := by
          have hξ_nhds : Tendsto (fun h : ℝ ↦ affineMartingaleMultiplierExt a (T : ℝ) (u + h))
              (𝓝[>] 0) (𝓝 (affineMartingaleMultiplierExt a (T : ℝ) u)) := by
            have hc : Continuous (fun h : ℝ ↦ affineMartingaleMultiplierExt a (T : ℝ) (u + h)) :=
              hξ_cont.comp (continuous_const.add continuous_id)
            simpa only [add_zero] using
              (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          have hξ_slope : Tendsto (fun h : ℝ ↦ h⁻¹ *
              (affineMartingaleMultiplierExt a (T : ℝ) (u + h) -
                affineMartingaleMultiplierExt a (T : ℝ) u))
              (𝓝[>] 0) (𝓝 (-a u * affineMartingaleMultiplierExt a (T : ℝ) u)) := by
            simpa only [clampToIcc_eq_self hu_mem, smul_eq_mul] using
              (hasDerivAt_affineMartingaleMultiplierExt T.coe_nonneg hAM.a_cont
                u).tendsto_slope_zero_right
          have hR_slope : Tendsto (fun h : ℝ ↦ h⁻¹ *
              (affineMartingaleRemainderExt a b (T : ℝ) (u + h) -
                affineMartingaleRemainderExt a b (T : ℝ) u))
              (𝓝[>] 0) (𝓝 (-b u * affineMartingaleMultiplierExt a (T : ℝ) u)) := by
            simpa only [clampToIcc_eq_self hu_mem, smul_eq_mul] using
              (hasDerivAt_affineMartingaleRemainderExt T.coe_nonneg hAM.a_cont hAM.b_cont
                u).tendsto_slope_zero_right
          have hcomb := ((hξ_nhds.mul_const (a u * I u + P.real A * b u + ε)).add
            (hξ_slope.mul_const (I u))).add
            ((tendsto_const_nhds (x := P.real A)).mul hR_slope)
          have hlim_eq : affineMartingaleMultiplierExt a (T : ℝ) u *
              (a u * I u + P.real A * b u + ε) +
              (-a u * affineMartingaleMultiplierExt a (T : ℝ) u) * I u +
              P.real A * (-b u * affineMartingaleMultiplierExt a (T : ℝ) u) = η / 2 := by
            have hmul : affineMartingaleMultiplierExt a (T : ℝ) u * ε = η / 2 := by
              dsimp only [ε]
              field_simp [hξu_pos.ne']
            linarith
          rwa [hlim_eq] at hcomb
        have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), err h < η :=
          herr_lim.eventually (gt_mem_nhds (by linarith))
        obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
          Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
        refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun h hh_pos hh_lt hh_ub ↦ ?_⟩
        have hh1 : h < δ₁ := hh_lt.trans_le (min_le_left _ _)
        have hh2 : dist h 0 < δ₂ := by
          simpa only [Real.dist_eq, sub_zero, abs_of_pos hh_pos] using
            hh_lt.trans_le (min_le_right _ _)
        have herr_lt : err h < η := hδ₂ hh2 hh_pos
        have hI_drift : (I (u + h) - I u) / h ≤ a u * I u + P.real A * b u + ε := by
          have hraw := hδ₁ h hh_pos hh1
            (by rw [hu_nn_eq]; exact hh_ub.trans (NNReal.coe_le_coe.mpr ht'T))
          have hadd_nn : (u + h).toNNReal = u.toNNReal + h.toNNReal :=
            Real.toNNReal_add (s.coe_nonneg.trans hu_ge) hh_pos.le
          have hB_int : IntegrableOn (fun ω ↦ B (Y u.toNNReal ω) u) A P := by
            simpa only [hu_nn_eq] using (hAM.integrable u.toNNReal huT.le).integrableOn
          have hrhs_eq : ∫ ω in A, (a (u.toNNReal : ℝ) * B (Y u.toNNReal ω)
              (u.toNNReal : ℝ) + b (u.toNNReal : ℝ)) ∂P = a u * I u + P.real A * b u := by
            rw [hu_nn_eq, integral_add (hB_int.const_mul (a u)) (integrable_const (b u)),
              integral_const_mul, setIntegral_const, smul_eq_mul]
          rw [hrhs_eq, hu_nn_eq] at hraw
          simpa only [I, hadd_nn] using hraw
        have hξ_uh_pos : 0 ≤ affineMartingaleMultiplierExt a (T : ℝ) (u + h) :=
          (Real.exp_pos _).le
        have hstep1 : affineMartingaleMultiplierExt a (T : ℝ) (u + h) * ((I (u + h) - I u) / h) ≤
            affineMartingaleMultiplierExt a (T : ℝ) (u + h) * (a u * I u + P.real A * b u + ε) :=
          mul_le_mul_of_nonneg_left hI_drift hξ_uh_pos
        have halg : (g (u + h) - g u) / h =
            affineMartingaleMultiplierExt a (T : ℝ) (u + h) * ((I (u + h) - I u) / h) +
              (h⁻¹ * (affineMartingaleMultiplierExt a (T : ℝ) (u + h) -
                affineMartingaleMultiplierExt a (T : ℝ) u)) * I u +
              P.real A * (h⁻¹ * (affineMartingaleRemainderExt a b (T : ℝ) (u + h) -
                affineMartingaleRemainderExt a b (T : ℝ) u)) := by
          dsimp only [g]
          field_simp [hh_pos.ne']
          ring
        rw [halg]
        dsimp only [err] at herr_lt
        linarith
  have hsub : Submartingale (-V) ℱ P :=
    submartingale_of_setIntegral_le hadp.neg (fun t ↦ (hint t).neg) fun s t hst A hA ↦ by
      simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff]
      exact hset_le s t hst A hA
  simpa only [neg_neg] using hsub.neg

/-- Nonnegativity of `affineMartingaleTransformed` on `[0, T]` under `IsAffineMartingale`. -/
lemma IsAffineMartingale.transformed_nonneg {α Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {Y : ℝ≥0 → Ω → α} {B : α → ℝ → ℝ} {a b : ℝ → ℝ}
    (hAM : IsAffineMartingale ℱ P T Y B a b) {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    0 ≤ affineMartingaleTransformed B a b (T : ℝ) (Y t ω) (t : ℝ) := by
  rw [affineMartingaleTransformed_def]
  have h1 : 0 ≤ B (Y t ω) (t : ℝ) * affineMartingaleMultiplier a (T : ℝ) (t : ℝ) :=
    mul_nonneg (hAM.nonneg t ht ω) (Real.exp_pos _).le
  have h2 : 0 ≤ ∫ τ in (t : ℝ)..(T : ℝ), b τ * affineMartingaleMultiplier a (T : ℝ) τ := by
    refine intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr ht) fun τ hτ ↦ ?_
    exact mul_nonneg (hAM.b_nonneg τ ⟨t.coe_nonneg.trans hτ.1, hτ.2⟩) (Real.exp_pos _).le
  linarith

/-- For an affine martingale `B(Y_t, t)` on `[0, T]` and any threshold `BBar > 0`,
`P(∀ t ≤ T, B̃(Y_t, t) ≤ BBar) ≥ 1 - E[B̃(Y_0, 0)] / BBar`. -/
theorem affineMartingale_sublevel_prob {α Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {Y : ℝ≥0 → Ω → α} {B : α → ℝ → ℝ} {a b : ℝ → ℝ}
    (hAM : IsAffineMartingale ℱ P T Y B a b) {BBar : ℝ} (hBBar : 0 < BBar) :
    1 - (∫ ω, affineMartingaleTransformed B a b (T : ℝ) (Y 0 ω) 0 ∂P) / BBar ≤
      P.real {ω | ∀ t ≤ T, affineMartingaleTransformed B a b (T : ℝ) (Y t ω) (t : ℝ) ≤ BBar} := by
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦
    affineMartingaleTransformed B a b (T : ℝ) (Y (min t T) ω) ((min t T : ℝ≥0) : ℝ)
  have hV_nonneg : ∀ t : ℝ≥0, ∀ ω : Ω, 0 ≤ V t ω := fun t ω ↦
    hAM.transformed_nonneg (min_le_right t T) ω
  let εNN : ℝ≥0 := ⟨BBar, hBBar.le⟩
  have hεNN_ne : εNN ≠ 0 := by
    intro h0
    exact hBBar.ne' (congrArg Subtype.val h0)
  have hville := hAM.supermartingale.mul_measure_exists_gt_le
    (.of_forall fun ω t ↦ hV_nonneg t ω) hAM.ae_rightContinuous εNN
  have hV0_nn : 0 ≤ ∫ ω, V 0 ω ∂P := integral_nonneg fun ω ↦ hV_nonneg 0 ω
  have hP_lt : P {ω | ∃ t : ℝ≥0, BBar < V t ω} ≤
      ENNReal.ofReal (∫ ω, V 0 ω ∂P) / (εNN : ℝ≥0∞) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.mpr hεNN_ne))
      (Or.inl ENNReal.coe_ne_top), mul_comm]
    exact hville
  have hPreal_lt : P.real {ω | ∃ t : ℝ≥0, BBar < V t ω} ≤ (∫ ω, V 0 ω ∂P) / BBar := by
    rw [Measure.real_def]
    calc (P {ω | ∃ t : ℝ≥0, BBar < V t ω}).toReal
        ≤ (ENNReal.ofReal (∫ ω, V 0 ω ∂P) / (εNN : ℝ≥0∞)).toReal :=
          ENNReal.toReal_mono (ENNReal.div_ne_top ENNReal.ofReal_ne_top
            (ENNReal.coe_ne_zero.mpr hεNN_ne)) hP_lt
      _ = (∫ ω, V 0 ω ∂P) / BBar := by
          rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hV0_nn, ENNReal.coe_toReal]
          rfl
  let A : Set Ω :=
    {ω | ∀ t ≤ T, affineMartingaleTransformed B a b (T : ℝ) (Y t ω) (t : ℝ) ≤ BBar}
  have hsub_compl : Aᶜ ⊆ {ω | ∃ t : ℝ≥0, BBar < V t ω} := by
    intro ω hω
    simp only [A, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨t, htT, hgt⟩ := hω
    refine ⟨t, ?_⟩
    simpa only [V, min_eq_left htT] using hgt
  have huniv_le : (1 : ℝ≥0∞) ≤ P A + P Aᶜ := by
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P (A ∪ Aᶜ) := by rw [Set.union_compl_self]
      _ ≤ P A + P Aᶜ := measure_union_le A Aᶜ
  have huniv_real : 1 ≤ P.real A + P.real Aᶜ := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top P A, measure_ne_top P Aᶜ⟩) huniv_le
    rwa [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top P A) (measure_ne_top P Aᶜ)] at h1
  have hcompl_le : P.real Aᶜ ≤ (∫ ω, V 0 ω ∂P) / BBar :=
    (measureReal_mono hsub_compl).trans hPreal_lt
  have hV0_eq : (∫ ω, V 0 ω ∂P) =
      ∫ ω, affineMartingaleTransformed B a b (T : ℝ) (Y 0 ω) 0 ∂P := by
    congr 1 with ω
    simp [V]
  rw [hV0_eq] at hcompl_le
  linarith

/-- When `B(Y_0, 0) = B₀` almost surely, an affine martingale `B(Y_t, t)` on `[0, T]` satisfies
`P(∀ t ≤ T, B̃(Y_t, t) ≤ BBar) ≥ 1 - (B₀ ξ_0 + ∫_0^T b_τ ξ_τ dτ) / BBar` for any `BBar > 0`. -/
theorem affineMartingale_sublevel_prob_of_init_eq {α Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {Y : ℝ≥0 → Ω → α} {B : α → ℝ → ℝ} {a b : ℝ → ℝ}
    (hAM : IsAffineMartingale ℱ P T Y B a b) {B₀ BBar : ℝ} (hBBar : 0 < BBar)
    (hinit : ∀ᵐ ω ∂P, B (Y 0 ω) 0 = B₀) :
    1 - (B₀ * affineMartingaleMultiplier a (T : ℝ) 0 +
          ∫ τ in (0 : ℝ)..(T : ℝ), b τ * affineMartingaleMultiplier a (T : ℝ) τ) / BBar ≤
      P.real {ω | ∀ t ≤ T, affineMartingaleTransformed B a b (T : ℝ) (Y t ω) (t : ℝ) ≤ BBar} := by
  have hsub := affineMartingale_sublevel_prob hAM hBBar
  have hint_eq : (∫ ω, affineMartingaleTransformed B a b (T : ℝ) (Y 0 ω) 0 ∂P) =
      B₀ * affineMartingaleMultiplier a (T : ℝ) 0 +
        ∫ τ in (0 : ℝ)..(T : ℝ), b τ * affineMartingaleMultiplier a (T : ℝ) τ := by
    have hae : (fun ω ↦ affineMartingaleTransformed B a b (T : ℝ) (Y 0 ω) 0) =ᵐ[P]
        fun _ ↦ B₀ * affineMartingaleMultiplier a (T : ℝ) 0 +
          ∫ τ in (0 : ℝ)..(T : ℝ), b τ * affineMartingaleMultiplier a (T : ℝ) τ := by
      filter_upwards [hinit] with ω hω
      simp only [affineMartingaleTransformed_def, hω]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, probReal_univ, one_mul]
  rwa [hint_eq] at hsub

/-- Genuine two-dimensional Wiener-space counterexample demonstrating that replacing the
exponential multiplier `ξ_τ` by the cumulative contraction rate `ψ_τ` in the sublevel probability
bound fails: for two-dimensional Brownian motion `Y_t = W_t` (`0`-contracting with `c_t = 0`, so
`ψ_τ = 0`), `B(y, t) = ‖y‖²` is an affine martingale on `[0, 1]` with `a_t = 0 ≥ 0`, `b_t = 2 ≥ 0`,
and `B(Y_0, 0) = 0` almost surely, yet at `BBar = 1 > 0` the sublevel probability is `0` while
`1 - (0 * ξ_0 + ∫_0^1 b_τ ψ_τ dτ) / BBar = 1`. -/
theorem affineMartingale_literal_psi_counterexample :
    let P := multiWienerMeasure (Fin 2)
    let ℱ := multiWienerFiltration (Fin 2)
    let Y : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun t ω ↦ WithLp.toLp 2 ![multiWienerCoord 0 t ω, multiWienerCoord 1 t ω]
    let B : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun y _ ↦ ‖y‖ ^ 2
    let a : ℝ → ℝ := fun _ ↦ 0
    let b : ℝ → ℝ := fun _ ↦ 2
    let c : ℝ → ℝ := fun _ ↦ 0
    IsProbabilityMeasure P ∧
      IsAffineMartingale ℱ P 1 Y B a b ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a t ∧ 0 ≤ b t) ∧
      (∀ᵐ ω ∂P, B (Y 0 ω) 0 = 0) ∧
      ¬ (1 - (0 * affineMartingaleMultiplier a 1 0 +
            ∫ τ in (0 : ℝ)..1, b τ * cumulativeContractionRate c τ) / (1 : ℝ) ≤
          P.real {ω | ∀ t ≤ (1 : ℝ≥0),
            affineMartingaleTransformed B a b 1 (Y t ω) (t : ℝ) ≤ 1}) := by
  intro P ℱ Y B a b c
  obtain ⟨_, hsum_ito, _⟩ := exists_isFilteredMultiItoProcess_sum_sq
  have hB_indep : IsFilteredIndepPreBrownian ℱ (multiWienerCoord (κ := Fin 2)) P :=
    isFilteredIndepPreBrownian_multiWienerCoord
  have hprob : IsProbabilityMeasure P := hB_indep.isProbabilityMeasure
  have hB_eq (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
      B (Y t ω) (t : ℝ) = (multiWienerCoord 0 t ω) ^ 2 + (multiWienerCoord 1 t ω) ^ 2 := by
    simp only [B, Y, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have htrans_eq (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
      affineMartingaleTransformed B a b 1 y t = ‖y‖ ^ 2 + 2 * (1 - t) := by
    simp only [affineMartingaleTransformed_def, affineMartingaleMultiplier_def, B, a, b,
      intervalIntegral.integral_zero, Real.exp_zero, mul_one, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  have hW_pred (k : Fin 2) : IsStronglyPredictable ℱ (multiWienerCoord k) :=
    (adapted_multiWienerCoord k).stronglyAdapted.isStronglyPredictable_of_continuous
      (continuous_multiWienerCoord k)
  have hbi (k : Fin 2) :
      TauCeti.BrownianIntegrable ℱ P (fun t ω ↦ 2 * multiWienerCoord k t ω) :=
    ((isFilteredPreBrownianReal_multiWienerCoord k).brownianIntegrable_self
      (hW_pred k)).const_mul 2
  have ha_int (t : ℝ≥0) :
      Integrable (fun (_ : MultiWienerSpace (Fin 2)) ↦
        ∫ _ in Ioc 0 t, |(2 : ℝ)| ∂nnvolume) P :=
    integrable_const _
  have hB_int (t : ℝ≥0) : Integrable (fun ω ↦ B (Y t ω) (t : ℝ)) P := by
    simp_rw [hB_eq]
    exact hsum_ito.integrable_of_brownianIntegrable (integrable_const 0) hbi (ha_int t)
  have hset_sub {u v : ℝ≥0} (huv : u ≤ v) {A : Set (MultiWienerSpace (Fin 2))}
      (hA : MeasurableSet[ℱ u] A) :
      ∫ ω in A, B (Y v ω) (v : ℝ) ∂P - ∫ ω in A, B (Y u ω) (u : ℝ) ∂P =
        2 * P.real A * ((v : ℝ) - (u : ℝ)) := by
    have hdiff := hsum_ito.setIntegral_sub_eq_of_brownianIntegrable hbi huv (ha_int v) hA
    have hsub_eq : ∫ ω in A, B (Y v ω) (v : ℝ) ∂P - ∫ ω in A, B (Y u ω) (u : ℝ) ∂P =
        ∫ ω in A, ((multiWienerCoord 0 v ω ^ 2 + multiWienerCoord 1 v ω ^ 2) -
          (multiWienerCoord 0 u ω ^ 2 + multiWienerCoord 1 u ω ^ 2)) ∂P := by
      rw [← integral_sub (hB_int v).integrableOn (hB_int u).integrableOn]
      congr 1 with ω
      rw [hB_eq v ω, hB_eq u ω]
    rw [hsub_eq, hdiff]
    have hIoc : (∫ _ in Ioc u v, (2 : ℝ) ∂nnvolume) = 2 * ((v : ℝ) - (u : ℝ)) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
        ENNReal.coe_toReal, NNReal.coe_sub huv, mul_comm]
    simp_rw [hIoc, setIntegral_const, smul_eq_mul]
    ring
  have hAM : IsAffineMartingale ℱ P 1 Y B a b :=
    { nonneg := fun _ _ ω ↦ sq_nonneg ‖Y _ ω‖
      b_nonneg := fun _ _ ↦ by norm_num [b]
      a_cont := continuousOn_const
      b_cont := continuousOn_const
      adapted := fun t _ ↦ by simp_rw [hB_eq]; exact hsum_ito.stronglyAdapted_X t
      integrable := fun t _ ↦ hB_int t
      ae_continuous := hsum_ito.ae_continuous_X.mono fun ω hc ↦ by
        simp_rw [hB_eq]; exact hc.continuousOn
      setIntegral_continuousOn := by
        intro t₀ ht₀ A hA
        have heq : Set.EqOn (fun t : ℝ ↦ ∫ ω in A, B (Y t.toNNReal ω) t ∂P)
            (fun t : ℝ ↦ (∫ ω in A, B (Y t₀ ω) (t₀ : ℝ) ∂P) +
              2 * P.real A * (t - (t₀ : ℝ))) (Set.Icc (t₀ : ℝ) 1) := by
          intro t ht
          have ht₀_le : t₀ ≤ t.toNNReal :=
            NNReal.coe_le_coe.mp (by
              rw [Real.coe_toNNReal t (t₀.coe_nonneg.trans ht.1)]
              exact ht.1)
          have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t (t₀.coe_nonneg.trans ht.1)
          have hs := hset_sub ht₀_le hA
          rw [ht_coe] at hs
          linarith
        exact (continuousOn_const.add
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).congr heq
      rightDrift_le := by
        intro t _ A hA ε hε
        refine ⟨1, one_pos, fun h hh_pos _ _ ↦ ?_⟩
        have ht_le : t ≤ t + h.toNNReal := le_self_add
        have hcoe : ((t + h.toNNReal : ℝ≥0) : ℝ) = (t : ℝ) + h := by
          simp [NNReal.coe_add, Real.coe_toNNReal h hh_pos.le]
        have hs := hset_sub ht_le hA
        rw [hcoe] at hs
        have hrhs : ∫ ω in A, (a (t : ℝ) * B (Y t ω) (t : ℝ) + b (t : ℝ)) ∂P = 2 * P.real A := by
          simp only [a, b, zero_mul, zero_add, setIntegral_const, smul_eq_mul]
          ring
        rw [hrhs]
        have hdiv : (∫ ω in A, B (Y (t + h.toNNReal) ω) ((t : ℝ) + h) ∂P -
              ∫ ω in A, B (Y t ω) (t : ℝ) ∂P) / h = 2 * P.real A := by
          rw [hs]
          have hsub_eq : (t : ℝ) + h - (t : ℝ) = h := by ring
          rw [hsub_eq]
          field_simp [hh_pos.ne']
        linarith }
  have hinit : ∀ᵐ ω ∂P, B (Y 0 ω) 0 = 0 := by
    filter_upwards [hsum_ito.zero_ae_eq] with ω h0
    rw [hB_eq 0 ω]
    exact h0
  refine ⟨hprob, hAM, fun _ _ ↦ ⟨le_rfl, by norm_num [b]⟩, hinit, ?_⟩
  have hempty :
      {ω : MultiWienerSpace (Fin 2) |
        ∀ t ≤ (1 : ℝ≥0), affineMartingaleTransformed B a b 1 (Y t ω) (t : ℝ) ≤ 1} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
    refine ⟨0, zero_le, not_le.mpr ?_⟩
    rw [NNReal.coe_zero, htrans_eq]
    nlinarith [sq_nonneg ‖Y 0 ω‖]
  have hpsi0 (τ : ℝ) : cumulativeContractionRate c τ = 0 := by
    simp [cumulativeContractionRate_def, c]
  simp only [hempty, measureReal_empty, hpsi0, mul_zero, intervalIntegral.integral_zero,
    zero_mul, add_zero, zero_div, sub_zero]
  norm_num

end Papers.arxiv_2604_01403
