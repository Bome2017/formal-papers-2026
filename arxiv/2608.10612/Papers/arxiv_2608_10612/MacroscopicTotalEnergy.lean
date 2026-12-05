module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.MacroscopicEnergyBalance

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Macroscopic Total-Energy Balance `(2.18)`

Formalization of the macroscopic total-energy balance equation `(2.18)` of *Morrey's Derivation of
Hydrodynamics from Statistical Mechanics: A Modern Exposition* (`arXiv:2608.10612`, Section 2.2,
lines 716–762) under standard Lean axioms, combining `macroKineticEnergy_balance_eq` (`(2.11)`)
from `MacroscopicBalance.lean` and `macroPotentialEnergy_balance_eq` (`(2.17)`) from
`MacroscopicEnergyBalance.lean` with particle-exchange symmetrization using `u' = u`.

## Main declarations

* `Papers.«arxiv-2608.10612».macroTotalEnergy_balance_eq`: macroscopic total-energy balance
  `(2.18)` with repaired `u' = u` in `phi2 (x - ε • ξ₁) u ξ₁ v₁`.

## Source correspondence

* `main.tex` (`arXiv:2608.10612`, Section 2.2, lines 716–762):
  - `(2.18)` (lines 716–745): `macroTotalEnergy_balance_eq`.

## Formalization notes

* Equation `(2.18)` (line 729) writes `u'` referencing `(2.15)`, whereas symmetrizing
  `(u + ½ v₁) φ₂` requires `u' = u` (`phi2 (x - ε • ξ₁) u ξ₁ v₁`); see
  `errata_2_13_2_15_counterexample` in `MacroscopicEnergyBalance.lean`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Finset MeasureTheory Metric Real Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

section

local instance instSigmaFiniteSpace3MacT : SigmaFinite (volume : Measure Space3) := inferInstance

private def negPairMeasT : Space3 × Space3 ≃ᵐ Space3 × Space3 where
  toFun p := -p
  invFun p := -p
  left_inv := neg_neg
  right_inv := neg_neg
  measurable_toFun := measurable_neg
  measurable_invFun := measurable_neg

private lemma mp_negPairMeasT : MeasurePreserving negPairMeasT volume volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_neg (volume : Measure Space3)).prod
    (Measure.measurePreserving_neg (volume : Measure Space3))

private def tripleAddSndMeasT : Space3 × (Space3 × Space3) ≃ᵐ Space3 × (Space3 × Space3) where
  toFun p := (p.1 + p.2.2, p.2)
  invFun p := (p.1 - p.2.2, p.2)
  left_inv _ := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv _ := Prod.ext (sub_add_cancel _ _) rfl
  measurable_toFun := (measurable_fst.add measurable_snd.snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub measurable_snd.snd).prodMk measurable_snd

private lemma mp_tripleAddSndMeasT : MeasurePreserving tripleAddSndMeasT volume volume := by
  refine ⟨tripleAddSndMeasT.measurable, ?_⟩
  rw [Measure.volume_eq_prod]; refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply tripleAddSndMeasT.measurable hs,
    Measure.prod_apply_symm (tripleAddSndMeasT.measurable hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun ξv ↦ ?_
  have hpre : (fun x : Space3 ↦ (x, ξv)) ⁻¹' (tripleAddSndMeasT ⁻¹' s) =
      (fun x : Space3 ↦ x + ξv.2) ⁻¹' ((fun x : Space3 ↦ (x, ξv)) ⁻¹' s) := rfl
  rw [hpre, measure_preimage_add_right]

private def tripleNegMeasT : Space3 × (Space3 × Space3) ≃ᵐ Space3 × (Space3 × Space3) :=
  (MeasurableEquiv.refl Space3).prodCongr negPairMeasT

private lemma mp_tripleNegMeasT : MeasurePreserving tripleNegMeasT volume volume := by
  rw [Measure.volume_eq_prod]; exact (MeasurePreserving.id _).prod mp_negPairMeasT

private def tripleShearMeasT : Space3 × (Space3 × Space3) ≃ᵐ Space3 × (Space3 × Space3) :=
  tripleAddSndMeasT.trans tripleNegMeasT

private lemma mp_tripleShearMeasT : MeasurePreserving tripleShearMeasT volume volume :=
  mp_tripleNegMeasT.comp mp_tripleAddSndMeasT

private lemma hasDerivAt_integral_mul_T {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {w : Y → ℝ} {g : ℝ → Y → ℝ} {t₀ rt : ℝ} (hrt : 0 < rt)
    (hMeas : ∀ τ ∈ ball t₀ rt, AEStronglyMeasurable (fun y ↦ w y * g τ y) μ)
    (hInt : Integrable (fun y ↦ w y * g t₀ y) μ)
    (hMeas_d : AEStronglyMeasurable (fun y ↦ w y * deriv (fun τ ↦ g τ y) t₀) μ)
    (hdiff : ∀ᵐ y ∂μ, ∀ τ ∈ ball t₀ rt, DifferentiableAt ℝ (fun τ' ↦ g τ' y) τ)
    {bound : Y → ℝ} (hb_int : Integrable bound μ)
    (hb : ∀ᵐ y ∂μ, ∀ τ ∈ ball t₀ rt, ‖w y * deriv (fun τ' ↦ g τ' y) τ‖ ≤ bound y) :
    HasDerivAt (fun τ ↦ ∫ y, w y * g τ y ∂μ) (∫ y, w y * deriv (fun τ ↦ g τ y) t₀ ∂μ) t₀ :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t₀ hrt)
    (Eventually.mono (ball_mem_nhds t₀ hrt) hMeas) hInt hMeas_d hb hb_int
    (hdiff.mono fun y hy τ hτ ↦ (hy τ hτ).hasDerivAt.const_mul (w y))).2

private lemma hasFDerivAt_integral_mul_T {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Y] {μ : Measure Y} {w : Y → ℝ} {g : E → Y → ℝ} {p₀ : E} {rp : ℝ}
    (hrp : 0 < rp) (hMeas : ∀ p ∈ ball p₀ rp, AEStronglyMeasurable (fun y ↦ w y * g p y) μ)
    (hInt : Integrable (fun y ↦ w y * g p₀ y) μ)
    (hMeas_d : AEStronglyMeasurable (fun y ↦ (w y) • fderiv ℝ (fun p ↦ g p y) p₀) μ)
    (hdiff : ∀ᵐ y ∂μ, ∀ p ∈ ball p₀ rp, DifferentiableAt ℝ (fun p' ↦ g p' y) p)
    {bound : Y → ℝ} (hb_int : Integrable bound μ)
    (hb : ∀ᵐ y ∂μ, ∀ p ∈ ball p₀ rp, ‖(w y) • fderiv ℝ (fun p' ↦ g p' y) p‖ ≤ bound y) :
    HasFDerivAt (fun p ↦ ∫ y, w y * g p y ∂μ)
      (∫ y, (w y) • fderiv ℝ (fun p ↦ g p y) p₀ ∂μ) p₀ := by
  have hs := ball_mem_nhds p₀ hrp
  have hMeas_d' : AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun p ↦ w y * g p y) p₀) μ :=
    hMeas_d.congr (hdiff.mono fun y hy ↦ (((hy p₀ (mem_ball_self hrp)).hasFDerivAt.const_mul
      _).fderiv.trans (by ext u; simp [smul_eq_mul])).symm)
  have hb' : ∀ᵐ y ∂μ, ∀ p ∈ ball p₀ rp, ‖fderiv ℝ (fun p' ↦ w y * g p' y) p‖ ≤ bound y := by
    filter_upwards [hdiff, hb] with y hy hbd p hp
    have hfe : fderiv ℝ (fun p' ↦ w y * g p' y) p = (w y) • fderiv ℝ (fun p' ↦ g p' y) p :=
      ((hy p hp).hasFDerivAt.const_mul _).fderiv.trans (by ext u; simp [smul_eq_mul])
    rw [hfe]; exact hbd p hp
  have hd0 := hasFDerivAt_integral_of_dominated_of_fderiv_le hs (Eventually.mono hs hMeas)
    hInt hMeas_d' hb' hb_int (hdiff.mono fun y hy p hp ↦ ((hy p hp).const_mul _).hasFDerivAt)
  have hcongr : ∫ y, fderiv ℝ (fun p ↦ w y * g p y) p₀ ∂μ =
      ∫ y, (w y) • fderiv ℝ (fun p ↦ g p y) p₀ ∂μ := integral_congr_ae (hdiff.mono fun y hy ↦
    ((hy p₀ (mem_ball_self hrp)).hasFDerivAt.const_mul _).fderiv.trans
      (by ext u; simp [smul_eq_mul]))
  rwa [hcongr] at hd0

/-- Macroscopic total-energy balance `(2.18)` with repaired symmetrized velocity `u' = u` in
`phi2 (x - ε • ξ₁) u ξ₁ v₁`. -/
theorem macroTotalEnergy_balance_eq {N : ℕ} (hl : 2 < N) {I : Set ℝ} {D K ε mN : ℝ}
    {Φ Φ' : ℝ → ℝ} (hmN : mN = D * ε ^ 3) (hD : D ≠ 0) (hε : 0 < ε)
    (hΦ : ∀ r > 0, HasDerivAt Φ (Φ' r) r)
    {pi : ℝ → Phase3 N → ℝ} (hpi : IsLiouvilleEquationSolution I K ε Φ' pi)
    {t r : ℝ} (hr : 0 < r) (hI : ball t r ⊆ I) (hsym : IsSymmetricParticles (pi t)) (x : Space3)
    (hInt_pi1 : ∀ u, Integrable (fun rest : Phase3 (N - 1) ↦
      pi t (joinPhase (Nat.le_of_lt (lt_trans Nat.one_lt_two hl))
        (localToEulerian ε x u Fin.elim0 Fin.elim0) rest)) volume)
    (hMeas_d1 : ∀ u, AEStronglyMeasurable (fun rest : Phase3 (N - 1) ↦ fderiv ℝ (fun tp : ℝ ×
      Phase3 1 ↦ pi tp.1 (joinPhase (Nat.le_of_lt (lt_trans Nat.one_lt_two hl)) tp.2 rest))
      (t, localToEulerian ε x u Fin.elim0 Fin.elim0)) volume)
    (bound1 : Space3 → Phase3 (N - 1) → ℝ) (hb_int1 : ∀ u, Integrable (bound1 u) volume)
    (hb1 : ∀ u, ∀ᵐ rest ∂volume,
      ∀ tp ∈ ball (t, localToEulerian ε x u Fin.elim0 Fin.elim0) r,
      ‖fderiv ℝ (fun tp' : ℝ × Phase3 1 ↦
        pi tp'.1 (joinPhase (Nat.le_of_lt (lt_trans Nat.one_lt_two hl)) tp'.2 rest)) tp‖ ≤
        bound1 u rest)
    (hInt_tail_x1 : ∀ u, ∀ k : Fin (N - 1), Integrable (fun rest : Phase3 (N - 1) ↦ fderiv ℝ
      (fun r' ↦ pi t (joinPhase (Nat.le_of_lt (lt_trans Nat.one_lt_two hl))
        (localToEulerian ε x u Fin.elim0 Fin.elim0) (r', rest.2))) rest.1
        (Pi.single k (rest.2 k))) volume)
    (hInt_tail_u1 : ∀ u, ∀ k : Fin (N - 1), Integrable (fun rest : Phase3 (N - 1) ↦ fderiv ℝ
      (fun w ↦ pi t (joinPhase (Nat.le_of_lt (lt_trans Nat.one_lt_two hl))
        (localToEulerian ε x u Fin.elim0 Fin.elim0) (rest.1, w))) rest.2 (Pi.single k (pairForce
          K ε Φ' (joinPhase (Nat.le_of_lt (lt_trans Nat.one_lt_two hl))
            (localToEulerian ε x u Fin.elim0 Fin.elim0) rest).1 ⟨1 + k.1, by omega⟩))) volume)
    (hInt_cross1 : ∀ u, ∀ α : Fin 3, Integrable (fun rest : Phase3 (N - 1) ↦ (K / ε) *
      (Φ' (‖x - rest.1 ⟨0, by omega⟩‖ / ε) / ‖x - rest.1 ⟨0, by omega⟩‖) *
      (rest.1 ⟨0, by omega⟩ α - x α) * fderiv ℝ (fun vel ↦ pi t
        (joinPhase (Nat.le_of_lt (lt_trans Nat.one_lt_two hl))
          ((localToEulerian ε x u Fin.elim0 Fin.elim0).1, vel) rest))
      (localToEulerian ε x u Fin.elim0 Fin.elim0).2 (Pi.single 0 (EuclideanSpace.single α 1)))
      volume)
    (ru : Space3 → ℝ) (hru : ∀ u, 0 < ru u)
    (hdiff_succ1 : ∀ u, ∀ u' ∈ ball u (ru u), ∀ ηw : Space3 × Space3,
      DifferentiableAt ℝ (piMarginal (lt_trans Nat.one_lt_two hl) (pi t))
        (localToEulerian ε x u' ![ηw.1] ![ηw.2]))
    (hMeas_f1 : ∀ u' : Space3, ∀ α : Fin 3, AEStronglyMeasurable (fun ξv : Space3 × Space3 ↦
      Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) *
        phi2 (lt_trans Nat.one_lt_two hl) mN ε (pi t) x u' ξv.1 ξv.2) volume)
    (hInt_succ_w1 : ∀ u, ∀ α : Fin 3, Integrable (fun ξv : Space3 × Space3 ↦
      Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) *
        phi2 (lt_trans Nat.one_lt_two hl) mN ε (pi t) x u ξv.1 ξv.2) volume)
    (hInt_succ_dw1 : ∀ u, ∀ α : Fin 3, Integrable (fun ξv : Space3 × Space3 ↦
      Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) *
        fderiv ℝ (fun w' ↦ phi2 (lt_trans Nat.one_lt_two hl) mN ε (pi t) x u ξv.1 w') ξv.2
          (EuclideanSpace.single α 1)) volume)
    (hMeas_df1 : ∀ u, ∀ α : Fin 3, AEStronglyMeasurable (fun ξv : Space3 × Space3 ↦
      (Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖)) •
        fderiv ℝ (fun u' ↦ phi2 (lt_trans Nat.one_lt_two hl) mN ε (pi t) x u' ξv.1 ξv.2) u)
      volume)
    (bound_f1 : Space3 → Space3 × Space3 → ℝ) (hb_f_int1 : ∀ u, Integrable (bound_f1 u) volume)
    (hb_f1 : ∀ u, ∀ α : Fin 3, ∀ᵐ ξv : Space3 × Space3 ∂volume, ∀ u' ∈ ball u (ru u),
      ‖(Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖)) •
        fderiv ℝ (fun u'' ↦ phi2 (lt_trans Nat.one_lt_two hl) mN ε (pi t) x u'' ξv.1 ξv.2) u'‖ ≤
        bound_f1 u ξv)
    {rt rx : ℝ} (hrt : 0 < rt) (hrx : 0 < rx)
    (hMeas_phi1_t : ∀ τ ∈ ball t rt,
      AEStronglyMeasurable (fun u : Space3 ↦
        phi1 (Nat.le_of_lt (lt_trans Nat.one_lt_two hl)) mN ε (pi τ) x u) volume)
    (hInt_u2_phi1_t : Integrable (fun u : Space3 ↦
      ‖u‖ ^ 2 * phi1 (Nat.le_of_lt (lt_trans Nat.one_lt_two hl)) mN ε (pi t) x u) volume)
    (hMeas_dphi1_t : AEStronglyMeasurable
      (fun u : Space3 ↦
        deriv (fun τ ↦ phi1 (Nat.le_of_lt (lt_trans Nat.one_lt_two hl)) mN ε (pi τ) x u) t) volume)
    (hdiff_phi1_t : ∀ᵐ u : Space3 ∂volume, ∀ τ ∈ ball t rt,
      DifferentiableAt ℝ
        (fun τ' ↦ phi1 (Nat.le_of_lt (lt_trans Nat.one_lt_two hl)) mN ε (pi τ') x u) τ)
    {bound_t1 : Space3 → ℝ} (hb_t_int1 : Integrable bound_t1 volume)
    (hb_t1 : ∀ᵐ u : Space3 ∂volume, ∀ τ ∈ ball t rt,
      ‖‖u‖ ^ 2 * deriv (fun τ' ↦
        phi1 (Nat.le_of_lt (lt_trans Nat.one_lt_two hl)) mN ε (pi τ') x u) τ‖ ≤ bound_t1 u)
    (hMeas_phi1_x : ∀ x' ∈ ball x rx,
      AEStronglyMeasurable (fun u : Space3 ↦
        phi1 (Nat.le_of_lt (lt_trans Nat.one_lt_two hl)) mN ε (pi t) x' u) volume)
    (hInt_u2_phi1_x_ball : ∀ x' ∈ ball x rx,
      Integrable (fun u : Space3 ↦
        ‖u‖ ^ 2 * phi1 (Nat.le_of_lt (lt_trans Nat.one_lt_two hl)) mN ε (pi t) x' u) volume)
    (hInt_uu2_phi1_x_ball : ∀ x' ∈ ball x rx, ∀ α : Fin 3,
      Integrable (fun u : Space3 ↦
        u α * ‖u‖ ^ 2 * phi1 (Nat.le_of_lt (lt_trans Nat.one_lt_two hl)) mN ε (pi t) x' u) volume)
    (hMeas_dphi1_x : AEStronglyMeasurable
      (fun u : Space3 ↦
        fderiv ℝ (fun x' ↦ phi1 (Nat.le_of_lt (lt_trans Nat.one_lt_two hl)) mN ε (pi t) x' u) x)
      volume)
    (hdiff_phi1_x : ∀ᵐ u : Space3 ∂volume, ∀ x' ∈ ball x rx,
      DifferentiableAt ℝ
        (fun x'' ↦ phi1 (Nat.le_of_lt (lt_trans Nat.one_lt_two hl)) mN ε (pi t) x'' u) x')
    {bound_x1 : Space3 → ℝ} (hb_x_int1 : Integrable bound_x1 volume)
    (hb_x1 : ∀ᵐ u : Space3 ∂volume, ∀ x' ∈ ball x rx,
      ‖u‖ ^ 3 * ‖fderiv ℝ (fun x'' ↦
        phi1 (Nat.le_of_lt (lt_trans Nat.one_lt_two hl)) mN ε (pi t) x'' u) x'‖ ≤ bound_x1 u)
    (hInt_u_f1 : ∀ α : Fin 3, Integrable (fun u : Space3 ↦
      u α * forceDensity1 (lt_trans Nat.one_lt_two hl) K D mN ε Φ' (pi t) x u α) volume)
    (hInt_u2_f1 : ∀ α : Fin 3, Integrable (fun u : Space3 ↦
      ‖u‖ ^ 2 * forceDensity1 (lt_trans Nat.one_lt_two hl) K D mN ε Φ' (pi t) x u α) volume)
    (hInt_u2_df1 : ∀ α : Fin 3, Integrable (fun u : Space3 ↦ ‖u‖ ^ 2 * fderiv ℝ (fun u' ↦
      forceDensity1 (lt_trans Nat.one_lt_two hl) K D mN ε Φ' (pi t) x u' α) u
        (EuclideanSpace.single α 1)) volume)
    (hInt_work_k_α : ∀ α : Fin 3, Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) * uξv.1 α *
        phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 uξv.2.1 uξv.2.2) volume)
    (hInt_pi2 : ∀ u ξ₁ v₁, Integrable (fun rest : Phase3 (N - 2) ↦
      pi t (joinPhase (le_of_lt hl) (localToEulerian ε x u ![ξ₁] ![v₁]) rest)) volume)
    (hMeas_d2 : ∀ u ξ₁ v₁, AEStronglyMeasurable (fun rest : Phase3 (N - 2) ↦
      fderiv ℝ (fun tp : ℝ × Phase3 2 ↦
        pi tp.1 (joinPhase (le_of_lt hl) tp.2 rest))
        (t, localToEulerian ε x u ![ξ₁] ![v₁])) volume)
    (bound2 : Space3 → Space3 → Space3 → Phase3 (N - 2) → ℝ)
    (hb_int2 : ∀ u ξ₁ v₁, Integrable (bound2 u ξ₁ v₁) volume)
    (hb2 : ∀ u ξ₁ v₁, ∀ᵐ rest ∂volume, ∀ tp ∈ ball (t, localToEulerian ε x u ![ξ₁] ![v₁]) r,
      ‖fderiv ℝ (fun tp' : ℝ × Phase3 2 ↦
        pi tp'.1 (joinPhase (le_of_lt hl) tp'.2 rest)) tp‖ ≤ bound2 u ξ₁ v₁ rest)
    (hInt_tail_x2 : ∀ u ξ₁ v₁, ∀ k : Fin (N - 2), Integrable (fun rest : Phase3 (N - 2) ↦
      fderiv ℝ (fun r' ↦ pi t (joinPhase (le_of_lt hl)
        (localToEulerian ε x u ![ξ₁] ![v₁]) (r', rest.2))) rest.1 (Pi.single k (rest.2 k)))
      volume)
    (hInt_tail_u2 : ∀ u ξ₁ v₁, ∀ k : Fin (N - 2), Integrable (fun rest : Phase3 (N - 2) ↦
      fderiv ℝ (fun w ↦ pi t (joinPhase (le_of_lt hl)
        (localToEulerian ε x u ![ξ₁] ![v₁]) (rest.1, w)))
        rest.2 (Pi.single k (pairForce K ε Φ'
          (joinPhase (le_of_lt hl) (localToEulerian ε x u ![ξ₁] ![v₁]) rest).1
          ⟨2 + k.1, by omega⟩))) volume)
    (hInt_cross2 : ∀ u ξ₁ v₁, ∀ (j : Fin 2) (α : Fin 3), Integrable (fun rest : Phase3 (N - 2) ↦
      (K / ε) * (Φ' (‖(localToEulerian ε x u ![ξ₁] ![v₁]).1 j - rest.1 ⟨0, by omega⟩‖ / ε) /
          ‖(localToEulerian ε x u ![ξ₁] ![v₁]).1 j - rest.1 ⟨0, by omega⟩‖) *
        (rest.1 ⟨0, by omega⟩ α - (localToEulerian ε x u ![ξ₁] ![v₁]).1 j α) *
        fderiv ℝ (fun vel ↦ pi t (joinPhase (le_of_lt hl)
          ((localToEulerian ε x u ![ξ₁] ![v₁]).1, vel) rest))
          (localToEulerian ε x u ![ξ₁] ![v₁]).2 (Pi.single j (EuclideanSpace.single α (1 : ℝ))))
      volume)
    (hdiff_succ2 : ∀ u ξ₁ v₁, ∀ ηw : Space3 × Space3, DifferentiableAt ℝ (piMarginal hl (pi t))
      (localToEulerian ε x u (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![v₁] ηw.2)))
    (hInt_succ_w2 : ∀ u ξ₁ v₁, ∀ α : Fin 3, Integrable (fun ηw : Space3 × Space3 ↦
      Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
        phiMarginal hl mN ε (pi t) x u (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![v₁] ηw.2)) volume)
    (hInt_succ_dw2 : ∀ u ξ₁ v₁, ∀ α : Fin 3, Integrable (fun ηw : Space3 × Space3 ↦
      Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
        fderiv ℝ (fun w' ↦ phiMarginal hl mN ε (pi t) x u (Fin.snoc ![ξ₁] ηw.1)
          (Fin.snoc ![v₁] w')) ηw.2 (EuclideanSpace.single α (1 : ℝ))) volume)
    (hInt_rhs2 : ∀ u ξ₁ v₁, Integrable (fun ηw : Space3 × Space3 ↦
      ∑ α : Fin 3, (Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
          fderiv ℝ (fun u' ↦ phiMarginal hl mN ε (pi t) x u'
            (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![v₁] ηw.2)) u (EuclideanSpace.single α (1 : ℝ)) +
        (Φ' ‖ηw.1 - ξ₁‖ * ((ηw.1 α - ξ₁ α) / ‖ηw.1 - ξ₁‖) -
            Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖)) *
          fderiv ℝ (fun w' ↦ phiMarginal hl mN ε (pi t) x u
            (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![w'] ηw.2)) v₁ (EuclideanSpace.single α (1 : ℝ))))
      volume)
    (hdiff_xi2 : ∀ u ξ₁ v₁, DifferentiableAt ℝ
      (fun ξ' : Fin 1 → Space3 ↦ phiMarginal (le_of_lt hl) mN ε (pi t) x u ξ' ![v₁]) ![ξ₁])
    (hdiff_v2 : ∀ u ξ₁ v₁, DifferentiableAt ℝ
      (fun v' : Fin 1 → Space3 ↦ phiMarginal (le_of_lt hl) mN ε (pi t) x u ![ξ₁] v') ![v₁])
    (hdiff_v32 : ∀ u ξ₁ v₁, ∀ ηw : Space3 × Space3, DifferentiableAt ℝ (fun v' : Fin 1 → Space3 ↦
      phiMarginal hl mN ε (pi t) x u (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc v' ηw.2)) ![v₁])
    (hInt_pot_t : ∀ τ ∈ ball t rt, Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      Φ ‖uξv.2.1‖ * phi2 (le_of_lt hl) mN ε (pi τ) x uξv.1 uξv.2.1 uξv.2.2) volume)
    (hMeas_dphi2_t : AEStronglyMeasurable (fun uξv : Space3 × (Space3 × Space3) ↦
      Φ ‖uξv.2.1‖ * deriv (fun τ ↦ phi2 (le_of_lt hl) mN ε (pi τ) x uξv.1 uξv.2.1 uξv.2.2) t)
      volume)
    (hdiff_phi2_t : ∀ᵐ uξv : Space3 × (Space3 × Space3) ∂volume, ∀ τ ∈ ball t rt,
      DifferentiableAt ℝ (fun τ' ↦ phi2 (le_of_lt hl) mN ε (pi τ') x uξv.1 uξv.2.1 uξv.2.2) τ)
    {bound_pot_t : Space3 × (Space3 × Space3) → ℝ} (hb_pot_t_int : Integrable bound_pot_t volume)
    (hb_pot_t : ∀ᵐ uξv : Space3 × (Space3 × Space3) ∂volume, ∀ τ ∈ ball t rt,
      ‖Φ ‖uξv.2.1‖ * deriv (fun τ' ↦ phi2 (le_of_lt hl) mN ε (pi τ') x uξv.1 uξv.2.1 uξv.2.2) τ‖
        ≤ bound_pot_t uξv)
    (hInt_pot_x0 : ∀ x' ∈ ball x rx, Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      Φ ‖uξv.2.1‖ * phi2 (le_of_lt hl) mN ε (pi t) x' uξv.1 uξv.2.1 uξv.2.2) volume)
    (hInt_pot_x : ∀ x' ∈ ball x rx, ∀ α : Fin 3, Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      uξv.1 α * Φ ‖uξv.2.1‖ * phi2 (le_of_lt hl) mN ε (pi t) x' uξv.1 uξv.2.1 uξv.2.2) volume)
    (hMeas_dphi2_x : ∀ α : Fin 3, AEStronglyMeasurable (fun uξv : Space3 × (Space3 × Space3) ↦
      (uξv.1 α * Φ ‖uξv.2.1‖) •
        fderiv ℝ (fun x' ↦ phi2 (le_of_lt hl) mN ε (pi t) x' uξv.1 uξv.2.1 uξv.2.2) x) volume)
    (hdiff_phi2_x : ∀ᵐ uξv : Space3 × (Space3 × Space3) ∂volume, ∀ x' ∈ ball x rx,
      DifferentiableAt ℝ (fun x'' ↦ phi2 (le_of_lt hl) mN ε (pi t) x'' uξv.1 uξv.2.1 uξv.2.2) x')
    {bound_pot_x : Space3 × (Space3 × Space3) → ℝ} (hb_pot_x_int : Integrable bound_pot_x volume)
    (hb_pot_x : ∀ α : Fin 3, ∀ᵐ uξv : Space3 × (Space3 × Space3) ∂volume, ∀ x' ∈ ball x rx,
      ‖(uξv.1 α * Φ ‖uξv.2.1‖) •
        fderiv ℝ (fun x'' ↦ phi2 (le_of_lt hl) mN ε (pi t) x'' uξv.1 uξv.2.1 uξv.2.2) x'‖
        ≤ bound_pot_x uξv)
    (hInt_pot_du : ∀ α : Fin 3, Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      Φ ‖uξv.2.1‖ * (K * Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) *
        fderiv ℝ (fun u' ↦ phi2 (le_of_lt hl) mN ε (pi t) x u' uξv.2.1 uξv.2.2) uξv.1
          (EuclideanSpace.single α (1 : ℝ)))) volume)
    (hdiff_u_phi2 : ∀ u ξ₁ v₁, DifferentiableAt ℝ (fun u' ↦
      phi2 (le_of_lt hl) mN ε (pi t) x u' ξ₁ v₁) u)
    (hInt_u_phi2 : ∀ ξ₁ v₁, Integrable (fun u ↦
      phi2 (le_of_lt hl) mN ε (pi t) x u ξ₁ v₁) volume)
    (hInt_u_dphi2 : ∀ ξ₁ v₁ (α : Fin 3), Integrable (fun u ↦
      fderiv ℝ (fun u' ↦ phi2 (le_of_lt hl) mN ε (pi t) x u' ξ₁ v₁) u
        (EuclideanSpace.single α (1 : ℝ))) volume)
    (hInt_pot_dξ : ∀ α : Fin 3, Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      Φ ‖uξv.2.1‖ * (uξv.2.2 α *
        fderiv ℝ (fun ξ' ↦ phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 ξ' uξv.2.2) uξv.2.1
          (EuclideanSpace.single α (1 : ℝ)))) volume)
    (hdiff_xi_phi2 : ∀ u ξ₁ v₁, DifferentiableAt ℝ (fun ξ' ↦
      phi2 (le_of_lt hl) mN ε (pi t) x u ξ' v₁) ξ₁)
    (hPhi_phi2_diff : ∀ u v₁ ξ₁, DifferentiableAt ℝ (fun η ↦
      Φ ‖η‖ * phi2 (le_of_lt hl) mN ε (pi t) x u η v₁) ξ₁)
    (hInt_ξ_Phi_phi2 : ∀ u v₁, Integrable (fun ξ₁ ↦
      Φ ‖ξ₁‖ * phi2 (le_of_lt hl) mN ε (pi t) x u ξ₁ v₁) volume)
    (hInt_ξ_Phi_dphi2 : ∀ u v₁ (α : Fin 3), Integrable (fun ξ₁ ↦
      Φ ‖ξ₁‖ * fderiv ℝ (fun ξ' ↦ phi2 (le_of_lt hl) mN ε (pi t) x u ξ' v₁) ξ₁
        (EuclideanSpace.single α (1 : ℝ))) volume)
    (hInt_ξ_Phi'_phi2 : ∀ u v₁ (α : Fin 3), Integrable (fun ξ₁ ↦
      Φ' ‖ξ₁‖ * (ξ₁ α / ‖ξ₁‖) * phi2 (le_of_lt hl) mN ε (pi t) x u ξ₁ v₁) volume)
    (hInt_vir_v1 : ∀ α : Fin 3, Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) * uξv.2.2 α *
        phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 uξv.2.1 uξv.2.2) volume)
    (hInt_pot_dv : ∀ α : Fin 3, Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      Φ ‖uξv.2.1‖ * (2 * K * Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) *
        fderiv ℝ (fun v' ↦ phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 uξv.2.1 v') uξv.2.2
          (EuclideanSpace.single α (1 : ℝ)))) volume)
    (hdiff_v_phi2 : ∀ u ξ₁ v₁, DifferentiableAt ℝ (fun v' ↦
      phi2 (le_of_lt hl) mN ε (pi t) x u ξ₁ v') v₁)
    (hInt_v_phi2 : ∀ u ξ₁, Integrable (fun v₁ ↦
      phi2 (le_of_lt hl) mN ε (pi t) x u ξ₁ v₁) volume)
    (hInt_v_dphi2 : ∀ u ξ₁ (α : Fin 3), Integrable (fun v₁ ↦
      fderiv ℝ (fun v' ↦ phi2 (le_of_lt hl) mN ε (pi t) x u ξ₁ v') v₁
        (EuclideanSpace.single α (1 : ℝ))) volume)
    (hInt_phi3_rhsA : ∀ α : Fin 3, Integrable (fun p : (Space3 × (Space3 × Space3)) ×
        (Space3 × Space3) ↦
      Φ ‖p.1.2.1‖ * (Φ' ‖p.2.1‖ * (p.2.1 α / ‖p.2.1‖) *
        fderiv ℝ (fun u' ↦ phiMarginal hl mN ε (pi t) x u'
          (Fin.snoc ![p.1.2.1] p.2.1) (Fin.snoc ![p.1.2.2] p.2.2)) p.1.1
          (EuclideanSpace.single α (1 : ℝ)))) volume)
    (hInt_phi3_rhsB : ∀ α : Fin 3, Integrable (fun p : (Space3 × (Space3 × Space3)) ×
        (Space3 × Space3) ↦
      Φ ‖p.1.2.1‖ * ((Φ' ‖p.2.1 - p.1.2.1‖ * ((p.2.1 α - p.1.2.1 α) / ‖p.2.1 - p.1.2.1‖) -
          Φ' ‖p.2.1‖ * (p.2.1 α / ‖p.2.1‖)) *
        fderiv ℝ (fun w' ↦ phiMarginal hl mN ε (pi t) x p.1.1
          (Fin.snoc ![p.1.2.1] p.2.1) (Fin.snoc ![w'] p.2.2)) p.1.2.2
          (EuclideanSpace.single α (1 : ℝ)))) volume)
    (hdiff_u_phi3 : ∀ u ξ₁ v₁ (ηw : Space3 × Space3), DifferentiableAt ℝ (fun u' ↦
      phiMarginal hl mN ε (pi t) x u' (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![v₁] ηw.2)) u)
    (hInt_u_phi3 : ∀ ξ₁ v₁ (ηw : Space3 × Space3), Integrable (fun u ↦
      phiMarginal hl mN ε (pi t) x u (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![v₁] ηw.2)) volume)
    (hInt_u_dphi3 : ∀ ξ₁ v₁ (ηw : Space3 × Space3) (α : Fin 3), Integrable (fun u ↦
      fderiv ℝ (fun u' ↦
        phiMarginal hl mN ε (pi t) x u' (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![v₁] ηw.2)) u
        (EuclideanSpace.single α (1 : ℝ))) volume)
    (hdiff_v_phi3 : ∀ u ξ₁ v₁ (ηw : Space3 × Space3), DifferentiableAt ℝ (fun w' ↦
      phiMarginal hl mN ε (pi t) x u (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![w'] ηw.2)) v₁)
    (hInt_v_phi3 : ∀ u ξ₁ (ηw : Space3 × Space3), Integrable (fun v₁ ↦
      phiMarginal hl mN ε (pi t) x u (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![v₁] ηw.2)) volume)
    (hInt_v_dphi3 : ∀ u ξ₁ (ηw : Space3 × Space3) (α : Fin 3), Integrable (fun v₁ ↦
      fderiv ℝ (fun w' ↦
        phiMarginal hl mN ε (pi t) x u (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![w'] ηw.2)) v₁
        (EuclideanSpace.single α (1 : ℝ))) volume) :
    deriv (fun τ ↦ macroTotalEnergy (Nat.le_of_lt (lt_trans Nat.one_lt_two hl))
        (le_of_lt hl) K D mN ε Φ (pi τ) x) t +
        ∑ α : Fin 3, fderiv ℝ (fun x' ↦
          macroMeanVel (Nat.le_of_lt (lt_trans Nat.one_lt_two hl)) mN ε (pi t) x' α *
            macroTotalEnergy (Nat.le_of_lt (lt_trans Nat.one_lt_two hl)) (le_of_lt hl) K D mN ε Φ
              (pi t) x' +
          energyFlux (Nat.le_of_lt (lt_trans Nat.one_lt_two hl)) (le_of_lt hl) K D mN ε Φ
            (pi t) x' α) x (EuclideanSpace.single α (1 : ℝ)) =
      (K / (2 * D)) * ∫ u : Space3, ∫ ξv : Space3 × Space3, ∑ α : Fin 3,
        Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * (u α + (1 / 2 : ℝ) * ξv.2 α) *
          ((phi2 (le_of_lt hl) mN ε (pi t) x u ξv.1 ξv.2 -
            phi2 (le_of_lt hl) mN ε (pi t) (x - ε • ξv.1) u ξv.1 ξv.2) / ε) := by
  have hl1 : 1 < N := lt_trans Nat.one_lt_two hl
  have hkin := macroKineticEnergy_balance_eq hl1 hmN hD hε hpi hr hI hsym x hInt_pi1 hMeas_d1
    bound1 hb_int1 hb1 hInt_tail_x1 hInt_tail_u1 hInt_cross1 ru hru hdiff_succ1 hMeas_f1
    hInt_succ_w1 hInt_succ_dw1 hMeas_df1 bound_f1 hb_f_int1 hb_f1 hrt hrx hMeas_phi1_t
    hInt_u2_phi1_t hMeas_dphi1_t hdiff_phi1_t hb_t_int1 hb_t1 hMeas_phi1_x
    (hInt_uu2_phi1_x_ball x (mem_ball_self hrx)) hMeas_dphi1_x hdiff_phi1_x hb_x_int1 hb_x1
    hInt_u_f1 hInt_u2_f1 hInt_u2_df1 hInt_work_k_α
  have hpot := macroPotentialEnergy_balance_eq hl hmN hD hε hΦ hpi hr hI hsym x
    hInt_pi2 hMeas_d2 bound2 hb_int2 hb2 hInt_tail_x2 hInt_tail_u2 hInt_cross2 hdiff_succ2
    hInt_succ_w2 hInt_succ_dw2 hInt_rhs2 hdiff_xi2 hdiff_v2 hdiff_v32 hrt hrx hInt_pot_t
    hMeas_dphi2_t hdiff_phi2_t hb_pot_t_int hb_pot_t hInt_pot_x hMeas_dphi2_x hdiff_phi2_x
    hb_pot_x_int hb_pot_x hInt_pot_du hdiff_u_phi2 hInt_u_phi2 hInt_u_dphi2 hInt_pot_dξ
    hdiff_xi_phi2 hPhi_phi2_diff hInt_ξ_Phi_phi2 hInt_ξ_Phi_dphi2 hInt_ξ_Phi'_phi2 hInt_vir_v1
    hInt_pot_dv hdiff_v_phi2 hInt_v_phi2 hInt_v_dphi2 hInt_phi3_rhsA hInt_phi3_rhsB hdiff_u_phi3
    hInt_u_phi3 hInt_u_dphi3 hdiff_v_phi3 hInt_v_phi3 hInt_v_dphi3
  have hdt_p : DifferentiableAt ℝ
      (fun τ ↦ macroPotentialEnergy (le_of_lt hl) K D mN ε Φ (pi τ) x) t :=
    (hasDerivAt_macroPotentialEnergy (le_of_lt hl) Φ hrt hInt_pot_t hMeas_dphi2_t
      hdiff_phi2_t hb_pot_t_int hb_pot_t).differentiableAt
  have hdx_p (α : Fin 3) : DifferentiableAt ℝ (fun x' ↦ (K / (2 * D)) * ∫ u : Space3,
      ∫ ξv : Space3 × Space3, u α * Φ ‖ξv.1‖ *
        phi2 (le_of_lt hl) mN ε (pi t) x' u ξv.1 ξv.2) x :=
    (hasFDerivAt_macroPotentialEnergyFlux (le_of_lt hl) Φ (pi t) α hrx
      (fun x' hx' ↦ hInt_pot_x x' hx' α) (hMeas_dphi2_x α) hdiff_phi2_x hb_pot_x_int
      (hb_pot_x α)).differentiableAt
  have hdt_k0 := hasDerivAt_integral_mul_T (μ := (volume : Measure Space3))
    (w := fun u ↦ ‖u‖ ^ 2)
    (g := fun τ u ↦ phi1 (Nat.le_of_lt hl1) mN ε (pi τ) x u) hrt
    (fun τ hτ ↦ (continuous_norm.pow 2).aestronglyMeasurable.mul (hMeas_phi1_t τ hτ))
    hInt_u2_phi1_t ((continuous_norm.pow 2).aestronglyMeasurable.mul hMeas_dphi1_t)
    hdiff_phi1_t hb_t_int1 hb_t1
  have hdt_k : DifferentiableAt ℝ
      (fun τ ↦ macroKineticEnergy (Nat.le_of_lt hl1) mN ε (pi τ) x) t := by
    simp_rw [macroKineticEnergy_def]; exact (hdt_k0.const_mul (1 / 2 : ℝ)).differentiableAt
  have hdx_k (α : Fin 3) : DifferentiableAt ℝ (fun x' ↦ (1 / 2 : ℝ) *
      ∫ u : Space3, u α * ‖u‖ ^ 2 * phi1 (Nat.le_of_lt hl1) mN ε (pi t) x' u) x := by
    have h0 := hasFDerivAt_integral_mul_T (μ := (volume : Measure Space3))
      (w := fun u ↦ u α * ‖u‖ ^ 2)
      (g := fun x' u ↦ phi1 (Nat.le_of_lt hl1) mN ε (pi t) x' u) hrx
      (fun x' hx' ↦ ((EuclideanSpace.proj α).continuous.mul
        (continuous_norm.pow 2)).aestronglyMeasurable.mul (hMeas_phi1_x x' hx'))
      (hInt_uu2_phi1_x_ball x (mem_ball_self hrx) α)
      (((EuclideanSpace.proj α).continuous.mul (continuous_norm.pow 2)).aestronglyMeasurable.smul
        hMeas_dphi1_x)
      hdiff_phi1_x hb_x_int1 (hb_x1.mono fun u hu x' hx' ↦ by
        have h2 : |u α| ≤ ‖u‖ := by
          have hp := PiLp.norm_apply_le u α; rwa [Real.norm_eq_abs] at hp
        dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖u‖)]
        have h3 := hu x' hx'
        rw [show ‖u‖ ^ 3 = ‖u‖ * ‖u‖ ^ 2 by ring] at h3
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
          (norm_nonneg _)).trans h3)
    exact (h0.const_mul (1 / 2 : ℝ)).differentiableAt
  have hdt_tot : deriv (fun τ ↦ macroTotalEnergy (Nat.le_of_lt hl1) (le_of_lt hl) K D mN ε Φ
        (pi τ) x) t =
      deriv (fun τ ↦ macroKineticEnergy (Nat.le_of_lt hl1) mN ε (pi τ) x) t +
        deriv (fun τ ↦ macroPotentialEnergy (le_of_lt hl) K D mN ε Φ (pi τ) x) t := by
    simp_rw [macroTotalEnergy_def]; exact deriv_add hdt_k hdt_p
  have hflux_ev (α : Fin 3) : (fun x' ↦
        macroMeanVel (Nat.le_of_lt hl1) mN ε (pi t) x' α *
          macroTotalEnergy (Nat.le_of_lt hl1) (le_of_lt hl) K D mN ε Φ (pi t) x' +
        energyFlux (Nat.le_of_lt hl1) (le_of_lt hl) K D mN ε Φ (pi t) x' α) =ᶠ[𝓝 x]
      fun x' ↦ ((1 / 2 : ℝ) * ∫ u : Space3, u α * ‖u‖ ^ 2 *
          phi1 (Nat.le_of_lt hl1) mN ε (pi t) x' u) +
        (K / (2 * D)) * ∫ u : Space3, ∫ ξv : Space3 × Space3,
          u α * Φ ‖ξv.1‖ * phi2 (le_of_lt hl) mN ε (pi t) x' u ξv.1 ξv.2 :=
    Eventually.mono (ball_mem_nhds x hrx) fun x' hx' ↦ energyFlux_decomp (Nat.le_of_lt hl1)
      (le_of_lt hl) K D mN ε Φ (pi t) x' α (hInt_u2_phi1_x_ball x' hx')
      (hInt_uu2_phi1_x_ball x' hx' α) (hInt_pot_x0 x' hx') (hInt_pot_x x' hx' α)
  have hdx_tot (α : Fin 3) : fderiv ℝ (fun x' ↦
        macroMeanVel (Nat.le_of_lt hl1) mN ε (pi t) x' α *
          macroTotalEnergy (Nat.le_of_lt hl1) (le_of_lt hl) K D mN ε Φ (pi t) x' +
        energyFlux (Nat.le_of_lt hl1) (le_of_lt hl) K D mN ε Φ (pi t) x' α) x
          (EuclideanSpace.single α (1 : ℝ)) =
      fderiv ℝ (fun x' ↦ (1 / 2 : ℝ) * ∫ u : Space3, u α * ‖u‖ ^ 2 *
          phi1 (Nat.le_of_lt hl1) mN ε (pi t) x' u) x (EuclideanSpace.single α (1 : ℝ)) +
        fderiv ℝ (fun x' ↦ (K / (2 * D)) * ∫ u : Space3, ∫ ξv : Space3 × Space3,
          u α * Φ ‖ξv.1‖ * phi2 (le_of_lt hl) mN ε (pi t) x' u ξv.1 ξv.2) x
          (EuclideanSpace.single α (1 : ℝ)) := by
    rw [(hflux_ev α).fderiv_eq, fderiv_fun_add (hdx_k α) (hdx_p α)]; rfl
  let g_tot (u ξ₁ v₁ : Space3) : ℝ := ∑ α : Fin 3,
    Φ' ‖ξ₁‖ * (ξ₁ α / ‖ξ₁‖) * (u α + (1 / 2 : ℝ) * v₁ α) *
      phi2 (le_of_lt hl) mN ε (pi t) x u ξ₁ v₁
  have hg_int : Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      g_tot uξv.1 uξv.2.1 uξv.2.2) volume :=
    integrable_finsetSum Finset.univ fun α _ ↦
      ((hInt_work_k_α α).fun_add ((hInt_vir_v1 α).const_mul (1 / 2 : ℝ))).congr
        (Eventually.of_forall fun uξv ↦ by ring)
  have hsum_rhs : (K / (D * ε)) * (∫ u : Space3, ∫ ξv : Space3 × Space3, ∑ α : Fin 3,
        Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * u α *
          phi2 (le_of_lt hl) mN ε (pi t) x u ξv.1 ξv.2) +
      (K / (D * ε)) * (∫ u : Space3, ∫ ξv : Space3 × Space3, ∑ α : Fin 3,
        Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * ((1 / 2 : ℝ) * ξv.2 α) *
          phi2 (le_of_lt hl) mN ε (pi t) x u ξv.1 ξv.2) =
      (K / (D * ε)) * ∫ uξv : Space3 × (Space3 × Space3), g_tot uξv.1 uξv.2.1 uξv.2.2 := by
    have hv : (volume : Measure (Space3 × (Space3 × Space3))) = volume.prod volume :=
      Measure.volume_eq_prod _ _
    have hk_i : Integrable (fun uξv : Space3 × (Space3 × Space3) ↦ ∑ α : Fin 3,
        Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) * uξv.1 α *
          phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 uξv.2.1 uξv.2.2) volume :=
      integrable_finsetSum Finset.univ fun α _ ↦ hInt_work_k_α α
    have hv_i : Integrable (fun uξv : Space3 × (Space3 × Space3) ↦ ∑ α : Fin 3,
        Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) * ((1 / 2 : ℝ) * uξv.2.2 α) *
          phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 uξv.2.1 uξv.2.2) volume :=
      integrable_finsetSum Finset.univ fun α _ ↦
        ((hInt_vir_v1 α).const_mul (1 / 2 : ℝ)).congr (Eventually.of_forall fun uξv ↦ by ring)
    have hk_p : Integrable (fun uξv : Space3 × (Space3 × Space3) ↦ ∑ α : Fin 3,
        Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) * uξv.1 α *
          phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 uξv.2.1 uξv.2.2) (volume.prod volume) := by
      rwa [← hv]
    have hv_p : Integrable (fun uξv : Space3 × (Space3 × Space3) ↦ ∑ α : Fin 3,
        Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) * ((1 / 2 : ℝ) * uξv.2.2 α) *
          phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 uξv.2.1 uξv.2.2) (volume.prod volume) := by
      rwa [← hv]
    rw [← integral_prod _ hk_p, ← integral_prod _ hv_p, ← hv, ← mul_add, ← integral_add hk_i hv_i]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun uξv ↦ by
      dsimp only [g_tot]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ by ring)
  have hg_shear_int : Integrable (fun p : Space3 × (Space3 × Space3) ↦
      g_tot (tripleShearMeasT p).1 (tripleShearMeasT p).2.1 (tripleShearMeasT p).2.2) volume :=
    (mp_tripleShearMeasT.integrable_comp_emb tripleShearMeasT.measurableEmbedding).mpr hg_int
  have hg_shear_eq : (∫ p : Space3 × (Space3 × Space3),
        g_tot (tripleShearMeasT p).1 (tripleShearMeasT p).2.1 (tripleShearMeasT p).2.2) =
      ∫ p : Space3 × (Space3 × Space3), g_tot p.1 p.2.1 p.2.2 :=
    mp_tripleShearMeasT.integral_comp' (fun p : Space3 × (Space3 × Space3) ↦ g_tot p.1 p.2.1 p.2.2)
  have hshear_id : (fun p : Space3 × (Space3 × Space3) ↦ ∑ α : Fin 3,
        Φ' ‖p.2.1‖ * (p.2.1 α / ‖p.2.1‖) * (p.1 α + (1 / 2 : ℝ) * p.2.2 α) *
          (phi2 (le_of_lt hl) mN ε (pi t) x p.1 p.2.1 p.2.2 -
            phi2 (le_of_lt hl) mN ε (pi t) (x - ε • p.2.1) p.1 p.2.1 p.2.2)) =
      fun p ↦ g_tot p.1 p.2.1 p.2.2 +
        g_tot (tripleShearMeasT p).1 (tripleShearMeasT p).2.1 (tripleShearMeasT p).2.2 := by
    ext p
    have hp1 : (tripleShearMeasT p).1 = p.1 + p.2.2 := rfl
    have hp2 : (tripleShearMeasT p).2.1 = -p.2.1 := rfl
    have hp3 : (tripleShearMeasT p).2.2 = -p.2.2 := rfl
    have hphi := phi2_exchange_symmetry (le_of_lt hl) mN ε hsym (x - ε • p.2.1) p.1 p.2.1 p.2.2
    rw [sub_add_cancel] at hphi
    dsimp only [g_tot]
    rw [hp1, hp2, hp3, norm_neg, ← hphi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ by
      simp only [PiLp.add_apply, PiLp.neg_apply, neg_div]; ring
  have hsym_p : Integrable (fun p : Space3 × (Space3 × Space3) ↦ ∑ α : Fin 3,
      Φ' ‖p.2.1‖ * (p.2.1 α / ‖p.2.1‖) * (p.1 α + (1 / 2 : ℝ) * p.2.2 α) *
        (phi2 (le_of_lt hl) mN ε (pi t) x p.1 p.2.1 p.2.2 -
          phi2 (le_of_lt hl) mN ε (pi t) (x - ε • p.2.1) p.1 p.2.1 p.2.2))
      (volume.prod volume) := by
    rw [hshear_id, ← Measure.volume_eq_prod]; exact hg_int.add hg_shear_int
  have hsym_eq : (2 : ℝ) * ∫ p : Space3 × (Space3 × Space3), g_tot p.1 p.2.1 p.2.2 =
      ∫ u : Space3, ∫ ξv : Space3 × Space3, ∑ α : Fin 3,
        Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * (u α + (1 / 2 : ℝ) * ξv.2 α) *
          (phi2 (le_of_lt hl) mN ε (pi t) x u ξv.1 ξv.2 -
            phi2 (le_of_lt hl) mN ε (pi t) (x - ε • ξv.1) u ξv.1 ξv.2) := by
    rw [two_mul]
    conv_lhs => rhs; rw [← hg_shear_eq]
    rw [← integral_add hg_int hg_shear_int, Measure.volume_eq_prod _ _, ← integral_prod _ hsym_p]
    congr 1; exact hshear_id.symm
  have hdiv_pull : (∫ u : Space3, ∫ ξv : Space3 × Space3, ∑ α : Fin 3,
        Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * (u α + (1 / 2 : ℝ) * ξv.2 α) *
          ((phi2 (le_of_lt hl) mN ε (pi t) x u ξv.1 ξv.2 -
            phi2 (le_of_lt hl) mN ε (pi t) (x - ε • ξv.1) u ξv.1 ξv.2) / ε)) =
      ε⁻¹ * ∫ u : Space3, ∫ ξv : Space3 × Space3, ∑ α : Fin 3,
        Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * (u α + (1 / 2 : ℝ) * ξv.2 α) *
          (phi2 (le_of_lt hl) mN ε (pi t) x u ξv.1 ξv.2 -
            phi2 (le_of_lt hl) mN ε (pi t) (x - ε • ξv.1) u ξv.1 ξv.2) := by
    simp_rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun u ↦
      integral_congr_ae (Eventually.of_forall fun ξv ↦ by
        dsimp only; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ by ring))
  rw [hdt_tot]; simp_rw [hdx_tot, Finset.sum_add_distrib]
  have hlhs_add := congrArg₂ (· + ·) hkin hpot
  have hlhs_re : (deriv (fun τ ↦ macroKineticEnergy (Nat.le_of_lt hl1) mN ε (pi τ) x) t +
        ∑ α : Fin 3, fderiv ℝ (fun x' ↦ (1 / 2 : ℝ) * ∫ u : Space3, u α * ‖u‖ ^ 2 *
          phi1 (Nat.le_of_lt hl1) mN ε (pi t) x' u) x (EuclideanSpace.single α (1 : ℝ))) +
      (deriv (fun τ ↦ macroPotentialEnergy (le_of_lt hl) K D mN ε Φ (pi τ) x) t +
        ∑ α : Fin 3, fderiv ℝ (fun x' ↦ (K / (2 * D)) * ∫ u : Space3, ∫ ξv : Space3 × Space3,
          u α * Φ ‖ξv.1‖ * phi2 (le_of_lt hl) mN ε (pi t) x' u ξv.1 ξv.2) x
          (EuclideanSpace.single α (1 : ℝ))) =
      deriv (fun τ ↦ macroKineticEnergy (Nat.le_of_lt hl1) mN ε (pi τ) x) t +
        deriv (fun τ ↦ macroPotentialEnergy (le_of_lt hl) K D mN ε Φ (pi τ) x) t +
        (∑ α : Fin 3, fderiv ℝ (fun x' ↦ (1 / 2 : ℝ) * ∫ u : Space3, u α * ‖u‖ ^ 2 *
          phi1 (Nat.le_of_lt hl1) mN ε (pi t) x' u) x (EuclideanSpace.single α (1 : ℝ)) +
        ∑ α : Fin 3, fderiv ℝ (fun x' ↦ (K / (2 * D)) * ∫ u : Space3, ∫ ξv : Space3 × Space3,
          u α * Φ ‖ξv.1‖ * phi2 (le_of_lt hl) mN ε (pi t) x' u ξv.1 ξv.2) x
          (EuclideanSpace.single α (1 : ℝ))) := by ring
  rw [hlhs_re] at hlhs_add
  rw [hlhs_add, hsum_rhs, hdiv_pull, ← hsym_eq]
  field_simp [hε.ne', hD]

end

end Papers.arxiv_2608_10612
