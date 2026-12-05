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

public import Papers.arxiv_2608_10612.OneCellExpBound

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# One-Particle Splitting `(6.35)`, Radial Force Kernels, and `(l + 1) → l` Partition Bound

First part of equations `(6.32)`–`(6.37)` (Section 6.2, lines 2399–2518) of *Morrey's Derivation of
Hydrodynamics from Statistical Mechanics: A Modern Exposition* (`arXiv:2608.10612v1`) under
standard Lean axioms:

1. **One-particle energy splitting `(6.35)` and coordinate Fubini**:
   * `omegaNl`: single-particle cross potential `2 K ∑_{j=0}^{l-1} Φ(‖x₀_j - z‖ / ε)`.
   * `oneCell_energy_sum_div_n`: exact identity `(6.35)`.
   * `wFree_add_wCross_split_coord`, `setIntegral_split_coord`: splitting of
     `W_{N,l}^{**} + W_{N,l}^*` and `R^{N-l}` Fubini decomposition along any free coordinate `c`.
2. **Radial Morrey force-Boltzmann kernels and `(l + 1) → l` Markov partition bound**:
   * `morreyForceExpKernel`, `tailForceKernel`, `integrable_morreyForceExpKernel`,
     `integrable_tailForceKernel`: integrable 3D kernels controlling short-range repulsion
     (`(6.33)`) and long-range force decay (`(6.36)`–`(6.37)`).
   * `C_Nkl_pow_succ_le_mul_shifted`: uniform Markov bound controlling `C_{N,k,l+1}^{n-k}` by
     `C_{N,k,l}^{n-k}` at an `O(1/n)`-shifted inverse temperature.

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 6.2, lines 2425–2516):
  - `(6.35)`: `oneCell_energy_sum_div_n`.
  - `(6.33)`–`(6.37)` radial force kernels and `(l + 1) → l` reduction:
    `integrable_morreyForceExpKernel`, `integrable_tailForceKernel`,
    `C_Nkl_pow_succ_le_mul_shifted`.
-/

public section

noncomputable section

open Bornology Filter Finset MeasureTheory Metric Real Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

/-! ### 1. One-Particle Splitting `(6.35)` and Coordinate Fubini -/

/-- Cross interaction energy `2 K ∑_{j=0}^{l-1} Φ(‖x₀_j - z‖ / ε)` between the `l` prescribed
positions `x₀` and a single distinguished free particle `z` (`(6.32)`, line 2428). -/
def omegaNl {l : ℕ} (K ε : ℝ) (Φ : ℝ → ℝ) (x₀ : Config3 l) (z : Space3) : ℝ :=
  2 * K * ∑ j : Fin l, Φ (‖x₀ j - z‖ / ε)

theorem omegaNl_def {l : ℕ} (K ε : ℝ) (Φ : ℝ → ℝ) (x₀ : Config3 l) (z : Space3) :
    omegaNl K ε Φ x₀ z = 2 * K * ∑ j : Fin l, Φ (‖x₀ j - z‖ / ε) := by
  unfold omegaNl; rfl

/-- Exact `(l + 1)`-particle energy decomposition `(6.35)`:
`(1 / n) (W^{**}_{N,l+1} + W^*_{N,l+1} + W_{N,l+1}) = (2 / 3) (K / N) ∑_{i ≠ k} Φ(‖x_i - x_k‖ / ε)`
where `n = 3 N / 2`. -/
theorem oneCell_energy_sum_div_n {N l : ℕ} (hN : 1 ≤ N) (hl1 : l + 1 ≤ N) (K ε : ℝ) (Φ : ℝ → ℝ)
    (x₁ : Config3 (l + 1)) (y' : Config3 (N - (l + 1))) :
    (1 / (3 * (N : ℝ) / 2)) *
        (W_Nl_free K ε Φ y' + W_Nl_cross K ε Φ x₁ y' + W_Nl_prescribed K ε Φ x₁) =
      (2 / 3 : ℝ) * (K / (N : ℝ)) *
        ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
          Φ (‖joinConfig hl1 x₁ y' i - joinConfig hl1 x₁ y' k‖ / ε) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit := oneCell_energy_splitting_eq hl1 K ε Φ x₁ y'
  rw [interactionEnergy_def] at hsplit
  have hsum : W_Nl_free K ε Φ y' + W_Nl_cross K ε Φ x₁ y' + W_Nl_prescribed K ε Φ x₁ =
      K * ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        Φ (‖joinConfig hl1 x₁ y' i - joinConfig hl1 x₁ y' k‖ / ε) := by linarith
  rw [hsum]; field_simp [hN0]

theorem sum_univ_erase_ite_db {n : ℕ} (a : Fin n) (h : Fin n → ℝ) :
    (∑ b ∈ Finset.univ.erase a, h b) = ∑ b : Fin n, (if b = a then 0 else h b) := by
  have ha := Finset.add_sum_erase Finset.univ (fun b ↦ if b = a then 0 else h b)
    (Finset.mem_univ a)
  simp only [↓reduceIte, zero_add] at ha
  rw [← ha]; exact Finset.sum_congr rfl fun b hb ↦ by simp [(Finset.mem_erase.mp hb).1]

/-- Splitting `W_Nl_free + W_Nl_cross` by singling out coordinate `c : Fin (m' + 1)` and appending
`y c` to `x₀` via `Fin.snoc`. -/
theorem wFree_add_wCross_split_coord {m' l : ℕ} (c : Fin (m' + 1)) (K ε : ℝ) (Φ : ℝ → ℝ)
    (x₀ : Config3 l) (y : Config3 (m' + 1)) :
    W_Nl_free K ε Φ y + W_Nl_cross K ε Φ x₀ y =
      W_Nl_free K ε Φ (fun j ↦ y (c.succAbove j)) +
        W_Nl_cross K ε Φ (Fin.snoc x₀ (y c)) (fun j ↦ y (c.succAbove j)) +
        omegaNl K ε Φ x₀ (y c) := by
  let z : Space3 := y c
  let y' : Config3 m' := fun j ↦ y (c.succAbove j)
  have hfree : W_Nl_free K ε Φ y =
      W_Nl_free K ε Φ y' + 2 * K * ∑ j : Fin m', Φ (‖z - y' j‖ / ε) := by
    rw [W_Nl_free_def, W_Nl_free_def]
    simp_rw [sum_univ_erase_ite_db]
    rw [Fin.sum_univ_succAbove _ c]
    simp_rw [Fin.sum_univ_succAbove _ c]
    have hne1 : ∀ j : Fin m', c.succAbove j ≠ c := fun j ↦ Fin.succAbove_ne c j
    have hne2 : ∀ j : Fin m', c ≠ c.succAbove j := fun j ↦ (Fin.succAbove_ne c j).symm
    have hinj : ∀ a b : Fin m', (c.succAbove b = c.succAbove a) ↔ b = a :=
      fun a b ↦ Fin.succAbove_right_injective.eq_iff
    simp only [↓reduceIte, hne1, hne2, hinj, zero_add, Finset.sum_add_distrib]
    have hrev : ∑ a : Fin m', Φ (‖y (c.succAbove a) - y c‖ / ε) =
        ∑ j : Fin m', Φ (‖z - y' j‖ / ε) :=
      Finset.sum_congr rfl fun a _ ↦ by dsimp only [z, y']; rw [norm_sub_rev]
    dsimp only [z, y'] at hrev ⊢
    rw [hrev]; ring
  have hcross1 : W_Nl_cross K ε Φ x₀ y =
      omegaNl K ε Φ x₀ z + 2 * K * ∑ i : Fin l, ∑ j : Fin m', Φ (‖x₀ i - y' j‖ / ε) := by
    rw [W_Nl_cross_def, omegaNl_def]
    simp_rw [Fin.sum_univ_succAbove _ c, Finset.sum_add_distrib]
    dsimp only [z, y']; ring
  have hcross2 : W_Nl_cross K ε Φ (Fin.snoc x₀ z) y' =
      2 * K * (∑ i : Fin l, ∑ j : Fin m', Φ (‖x₀ i - y' j‖ / ε)) +
        2 * K * ∑ j : Fin m', Φ (‖z - y' j‖ / ε) := by
    rw [W_Nl_cross_def, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    ring
  dsimp only [z, y'] at hfree hcross1 hcross2 ⊢
  linarith

/-- Coordinate Fubini splitting on `R^{N-l}` along any coordinate `c : Fin (N - l)`, without
requiring `MeasurableSet R`. -/
theorem setIntegral_split_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N l : ℕ} (hl1 : l + 1 ≤ N) (c : Fin (N - l))
    {R : Set Space3} {G : Space3 → Config3 (N - (l + 1)) → E}
    {F : Config3 (N - l) → E} (hF_int : IntegrableOn F (Set.pi Set.univ (fun _ : Fin (N - l) ↦ R)))
    (hFG : ∀ y : Config3 (N - l),
      let e_fin : Fin ((N - (l + 1)) + 1) ≃ Fin (N - l) := finCongr (by omega)
      let c' : Fin ((N - (l + 1)) + 1) := e_fin.symm c
      F y = G (y c) (fun j ↦ y (e_fin (c'.succAbove j)))) :
    Integrable (fun p : Space3 × Config3 (N - (l + 1)) ↦ G p.1 p.2)
      ((volume.restrict R).prod
        (volume.restrict (Set.pi Set.univ (fun _ : Fin (N - (l + 1)) ↦ R)))) ∧
    ∫ y in Set.pi Set.univ (fun _ : Fin (N - l) ↦ R), F y =
      ∫ z in R, ∫ y' in Set.pi Set.univ (fun _ : Fin (N - (l + 1)) ↦ R), G z y' := by
  let m' : ℕ := N - (l + 1)
  let e_fin : Fin (m' + 1) ≃ Fin (N - l) := finCongr (by omega)
  let c' : Fin (m' + 1) := e_fin.symm c
  let e1 : Config3 (m' + 1) ≃ᵐ Config3 (N - l) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (N - l) ↦ Space3) e_fin
  let e2 : Config3 (m' + 1) ≃ᵐ Space3 × Config3 m' :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ Space3) c'
  let e_tot : Space3 × Config3 m' ≃ᵐ Config3 (N - l) := e2.symm.trans e1
  have hmp1 := volume_measurePreserving_piCongrLeft (fun _ : Fin (N - l) ↦ Space3) e_fin
  have hmp2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 1) ↦ Space3) c').symm
  have hmp : MeasurePreserving e_tot volume volume := hmp1.comp hmp2
  let S_nl := Set.pi Set.univ (fun _ : Fin (N - l) ↦ R)
  let S_m' := Set.pi Set.univ (fun _ : Fin m' ↦ R)
  have hpre : e_tot ⁻¹' S_nl = R ×ˢ S_m' := by
    ext ⟨z, y'⟩
    simp only [e_tot, e1, e2, S_nl, S_m', MeasurableEquiv.trans_apply, Set.mem_preimage,
      Set.mem_prod, Set.mem_pi, Set.mem_univ, true_imp_iff]
    refine ⟨fun h ↦ ?_, fun ⟨hz, hy'⟩ k ↦ ?_⟩
    · have hc_val : (MeasurableEquiv.piCongrLeft (fun _ : Fin (N - l) ↦ Space3) e_fin)
          (c'.insertNth z y') c = z := by
        rw [MeasurableEquiv.coe_piCongrLeft,
          show c = e_fin c' from (e_fin.apply_symm_apply c).symm,
          Equiv.piCongrLeft_apply_apply]
        simp
      have hj_val : ∀ j : Fin m',
          (MeasurableEquiv.piCongrLeft (fun _ : Fin (N - l) ↦ Space3) e_fin)
            (c'.insertNth z y') (e_fin (c'.succAbove j)) = y' j := fun j ↦ by
        rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
        simp
      exact ⟨hc_val ▸ h c, fun j ↦ hj_val j ▸ h (e_fin (c'.succAbove j))⟩
    · obtain ⟨k', rfl⟩ := e_fin.surjective k
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
      exact c'.succAboveCases (by simpa using hz) (fun j ↦ by simpa using hy' j) k'
  have hval : ∀ z : Space3, ∀ y' : Config3 m', F (e_tot (z, y')) = G z y' := fun z y' ↦ by
    have h1 := hFG (e_tot (z, y'))
    dsimp only at h1
    have hc_eq : e_tot (z, y') c = z := by
      simp only [e_tot, e1, e2, MeasurableEquiv.trans_apply,
        MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [MeasurableEquiv.coe_piCongrLeft,
        show c = e_fin c' from (e_fin.apply_symm_apply c).symm,
        Equiv.piCongrLeft_apply_apply]
      simp
    have hj_eq : (fun j : Fin m' ↦ e_tot (z, y') (e_fin (c'.succAbove j))) = y' := by
      ext1 j
      simp only [e_tot, e1, e2, MeasurableEquiv.trans_apply,
        MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
      simp
    rw [h1, hc_eq, hj_eq]
  have hcomp_eq : ∫ y in S_nl, F y = ∫ p in R ×ˢ S_m', F (e_tot p) := by
    rw [← hmp.setIntegral_preimage_emb e_tot.measurableEmbedding F S_nl, hpre]
  have hInt_prod : Integrable (fun p ↦ F (e_tot p))
      ((volume.restrict R).prod (volume.restrict S_m')) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← hpre]
    exact (hmp.integrableOn_comp_preimage e_tot.measurableEmbedding).mpr hF_int
  refine ⟨hInt_prod.congr (Eventually.of_forall fun ⟨z, y'⟩ ↦ hval z y'), ?_⟩
  rw [hcomp_eq, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hInt_prod]
  exact integral_congr_ae (Eventually.of_forall fun z ↦
    integral_congr_ae (Eventually.of_forall fun y' ↦ hval z y'))

/-! ### 2. Radial Force-Boltzmann Kernels and `(l + 1) → l` Markov Partition Bound -/

private lemma toSphere_univ_space3_db :
    (volume : Measure Space3).toSphere Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  have h1 := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ
    (μ := (volume : Measure Space3)) (R := 1)
  have hdim : Module.finrank ℝ Space3 - 1 = 2 := by rw [finrank_euclideanSpace, Fintype.card_fin]
  have hint : ∫ s in Set.Ioo (0 : ℝ) 1, s ^ 2 = 1 / 3 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    norm_num
  have hball : volume.real (Metric.ball (0 : Space3) 1) = Real.pi * 4 / 3 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [hdim, hint, hball] at h1
  have hreal : (volume : Measure Space3).toSphere.real Set.univ = 4 * Real.pi := by linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top (volume : Measure Space3).toSphere Set.univ),
    ← Measure.real_def, hreal]

private lemma integrableOn_rpow_neg_outside_ball_db {s r₁ : ℝ} (hs : 3 < s) (hr₁ : 0 < r₁) :
    IntegrableOn (fun ξ : Space3 ↦ ‖ξ‖ ^ (-s)) {ξ : Space3 | r₁ < ‖ξ‖} := by
  have hmeas : MeasurableSet {ξ : Space3 | r₁ < ‖ξ‖} :=
    measurableSet_lt measurable_const measurable_norm
  let f : Space3 → ℝ≥0∞ := fun ξ ↦ if r₁ < ‖ξ‖ then ENNReal.ofReal (‖ξ‖ ^ (-s)) else 0
  have hf_meas : Measurable f :=
    Measurable.ite hmeas (measurable_norm.pow_const (-s)).ennreal_ofReal measurable_const
  have heq : ∫⁻ ξ in {ξ : Space3 | r₁ < ‖ξ‖}, ENNReal.ofReal (‖ξ‖ ^ (-s)) = ∫⁻ ξ : Space3, f ξ := by
    rw [← lintegral_indicator hmeas]
    exact lintegral_congr fun ξ ↦ by by_cases h : r₁ < ‖ξ‖ <;> simp [f, h]
  have hdim : Module.finrank ℝ Space3 - 1 = 2 := by rw [finrank_euclideanSpace, Fintype.card_fin]
  have heq_rad : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
      (if r₁ < r then ENNReal.ofReal (r ^ (-s)) else 0) =
      ∫⁻ r in Set.Ioi r₁, ENNReal.ofReal (r ^ (2 - s)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r ↦ ?_
    by_cases h0 : 0 < r <;> by_cases h1 : r₁ < r
    · simp only [Set.indicator_of_mem (show r ∈ Set.Ioi (0 : ℝ) from h0),
        Set.indicator_of_mem (show r ∈ Set.Ioi r₁ from h1), h1, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (sq_nonneg r), ← Real.rpow_natCast r 2, ← Real.rpow_add h0,
        Nat.cast_ofNat, ← sub_eq_add_neg]
    · simp [h0, h1]
    · exact False.elim (h0 (hr₁.trans h1))
    · simp [h0, h1]
  have hrad : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ Space3 - 1)) *
      (if r₁ < r then ENNReal.ofReal (r ^ (-s)) else 0) =
      ENNReal.ofReal (r₁ ^ (3 - s) / (s - 3)) := by
    rw [hdim, heq_rad, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_rpow_of_lt (by linarith : 2 - s < -1) hr₁)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
        Real.rpow_nonneg (hr₁.trans hr).le _),
      integral_Ioi_rpow_of_lt (by linarith : 2 - s < -1) hr₁]
    congr 1; rw [show (2 - s + 1 : ℝ) = -(s - 3) by ring, show 3 - s = -(s - 3) by ring,
      neg_div_neg_eq]
  refine ⟨(measurable_norm.pow_const (-s)).aestronglyMeasurable.restrict, ?_⟩
  change ∫⁻ ξ in {ξ : Space3 | r₁ < ‖ξ‖}, ‖‖ξ‖ ^ (-s)‖ₑ < ⊤
  have hcongr : ∫⁻ ξ in {ξ : Space3 | r₁ < ‖ξ‖}, ‖‖ξ‖ ^ (-s)‖ₑ =
      ∫⁻ ξ in {ξ : Space3 | r₁ < ‖ξ‖}, ENNReal.ofReal (‖ξ‖ ^ (-s)) :=
    lintegral_congr fun ξ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _)]
  rw [hcongr, heq, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hf_meas]
  have hsphere : ∀ u : sphere (0 : Space3) 1,
      (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ Space3 - 1)) *
        f (r • (u : Space3))) = ENNReal.ofReal (r₁ ^ (3 - s) / (s - 3)) := fun u ↦ by
    rw [← hrad]; exact setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      simp [f, norm_smul, norm_eq_of_mem_sphere u, Real.norm_of_nonneg hr.le]
  simp_rw [hsphere, lintegral_const, toSphere_univ_space3_db,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ r₁ ^ (3 - s) / (s - 3))]
  exact ENNReal.ofReal_lt_top

private lemma measurable_piecewise_Ici {g : ℝ → ℝ} {a : ℝ} (hg : ContinuousOn g (Ici a)) :
    Measurable (fun r : ℝ ↦ if a ≤ r then g r else 0) :=
  hg.measurable_piecewise (f := g) (g := 0) continuousOn_const measurableSet_Ici

private lemma integrable_radial_Ici_of_rpow_decay {f : ℝ → ℝ} {s r₀ : ℝ}
    (hs : 3 < s) (hr₀ : 0 < r₀) (hf_cont : ContinuousOn f (Ioi 0))
    (hf_nn : ∀ r ≥ r₀, 0 ≤ f r)
    (hf_inf : ∃ r₁ : ℝ, ∀ r ≥ r₁, f r ≤ r ^ (-s)) :
    Integrable (fun ζ : Space3 ↦ if r₀ ≤ ‖ζ‖ then f ‖ζ‖ else 0) := by
  obtain ⟨r₁, hr₁⟩ := hf_inf
  let r₂ : ℝ := max 1 (max r₀ r₁)
  have hr₂_pos : 0 < r₂ := by positivity
  let g : Space3 → ℝ := fun ζ ↦ if r₀ ≤ ‖ζ‖ then f ‖ζ‖ else 0
  have hg_meas : Measurable g :=
    (measurable_piecewise_Ici (hf_cont.mono fun _ hr ↦ hr₀.trans_le hr)).comp measurable_norm
  obtain ⟨M_mid, hM_mid⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf_cont.mono fun r hr ↦ hr₀.trans_le hr.1) (s := Icc r₀ r₂)
  have hball_int : IntegrableOn g (Metric.closedBall 0 r₂) := by
    have : Fact (volume (Metric.closedBall (0 : Space3) r₂) < ⊤) := ⟨measure_closedBall_lt_top⟩
    refine Integrable.of_bound hg_meas.aestronglyMeasurable.restrict (max M_mid 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with ζ hζ
    have hle_r2 : ‖ζ‖ ≤ r₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    dsimp only [g]
    by_cases hge : r₀ ≤ ‖ζ‖
    · rw [ite_eq_left hge]; exact (hM_mid ‖ζ‖ ⟨hge, hle_r2⟩).trans (le_max_left _ _)
    · rw [ite_eq_right hge, norm_zero]; exact le_max_right _ _
  have hout_int : IntegrableOn g {ζ : Space3 | r₂ < ‖ζ‖} := by
    refine Integrable.mono (integrableOn_rpow_neg_outside_ball_db hs hr₂_pos)
      hg_meas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const measurable_norm)]
      with ζ hr_gt
    have hge0 : r₀ ≤ ‖ζ‖ := ((le_max_left r₀ r₁).trans (le_max_right 1 _)).trans hr_gt.le
    have hge1 : r₁ ≤ ‖ζ‖ := ((le_max_right r₀ r₁).trans (le_max_right 1 _)).trans hr_gt.le
    dsimp only [g]; rw [ite_eq_left hge0, Real.norm_of_nonneg (hf_nn ‖ζ‖ hge0),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ζ) _)]
    exact hr₁ ‖ζ‖ hge1
  rw [← integrableOn_univ, ← show Metric.closedBall (0 : Space3) r₂ ∪ {ζ : Space3 | r₂ < ‖ζ‖} =
    Set.univ by ext ζ; simp [Metric.mem_closedBall, dist_zero_right, le_or_gt]]
  exact hball_int.union hout_int

/-- Radial force-Boltzmann kernel `|Φ'(‖ζ‖)| exp (-c₀ max(Φ(‖ζ‖), 0))` for `(6.33)`–`(6.37)`. -/
def morreyForceExpKernel (Φ Φ' : ℝ → ℝ) (c₀ : ℝ) (ζ : Space3) : ℝ :=
  if 0 < ‖ζ‖ then |Φ' ‖ζ‖| * Real.exp (-c₀ * max (Φ ‖ζ‖) 0) else 0

theorem morreyForceExpKernel_def (Φ Φ' : ℝ → ℝ) (c₀ : ℝ) (ζ : Space3) :
    morreyForceExpKernel Φ Φ' c₀ ζ =
      if 0 < ‖ζ‖ then |Φ' ‖ζ‖| * Real.exp (-c₀ * max (Φ ‖ζ‖) 0) else 0 := by
  unfold morreyForceExpKernel; rfl

/-- Exterior force kernel `1_{‖ζ‖ ≥ r_core} |Φ'(‖ζ‖)|` for `(6.36)`–`(6.37)`. -/
def tailForceKernel (Φ' : ℝ → ℝ) (r_core : ℝ) (ζ : Space3) : ℝ :=
  if r_core ≤ ‖ζ‖ then |Φ' ‖ζ‖| else 0

theorem tailForceKernel_def (Φ' : ℝ → ℝ) (r_core : ℝ) (ζ : Space3) :
    tailForceKernel Φ' r_core ζ = if r_core ≤ ‖ζ‖ then |Φ' ‖ζ‖| else 0 := by
  unfold tailForceKernel; rfl

/-- Integrability of `tailForceKernel Φ' r_core` on `Space3` for every `r_core > 0`. -/
theorem integrable_tailForceKernel {Φ Φ' : ℝ → ℝ} {s δ r_core : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (hr_core : 0 < r_core) :
    Integrable (tailForceKernel Φ' r_core) := by
  obtain ⟨hs, _, _, hΦ'_cont, _, _, hΦ'_inf, _, _⟩ :=
    (hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ
  obtain ⟨r₁, hr₁⟩ := Metric.tendsto_atTop.mp hΦ'_inf 1 zero_lt_one
  refine integrable_radial_Ici_of_rpow_decay (s := s + 1) (by linarith) hr_core hΦ'_cont.abs
    (fun _ _ ↦ abs_nonneg _) ⟨max 1 r₁, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_left 1 r₁).trans hr)
  have hdist : |r ^ (s + 1) * Φ' r| < 1 := by
    simpa [Real.dist_eq] using hr₁ r ((le_max_right 1 r₁).trans hr)
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)] at hdist
  have hmul := mul_le_mul_of_nonneg_left hdist.le (Real.rpow_pos_of_pos hr_pos (-(s + 1))).le
  rwa [mul_one, ← mul_assoc, ← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero,
    one_mul] at hmul

theorem measurable_piecewise_Ioi_db {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) :
    Measurable fun r : ℝ ↦ if 0 < r then f r else 0 :=
  hf.measurable_piecewise (f := f) (g := 0) continuousOn_const measurableSet_Ioi

/-- Integrability of `morreyForceExpKernel Φ Φ' c₀` on `Space3` for every `c₀ > 0`. -/
theorem integrable_morreyForceExpKernel {Φ Φ' : ℝ → ℝ} {s δ c₀ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (hc₀ : 0 < c₀) :
    Integrable (morreyForceExpKernel Φ Φ' c₀) := by
  obtain ⟨hs, hδ, _, hΦ'_cont, hΦ_zero, _, hΦ'_inf, hbdd, hlimsup⟩ :=
    (hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ
  have hΦ_cont := hasMorreyPairPotential_continuousOn hΦ
  have hev_rat : ∀ᶠ r in 𝓝[>] 0, |r * Φ' r| / Φ r < δ + 1 :=
    eventually_lt_of_limsup_lt (by rw [hlimsup]; linarith) hbdd
  have hev_pos : ∀ᶠ r in 𝓝[>] 0, 1 ≤ r ^ s * Φ r := hΦ_zero (eventually_ge_atTop 1)
  obtain ⟨δ₀, hδ₀, hnhds⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hev_rat.and hev_pos))
  let r₀ : ℝ := min (δ₀ / 2) (1 / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ₀) (by norm_num)
  let fr : ℝ → ℝ := fun r ↦ if 0 < r then |Φ' r| * Real.exp (-c₀ * max (Φ r) 0) else 0
  have hfr_meas : Measurable fr := measurable_piecewise_Ioi_db
    (hΦ'_cont.abs.mul (Real.continuous_exp.comp_continuousOn
      (((continuous_id.max continuous_const).comp_continuousOn hΦ_cont).const_mul (-c₀))))
  have hker_eq : morreyForceExpKernel Φ Φ' c₀ = fun ζ : Space3 ↦ fr ‖ζ‖ := by
    ext ζ; rfl
  have hg_meas : Measurable (morreyForceExpKernel Φ Φ' c₀) :=
    hker_eq ▸ hfr_meas.comp measurable_norm
  have hball_int : IntegrableOn (morreyForceExpKernel Φ Φ' c₀) (Metric.closedBall 0 r₀) := by
    have : Fact (volume (Metric.closedBall (0 : Space3) r₀) < ⊤) := ⟨measure_closedBall_lt_top⟩
    refine Integrable.of_bound hg_meas.aestronglyMeasurable.restrict ((δ + 1) * (4 / c₀ ^ 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with ζ hζ
    have hr_le : ‖ζ‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    rw [morreyForceExpKernel_def]
    by_cases hpos : 0 < ‖ζ‖
    · rw [ite_eq_left hpos]
      have hr_lt_δ : dist ‖ζ‖ 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
        exact hr_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀))
      obtain ⟨hrat, hrs1⟩ := hnhds hr_lt_δ hpos
      have hrs_pos : 0 < ‖ζ‖ ^ s := Real.rpow_pos_of_pos hpos s
      have hΦ_pos : 0 < Φ ‖ζ‖ := (mul_pos_iff_of_pos_left hrs_pos).mp (zero_lt_one.trans_le hrs1)
      have hr_le1 : ‖ζ‖ ≤ 1 := hr_le.trans ((min_le_right _ _).trans (by norm_num))
      have hrs_le_r : ‖ζ‖ ^ s ≤ ‖ζ‖ :=
        (Real.rpow_le_rpow_of_exponent_ge hpos hr_le1 (by linarith : (1 : ℝ) ≤ s)).trans_eq
          (Real.rpow_one _)
      have h1_le_rΦ : 1 ≤ ‖ζ‖ * Φ ‖ζ‖ :=
        hrs1.trans (mul_le_mul_of_nonneg_right hrs_le_r hΦ_pos.le)
      have hinv_le : ‖ζ‖⁻¹ ≤ Φ ‖ζ‖ := (inv_le_iff_one_le_mul₀' hpos).mpr h1_le_rΦ
      have hΦ'_le : |Φ' ‖ζ‖| ≤ (δ + 1) * (Φ ‖ζ‖) ^ 2 := by
        have h1 : |‖ζ‖ * Φ' ‖ζ‖| < (δ + 1) * Φ ‖ζ‖ := (div_lt_iff₀ hΦ_pos).mp hrat
        rw [abs_mul, abs_of_pos hpos] at h1
        have h2 := (lt_div_iff₀' hpos).mpr h1
        calc |Φ' ‖ζ‖| ≤ (δ + 1) * Φ ‖ζ‖ / ‖ζ‖ := h2.le
          _ = (δ + 1) * Φ ‖ζ‖ * ‖ζ‖⁻¹ := div_eq_mul_inv _ _
          _ ≤ (δ + 1) * Φ ‖ζ‖ * Φ ‖ζ‖ := mul_le_mul_of_nonneg_left hinv_le (by positivity)
          _ = (δ + 1) * (Φ ‖ζ‖) ^ 2 := by ring
      have hu_exp : (Φ ‖ζ‖) ^ 2 * Real.exp (-c₀ * max (Φ ‖ζ‖) 0) ≤ 4 / c₀ ^ 2 := by
        rw [max_eq_left hΦ_pos.le]
        have he1 : c₀ * Φ ‖ζ‖ / 2 ≤ Real.exp (c₀ * Φ ‖ζ‖ / 2) :=
          (lt_add_one _).le.trans (Real.add_one_le_exp _)
        have hsq : (c₀ * Φ ‖ζ‖ / 2) ^ 2 ≤ Real.exp (c₀ * Φ ‖ζ‖) :=
          (pow_le_pow_left₀ (by positivity) he1 2).trans_eq
            (by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
        have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-c₀ * Φ ‖ζ‖)).le
        rw [← Real.exp_add, show c₀ * Φ ‖ζ‖ + -c₀ * Φ ‖ζ‖ = 0 by ring, Real.exp_zero] at hmul
        have hrew : (c₀ * Φ ‖ζ‖ / 2) ^ 2 * Real.exp (-c₀ * Φ ‖ζ‖) =
            (c₀ ^ 2 / 4) * ((Φ ‖ζ‖) ^ 2 * Real.exp (-c₀ * Φ ‖ζ‖)) := by ring
        rw [hrew] at hmul
        exact (le_div_iff₀' (by positivity : 0 < c₀ ^ 2 / 4)).mpr hmul |>.trans_eq
          (by field_simp [hc₀.ne'])
      rw [Real.norm_of_nonneg (by positivity)]
      calc |Φ' ‖ζ‖| * Real.exp (-c₀ * max (Φ ‖ζ‖) 0)
          ≤ ((δ + 1) * (Φ ‖ζ‖) ^ 2) * Real.exp (-c₀ * max (Φ ‖ζ‖) 0) :=
            mul_le_mul_of_nonneg_right hΦ'_le (Real.exp_pos _).le
        _ = (δ + 1) * ((Φ ‖ζ‖) ^ 2 * Real.exp (-c₀ * max (Φ ‖ζ‖) 0)) := by ring
        _ ≤ (δ + 1) * (4 / c₀ ^ 2) := mul_le_mul_of_nonneg_left hu_exp (by positivity)
    · rw [ite_eq_right hpos, norm_zero]; positivity
  have hout_int : IntegrableOn (morreyForceExpKernel Φ Φ' c₀) {ζ : Space3 | r₀ < ‖ζ‖} := by
    refine Integrable.mono (integrable_tailForceKernel hΦ hr₀_pos).integrableOn
      hg_meas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const measurable_norm)]
      with ζ hr_gt
    rw [morreyForceExpKernel_def, tailForceKernel_def, ite_eq_left (hr₀_pos.trans hr_gt),
      ite_eq_left hr_gt.le, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (abs_nonneg _)]
    have hexp1 : Real.exp (-c₀ * max (Φ ‖ζ‖) 0) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₀.le)
        (le_max_right _ _))
    exact mul_le_of_le_one_right (abs_nonneg _) hexp1
  rw [← integrableOn_univ, ← show Metric.closedBall (0 : Space3) r₀ ∪ {ζ : Space3 | r₀ < ‖ζ‖} =
    Set.univ by ext ζ; simp [Metric.mem_closedBall, dist_zero_right, le_or_gt]]
  exact hball_int.union hout_int

theorem setIntegral_rescaled_kernel_le {f : Space3 → ℝ} (hf_int : Integrable f)
    (hf_nn : ∀ ζ : Space3, 0 ≤ f ζ) {ε : ℝ} (hε : 0 < ε) (R : Set Space3) (p_pt : Space3) :
    ∫ z in R, f (ε⁻¹ • (z - p_pt)) ≤ ε ^ 3 * ∫ ζ : Space3, f ζ := by
  have hcomp_int : Integrable (fun z : Space3 ↦ f (ε⁻¹ • (z - p_pt))) :=
    (hf_int.comp_smul (inv_ne_zero hε.ne')).comp_sub_right p_pt
  have hle := setIntegral_le_integral (s := R) hcomp_int
    (Eventually.of_forall fun z ↦ hf_nn _)
  have hsub := integral_sub_right_eq_self (μ := volume) (fun y : Space3 ↦ f (ε⁻¹ • y)) p_pt
  have hsmul : ∫ y : Space3, f (ε⁻¹ • y) = ε ^ 3 * ∫ ζ : Space3, f ζ := by
    rw [MeasureTheory.Measure.integral_comp_smul_of_nonneg volume f ε⁻¹ (hR := (inv_pos.mpr hε).le),
      finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv, smul_eq_mul]
  linarith

/-- Uniform `(l + 1) → l` partition bound via Markov's inequality on `volume.restrict R`:
there exists `C_mk ≥ 0` depending only on `(Φ, K, D, ρ₀)` such that for every `N ≥ l + 1`,
`k < 3 N / 2`, and `b ≥ 0`, with `ε = (ρ₀ |R| / (N D))^(1/3)` and `n = 3 N / 2`:
`C_{N,k,l+1}^{n-k}(b) ≤ 2 * (1 + (b / n) C_mk)^{n-k} * C_{N,k,l}^{n-k}(b / (1 + (b / n) C_mk))`. -/
theorem C_Nkl_pow_succ_le_mul_shifted {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {K D ρ₀ : ℝ} (hK : 0 ≤ K) (hD : 0 < D)
    (hρ₀ : 0 < ρ₀) :
    ∃ C_mk ≥ 0, ∀ {N l : ℕ} {k b : ℝ} {R : Set Space3},
      l + 1 ≤ N → k < 3 * (N : ℝ) / 2 → 0 ≤ b → 0 < volume.real R →
      let ε := (ρ₀ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ)
      let n := 3 * (N : ℝ) / 2
      C_Nkl_pow N k (l + 1) K ε Φ R b ≤
        2 * (1 + (b / n) * C_mk) ^ (n - k) *
          C_Nkl_pow N k l K ε Φ R (b / (1 + (b / n) * C_mk)) := by
  obtain ⟨hs, _, _, _, _, hΦ_inf, _, _, _⟩ := (hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ
  have hΦ_cont := hasMorreyPairPotential_continuousOn hΦ
  let δ_rad : ℝ := (D / (16 * Real.pi * ρ₀)) ^ (1 / 3 : ℝ)
  have hδ_rad : 0 < δ_rad := by dsimp only [δ_rad]; positivity
  obtain ⟨r₁, hr₁⟩ := Metric.tendsto_atTop.mp hΦ_inf 1 zero_lt_one
  let Φ_ext : Space3 → ℝ := fun ζ ↦ if δ_rad ≤ ‖ζ‖ then max (Φ ‖ζ‖) 0 else 0
  have hΦ_ext_meas : Measurable Φ_ext :=
    (measurable_piecewise_Ici (((continuous_id.max continuous_const).comp_continuousOn
      hΦ_cont).mono fun _ hr ↦ hδ_rad.trans_le hr)).comp measurable_norm
  have hΦ_ext_nn : ∀ ζ : Space3, 0 ≤ Φ_ext ζ := fun ζ ↦ by
    dsimp only [Φ_ext]; split_ifs <;> positivity
  have hΦ_ext_int : Integrable Φ_ext := by
    refine integrable_radial_Ici_of_rpow_decay hs hδ_rad
      ((continuous_id.max continuous_const).comp_continuousOn hΦ_cont)
      (fun _ _ ↦ le_max_right _ _) ⟨max 1 r₁, fun r hr ↦ ?_⟩
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_left 1 r₁).trans hr)
    have hdist : |r ^ s * Φ r| < 1 := by
      simpa [Real.dist_eq] using hr₁ r ((le_max_right 1 r₁).trans hr)
    have hΦ_le : Φ r ≤ r ^ (-s) := by
      have hmul := mul_le_mul_of_nonneg_left (abs_lt.mp hdist).2.le
        (Real.rpow_pos_of_pos hr_pos (-s)).le
      rwa [mul_one, ← mul_assoc, ← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero,
        one_mul] at hmul
    exact max_le hΦ_le (Real.rpow_nonneg hr_pos.le _)
  let I_ext : ℝ := ∫ ζ : Space3, Φ_ext ζ
  have hI_nn : 0 ≤ I_ext := integral_nonneg hΦ_ext_nn
  let M_mk : ℝ := 4 * (ρ₀ / D) * I_ext + 1
  have hM_mk_pos : 0 < M_mk := by dsimp only [M_mk]; positivity
  let C_mk : ℝ := 2 * K * M_mk
  refine ⟨C_mk, by dsimp only [C_mk]; positivity,
    fun {N l k b R} hl1 hk hb hR_pos ↦ ?_⟩
  intro ε n
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hn_pos : 0 < n := by dsimp only [n]; linarith
  have hnk_pos : 0 < n - k := sub_pos.mpr hk
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε3 : (N : ℝ) * ε ^ 3 = (ρ₀ / D) * volume.real R := by
    dsimp only [ε]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
    field_simp [hN_pos.ne', hD.ne']
  let s_mk : ℝ := 1 + (b / n) * C_mk
  have hs_pos : 0 < s_mk := by dsimp only [s_mk]; positivity
  let b_low : ℝ := b / s_mk
  have hb_low_nn : 0 ≤ b_low := div_nonneg hb hs_pos.le
  let m' : ℕ := N - (l + 1)
  let S_nl := Set.pi Set.univ (fun _ : Fin (N - l) ↦ R)
  let S_m' := Set.pi Set.univ (fun _ : Fin m' ↦ R)
  obtain ⟨L_free, hL_free_nn, hL_free⟩ := morrey_pair_sum_lower_bound_rescaled hΦ
  have hW_lb_nl : ∀ᵐ y ∂(volume.restrict S_nl), -(K * ((N - l : ℕ) : ℝ) * L_free) ≤
      W_Nl_free K ε Φ y := by
    filter_upwards [ae_restrict_of_ae (ae_injective_config3 (N - l))] with y hy
    rw [W_Nl_free_def]
    exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (hL_free hε_pos _ y hy) hK)
  have hW_lb_m' : ∀ᵐ y' ∂(volume.restrict S_m'), -(K * (m' : ℝ) * L_free) ≤
      W_Nl_free K ε Φ y' := by
    filter_upwards [ae_restrict_of_ae (ae_injective_config3 m')] with y' hy'
    rw [W_Nl_free_def]
    exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (hL_free hε_pos _ y' hy') hK)
  have hint_nl := integrableOn_posPart_energy (aestronglyMeasurable_wFree K ε hΦ_cont hε_pos S_nl)
    hW_lb_nl (mul_nonneg (mul_nonneg hK (Nat.cast_nonneg _)) hL_free_nn)
    (div_nonneg hb_low_nn hn_pos.le) hnk_pos.le hR_pos
  have hint_m' := integrableOn_posPart_energy (aestronglyMeasurable_wFree K ε hΦ_cont hε_pos S_m')
    hW_lb_m' (mul_nonneg (mul_nonneg hK (Nat.cast_nonneg _)) hL_free_nn)
    (div_nonneg hb hn_pos.le) hnk_pos.le hR_pos
  let c0 : Fin (N - l) := ⟨0, by omega⟩
  obtain ⟨hG_prod_int, hFub⟩ := setIntegral_split_coord hl1 c0 hint_nl
    (G := fun z y' ↦ posPart (1 - (b_low / n) *
      (W_Nl_free K ε Φ y' + 2 * K * ∑ j : Fin m', Φ (‖z - y' j‖ / ε))) ^ (n - k))
    fun y ↦ by
      let e_fin : Fin (m' + 1) ≃ Fin (N - l) := finCongr (by omega)
      let c' : Fin (m' + 1) := e_fin.symm c0
      have hsp := wFree_add_wCross_split_coord c' K ε Φ Fin.elim0 (fun a ↦ y (e_fin a))
      rw [W_Nl_cross_def, omegaNl_def] at hsp
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero] at hsp
      have hcross_1 : W_Nl_cross K ε Φ (Fin.snoc Fin.elim0 (y (e_fin c')))
          (fun j ↦ y (e_fin (c'.succAbove j))) =
          2 * K * ∑ j : Fin m', Φ (‖y c0 - y (e_fin (c'.succAbove j))‖ / ε) := by
        rw [W_Nl_cross_def, Fin.sum_univ_one]
        have h0 : (0 : Fin 1) = Fin.last 0 := rfl
        rw [h0, Fin.snoc_last, show e_fin c' = c0 from e_fin.apply_symm_apply c0]
      have hfree_eq : W_Nl_free K ε Φ (fun a ↦ y (e_fin a)) = W_Nl_free K ε Φ y := by
        rw [W_Nl_free_def, W_Nl_free_def]; simp_rw [sum_univ_erase_ite_db]
        rw [← e_fin.sum_comp]; simp_rw [← e_fin.sum_comp, e_fin.injective.eq_iff]
      rw [hcross_1, hfree_eq] at hsp
      dsimp only; rw [hsp]
  let μR : Measure Space3 := volume.restrict R
  have hR_lt_top : volume R < ⊤ := volume_lt_top_of_real_pos hR_pos
  have : IsFiniteMeasure μR := ⟨by rw [Measure.restrict_apply_univ]; exact hR_lt_top⟩
  have hinner_ge : ∀ᵐ y' ∂(volume.restrict S_m'),
      (volume.real R / 2) * s_mk ^ (-(n - k)) *
          posPart (1 - (b / n) * W_Nl_free K ε Φ y') ^ (n - k) ≤
        ∫ z in R, posPart (1 - (b_low / n) *
          (W_Nl_free K ε Φ y' + 2 * K * ∑ j : Fin m', Φ (‖z - y' j‖ / ε))) ^ (n - k) := by
    filter_upwards [hG_prod_int.prod_left_ae] with y' hH_int
    let G_sum : Space3 → ℝ := fun z ↦ ∑ j : Fin m', Φ_ext (ε⁻¹ • (z - y' j))
    have hG_meas : Measurable G_sum :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        hΦ_ext_meas.comp (((measurable_id.sub measurable_const).const_smul ε⁻¹))
    have hG_int : IntegrableOn G_sum R :=
      integrable_finsetSum Finset.univ fun j _ ↦
        ((hΦ_ext_int.comp_smul (inv_ne_zero hε_pos.ne')).comp_sub_right (y' j)).integrableOn
    have hG_bound : ∫ z in R, G_sum z ≤ (ρ₀ / D) * I_ext * volume.real R := by
      rw [integral_finsetSum Finset.univ fun j _ ↦
        ((hΦ_ext_int.comp_smul (inv_ne_zero hε_pos.ne')).comp_sub_right (y' j)).integrableOn]
      calc ∑ j : Fin m', ∫ z in R, Φ_ext (ε⁻¹ • (z - y' j))
          ≤ ∑ _j : Fin m', (ε ^ 3 * I_ext) :=
            Finset.sum_le_sum fun j _ ↦ setIntegral_rescaled_kernel_le hΦ_ext_int hΦ_ext_nn
              hε_pos R (y' j)
        _ = (m' : ℝ) * ε ^ 3 * I_ext := by simp [mul_assoc]
        _ ≤ (N : ℝ) * ε ^ 3 * I_ext := by
            have hmN : (m' : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N (l + 1)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hmN (pow_nonneg hε_pos.le 3)) hI_nn
        _ = (ρ₀ / D) * I_ext * volume.real R := by rw [hε3]; ring
    let E1 : Set Space3 := {z : Space3 | M_mk ≤ G_sum z}
    have hE1_meas : MeasurableSet E1 := measurableSet_le measurable_const hG_meas
    have hE1_vol : μR.real E1 ≤ volume.real R / 4 := by
      have hind_le : ∀ z : Space3, E1.indicator (fun _ ↦ M_mk) z ≤ G_sum z := fun z ↦ by
        by_cases hz : z ∈ E1
        · rw [Set.indicator_of_mem hz]; exact hz
        · rw [Set.indicator_of_notMem hz]
          exact Finset.sum_nonneg fun _ _ ↦ hΦ_ext_nn _
      have hind_int : Integrable (E1.indicator (fun _ ↦ M_mk)) μR :=
        (integrable_const M_mk).indicator hE1_meas
      have hint_ind := integral_mono hind_int hG_int hind_le
      rw [integral_indicator hE1_meas, setIntegral_const, smul_eq_mul] at hint_ind
      have h1 : μR.real E1 * M_mk ≤ (volume.real R / 4) * M_mk :=
        hint_ind.trans (by dsimp only [M_mk]; nlinarith [hR_pos, hI_nn])
      exact le_of_mul_le_mul_right h1 hM_mk_pos
    let E2 : Set Space3 := ⋃ j : Fin m', Metric.ball (y' j) (δ_rad * ε)
    have hE2_meas : MeasurableSet E2 := MeasurableSet.iUnion fun _ ↦ measurableSet_ball
    have hE2_vol : μR.real E2 ≤ volume.real R / 4 := by
      have h_u : μR E2 ≤ ∑ j : Fin m', volume (Metric.ball (y' j) (δ_rad * ε)) :=
        (Measure.restrict_apply_le R E2).trans (measure_iUnion_fintype_le volume _)
      have hball_eq : ∀ j : Fin m', volume (Metric.ball (y' j) (δ_rad * ε)) =
          ENNReal.ofReal ((δ_rad * ε) ^ 3 * (Real.pi * 4 / 3)) := fun j ↦ by
        rw [EuclideanSpace.volume_ball_fin_three,
          ← ENNReal.ofReal_pow (mul_pos hδ_rad hε_pos).le,
          ← ENNReal.ofReal_mul (pow_nonneg (mul_pos hδ_rad hε_pos).le 3)]
      simp_rw [hball_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_nsmul, nsmul_eq_mul] at h_u
      have hreal_le := (ENNReal.toReal_le_toReal (measure_ne_top μR E2) ENNReal.ofReal_ne_top).mpr
        h_u
      rw [← Measure.real_def, ENNReal.toReal_ofReal (by positivity)] at hreal_le
      have hδ3 : δ_rad ^ 3 = D / (16 * Real.pi * ρ₀) := by
        dsimp only [δ_rad]
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
        norm_num
      have hcalc : (m' : ℝ) * ((δ_rad * ε) ^ 3 * (Real.pi * 4 / 3)) ≤ volume.real R / 4 := by
        have hmN : (m' : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N (l + 1)
        calc (m' : ℝ) * ((δ_rad * ε) ^ 3 * (Real.pi * 4 / 3))
            ≤ (N : ℝ) * ((δ_rad * ε) ^ 3 * (Real.pi * 4 / 3)) :=
              mul_le_mul_of_nonneg_right hmN (by positivity)
          _ = δ_rad ^ 3 * ((N : ℝ) * ε ^ 3) * (Real.pi * 4 / 3) := by ring
          _ = (D / (16 * Real.pi * ρ₀)) * ((ρ₀ / D) * volume.real R) * (Real.pi * 4 / 3) := by
              rw [hδ3, hε3]
          _ = volume.real R / 12 := by
              field_simp [Real.pi_pos.ne', hρ₀.ne', hD.ne']; ring
          _ ≤ volume.real R / 4 := by linarith
      exact hreal_le.trans hcalc
    let B_bad : Set Space3 := E1 ∪ E2
    have hB_meas : MeasurableSet B_bad := hE1_meas.union hE2_meas
    have hcompl_ge : volume.real R / 2 ≤ μR.real (B_badᶜ) := by
      have hbad_le : μR.real B_bad ≤ volume.real R / 2 :=
        (measureReal_union_le E1 E2).trans (by linarith)
      have hsum_compl : μR.real B_bad + μR.real (B_badᶜ) = volume.real R := by
        have h1 := measure_add_measure_compl (μ := μR) hB_meas
        have h2 := congrArg ENNReal.toReal h1
        rwa [ENNReal.toReal_add (measure_ne_top μR _) (measure_ne_top μR _),
          Measure.restrict_apply_univ, ← Measure.real_def, ← Measure.real_def,
          ← Measure.real_def] at h2
      linarith
    let c_val : ℝ := s_mk ^ (-(n - k)) *
      posPart (1 - (b / n) * W_Nl_free K ε Φ y') ^ (n - k)
    have hc_nn : 0 ≤ c_val :=
      mul_nonneg (Real.rpow_nonneg hs_pos.le _) (Real.rpow_nonneg (posPart_nonneg _) _)
    let H_fn : Space3 → ℝ := fun z ↦ posPart (1 - (b_low / n) *
      (W_Nl_free K ε Φ y' + 2 * K * ∑ j : Fin m', Φ (‖z - y' j‖ / ε))) ^ (n - k)
    have hind_le : ∀ z : Space3, (B_badᶜ).indicator (fun _ ↦ c_val) z ≤ H_fn z := fun z ↦ by
      by_cases hz : z ∈ B_badᶜ
      · rw [Set.indicator_of_mem hz]
        have hz1 : z ∉ E1 := fun h ↦ hz (Or.inl h)
        have hz2 : z ∉ E2 := fun h ↦ hz (Or.inr h)
        have hsum_le : ∑ j : Fin m', Φ (‖z - y' j‖ / ε) ≤ G_sum z := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hj_ball : z ∉ Metric.ball (y' j) (δ_rad * ε) :=
            fun h ↦ hz2 (Set.mem_iUnion.mpr ⟨j, h⟩)
          have hdist : δ_rad * ε ≤ ‖z - y' j‖ := by
            simpa [Metric.mem_ball, dist_eq_norm] using hj_ball
          have hnorm_ge : δ_rad ≤ ‖ε⁻¹ • (z - y' j)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hε_pos).le, inv_mul_eq_div]
            exact (le_div_iff₀ hε_pos).mpr hdist
          have hnorm_eq : ‖ε⁻¹ • (z - y' j)‖ = ‖z - y' j‖ / ε := by
            rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hε_pos).le, inv_mul_eq_div]
          dsimp only [Φ_ext]
          rw [ite_eq_left hnorm_ge, hnorm_eq]
          exact le_max_left _ _
        have hG_lt : G_sum z < M_mk := not_le.mp hz1
        have hcross_le : 2 * K * ∑ j : Fin m', Φ (‖z - y' j‖ / ε) ≤ C_mk := by
          dsimp only [C_mk]
          exact mul_le_mul_of_nonneg_left (hsum_le.trans hG_lt.le) (by positivity)
        have hlin_id : s_mk⁻¹ * (1 - (b / n) * W_Nl_free K ε Φ y') =
            1 - (b_low / n) * (W_Nl_free K ε Φ y' + C_mk) := by
          apply mul_left_cancel₀ hs_pos.ne'
          have hb_low_eq : s_mk * b_low = b := mul_div_cancel₀ b hs_pos.ne'
          rw [mul_inv_cancel_left₀ hs_pos.ne']
          calc 1 - (b / n) * W_Nl_free K ε Φ y'
              = s_mk - ((s_mk * b_low) / n) * (W_Nl_free K ε Φ y' + C_mk) := by
                rw [hb_low_eq]; dsimp only [s_mk]; ring
            _ = s_mk * (1 - (b_low / n) * (W_Nl_free K ε Φ y' + C_mk)) := by ring
        have harg_le : s_mk⁻¹ * (1 - (b / n) * W_Nl_free K ε Φ y') ≤
            1 - (b_low / n) * (W_Nl_free K ε Φ y' + 2 * K * ∑ j : Fin m', Φ (‖z - y' j‖ / ε)) := by
          rw [hlin_id]
          have hmul := mul_le_mul_of_nonneg_left
            (add_le_add_left hcross_le (W_Nl_free K ε Φ y')) (div_nonneg hb_low_nn hn_pos.le)
          linarith
        have hpos_le : s_mk⁻¹ * posPart (1 - (b / n) * W_Nl_free K ε Φ y') ≤
            posPart (1 - (b_low / n) *
              (W_Nl_free K ε Φ y' + 2 * K * ∑ j : Fin m', Φ (‖z - y' j‖ / ε))) := by
          rw [posPart_def, posPart_def, mul_max_of_nonneg _ _ (inv_pos.mpr hs_pos).le, mul_zero]
          exact max_le_max_right 0 harg_le
        have hrpow_le := Real.rpow_le_rpow
          (mul_nonneg (inv_pos.mpr hs_pos).le (posPart_nonneg _)) hpos_le hnk_pos.le
        rw [Real.mul_rpow (inv_pos.mpr hs_pos).le (posPart_nonneg _),
          Real.inv_rpow hs_pos.le, ← Real.rpow_neg hs_pos.le] at hrpow_le
        exact hrpow_le
      · rw [Set.indicator_of_notMem hz]
        exact Real.rpow_nonneg (posPart_nonneg _) _
    have hint_ind := integral_mono ((integrable_const c_val).indicator hB_meas.compl)
      hH_int hind_le
    rw [integral_indicator hB_meas.compl, setIntegral_const, smul_eq_mul] at hint_ind
    exact le_of_eq_of_le (by dsimp only [c_val]; ring)
      ((mul_le_mul_of_nonneg_right hcompl_ge hc_nn).trans hint_ind)
  let G_fn : Space3 → Config3 m' → ℝ := fun z y' ↦
    posPart (1 - (b_low / n) *
      (W_Nl_free K ε Φ y' + 2 * K * ∑ j : Fin m', Φ (‖z - y' j‖ / ε))) ^ (n - k)
  have houter_int : Integrable (fun y' : Config3 m' ↦ ∫ z in R, G_fn z y')
      (volume.restrict S_m') :=
    hG_prod_int.integral_norm_prod_right.congr (Eventually.of_forall fun y' ↦
      integral_congr_ae (Eventually.of_forall fun z ↦
        Real.norm_of_nonneg (Real.rpow_nonneg (posPart_nonneg _) _)))
  have hG_unc : Integrable (Function.uncurry G_fn)
      ((volume.restrict R).prod (volume.restrict S_m')) :=
    hG_prod_int.congr (Eventually.of_forall fun ⟨z, y'⟩ ↦
      (Function.uncurry_apply_pair G_fn z y').symm)
  have hswap := integral_integral_swap hG_unc
  have hint_m'_le : (volume.real R / 2) * s_mk ^ (-(n - k)) *
      ∫ y' in S_m', posPart (1 - (b / n) * W_Nl_free K ε Φ y') ^ (n - k) ≤
      ∫ y in S_nl, posPart (1 - (b_low / n) * W_Nl_free K ε Φ y) ^ (n - k) := by
    rw [hFub, hswap, ← integral_const_mul]
    exact integral_mono_ae (hint_m'.const_mul _) houter_int hinner_ge
  have hvol_split : volume.real R ^ (-((m' : ℕ) : ℝ)) =
      volume.real R * volume.real R ^ (-((N - l : ℕ) : ℝ)) := by
    have hm_eq : -((m' : ℕ) : ℝ) = 1 + (-((N - l : ℕ) : ℝ)) := by
      have hnl : (N - l : ℕ) = m' + 1 := by omega
      rw [hnl, Nat.cast_add, Nat.cast_one]; ring
    rw [hm_eq, Real.rpow_add hR_pos, Real.rpow_one]
  have hs_cancel : s_mk ^ (n - k) * s_mk ^ (-(n - k)) = 1 := by
    rw [← Real.rpow_add hs_pos, add_neg_cancel, Real.rpow_zero]
  rw [C_Nkl_pow_def, C_Nkl_pow_def]
  change volume.real R ^ (-((m' : ℕ) : ℝ)) *
      (∫ y' in S_m', posPart (1 - (b / n) * W_Nl_free K ε Φ y') ^ (n - k)) ≤
    2 * s_mk ^ (n - k) * (volume.real R ^ (-((N - l : ℕ) : ℝ)) *
      ∫ y in S_nl, posPart (1 - (b_low / n) * W_Nl_free K ε Φ y) ^ (n - k))
  have hmul := mul_le_mul_of_nonneg_left hint_m'_le
    (by positivity : 0 ≤ 2 * s_mk ^ (n - k) * volume.real R ^ (-((N - l : ℕ) : ℝ)))
  have hlhs_eq : 2 * s_mk ^ (n - k) * volume.real R ^ (-((N - l : ℕ) : ℝ)) *
      ((volume.real R / 2) * s_mk ^ (-(n - k)) *
        ∫ y' in S_m', posPart (1 - (b / n) * W_Nl_free K ε Φ y') ^ (n - k)) =
      volume.real R ^ (-((m' : ℕ) : ℝ)) *
        ∫ y' in S_m', posPart (1 - (b / n) * W_Nl_free K ε Φ y') ^ (n - k) := by
    rw [hvol_split]
    calc 2 * s_mk ^ (n - k) * volume.real R ^ (-((N - l : ℕ) : ℝ)) *
          ((volume.real R / 2) * s_mk ^ (-(n - k)) *
            ∫ y' in S_m', posPart (1 - (b / n) * W_Nl_free K ε Φ y') ^ (n - k))
        = (s_mk ^ (n - k) * s_mk ^ (-(n - k))) *
            (volume.real R * volume.real R ^ (-((N - l : ℕ) : ℝ)) *
              ∫ y' in S_m', posPart (1 - (b / n) * W_Nl_free K ε Φ y') ^ (n - k)) := by ring
      _ = _ := by rw [hs_cancel, one_mul]
  linarith

/-! ### 3. Gradient Definitions `(6.32)` and Shifted Exponent Squeeze Helpers -/

/-- Continuous linear embedding sending `v : Space3` to `h ↦ ⟪v, h i⟫_ℝ` on `Fin l → Space3`. -/
def embedDualCoord {l : ℕ} (i : Fin l) : Space3 →L[ℝ] ((Fin l → Space3) →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (innerSL ℝ v).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l ↦ Space3) i)
      map_add' := fun u v ↦ by ext h; simp
      map_smul' := fun c v ↦ by ext h; simp }
    1 fun v ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0 ≤ 1 * ‖v‖) fun h ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, innerSL_apply_apply, one_mul]
      exact (norm_inner_le_norm v (h i)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm h i) (norm_nonneg v))

theorem embedDualCoord_apply {l : ℕ} (i : Fin l) (v : Space3) (h : Fin l → Space3) :
    embedDualCoord i v h = ⟪v, h i⟫_ℝ := by
  unfold embedDualCoord; simp

theorem norm_embedDualCoord_le {l : ℕ} (i : Fin l) : ‖embedDualCoord i‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Relative-coordinate gradient vector `∇_{ξ_i} (D_{Nkl}^{n-k})(x, ξ; b)` corresponding to the
numerator of `(6.32)`. -/
def gradXi_D_Nkl_pow (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ Φ' : ℝ → ℝ) (R : Set Space3)
    (x : Space3) (ξ : Fin l → Space3) (b : ℝ) (i : Fin l) : Space3 :=
  let n : ℝ := 3 * (N : ℝ) / 2
  let x₀ : Config3 l := fun j ↦ x + ε • ξ j
  (-2 * K * b * (1 - k / n) * ((N - l : ℕ) : ℝ) *
    volume.real R ^ (-((N - l : ℕ) : ℝ))) •
    ∫ z in R,
      (∫ y' : Config3 (N - (l + 1)) in Set.pi Set.univ (fun _ ↦ R),
        posPart (1 - (b / n) * omegaNl K ε Φ x₀ z -
          (b / n) * W_Nl_free K ε Φ y' -
          (b / n) * W_Nl_cross K ε Φ (Fin.snoc x₀ z) y') ^ (n - k - 1)) •
      ((Φ' (‖x₀ i - z‖ / ε) * ‖x₀ i - z‖⁻¹) • (x₀ i - z))

theorem gradXi_D_Nkl_pow_def (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ Φ' : ℝ → ℝ) (R : Set Space3)
    (x : Space3) (ξ : Fin l → Space3) (b : ℝ) (i : Fin l) :
    gradXi_D_Nkl_pow N k l K ε Φ Φ' R x ξ b i =
      let n : ℝ := 3 * (N : ℝ) / 2
      let x₀ : Config3 l := fun j ↦ x + ε • ξ j
      (-2 * K * b * (1 - k / n) * ((N - l : ℕ) : ℝ) *
        volume.real R ^ (-((N - l : ℕ) : ℝ))) •
        ∫ z in R,
          (∫ y' : Config3 (N - (l + 1)) in Set.pi Set.univ (fun _ ↦ R),
            posPart (1 - (b / n) * omegaNl K ε Φ x₀ z -
              (b / n) * W_Nl_free K ε Φ y' -
              (b / n) * W_Nl_cross K ε Φ (Fin.snoc x₀ z) y') ^ (n - k - 1)) •
          ((Φ' (‖x₀ i - z‖ / ε) * ‖x₀ i - z‖⁻¹) • (x₀ i - z)) := by
  unfold gradXi_D_Nkl_pow; rfl

/-- Relative-coordinate gradient vector `g_{Nkl, i}(x, ξ; b) : Space3` (`(6.32)`, lines 2402–2429).
Note: `(6.32)` prints `(x_{l+1}^α - x_i^α) / |x_{l+1} - x_i|` while `(6.37)` prints
`(ξ_i^α - ξ_l^α) / |ξ_i - ξ_l|`; differentiating `1 - (b/n) W_{Nl}^*` wrt `ξ_i` (`x_i = x + ε ξ_i`)
yields `-2 K b (1 - k/n)` paired with `(x_i - x_{l+1}) / ‖x_i - x_{l+1}‖` (matching `(6.37)`). -/
def gradXi_g_Nkl (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ Φ' : ℝ → ℝ) (R : Set Space3)
    (x : Space3) (ξ : Fin l → Space3) (b : ℝ) (i : Fin l) : Space3 :=
  ((C_Nkl N (5 / 2) l K ε Φ R b) ^ (-(3 * (N : ℝ) / 2 - k))) •
    gradXi_D_Nkl_pow N k l K ε Φ Φ' R x ξ b i

theorem gradXi_g_Nkl_def (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ Φ' : ℝ → ℝ) (R : Set Space3)
    (x : Space3) (ξ : Fin l → Space3) (b : ℝ) (i : Fin l) :
    gradXi_g_Nkl N k l K ε Φ Φ' R x ξ b i =
      ((C_Nkl N (5 / 2) l K ε Φ R b) ^ (-(3 * (N : ℝ) / 2 - k))) •
        gradXi_D_Nkl_pow N k l K ε Φ Φ' R x ξ b i := by
  unfold gradXi_g_Nkl; rfl

theorem D_Nkl_pow_squeeze_db {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (l : ℕ) :
    ∃ L_D ≥ 0,
      (∀ {N : ℕ} {K ε : ℝ} {R : Set Space3} (x₀ : Config3 l),
        1 ≤ N → l ≤ N → 0 ≤ K → 0 < ε →
        ∀ᵐ y ∂(volume.restrict (Set.pi Set.univ (fun _ : Fin (N - l) ↦ R))),
          -((N : ℝ) * K * L_D) ≤ W_Nl_free K ε Φ y + W_Nl_cross K ε Φ x₀ y) ∧
      (∀ {N : ℕ} {k₁ k₂ K ε b : ℝ} {R : Set Space3} (x₀ : Config3 l),
        1 ≤ N → l ≤ N → k₁ ≤ k₂ → k₂ < 3 * (N : ℝ) / 2 → 0 ≤ K → 0 < ε → 0 ≤ b →
        0 < volume.real R →
        D_Nkl_pow N k₁ l K ε Φ R x₀ b ≤
          (1 + (2 / 3) * b * K * L_D) ^ (k₂ - k₁) * D_Nkl_pow N k₂ l K ε Φ R x₀ b) := by
  obtain ⟨L_D, hLD_nn, hW_lb_gen⟩ := D_Nkl_uniform_lower_const_exp hΦ l
  refine ⟨L_D, hLD_nn, hW_lb_gen, fun {N k₁ k₂ K ε b R} x₀ hN hl hk₁₂ hk₂ hK hε hb hR_pos ↦ ?_⟩
  let m : ℕ := N - l
  let S : Set (Config3 m) := Set.pi Set.univ (fun _ : Fin m ↦ R)
  let n : ℝ := 3 * (N : ℝ) / 2
  have hn_pos : 0 < n := by have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; dsimp only [n]; linarith
  let A : ℝ := 1 + (2 / 3) * b * K * L_D
  have hW_lb := hW_lb_gen (R := R) x₀ hN hl hK hε
  have hcont := hasMorreyPairPotential_continuousOn hΦ
  have hW_meas := (aestronglyMeasurable_wFree K ε hcont hε S).add
    (aestronglyMeasurable_wCross K ε hcont hε x₀ S)
  have hint1 : Integrable (fun y ↦
      posPart (1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ x₀ y) ^ (n - k₁))
      (volume.restrict S) :=
    (integrableOn_posPart_energy hW_meas hW_lb (by positivity)
      (div_nonneg hb hn_pos.le) (p := n - k₁) (by dsimp only [n]; linarith) hR_pos).congr
      (Eventually.of_forall fun y ↦ congrArg (fun t ↦ posPart t ^ (n - k₁))
        (by dsimp only [Pi.add_apply]; ring))
  have hint2 : Integrable (fun y ↦
      posPart (1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ x₀ y) ^ (n - k₂))
      (volume.restrict S) :=
    (integrableOn_posPart_energy hW_meas hW_lb (by positivity)
      (div_nonneg hb hn_pos.le) (p := n - k₂) (by dsimp only [n]; linarith) hR_pos).congr
      (Eventually.of_forall fun y ↦ congrArg (fun t ↦ posPart t ^ (n - k₂))
        (by dsimp only [Pi.add_apply]; ring))
  have hae : ∀ᵐ y ∂(volume.restrict S),
      posPart (1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ x₀ y) ^ (n - k₁) ≤
        A ^ (k₂ - k₁) *
          posPart (1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ x₀ y) ^
            (n - k₂) := by
    filter_upwards [hW_lb] with y hy
    let u : ℝ := posPart (1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ x₀ y)
    have hu_nn : 0 ≤ u := posPart_nonneg _
    have hu_le : u ≤ A := by
      dsimp only [u, A]; rw [posPart_def]
      have h1 := mul_le_mul_of_nonneg_left hy (div_nonneg hb hn_pos.le)
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcalc : (b / n) * ((N : ℝ) * K * L_D) = (2 / 3) * b * K * L_D := by
        dsimp only [n]; field_simp [hN_ne]
      exact max_le (by linarith) (by positivity)
    rcases hu_nn.eq_or_lt with hu0 | hu_pos
    · change u ^ (n - k₁) ≤ A ^ (k₂ - k₁) * u ^ (n - k₂)
      rw [← hu0, Real.zero_rpow (by dsimp only [n]; linarith),
        Real.zero_rpow (by dsimp only [n]; linarith), mul_zero]
    · have hexp : n - k₁ = (k₂ - k₁) + (n - k₂) := by ring
      change u ^ (n - k₁) ≤ A ^ (k₂ - k₁) * u ^ (n - k₂)
      rw [hexp, Real.rpow_add hu_pos]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu_nn hu_le (sub_nonneg.mpr hk₁₂))
        (Real.rpow_nonneg hu_nn _)
  have hint_le := (integral_mono_ae hint1 (hint2.const_mul _) hae).trans_eq
    (integral_const_mul _ _)
  rw [D_Nkl_pow_def, D_Nkl_pow_def]
  exact (mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hR_pos.le _)).trans_eq (by ring)

theorem b_double_shift_bound {B₀ n C_om C_mk ω_val : ℝ} (hB₀ : 0 < B₀) (hn : 0 < n)
    (_hC_om : 0 ≤ C_om) (hC_mk : 0 ≤ C_mk) (hω_lb : -C_om ≤ ω_val) (hω_ub : ω_val ≤ 0) :
    let s_om := 1 - (B₀ / n) * ω_val
    let B' := B₀ / s_om
    let s_mk := 1 + (B' / n) * C_mk
    let B'' := B' / s_mk
    1 ≤ s_om ∧ s_om ≤ 1 + (B₀ / n) * C_om ∧
    0 < B' ∧ B' ≤ B₀ ∧ B₀ - B' ≤ (B₀ ^ 2 * C_om) / n ∧
    0 < B'' ∧ B'' ≤ B₀ ∧ 0 ≤ B₀ - B'' ∧ B₀ - B'' ≤ (B₀ ^ 2 * C_om + B₀ ^ 2 * C_mk) / n := by
  intro s_om B' s_mk B''
  have hs_om_ge1 : 1 ≤ s_om := by
    dsimp only [s_om]
    have : (B₀ / n) * ω_val ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hB₀.le hn.le) hω_ub
    linarith
  have hs_om_pos : 0 < s_om := zero_lt_one.trans_le hs_om_ge1
  have hs_om_ub : s_om ≤ 1 + (B₀ / n) * C_om := by
    dsimp only [s_om]
    have := mul_le_mul_of_nonneg_left hω_lb (div_nonneg hB₀.le hn.le)
    linarith
  have hB'_pos : 0 < B' := div_pos hB₀ hs_om_pos
  have hB'_le : B' ≤ B₀ := div_le_self hB₀.le hs_om_ge1
  have hB'_diff : B₀ - B' ≤ (B₀ ^ 2 * C_om) / n := by
    have h1 : B₀ - B' = B₀ * (s_om - 1) / s_om := by
      dsimp only [B']; field_simp [hs_om_pos.ne']
    rw [h1]
    calc B₀ * (s_om - 1) / s_om
        ≤ B₀ * (s_om - 1) := div_le_self (mul_nonneg hB₀.le (by linarith)) hs_om_ge1
      _ ≤ B₀ * ((B₀ / n) * C_om) := mul_le_mul_of_nonneg_left (by linarith) hB₀.le
      _ = (B₀ ^ 2 * C_om) / n := by ring
  have hs_mk_ge1 : 1 ≤ s_mk :=
    le_add_of_nonneg_right (mul_nonneg (div_nonneg hB'_pos.le hn.le) hC_mk)
  have hs_mk_pos : 0 < s_mk := zero_lt_one.trans_le hs_mk_ge1
  have hB''_pos : 0 < B'' := div_pos hB'_pos hs_mk_pos
  have hB''_le_B' : B'' ≤ B' := div_le_self hB'_pos.le hs_mk_ge1
  have hB''_le : B'' ≤ B₀ := hB''_le_B'.trans hB'_le
  have hB''_diff_B' : B' - B'' ≤ (B₀ ^ 2 * C_mk) / n := by
    have h1 : B' - B'' = B' * (s_mk - 1) / s_mk := by
      dsimp only [B'']; field_simp [hs_mk_pos.ne']
    rw [h1]
    calc B' * (s_mk - 1) / s_mk
        ≤ B' * (s_mk - 1) := div_le_self (mul_nonneg hB'_pos.le (by linarith)) hs_mk_ge1
      _ = B' * ((B' / n) * C_mk) := by dsimp only [s_mk]; ring
      _ ≤ B₀ * ((B₀ / n) * C_mk) := by
          have hsq : B' * B' ≤ B₀ * B₀ := mul_le_mul hB'_le hB'_le hB'_pos.le hB₀.le
          calc B' * ((B' / n) * C_mk) = (B' * B') * (C_mk / n) := by ring
            _ ≤ (B₀ * B₀) * (C_mk / n) := mul_le_mul_of_nonneg_right hsq (div_nonneg hC_mk hn.le)
            _ = B₀ * ((B₀ / n) * C_mk) := by ring
      _ = (B₀ ^ 2 * C_mk) / n := by ring
  exact ⟨hs_om_ge1, hs_om_ub, hB'_pos, hB'_le, hB'_diff, hB''_pos, hB''_le, by linarith,
    by rw [add_div]; linarith⟩

end Papers.arxiv_2608_10612
