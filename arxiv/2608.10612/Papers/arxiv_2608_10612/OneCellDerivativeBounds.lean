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

public import Papers.arxiv_2608_10612.OneCellDerivativeIdentities

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Relative-Coordinate Derivative Identities `(6.32)` and Uniform Bounds `(6.33)`–`(6.37)`

Formalization of equations `(6.32)`–`(6.34)` and `(6.36)`–`(6.37)` (Section 6.2, lines 2399–2518)
of *Morrey's Derivation of Hydrodynamics from Statistical Mechanics: A Modern Exposition*
(`arXiv:2608.10612v1`) under standard Lean axioms:

1. **Exact Fréchet derivative `(6.32)`**:
   * `gradXi_D_Nkl_pow`, `gradXi_g_Nkl`: vector-valued relative-coordinate gradients matching
     `(6.32)`.
   * `hasFDerivAt_D_Nkl_pow_xi`, `hasFDerivAt_g_Nkl_xi`: exact Fréchet derivative of
     `ξ ↦ g_{Nkl}(x, ξ; b)` at every `ξ : Fin l → Space3`.
2. **Uniform relative-coordinate gradient bound `(6.33)`–`(6.37)`**:
   * `fderiv_g_Nkl_xi_uniform_bound`: uniform bound on
     `‖fderiv ℝ (ξ' ↦ g_{N,k₁,l}(x, ξ'; B₀)) ξ‖` across `(x, ξ) ∈ Gx ×ˢ Gξ` under `(6.3)` at
     `l + 1`.

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 6.2, lines 2399–2518):
  - `(6.32)`: `hasFDerivAt_D_Nkl_pow_xi`, `hasFDerivAt_g_Nkl_xi`.
  - `(6.33)`–`(6.34)`, `(6.36)`–`(6.37)`: `fderiv_g_Nkl_xi_uniform_bound`.

## Formalization notes

* Equation `(6.32)` (lines 2405–2420) prints `-2 K B₀ (1 - k/n)` together with
  `(x_{l+1}^α - x_i^α) / |x_{l+1} - x_i|`, whereas differentiating `1 - (B₀/n) W_{Nl}^*` wrt `ξ_i`
  (`x_i = x + ε ξ_i`) gives `-2 K B₀ (1 - k/n)` paired with `(x_i - x_{l+1}) / ‖x_i - x_{l+1}‖`
  (matching `ξ_i - ξ_l` in `(6.37)`), and replaces `C_{N,k,0}` by `C_{N,k₀,l}` (`k₀ = 5/2`).
-/

public section

noncomputable section

open Bornology Filter Finset MeasureTheory Metric Real Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

/-! ### 1. Relative-Coordinate Derivative Identities `(6.32)` -/

private lemma hasFDerivAt_norm_ne_zero_db {y : Space3} (hy : y ≠ 0) :
    HasFDerivAt (fun v : Space3 ↦ ‖v‖) ((‖y‖⁻¹) • innerSL ℝ y) y := by
  have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hcomp := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')).comp_hasFDerivAt y
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  refine (hcomp.congr_of_eventuallyEq
    (Eventually.of_forall fun v ↦ (Real.sqrt_sq (norm_nonneg v)).symm)).congr_fderiv ?_
  ext w
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    innerSL_apply_apply, Real.sqrt_sq hpos.le]
  have hn : ‖y‖ ≠ 0 := hpos.ne'; field_simp [hn]

private lemma norm_inv_smul_le_one_db (v : Space3) : ‖(‖v‖⁻¹) • v‖ ≤ 1 := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Exact Fréchet derivative of `ξ ↦ D_{Nkl}^{n-k}(x + ε • ξ; b)` at every `ξ₀ : Fin l → Space3`
whenever `1 < 3 N / 2 - k`. -/
theorem hasFDerivAt_D_Nkl_pow_xi {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l : ℕ} {k K ε b : ℝ} {R : Set Space3}
    (hN : 1 ≤ N) (hl : l ≤ N) (hnk : 1 < 3 * (N : ℝ) / 2 - k) (hK : 0 ≤ K) (hε : 0 < ε)
    (hb : 0 ≤ b) (hR_pos : 0 < volume.real R) (x : Space3) (ξ₀ : Fin l → Space3) :
    HasFDerivAt (fun ξ' : Fin l → Space3 ↦ D_Nkl_pow N k l K ε Φ R (fun j ↦ x + ε • ξ' j) b)
      (∑ i : Fin l, embedDualCoord i (gradXi_D_Nkl_pow N k l K ε Φ Φ' R x ξ₀ b i)) ξ₀ := by
  let n : ℝ := 3 * (N : ℝ) / 2
  have hn_pos : 0 < n := by have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; dsimp only [n]; linarith
  have hnk1_pos : 0 < n - k - 1 := by dsimp only [n]; linarith
  rcases hK.eq_or_lt with rfl | hK_pos
  · have hconst : (fun ξ' : Fin l → Space3 ↦ D_Nkl_pow N k l 0 ε Φ R (fun j ↦ x + ε • ξ' j) b) =
        fun _ ↦ D_Nkl_pow N k l 0 ε Φ R (fun j ↦ x + ε • ξ₀ j) b := by
      ext ξ'; rw [D_Nkl_pow_def, D_Nkl_pow_def]; dsimp only; congr 1
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [W_Nl_cross_def, W_Nl_cross_def, mul_zero, zero_mul, zero_mul]
    rw [hconst]; refine (hasFDerivAt_const _ ξ₀).congr_fderiv (Eq.symm (Finset.sum_eq_zero
      fun i _ ↦ by rw [gradXi_D_Nkl_pow_def]; dsimp only; simp))
  rcases hb.eq_or_lt with rfl | hb_pos
  · have hconst : (fun ξ' : Fin l → Space3 ↦ D_Nkl_pow N k l K ε Φ R (fun j ↦ x + ε • ξ' j) 0) =
        fun _ ↦ D_Nkl_pow N k l K ε Φ R (fun j ↦ x + ε • ξ₀ j) 0 := by
      ext ξ'; rw [D_Nkl_pow_def, D_Nkl_pow_def]; dsimp only; congr 1
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only; simp only [zero_div, zero_mul]
    rw [hconst]; refine (hasFDerivAt_const _ ξ₀).congr_fderiv (Eq.symm (Finset.sum_eq_zero
      fun i _ ↦ by rw [gradXi_D_Nkl_pow_def]; dsimp only; simp))
  rcases eq_or_lt_of_le hl with rfl | hl_lt
  · have hconst : (fun ξ' : Fin l → Space3 ↦ D_Nkl_pow l k l K ε Φ R (fun j ↦ x + ε • ξ' j) b) =
        fun _ ↦ D_Nkl_pow l k l K ε Φ R (fun j ↦ x + ε • ξ₀ j) b := by
      ext ξ'; rw [D_Nkl_pow_def, D_Nkl_pow_def]; dsimp only; congr 1
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [W_Nl_cross_def, W_Nl_cross_def]
      have h0 : ∀ g : Fin l → Fin (l - l) → ℝ, (∑ a, ∑ c, g a c) = 0 := fun _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun c _ ↦ absurd c.isLt (by omega)
      rw [h0, h0]
    rw [hconst]; refine (hasFDerivAt_const _ ξ₀).congr_fderiv (Eq.symm (Finset.sum_eq_zero
      fun i _ ↦ by rw [gradXi_D_Nkl_pow_def]; dsimp only; simp))
  have hl1 : l + 1 ≤ N := hl_lt
  let m_free : ℕ := N - l; let m' : ℕ := N - (l + 1)
  let S_nl : Set (Config3 m_free) := Set.pi Set.univ (fun _ : Fin m_free ↦ R)
  let μ : Measure (Config3 m_free) := volume.restrict S_nl
  have h_fin_μ := fact_volume_pi_lt_top m_free hR_pos
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact h_fin_μ.out⟩
  obtain ⟨hs, _, hΦ_deriv, hΦ'_cont, hΦ_zero, _, hΦ'_inf, _, _⟩ :=
    (hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ
  have hΦ_cont := hasMorreyPairPotential_continuousOn hΦ
  obtain ⟨m_bd, hm_bd_nn, hm_bd⟩ := hasMorreyPairPotential_bddBelow hΦ
  obtain ⟨L_free, hL_free_nn, hL_free⟩ := morrey_pair_sum_lower_bound_rescaled hΦ
  let M_cut : ℝ := (n / (2 * K * b)) * (2 + (b / n) * (K * (m_free : ℝ) * L_free)) +
    ((l * m_free : ℕ) : ℝ) * m_bd + 1
  have hM_cut_pos : 0 < M_cut := by dsimp only [M_cut]; positivity
  obtain ⟨δ_cut, hδ_cut, hδ_cut_sub⟩ :=
    (nhdsGT_basis_Ioc (0 : ℝ)).mem_iff.mp (hΦ_zero (eventually_ge_atTop M_cut))
  let r_cut : ℝ := min (δ_cut / 3) (1 / 3)
  have hr_cut : 0 < r_cut := lt_min (by positivity) (by norm_num)
  let Φ_reg : ℝ → ℝ := fun r ↦ if 0 < r then Φ r else M_cut
  have hΦ_reg_meas : Measurable Φ_reg :=
    hΦ_cont.measurable_piecewise continuousOn_const measurableSet_Ioi
  have hΦ_reg_lb : ∀ r : ℝ, -m_bd ≤ Φ_reg r := fun r ↦ by
    dsimp only [Φ_reg]; split_ifs with hr; exacts [hm_bd r hr, by linarith]
  have hΦ_reg_short : ∀ {r : ℝ}, r < 2 * r_cut → M_cut ≤ Φ_reg r := fun {r} hr_lt ↦ by
    dsimp only [Φ_reg]; split_ifs with hr
    · have hr_δ : r ≤ δ_cut := by linarith [min_le_left (δ_cut / 3) (1 / 3)]
      have hr_1 : r ≤ 1 := by linarith [min_le_right (δ_cut / 3) (1 / 3)]
      have hrs_ge := hδ_cut_sub ⟨hr, hr_δ⟩
      have hΦr_pos : 0 < Φ r := (mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos hr s)).mp
        (hM_cut_pos.trans_le hrs_ge)
      exact hrs_ge.trans ((mul_le_mul_of_nonneg_right
        (Real.rpow_le_one hr.le hr_1 (by linarith)) hΦr_pos.le).trans_eq (one_mul _))
    · exact le_rfl
  obtain ⟨r₁, hr₁⟩ := Metric.tendsto_atTop.mp hΦ'_inf 1 zero_lt_one
  let r_top : ℝ := max 1 (max r_cut r₁)
  obtain ⟨M_mid, hM_mid⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hΦ'_cont.mono fun _ hr ↦ hr_cut.trans_le hr.1) (s := Icc r_cut r_top)
  let M_Φ' : ℝ := max (max M_mid 1) 0
  have hM_Φ'_nn : 0 ≤ M_Φ' := le_max_right _ _
  have hΦ'_bd : ∀ {r : ℝ}, r_cut ≤ r → |Φ' r| ≤ M_Φ' := fun {r} hr_ge ↦ by
    rcases le_or_gt r r_top with hle | hgt
    · have h1 : |Φ' r| ≤ M_mid := by simpa [Real.norm_eq_abs] using hM_mid r ⟨hr_ge, hle⟩
      exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have hr_ge1 : 1 ≤ r := (le_max_left 1 _).trans hgt.le
      have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge1
      have hdist : |r ^ (s + 1) * Φ' r| < 1 := by
        simpa [Real.dist_eq] using hr₁ r
          (((le_max_right r_cut r₁).trans (le_max_right 1 _)).trans hgt.le)
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)] at hdist
      have hrs_ge1 : 1 ≤ r ^ (s + 1) := Real.one_le_rpow hr_ge1 (by linarith)
      have h1 : |Φ' r| ≤ 1 := by nlinarith [abs_nonneg (Φ' r)]
      exact h1.trans ((le_max_right M_mid 1).trans (le_max_left _ _))
  let x' (ξ' : Fin l → Space3) : Config3 l := fun j ↦ x + ε • ξ' j
  let U_reg (ξ' : Fin l → Space3) (y : Config3 m_free) : ℝ :=
    1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ_reg (x' ξ') y
  let F (ξ' : Fin l → Space3) (y : Config3 m_free) : ℝ := posPart (U_reg ξ' y) ^ (n - k)
  let Φ'_0 : ℝ → ℝ := fun r ↦ if 0 < r then Φ' r else 0
  have hΦ'_0_meas : Measurable Φ'_0 := measurable_piecewise_Ioi_db hΦ'_cont
  let V_i (ξ' : Fin l → Space3) (y : Config3 m_free) (i : Fin l) : Space3 :=
    (-2 * K * b * (1 - k / n)) •
      ∑ c : Fin m_free,
        (posPart (U_reg ξ' y) ^ (n - k - 1) * Φ'_0 (‖x' ξ' i - y c‖ / ε) *
          ‖x' ξ' i - y c‖⁻¹) • (x' ξ' i - y c)
  let F' (ξ' : Fin l → Space3) (y : Config3 m_free) : (Fin l → Space3) →L[ℝ] ℝ :=
    ∑ i : Fin l, embedDualCoord i (V_i ξ' y i)
  have hD_eq_F : ∀ ξ' : Fin l → Space3,
      D_Nkl_pow N k l K ε Φ R (x' ξ') b =
        volume.real R ^ (-((m_free : ℕ) : ℝ)) * ∫ y, F ξ' y ∂μ := fun ξ' ↦ by
    rw [D_Nkl_pow_def]; dsimp only; congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_disjoint_config3 l m_free (x' ξ'))] with y hy
    dsimp only [F, U_reg]
    have hcr : W_Nl_cross K ε Φ (x' ξ') y = W_Nl_cross K ε Φ_reg (x' ξ') y := by
      rw [W_Nl_cross_def, W_Nl_cross_def]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp only [Φ_reg]
      rw [ite_eq_left (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hy i c).symm)) hε)]
    rw [hcr]
  have hcr_m : ∀ ξ' : Fin l → Space3, Measurable (W_Nl_cross K ε Φ_reg (x' ξ')) := fun ξ' ↦ by
    have h1 : W_Nl_cross K ε Φ_reg (x' ξ') = fun y : Config3 m_free ↦
        2 * K * ∑ j : Fin l, ∑ c : Fin m_free, Φ_reg (‖x' ξ' j - y c‖ / ε) :=
      funext (W_Nl_cross_def K ε Φ_reg (x' ξ'))
    rw [h1]
    exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      Finset.measurable_sum _ fun c _ ↦ hΦ_reg_meas.comp
        ((continuous_const.sub (continuous_pi_iff.mp continuous_id c)).norm.div_const
          ε).measurable)
  have hF_meas : ∀ ξ' : Fin l → Space3, AEStronglyMeasurable (F ξ') μ := fun ξ' ↦
    (continuous_posPart_rpow (by dsimp only [n]; linarith)).comp_aestronglyMeasurable
      ((aestronglyMeasurable_const.sub
        ((aestronglyMeasurable_wFree K ε hΦ_cont hε S_nl).const_mul (b / n))).sub
        ((hcr_m ξ').aestronglyMeasurable.const_mul (b / n)))
  have hF0_int : Integrable (F ξ₀) μ := by
    obtain ⟨M_lb, hM_lb_nn, hW_lb⟩ :=
      free_plus_cross_bddBelow_ae hΦ hK_pos.le hε (x' ξ₀) R (m := m_free)
    have hint := integrableOn_posPart_energy
      ((aestronglyMeasurable_wFree K ε hΦ_cont hε S_nl).add
        (aestronglyMeasurable_wCross K ε hΦ_cont hε (x' ξ₀) S_nl))
      hW_lb hM_lb_nn (div_nonneg hb_pos.le hn_pos.le) (p := n - k)
      (by dsimp only [n]; linarith) hR_pos
    refine hint.congr ?_
    filter_upwards [ae_restrict_of_ae (ae_disjoint_config3 l m_free (x' ξ₀))] with y hy
    dsimp only [F, U_reg]
    have hcr : W_Nl_cross K ε Φ (x' ξ₀) y = W_Nl_cross K ε Φ_reg (x' ξ₀) y := by
      rw [W_Nl_cross_def, W_Nl_cross_def]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp only [Φ_reg]
      rw [ite_eq_left (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hy i c).symm)) hε)]
    exact congrArg (fun t ↦ posPart t ^ (n - k)) (by dsimp only [Pi.add_apply]; rw [hcr]; ring)
  have hVi_meas : ∀ (ξ' : Fin l → Space3) (i : Fin l),
      AEStronglyMeasurable (fun y ↦ V_i ξ' y i) μ := fun ξ' i ↦ by
    have hpos_m : AEStronglyMeasurable (fun y ↦ posPart (U_reg ξ' y) ^ (n - k - 1)) μ :=
      (continuous_posPart_rpow hnk1_pos.le).comp_aestronglyMeasurable
        ((aestronglyMeasurable_const.sub
          ((aestronglyMeasurable_wFree K ε hΦ_cont hε S_nl).const_mul (b / n))).sub
          ((hcr_m ξ').aestronglyMeasurable.const_mul (b / n)))
    have hsum_m : AEStronglyMeasurable (fun y : Config3 m_free ↦
        ∑ c : Fin m_free,
          (posPart (U_reg ξ' y) ^ (n - k - 1) * Φ'_0 (‖x' ξ' i - y c‖ / ε) *
            ‖x' ξ' i - y c‖⁻¹) • (x' ξ' i - y c)) μ := by
      refine (Finset.aestronglyMeasurable_sum Finset.univ fun c _ ↦ ?_).congr
        (Eventually.of_forall fun y ↦ Finset.sum_apply y Finset.univ _)
      have hd_m : Measurable (fun y : Config3 m_free ↦ x' ξ' i - y c) :=
        measurable_const.sub (measurable_pi_apply c)
      have hsc_m : AEStronglyMeasurable (fun y : Config3 m_free ↦
          posPart (U_reg ξ' y) ^ (n - k - 1) * Φ'_0 (‖x' ξ' i - y c‖ / ε) *
            ‖x' ξ' i - y c‖⁻¹) μ :=
        (hpos_m.mul (hΦ'_0_meas.comp (hd_m.norm.div_const ε)).aestronglyMeasurable).mul
          hd_m.norm.inv.aestronglyMeasurable
      exact hsc_m.smul hd_m.aestronglyMeasurable
    exact (hsum_m.const_smul (-2 * K * b * (1 - k / n))).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hF'_meas : AEStronglyMeasurable (F' ξ₀) μ :=
    (Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      (embedDualCoord i).continuous.comp_aestronglyMeasurable (hVi_meas ξ₀ i)).congr
      (Eventually.of_forall fun y ↦ Finset.sum_apply y Finset.univ _)
  let M_base : ℝ :=
    1 + (b / n) * (K * (m_free : ℝ) * L_free + 2 * K * ((l * m_free : ℕ) : ℝ) * m_bd)
  have hM_base_pos : 0 < M_base := by dsimp only [M_base]; positivity
  let B_dom : ℝ :=
    2 * K * b * |1 - k / n| * ((l * m_free : ℕ) : ℝ) * M_base ^ (n - k - 1) * M_Φ'
  have h_close_neg : ∀ {y : Config3 m_free}, Function.Injective y →
      (∃ (i₀ : Fin l) (c₀ : Fin m_free), ‖x' ξ₀ i₀ - y c₀‖ / ε < 3 * r_cut / 2) →
      ∀ ξ' ∈ Metric.ball ξ₀ (r_cut / 2), U_reg ξ' y < 0 := by
    rintro y hy ⟨i₀, c₀, hlt0⟩ ξ' hξ'
    have hξ'_lt : ‖ξ' - ξ₀‖ < r_cut / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hξ'
    have hdiff_lt : ‖x' ξ' i₀ - x' ξ₀ i₀‖ / ε < r_cut / 2 := by
      have heq : x' ξ' i₀ - x' ξ₀ i₀ = ε • (ξ' i₀ - ξ₀ i₀) := by
        dsimp only [x']; rw [add_sub_add_left_eq_sub, ← smul_sub]
      rw [heq, norm_smul, Real.norm_of_nonneg hε.le, mul_div_cancel_left₀ _ hε.ne']
      exact (norm_le_pi_norm (ξ' - ξ₀) i₀).trans_lt hξ'_lt
    have htri : ‖x' ξ' i₀ - y c₀‖ / ε < 2 * r_cut := by
      have h1 : ‖x' ξ' i₀ - y c₀‖ ≤ ‖x' ξ' i₀ - x' ξ₀ i₀‖ + ‖x' ξ₀ i₀ - y c₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub (x' ξ' i₀) (x' ξ₀ i₀) (y c₀)
      have h2 := (div_le_div_iff_of_pos_right hε).mpr h1
      rw [add_div] at h2; linarith
    have hterm0 : M_cut ≤ Φ_reg (‖x' ξ' i₀ - y c₀‖ / ε) := hΦ_reg_short htri
    let P_fin : Finset (Fin l × Fin m_free) := Finset.univ
    have hsum_prod : (∑ i : Fin l, ∑ c : Fin m_free, Φ_reg (‖x' ξ' i - y c‖ / ε)) =
        ∑ p ∈ P_fin, Φ_reg (‖x' ξ' p.1 - y p.2‖ / ε) :=
      (Fintype.sum_prod_type' (fun i c ↦ Φ_reg (‖x' ξ' i - y c‖ / ε))).symm
    have hp0 : (i₀, c₀) ∈ P_fin := Finset.mem_univ _
    have herase_lb : -(((l * m_free : ℕ) : ℝ) * m_bd) ≤
        ∑ p ∈ P_fin.erase (i₀, c₀), Φ_reg (‖x' ξ' p.1 - y p.2‖ / ε) := by
      calc -(((l * m_free : ℕ) : ℝ) * m_bd)
          ≤ -(((P_fin.erase (i₀, c₀)).card : ℝ) * m_bd) := by
            have hcard : (P_fin.erase (i₀, c₀)).card ≤ l * m_free := by
              calc (P_fin.erase (i₀, c₀)).card ≤ P_fin.card := Finset.card_erase_le
                _ = l * m_free := by simp [P_fin]
            have hcast : ((P_fin.erase (i₀, c₀)).card : ℝ) ≤ ((l * m_free : ℕ) : ℝ) := by
              exact_mod_cast hcard
            exact neg_le_neg (mul_le_mul_of_nonneg_right hcast hm_bd_nn)
        _ = ∑ _p ∈ P_fin.erase (i₀, c₀), (-m_bd) := by simp [mul_comm]
        _ ≤ ∑ p ∈ P_fin.erase (i₀, c₀), Φ_reg (‖x' ξ' p.1 - y p.2‖ / ε) :=
            Finset.sum_le_sum fun p _ ↦ hΦ_reg_lb _
    have hsum_ge : M_cut - ((l * m_free : ℕ) : ℝ) * m_bd ≤
        ∑ i : Fin l, ∑ c : Fin m_free, Φ_reg (‖x' ξ' i - y c‖ / ε) := by
      rw [hsum_prod, ← Finset.add_sum_erase P_fin _ hp0]; linarith
    have hcr_ge : 2 * K * (M_cut - ((l * m_free : ℕ) : ℝ) * m_bd) ≤
        W_Nl_cross K ε Φ_reg (x' ξ') y := by
      rw [W_Nl_cross_def]; exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    have hfr_ge : -(K * (m_free : ℝ) * L_free) ≤ W_Nl_free K ε Φ y := by
      rw [W_Nl_free_def]
      exact le_of_eq_of_le (by ring)
        (mul_le_mul_of_nonneg_left (hL_free hε m_free y hy) hK_pos.le)
    have hM_val : (b / n) * (2 * K * (M_cut - ((l * m_free : ℕ) : ℝ) * m_bd)) =
        2 + (b / n) * (K * (m_free : ℝ) * L_free) + (2 * K * b / n) := by
      have hc_ne : 2 * K * b ≠ 0 := by positivity
      dsimp only [M_cut]
      calc (b / n) * (2 * K * ((n / (2 * K * b)) *
              (2 + (b / n) * (K * (m_free : ℝ) * L_free)) +
              ((l * m_free : ℕ) : ℝ) * m_bd + 1 - ((l * m_free : ℕ) : ℝ) * m_bd))
          = ((2 * K * b) * (2 * K * b)⁻¹) * ((n * n⁻¹) *
              (2 + (b / n) * (K * (m_free : ℝ) * L_free))) + (2 * K * b / n) := by ring
        _ = 2 + (b / n) * (K * (m_free : ℝ) * L_free) + (2 * K * b / n) := by
            rw [mul_inv_cancel₀ hc_ne, mul_inv_cancel₀ hn_pos.ne', one_mul, one_mul]
    dsimp only [U_reg]
    have h1 := mul_le_mul_of_nonneg_left hfr_ge (div_nonneg hb_pos.le hn_pos.le)
    have h2 := mul_le_mul_of_nonneg_left hcr_ge (div_nonneg hb_pos.le hn_pos.le)
    have hpos_2Kb : 0 < 2 * K * b / n := by positivity
    linarith
  have h_diff_and_bd : ∀ᵐ y ∂μ,
      (∀ ξ' ∈ Metric.ball ξ₀ (r_cut / 2), HasFDerivAt (F · y) (F' ξ' y) ξ') ∧
      (∀ ξ' ∈ Metric.ball ξ₀ (r_cut / 2), ‖F' ξ' y‖ ≤ B_dom) := by
    filter_upwards [ae_restrict_of_ae (ae_injective_config3 m_free)] with y hy
    by_cases hclose : ∃ (i₀ : Fin l) (c₀ : Fin m_free), ‖x' ξ₀ i₀ - y c₀‖ / ε < 3 * r_cut / 2
    · have hF_zero_on : ∀ ξ' ∈ Metric.ball ξ₀ (r_cut / 2), F ξ' y = 0 := fun ξ' hξ' ↦ by
        dsimp only [F]
        rw [posPart_of_nonpos (h_close_neg hy hclose ξ' hξ').le,
          Real.zero_rpow (by dsimp only [n]; linarith)]
      have hF'_zero_on : ∀ ξ' ∈ Metric.ball ξ₀ (r_cut / 2), F' ξ' y = 0 := fun ξ' hξ' ↦ by
        dsimp only [F', V_i]
        have hp0 : posPart (U_reg ξ' y) ^ (n - k - 1) = 0 := by
          rw [posPart_of_nonpos (h_close_neg hy hclose ξ' hξ').le, Real.zero_rpow hnk1_pos.ne']
        simp [hp0]
      refine ⟨fun ξ' hξ' ↦ ?_, fun ξ' hξ' ↦ ?_⟩
      · rw [hF'_zero_on ξ' hξ']
        refine (hasFDerivAt_const (0 : ℝ) ξ').congr_of_eventuallyEq ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds hξ'] with ξ'' hξ''
        exact hF_zero_on ξ'' hξ''
      · rw [hF'_zero_on ξ' hξ', norm_zero]; dsimp only [B_dom]; positivity
    · push Not at hclose
      have hsep_ball : ∀ ξ' ∈ Metric.ball ξ₀ (r_cut / 2), ∀ (i : Fin l) (c : Fin m_free),
          r_cut ≤ ‖x' ξ' i - y c‖ / ε := fun ξ' hξ' i c ↦ by
        have hξ'_lt : ‖ξ' - ξ₀‖ < r_cut / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hξ'
        have hdiff_lt : ‖x' ξ₀ i - x' ξ' i‖ / ε < r_cut / 2 := by
          have heq : x' ξ₀ i - x' ξ' i = ε • (ξ₀ i - ξ' i) := by
            dsimp only [x']; rw [add_sub_add_left_eq_sub, ← smul_sub]
          rw [heq, norm_smul, Real.norm_of_nonneg hε.le, mul_div_cancel_left₀ _ hε.ne',
            norm_sub_rev]
          exact (norm_le_pi_norm (ξ' - ξ₀) i).trans_lt hξ'_lt
        have htri : ‖x' ξ₀ i - y c‖ ≤ ‖x' ξ₀ i - x' ξ' i‖ + ‖x' ξ' i - y c‖ :=
          norm_sub_le_norm_sub_add_norm_sub (x' ξ₀ i) (x' ξ' i) (y c)
        have h2 := (div_le_div_iff_of_pos_right hε).mpr htri
        rw [add_div] at h2; linarith [hclose i c]
      refine ⟨fun ξ' hξ' ↦ ?_, fun ξ' hξ' ↦ ?_⟩
      · have hpair_diff : ∀ (i : Fin l) (c : Fin m_free),
            HasFDerivAt (fun ξ'' : Fin l → Space3 ↦ Φ_reg (‖x' ξ'' i - y c‖ / ε))
              (embedDualCoord i
                ((Φ'_0 (‖x' ξ' i - y c‖ / ε) * ‖x' ξ' i - y c‖⁻¹) • (x' ξ' i - y c))) ξ' := by
          intro i c
          let L_i : (Fin l → Space3) →L[ℝ] Space3 :=
            ε • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l ↦ Space3) i
          have hlin : HasFDerivAt (fun ξ'' : Fin l → Space3 ↦ x' ξ'' i - y c) L_i ξ' :=
            (L_i.hasFDerivAt.add_const (x - y c)).congr_of_eventuallyEq
              (Eventually.of_forall fun ξ'' ↦ by dsimp only [x', L_i]; simp; abel)
          have hr_ge : r_cut ≤ ‖x' ξ' i - y c‖ / ε := hsep_ball ξ' hξ' i c
          have hr_pos : 0 < ‖x' ξ' i - y c‖ / ε := hr_cut.trans_le hr_ge
          have hne : x' ξ' i - y c ≠ 0 := by
            intro h0; rw [h0, norm_zero, zero_div] at hr_pos; exact hr_pos.false
          have hnorm := (hasFDerivAt_norm_ne_zero_db hne).comp ξ' hlin
          have hdiv : HasFDerivAt (fun ξ'' : Fin l → Space3 ↦ ‖x' ξ'' i - y c‖ / ε)
              (embedDualCoord i ((‖x' ξ' i - y c‖⁻¹) • (x' ξ' i - y c))) ξ' := by
            refine (hnorm.const_mul ε⁻¹).congr_of_eventuallyEq
              (Eventually.of_forall fun ξ'' ↦ div_eq_inv_mul _ _) |>.congr_fderiv ?_
            ext h
            simp only [smul_apply, ContinuousLinearMap.comp_apply, L_i,
              ContinuousLinearMap.proj_apply, innerSL_apply_apply, embedDualCoord_apply,
              inner_smul_right, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
            field_simp [hε.ne']
          have hcomp := (hΦ_deriv _ hr_pos).comp_hasFDerivAt ξ' hdiv
          have hev_eq : (fun ξ'' : Fin l → Space3 ↦ Φ (‖x' ξ'' i - y c‖ / ε)) =ᶠ[𝓝 ξ']
              (fun ξ'' ↦ Φ_reg (‖x' ξ'' i - y c‖ / ε)) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hξ'] with ξ'' hξ''
            dsimp only [Φ_reg]
            rw [ite_eq_left (hr_cut.trans_le (hsep_ball ξ'' hξ'' i c))]
          refine (hcomp.congr_of_eventuallyEq hev_eq.symm).congr_fderiv ?_
          ext h
          dsimp only [Φ'_0]
          rw [ite_eq_left hr_pos]
          simp only [smul_apply, embedDualCoord_apply, inner_smul_left,
            RCLike.conj_to_real, smul_eq_mul, mul_assoc]
        have hcross_diff : HasFDerivAt (fun ξ'' ↦ W_Nl_cross K ε Φ_reg (x' ξ'') y)
            ((2 * K) • ∑ i : Fin l, ∑ c : Fin m_free, embedDualCoord i
              ((Φ'_0 (‖x' ξ' i - y c‖ / ε) * ‖x' ξ' i - y c‖⁻¹) • (x' ξ' i - y c))) ξ' := by
          have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
            HasFDerivAt.fun_sum (u := Finset.univ) fun c _ ↦ hpair_diff i c
          simpa only [W_Nl_cross_def, smul_eq_mul] using hsum.const_mul (2 * K)
        have hU_diff : HasFDerivAt (fun ξ'' ↦ U_reg ξ'' y)
            (-(b / n) • ((2 * K) • ∑ i : Fin l, ∑ c : Fin m_free, embedDualCoord i
              ((Φ'_0 (‖x' ξ' i - y c‖ / ε) * ‖x' ξ' i - y c‖⁻¹) • (x' ξ' i - y c)))) ξ' := by
          have h1 := (hcross_diff.const_mul (b / n)).neg
          have h2 := h1.add_const (1 - (b / n) * W_Nl_free K ε Φ y)
          refine h2.congr_of_eventuallyEq (Eventually.of_forall fun ξ'' ↦ ?_) |>.congr_fderiv ?_
          · simp only [U_reg, Pi.neg_apply]; ring
          · ext h; simp [smul_eq_mul]
        have hF_diff := (hasDerivAt_posPart_rpow (by dsimp only [n]; linarith : 1 < n - k)
          (U_reg ξ' y)).comp_hasFDerivAt ξ' hU_diff
        refine hF_diff.congr_fderiv ?_
        ext h
        dsimp only [F', V_i]
        simp only [sum_apply, smul_apply, embedDualCoord_apply, map_smul, map_sum, smul_eq_mul]
        have hpref : (n - k) * posPart (U_reg ξ' y) ^ (n - k - 1) * (-(b / n) * (2 * K)) =
            -2 * K * b * (1 - k / n) * posPart (U_reg ξ' y) ^ (n - k - 1) := by
          field_simp [hn_pos.ne']
        calc (n - k) * posPart (U_reg ξ' y) ^ (n - k - 1) *
              (-(b / n) * (2 * K * ∑ i : Fin l, ∑ c : Fin m_free,
                Φ'_0 (‖x' ξ' i - y c‖ / ε) * ‖x' ξ' i - y c‖⁻¹ * ⟪x' ξ' i - y c, h i⟫_ℝ))
            = ((n - k) * posPart (U_reg ξ' y) ^ (n - k - 1) * (-(b / n) * (2 * K))) *
                ∑ i : Fin l, ∑ c : Fin m_free,
                  Φ'_0 (‖x' ξ' i - y c‖ / ε) * ‖x' ξ' i - y c‖⁻¹ * ⟪x' ξ' i - y c, h i⟫_ℝ := by
              ring
          _ = _ := by
              rw [hpref, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun c _ ↦ by ring
      · have hfr_ge : -(K * (m_free : ℝ) * L_free) ≤ W_Nl_free K ε Φ y := by
          rw [W_Nl_free_def]
          exact le_of_eq_of_le (by ring)
            (mul_le_mul_of_nonneg_left (hL_free hε m_free y hy) hK_pos.le)
        have hcr_ge : -(2 * K * ((l * m_free : ℕ) : ℝ) * m_bd) ≤
            W_Nl_cross K ε Φ_reg (x' ξ') y := by
          rw [W_Nl_cross_def]
          have hsum_ge : -(((l * m_free : ℕ) : ℝ) * m_bd) ≤
              ∑ i : Fin l, ∑ c : Fin m_free, Φ_reg (‖x' ξ' i - y c‖ / ε) := by
            calc -(((l * m_free : ℕ) : ℝ) * m_bd)
                = ∑ _i : Fin l, ∑ _c : Fin m_free, (-m_bd) := by simp; ring
              _ ≤ ∑ i : Fin l, ∑ c : Fin m_free, Φ_reg (‖x' ξ' i - y c‖ / ε) :=
                  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun c _ ↦ hΦ_reg_lb _
          have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ 2 * K)
          linarith
        have hU_le : posPart (U_reg ξ' y) ≤ M_base := by
          rw [posPart_def]
          refine max_le ?_ hM_base_pos.le
          dsimp only [U_reg, M_base]
          have h1 := mul_le_mul_of_nonneg_left hfr_ge (div_nonneg hb_pos.le hn_pos.le)
          have h2 := mul_le_mul_of_nonneg_left hcr_ge (div_nonneg hb_pos.le hn_pos.le)
          linarith
        have hrpow_le : posPart (U_reg ξ' y) ^ (n - k - 1) ≤ M_base ^ (n - k - 1) :=
          Real.rpow_le_rpow (posPart_nonneg _) hU_le hnk1_pos.le
        dsimp only [F']
        calc ‖∑ i : Fin l, embedDualCoord i (V_i ξ' y i)‖
            ≤ ∑ i : Fin l, ‖embedDualCoord i (V_i ξ' y i)‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin l, ‖V_i ξ' y i‖ := Finset.sum_le_sum fun i _ ↦
              ((embedDualCoord i).le_opNorm _).trans
                (mul_le_of_le_one_left (norm_nonneg _) (norm_embedDualCoord_le i))
          _ ≤ ∑ _i : Fin l, (2 * K * b * |1 - k / n| * (m_free : ℝ) *
                M_base ^ (n - k - 1) * M_Φ') := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              dsimp only [V_i]
              rw [norm_smul, Real.norm_eq_abs,
                show |-2 * K * b * (1 - k / n)| = 2 * K * b * |1 - k / n| by
                  rw [show -2 * K * b * (1 - k / n) = -(2 * K * b * (1 - k / n)) by ring, abs_neg,
                    abs_mul, abs_of_pos (by positivity : 0 < 2 * K * b)]]
              refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
              have hsum_c : ∑ c : Fin m_free,
                  ‖(posPart (U_reg ξ' y) ^ (n - k - 1) * Φ'_0 (‖x' ξ' i - y c‖ / ε) *
                      ‖x' ξ' i - y c‖⁻¹) • (x' ξ' i - y c)‖ ≤
                  ∑ _c : Fin m_free, (M_base ^ (n - k - 1) * M_Φ') := by
                refine Finset.sum_le_sum fun c _ ↦ ?_
                have hr_ge : r_cut ≤ ‖x' ξ' i - y c‖ / ε := hsep_ball ξ' hξ' i c
                have hr_pos : 0 < ‖x' ξ' i - y c‖ / ε := hr_cut.trans_le hr_ge
                rw [mul_smul, norm_smul, Real.norm_eq_abs, abs_mul,
                  abs_of_nonneg (Real.rpow_nonneg (posPart_nonneg _) _)]
                dsimp only [Φ'_0]; rw [ite_eq_left hr_pos]
                have hunit := norm_inv_smul_le_one_db (x' ξ' i - y c)
                calc posPart (U_reg ξ' y) ^ (n - k - 1) * |Φ' (‖x' ξ' i - y c‖ / ε)| *
                      ‖‖x' ξ' i - y c‖⁻¹ • (x' ξ' i - y c)‖
                    ≤ posPart (U_reg ξ' y) ^ (n - k - 1) * |Φ' (‖x' ξ' i - y c‖ / ε)| * 1 :=
                      mul_le_mul_of_nonneg_left hunit
                        (mul_nonneg (Real.rpow_nonneg (posPart_nonneg _) _) (abs_nonneg _))
                  _ = posPart (U_reg ξ' y) ^ (n - k - 1) * |Φ' (‖x' ξ' i - y c‖ / ε)| := mul_one _
                  _ ≤ M_base ^ (n - k - 1) * M_Φ' :=
                      mul_le_mul hrpow_le (hΦ'_bd hr_ge) (abs_nonneg _) (by positivity)
              calc 2 * K * b * |1 - k / n| * ∑ c : Fin m_free,
                    ‖(posPart (U_reg ξ' y) ^ (n - k - 1) * Φ'_0 (‖x' ξ' i - y c‖ / ε) *
                        ‖x' ξ' i - y c‖⁻¹) • (x' ξ' i - y c)‖
                  ≤ 2 * K * b * |1 - k / n| *
                      ∑ _c : Fin m_free, (M_base ^ (n - k - 1) * M_Φ') :=
                    mul_le_mul_of_nonneg_left hsum_c (by positivity)
                _ = 2 * K * b * |1 - k / n| * (m_free : ℝ) * M_base ^ (n - k - 1) * M_Φ' := by
                    simp; ring
          _ = B_dom := by dsimp only [B_dom]; simp; ring
  have hint_deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.ball ξ₀ (r_cut / 2)) (bound := fun _ ↦ B_dom)
    (Metric.ball_mem_nhds ξ₀ (half_pos hr_cut))
    (Eventually.of_forall hF_meas) hF0_int hF'_meas
    (h_diff_and_bd.mono fun _ h ↦ h.2) (integrable_const B_dom)
    (h_diff_and_bd.mono fun _ h ↦ h.1)
  have hD_deriv : HasFDerivAt (fun ξ' ↦ D_Nkl_pow N k l K ε Φ R (fun j ↦ x + ε • ξ' j) b)
      (volume.real R ^ (-((m_free : ℕ) : ℝ)) • ∫ y, F' ξ₀ y ∂μ) ξ₀ :=
    (hint_deriv.const_smul (volume.real R ^ (-((m_free : ℕ) : ℝ)))).congr_of_eventuallyEq
      (Eventually.of_forall fun ξ' ↦ (hD_eq_F ξ').trans (smul_eq_mul _ _).symm)
  refine hD_deriv.congr_fderiv ?_
  have hVi_int : ∀ i : Fin l, Integrable (fun y ↦ V_i ξ₀ y i) μ := fun i ↦ by
    refine Integrable.of_bound (hVi_meas ξ₀ i) B_dom ?_
    filter_upwards [h_diff_and_bd] with y hy
    have hmem0 : ξ₀ ∈ Metric.ball ξ₀ (r_cut / 2) := Metric.mem_ball_self (half_pos hr_cut)
    have hbd := hy.2 ξ₀ hmem0
    by_cases hv0 : V_i ξ₀ y i = 0
    · rw [hv0, norm_zero]; dsimp only [B_dom]; positivity
    · let u_dir : Space3 := ‖V_i ξ₀ y i‖⁻¹ • V_i ξ₀ y i
      let h_test : Fin l → Space3 := Pi.single i u_dir
      have hh_norm : ‖h_test‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j
        dsimp only [h_test]; by_cases hji : j = i
        · subst hji; rw [Pi.single_eq_same]; exact norm_inv_smul_le_one_db _
        · rw [Pi.single_eq_of_ne hji, norm_zero]; exact zero_le_one
      have heval : F' ξ₀ y h_test = ‖V_i ξ₀ y i‖ := by
        dsimp only [F', h_test]
        rw [sum_apply, Finset.sum_eq_single i]
        · rw [embedDualCoord_apply, Pi.single_eq_same]
          dsimp only [u_dir]
          rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0), one_mul]
        · intro j _ hji; rw [embedDualCoord_apply, Pi.single_eq_of_ne hji, inner_zero_right]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      calc ‖V_i ξ₀ y i‖ ≤ |F' ξ₀ y h_test| := by rw [heval]; exact le_abs_self _
        _ ≤ ‖F' ξ₀ y‖ * ‖h_test‖ := (F' ξ₀ y).le_opNorm h_test
        _ ≤ ‖F' ξ₀ y‖ * 1 := mul_le_mul_of_nonneg_left hh_norm (norm_nonneg _)
        _ ≤ B_dom := by rw [mul_one]; exact hbd
  have hsum_int : ∫ y, F' ξ₀ y ∂μ = ∑ i : Fin l, embedDualCoord i (∫ y, V_i ξ₀ y i ∂μ) := by
    dsimp only [F']
    rw [integral_finsetSum Finset.univ fun i _ ↦
      (embedDualCoord i).integrable_comp (hVi_int i)]
    exact Finset.sum_congr rfl fun i _ ↦ (embedDualCoord i).integral_comp_comm (hVi_int i)
  rw [hsum_int, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_smul (embedDualCoord i)]
  congr 1
  let term_ic (i : Fin l) (c : Fin m_free) (y : Config3 m_free) : Space3 :=
    (posPart (1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ (x' ξ₀) y) ^
      (n - k - 1) * Φ' (‖x' ξ₀ i - y c‖ / ε) * ‖x' ξ₀ i - y c‖⁻¹) • (x' ξ₀ i - y c)
  let term_ic_reg (i : Fin l) (c : Fin m_free) (y : Config3 m_free) : Space3 :=
    (posPart (U_reg ξ₀ y) ^ (n - k - 1) * Φ'_0 (‖x' ξ₀ i - y c‖ / ε) *
      ‖x' ξ₀ i - y c‖⁻¹) • (x' ξ₀ i - y c)
  have hterm_reg_int : ∀ c : Fin m_free, Integrable (term_ic_reg i c) μ := fun c ↦ by
    have hd_m : Measurable (fun y : Config3 m_free ↦ x' ξ₀ i - y c) :=
      measurable_const.sub (measurable_pi_apply c)
    have hpos_m : AEStronglyMeasurable (fun y ↦ posPart (U_reg ξ₀ y) ^ (n - k - 1)) μ :=
      (continuous_posPart_rpow hnk1_pos.le).comp_aestronglyMeasurable
        ((aestronglyMeasurable_const.sub
          ((aestronglyMeasurable_wFree K ε hΦ_cont hε S_nl).const_mul (b / n))).sub
          ((hcr_m ξ₀).aestronglyMeasurable.const_mul (b / n)))
    have hm_t : AEStronglyMeasurable (term_ic_reg i c) μ :=
      ((hpos_m.mul (hΦ'_0_meas.comp (hd_m.norm.div_const ε)).aestronglyMeasurable).mul
        hd_m.norm.inv.aestronglyMeasurable).smul hd_m.aestronglyMeasurable
    refine Integrable.of_bound hm_t (M_base ^ (n - k - 1) * M_Φ') ?_
    filter_upwards [ae_restrict_of_ae (ae_injective_config3 m_free)] with y hy
    by_cases hclose : ∃ (i₀ : Fin l) (c₀ : Fin m_free), ‖x' ξ₀ i₀ - y c₀‖ / ε < 3 * r_cut / 2
    · have hneg := h_close_neg hy hclose ξ₀ (Metric.mem_ball_self (half_pos hr_cut))
      dsimp only [term_ic_reg]
      rw [posPart_of_nonpos hneg.le, Real.zero_rpow hnk1_pos.ne', zero_mul, zero_mul, zero_smul,
        norm_zero]
      positivity
    · push Not at hclose
      have hr_ge : r_cut ≤ ‖x' ξ₀ i - y c‖ / ε := by linarith [hclose i c]
      have hr_pos : 0 < ‖x' ξ₀ i - y c‖ / ε := hr_cut.trans_le hr_ge
      have hfr_ge : -(K * (m_free : ℝ) * L_free) ≤ W_Nl_free K ε Φ y := by
        rw [W_Nl_free_def]
        exact le_of_eq_of_le (by ring)
          (mul_le_mul_of_nonneg_left (hL_free hε m_free y hy) hK_pos.le)
      have hcr_ge : -(2 * K * ((l * m_free : ℕ) : ℝ) * m_bd) ≤
          W_Nl_cross K ε Φ_reg (x' ξ₀) y := by
        rw [W_Nl_cross_def]
        have hsum_ge : -(((l * m_free : ℕ) : ℝ) * m_bd) ≤
            ∑ j : Fin l, ∑ c' : Fin m_free, Φ_reg (‖x' ξ₀ j - y c'‖ / ε) := by
          calc -(((l * m_free : ℕ) : ℝ) * m_bd)
              = ∑ _j : Fin l, ∑ _c' : Fin m_free, (-m_bd) := by simp; ring
            _ ≤ _ := Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ hΦ_reg_lb _
        have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ 2 * K)
        linarith
      have hU_le : posPart (U_reg ξ₀ y) ≤ M_base := by
        rw [posPart_def]; refine max_le ?_ hM_base_pos.le
        dsimp only [U_reg, M_base]
        have h1 := mul_le_mul_of_nonneg_left hfr_ge (div_nonneg hb_pos.le hn_pos.le)
        have h2 := mul_le_mul_of_nonneg_left hcr_ge (div_nonneg hb_pos.le hn_pos.le)
        linarith
      dsimp only [term_ic_reg, Φ'_0]; rw [ite_eq_left hr_pos, mul_smul, norm_smul, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (Real.rpow_nonneg (posPart_nonneg _) _)]
      calc posPart (U_reg ξ₀ y) ^ (n - k - 1) * |Φ' (‖x' ξ₀ i - y c‖ / ε)| *
            ‖‖x' ξ₀ i - y c‖⁻¹ • (x' ξ₀ i - y c)‖
          ≤ posPart (U_reg ξ₀ y) ^ (n - k - 1) * |Φ' (‖x' ξ₀ i - y c‖ / ε)| * 1 :=
            mul_le_mul_of_nonneg_left (norm_inv_smul_le_one_db _)
              (mul_nonneg (Real.rpow_nonneg (posPart_nonneg _) _) (abs_nonneg _))
        _ ≤ M_base ^ (n - k - 1) * M_Φ' := by
            rw [mul_one]
            exact mul_le_mul (Real.rpow_le_rpow (posPart_nonneg _) hU_le hnk1_pos.le)
              (hΦ'_bd hr_ge) (abs_nonneg _) (by positivity)
  have hae_eq : ∀ c : Fin m_free, term_ic_reg i c =ᵐ[μ] term_ic i c := fun c ↦ by
    filter_upwards [ae_restrict_of_ae (ae_disjoint_config3 l m_free (x' ξ₀))] with y hy
    dsimp only [term_ic_reg, term_ic, U_reg, Φ'_0]
    have hr_pos : 0 < ‖x' ξ₀ i - y c‖ / ε :=
      div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hy i c).symm)) hε
    rw [ite_eq_left hr_pos]
    have hcr : W_Nl_cross K ε Φ_reg (x' ξ₀) y = W_Nl_cross K ε Φ (x' ξ₀) y := by
      rw [W_Nl_cross_def, W_Nl_cross_def]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
      dsimp only [Φ_reg]
      rw [ite_eq_left (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hy j c').symm)) hε)]
    rw [hcr]
  let I_vec : Space3 :=
    ∫ z in R,
      (∫ y' : Config3 m' in Set.pi Set.univ (fun _ ↦ R),
        posPart (1 - (b / n) * omegaNl K ε Φ (x' ξ₀) z -
          (b / n) * W_Nl_free K ε Φ y' -
          (b / n) * W_Nl_cross K ε Φ (Fin.snoc (x' ξ₀) z) y') ^ (n - k - 1)) •
      ((Φ' (‖x' ξ₀ i - z‖ / ε) * ‖x' ξ₀ i - z‖⁻¹) • (x' ξ₀ i - z))
  have hc_eq : ∀ c : Fin m_free, ∫ y, term_ic_reg i c y ∂μ = I_vec := fun c ↦ by
    have h1 : ∫ y, term_ic_reg i c y ∂μ = ∫ y in S_nl, term_ic i c y :=
      integral_congr_ae (hae_eq c)
    have h2 := (setIntegral_split_coord hl1 c ((hterm_reg_int c).congr (hae_eq c))
      (G := fun z y' ↦ posPart (1 - (b / n) * omegaNl K ε Φ (x' ξ₀) z -
          (b / n) * W_Nl_free K ε Φ y' -
          (b / n) * W_Nl_cross K ε Φ (Fin.snoc (x' ξ₀) z) y') ^ (n - k - 1) •
        ((Φ' (‖x' ξ₀ i - z‖ / ε) * ‖x' ξ₀ i - z‖⁻¹) • (x' ξ₀ i - z)))
      fun y ↦ by
        let e_fin : Fin (m' + 1) ≃ Fin m_free := finCongr (by omega)
        let c' : Fin (m' + 1) := e_fin.symm c
        have hsp := wFree_add_wCross_split_coord c' K ε Φ (x' ξ₀) (fun a ↦ y (e_fin a))
        have hfree_eq : W_Nl_free K ε Φ (fun a ↦ y (e_fin a)) = W_Nl_free K ε Φ y := by
          rw [W_Nl_free_def, W_Nl_free_def]; congr 1; simp_rw [sum_univ_erase_ite_db]
          rw [← e_fin.sum_comp (fun a ↦ ∑ b, if b = a then 0 else Φ (‖y a - y b‖ / ε))]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← e_fin.sum_comp (fun b ↦ if b = e_fin a then 0 else Φ (‖y (e_fin a) - y b‖ / ε))]
          exact Finset.sum_congr rfl fun b _ ↦ by simp [e_fin.injective.eq_iff]
        have hcr_eq : W_Nl_cross K ε Φ (x' ξ₀) (fun a ↦ y (e_fin a)) =
            W_Nl_cross K ε Φ (x' ξ₀) y := by
          rw [W_Nl_cross_def, W_Nl_cross_def]; congr 1
          exact Finset.sum_congr rfl fun j _ ↦
            e_fin.sum_comp (fun a ↦ Φ (‖x' ξ₀ j - y a‖ / ε))
        have hc_apply : e_fin c' = c := e_fin.apply_symm_apply c
        rw [hfree_eq, hcr_eq, hc_apply] at hsp
        have harg : 1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ (x' ξ₀) y =
            1 - (b / n) * omegaNl K ε Φ (x' ξ₀) (y c) -
              (b / n) * W_Nl_free K ε Φ (fun j ↦ y (e_fin (c'.succAbove j))) -
              (b / n) * W_Nl_cross K ε Φ (Fin.snoc (x' ξ₀) (y c))
                (fun j ↦ y (e_fin (c'.succAbove j))) := by
          linear_combination -(b / n) * hsp
        dsimp only [term_ic]
        rw [harg, mul_assoc, mul_smul]).2
    rw [h1, h2]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ integral_smul_const _ _)
  dsimp only [V_i]
  rw [integral_smul, integral_finsetSum Finset.univ fun c _ ↦ hterm_reg_int c,
    Finset.sum_congr rfl fun c _ ↦ hc_eq c]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    gradXi_D_Nkl_pow_def]
  dsimp only [I_vec, m_free, m', n, x']
  rw [smul_smul, smul_smul]; congr 1; ring

/-- Exact Fréchet derivative `(6.32)` of `ξ ↦ g_{Nkl}(x, ξ; b)` at every `ξ₀ : Fin l → Space3`
whenever `1 < 3 N / 2 - k`. -/
theorem hasFDerivAt_g_Nkl_xi {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l : ℕ} {k K ε b : ℝ} {R : Set Space3}
    (hN : 1 ≤ N) (hl : l ≤ N) (hnk : 1 < 3 * (N : ℝ) / 2 - k) (hK : 0 ≤ K) (hε : 0 < ε)
    (hb : 0 ≤ b) (hR_pos : 0 < volume.real R) (x : Space3) (ξ₀ : Fin l → Space3) :
    HasFDerivAt (fun ξ' : Fin l → Space3 ↦ g_Nkl N k l K ε Φ R x ξ' b)
      (∑ i : Fin l, embedDualCoord i (gradXi_g_Nkl N k l K ε Φ Φ' R x ξ₀ b i)) ξ₀ := by
  let c_inv : ℝ := ((C_Nkl N (5 / 2) l K ε Φ R b) ^ (3 * (N : ℝ) / 2 - k))⁻¹
  have h1 := (hasFDerivAt_D_Nkl_pow_xi hΦ hN hl hnk hK hε hb hR_pos x ξ₀).const_mul c_inv
  have heq : (fun ξ' : Fin l → Space3 ↦
      c_inv * D_Nkl_pow N k l K ε Φ R (fun j ↦ x + ε • ξ' j) b) =
      fun ξ' ↦ g_Nkl N k l K ε Φ R x ξ' b := by
    ext ξ'; rw [g_Nkl_def, gamma_Nkl_def, div_eq_inv_mul]
  refine (h1.congr_of_eventuallyEq
    (Eventually.of_forall fun ξ' ↦ (congrFun heq ξ').symm)).congr_fderiv ?_
  have hc_pow : c_inv = (C_Nkl N (5 / 2) l K ε Φ R b) ^ (-(3 * (N : ℝ) / 2 - k)) := by
    dsimp only [c_inv]
    rw [Real.rpow_neg (C_Nkl_nonneg ..)]
  rw [hc_pow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gradXi_g_Nkl_def, map_smul]

/-! ### 2. Uniform Relative-Coordinate Gradient Bound `(6.33)`–`(6.37)` -/

private lemma norm_integral_le_of_ae_bound_db {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} {g : α → ℝ}
    (hg : Integrable g μ) (hg_nn : ∀ x, 0 ≤ g x) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ g x) :
    ‖∫ x, f x ∂μ‖ ≤ ∫ x, g x ∂μ := by
  by_cases hf : Integrable f μ
  · exact (norm_integral_le_integral_norm f).trans (integral_mono_ae hf.norm hg h)
  · rw [integral_undef hf, norm_zero]; exact integral_nonneg hg_nn

private lemma norm_gradXi_g_Nkl_le_db {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l : ℕ}
    {K ε B₀ ρ_over_D m_bd r_core L_D1 K_common : ℝ} {R : Set Space3}
    (hN2 : l + 2 ≤ N) (hnk_2 : 2 * ((3 * (l : ℝ) + 5) / 2 + 1) < 3 * (N : ℝ) / 2)
    (hK_pos : 0 < K) (hε_pos : 0 < ε) (hB₀ : 0 < B₀)
    (hR_meas : MeasurableSet R) (hR_pos : 0 < volume.real R)
    (hε3 : (N : ℝ) * ε ^ 3 = ρ_over_D * volume.real R)
    (hm_bd_nn : 0 ≤ m_bd) (hm_bd : ∀ r > 0, -m_bd ≤ Φ r)
    (hr_core : 0 < r_core) (hcore_Φ : ∀ {r : ℝ}, 0 < r → r < r_core → (l : ℝ) * m_bd + 1 < Φ r)
    (hLD1_nn : 0 ≤ L_D1)
    (hW_lb_D1 : ∀ (x₁ : Config3 (l + 1)),
      ∀ᵐ y ∂(volume.restrict (Set.pi Set.univ (fun _ : Fin (N - (l + 1)) ↦ R))),
        -((N : ℝ) * K * L_D1) ≤ W_Nl_free K ε Φ y + W_Nl_cross K ε Φ x₁ y)
    (hCB0_pos : 0 < C_Nkl N (5 / 2) l K ε Φ R B₀) (hK_common_nn : 0 ≤ K_common)
    {x : Space3} {ξ : Fin l → Space3}
    (hratio_step : ∀ {z : Space3}, z ∈ R → ∀ {ω_val : ℝ},
      -(2 * K * (l : ℝ) * m_bd) ≤ ω_val → ω_val ≤ 0 →
      let b' := B₀ / (1 - (B₀ / (3 * (N : ℝ) / 2)) * ω_val)
      (1 - (B₀ / (3 * (N : ℝ) / 2)) * ω_val) ^ (3 * (N : ℝ) / 2 - ((3 * (l : ℝ) + 5) / 2 + 1)) *
          D_Nkl_pow N ((3 * (l : ℝ) + 5) / 2 + 1) (l + 1) K ε Φ R
            (Fin.snoc (fun j ↦ x + ε • ξ j) z) b' *
          (C_Nkl N (5 / 2) l K ε Φ R B₀) ^ (-(3 * (N : ℝ) / 2 - (3 * (l : ℝ) + 5) / 2)) ≤
        K_common * Real.exp (-B₀ * ω_val))
    (i : Fin l) :
    let M_X1 := 1 + (2 / 3 : ℝ) * B₀ * K * L_D1
    let c₀ := B₀ * K / M_X1
    let K_caseA := K_common * Real.exp (B₀ * K * (l : ℝ) * m_bd / M_X1)
    let K_caseB := K_common * Real.exp (B₀ * (2 * K * (l : ℝ) * m_bd))
    ‖gradXi_g_Nkl N ((3 * (l : ℝ) + 5) / 2) l K ε Φ Φ' R x ξ B₀ i‖ ≤
      (2 * K * B₀ * ρ_over_D) *
        (K_caseA * (∫ ζ : Space3, morreyForceExpKernel Φ Φ' c₀ ζ) +
          K_caseB * (∫ ζ : Space3, tailForceKernel Φ' r_core ζ)) := by
  intro M_X1 c₀ K_caseA K_caseB
  let k₀ : ℝ := 5 / 2
  let k₁ : ℝ := (3 * (l : ℝ) + 5) / 2
  let n : ℝ := 3 * (N : ℝ) / 2
  let C_om : ℝ := 2 * K * (l : ℝ) * m_bd
  let x₀ : Config3 l := fun j ↦ x + ε • ξ j
  have hl_nn : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hk₁_pos : 0 < k₁ := by dsimp only [k₁]; positivity
  have hn_pos : 0 < n := by dsimp only [n]; linarith
  have hnk1_nn : 0 ≤ n - (k₁ + 1) := by dsimp only [k₁, n]; linarith
  have hΦ_cont := hasMorreyPairPotential_continuousOn hΦ
  have hMX1_pos : 0 < M_X1 := by dsimp only [M_X1]; positivity
  have hc₀_pos : 0 < c₀ := div_pos (mul_pos hB₀ hK_pos) hMX1_pos
  have hker_exp_int := integrable_morreyForceExpKernel hΦ hc₀_pos
  have hker_tail_int := integrable_tailForceKernel hΦ hr_core
  have hker_exp_nn : ∀ ζ : Space3, 0 ≤ morreyForceExpKernel Φ Φ' c₀ ζ := fun ζ ↦ by
    rw [morreyForceExpKernel_def]; split_ifs <;> positivity
  have hker_tail_nn : ∀ ζ : Space3, 0 ≤ tailForceKernel Φ' r_core ζ := fun ζ ↦ by
    rw [tailForceKernel_def]; split_ifs <;> positivity
  let I_exp : ℝ := ∫ ζ : Space3, morreyForceExpKernel Φ Φ' c₀ ζ
  let I_tail : ℝ := ∫ ζ : Space3, tailForceKernel Φ' r_core ζ
  let m_free : ℕ := N - l
  let m' : ℕ := N - (l + 1)
  let S_m' : Set (Config3 m') := Set.pi Set.univ (fun _ : Fin m' ↦ R)
  let J_raw (z : Space3) : ℝ :=
    ∫ y' in S_m', posPart (1 - (B₀ / n) * omegaNl K ε Φ x₀ z -
      (B₀ / n) * W_Nl_free K ε Φ y' -
      (B₀ / n) * W_Nl_cross K ε Φ (Fin.snoc x₀ z) y') ^ (n - k₁ - 1)
  have hJ_nn : ∀ z : Space3, 0 ≤ J_raw z := fun z ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (posPart_nonneg _) _
  have hvol_split : volume.real R ^ (-((m_free : ℕ) : ℝ)) =
      (volume.real R)⁻¹ * volume.real R ^ (-((m' : ℕ) : ℝ)) := by
    rw [← Real.rpow_neg_one (volume.real R), ← Real.rpow_add hR_pos]
    congr 1; have : m_free = m' + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_one]; ring
  let Dom_i (z : Space3) : ℝ :=
    K_caseA * morreyForceExpKernel Φ Φ' c₀ (ε⁻¹ • (z - x₀ i)) +
      K_caseB * tailForceKernel Φ' r_core (ε⁻¹ • (z - x₀ i))
  have hDom_int : IntegrableOn Dom_i R :=
    (((hker_exp_int.comp_smul (inv_ne_zero hε_pos.ne')).comp_sub_right (x₀ i)).const_mul
      K_caseA).integrableOn.add
    (((hker_tail_int.comp_smul (inv_ne_zero hε_pos.ne')).comp_sub_right (x₀ i)).const_mul
      K_caseB).integrableOn
  have hDom_nn : ∀ z : Space3, 0 ≤ Dom_i z := fun z ↦
    add_nonneg (mul_nonneg (by dsimp only [K_caseA]; positivity) (hker_exp_nn _))
      (mul_nonneg (by dsimp only [K_caseB]; positivity) (hker_tail_nn _))
  have hDom_bound : ∫ z in R, Dom_i z ≤ ε ^ 3 * (K_caseA * I_exp + K_caseB * I_tail) := by
    rw [integral_add
      (((hker_exp_int.comp_smul (inv_ne_zero hε_pos.ne')).comp_sub_right (x₀ i)).const_mul
        K_caseA).integrableOn
      (((hker_tail_int.comp_smul (inv_ne_zero hε_pos.ne')).comp_sub_right (x₀ i)).const_mul
        K_caseB).integrableOn,
      integral_const_mul, integral_const_mul]
    have h1 := setIntegral_rescaled_kernel_le hker_exp_int hker_exp_nn hε_pos R (x₀ i)
    have h2 := setIntegral_rescaled_kernel_le hker_tail_int hker_tail_nn hε_pos R (x₀ i)
    calc (K_caseA * ∫ z in R, morreyForceExpKernel Φ Φ' c₀ (ε⁻¹ • (z - x₀ i))) +
          (K_caseB * ∫ z in R, tailForceKernel Φ' r_core (ε⁻¹ • (z - x₀ i)))
        ≤ K_caseA * (ε ^ 3 * I_exp) + K_caseB * (ε ^ 3 * I_tail) :=
          add_le_add
            (mul_le_mul_of_nonneg_left h1 (mul_nonneg hK_common_nn (Real.exp_pos _).le))
            (mul_le_mul_of_nonneg_left h2 (mul_nonneg hK_common_nn (Real.exp_pos _).le))
      _ = ε ^ 3 * (K_caseA * I_exp + K_caseB * I_tail) := by ring
  have hnull_pts : ∀ᵐ z ∂(volume.restrict R), ∀ j : Fin l, z ≠ x₀ j := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff, show {z : Space3 | ¬ ∀ j : Fin l, z ≠ x₀ j} =
      ⋃ j : Fin l, ({x₀ j} : Set Space3) by ext z; simp [eq_comm]]
    exact measure_iUnion_null_iff.mpr fun j ↦ measure_singleton (x₀ j)
  let c_scale : ℝ :=
    (C_Nkl N k₀ l K ε Φ R B₀) ^ (-(n - k₁)) * volume.real R ^ (-((m' : ℕ) : ℝ))
  have hc_scale_nn : 0 ≤ c_scale :=
    mul_nonneg (Real.rpow_nonneg hCB0_pos.le _) (Real.rpow_nonneg hR_pos.le _)
  have hae_z : ∀ᵐ z ∂(volume.restrict R),
      ‖c_scale • (J_raw z • ((Φ' (‖x₀ i - z‖ / ε) * ‖x₀ i - z‖⁻¹) • (x₀ i - z)))‖ ≤
        Dom_i z := by
    filter_upwards [ae_restrict_mem hR_meas, hnull_pts] with z hz hdisj
    let ζ_i : Space3 := ε⁻¹ • (z - x₀ i)
    have hζ_norm : ‖ζ_i‖ = ‖x₀ i - z‖ / ε := by
      dsimp only [ζ_i]
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hε_pos).le, norm_sub_rev, inv_mul_eq_div]
    have hζ_pos : 0 < ‖ζ_i‖ := by
      rw [hζ_norm]
      exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj i).symm)) hε_pos
    have hvec_norm : ‖(Φ' (‖x₀ i - z‖ / ε) * ‖x₀ i - z‖⁻¹) • (x₀ i - z)‖ ≤ |Φ' ‖ζ_i‖| := by
      rw [← hζ_norm, mul_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_inv_smul_le_one_db _)
    have her : -((l : ℝ) * m_bd) ≤ ∑ j ∈ Finset.univ.erase i, Φ (‖x₀ j - z‖ / ε) := by
      calc -((l : ℝ) * m_bd)
          ≤ -(((Finset.univ.erase i).card : ℝ) * m_bd) := by
            have hcard : ((Finset.univ.erase i).card : ℝ) ≤ l := by
              exact_mod_cast Finset.card_erase_le.trans_eq (by simp)
            exact neg_le_neg (mul_le_mul_of_nonneg_right hcard hm_bd_nn)
        _ = ∑ _j ∈ Finset.univ.erase i, (-m_bd) := by simp [mul_comm]
        _ ≤ ∑ j ∈ Finset.univ.erase i, Φ (‖x₀ j - z‖ / ε) :=
            Finset.sum_le_sum fun j _ ↦ hm_bd _
              (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj j).symm)) hε_pos)
    rw [norm_smul, Real.norm_of_nonneg hc_scale_nn, norm_smul, Real.norm_of_nonneg (hJ_nn z)]
    have hlhs_le : c_scale * (J_raw z * ‖(Φ' (‖x₀ i - z‖ / ε) * ‖x₀ i - z‖⁻¹) • (x₀ i - z)‖) ≤
        (c_scale * J_raw z) * |Φ' ‖ζ_i‖| := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hvec_norm (mul_nonneg hc_scale_nn (hJ_nn z))
    refine hlhs_le.trans ?_
    rcases le_or_gt 0 (omegaNl K ε Φ x₀ z) with hω_nn | hω_lt
    · -- Case A: `0 ≤ omegaNl`
      have hW_lb_z := hW_lb_D1 (Fin.snoc x₀ z)
      have hW_meas_z := (aestronglyMeasurable_wFree K ε hΦ_cont hε_pos S_m').add
        (aestronglyMeasurable_wCross K ε hΦ_cont hε_pos (Fin.snoc x₀ z) S_m')
      have hint_X : Integrable (fun y' ↦
          posPart (1 - (B₀ / n) * W_Nl_free K ε Φ y' -
            (B₀ / n) * W_Nl_cross K ε Φ (Fin.snoc x₀ z) y') ^ (n - (k₁ + 1)))
          (volume.restrict S_m') :=
        (integrableOn_posPart_energy hW_meas_z hW_lb_z (by positivity)
          (div_nonneg hB₀.le hn_pos.le) (p := n - (k₁ + 1)) hnk1_nn hR_pos).congr
          (Eventually.of_forall fun y' ↦ congrArg (fun t ↦ posPart t ^ (n - (k₁ + 1)))
            (by dsimp only [Pi.add_apply]; ring))
      let e_fac : ℝ := Real.exp ((-((B₀ / n) * omegaNl K ε Φ x₀ z) / M_X1) * (n - (k₁ + 1)))
      have hae_y' : ∀ᵐ y' ∂(volume.restrict S_m'),
          ‖posPart (1 - (B₀ / n) * omegaNl K ε Φ x₀ z -
            (B₀ / n) * W_Nl_free K ε Φ y' -
            (B₀ / n) * W_Nl_cross K ε Φ (Fin.snoc x₀ z) y') ^ (n - k₁ - 1)‖ ≤
          posPart (1 - (B₀ / n) * W_Nl_free K ε Φ y' -
            (B₀ / n) * W_Nl_cross K ε Φ (Fin.snoc x₀ z) y') ^ (n - (k₁ + 1)) * e_fac := by
        filter_upwards [hW_lb_z] with y' hy'
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (posPart_nonneg _) _)]
        let X_y : ℝ := 1 - (B₀ / n) * W_Nl_free K ε Φ y' -
          (B₀ / n) * W_Nl_cross K ε Φ (Fin.snoc x₀ z) y'
        let u_z : ℝ := (B₀ / n) * omegaNl K ε Φ x₀ z
        have hXy_le : X_y ≤ M_X1 := by
          dsimp only [X_y, M_X1]
          have h1 := mul_le_mul_of_nonneg_left hy' (div_nonneg hB₀.le hn_pos.le)
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hcalc : (B₀ / n) * ((N : ℝ) * K * L_D1) = (2 / 3) * B₀ * K * L_D1 := by
            dsimp only [n]; field_simp [hN_ne]
          linarith
        have hp_sub := posPart_sub_le_mul_exp hMX1_pos hXy_le
          (mul_nonneg (div_nonneg hB₀.le hn_pos.le) hω_nn)
        have harg_eq : 1 - (B₀ / n) * omegaNl K ε Φ x₀ z -
            (B₀ / n) * W_Nl_free K ε Φ y' -
            (B₀ / n) * W_Nl_cross K ε Φ (Fin.snoc x₀ z) y' = X_y - u_z := by
          dsimp only [X_y, u_z]; ring
        rw [harg_eq, show n - k₁ - 1 = n - (k₁ + 1) by ring]
        have hrp := Real.rpow_le_rpow (posPart_nonneg _) hp_sub hnk1_nn
        rwa [Real.mul_rpow (posPart_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul] at hrp
      have hJ_le : J_raw z ≤
          (∫ y' in S_m', posPart (1 - (B₀ / n) * W_Nl_free K ε Φ y' -
            (B₀ / n) * W_Nl_cross K ε Φ (Fin.snoc x₀ z) y') ^ (n - (k₁ + 1))) * e_fac := by
        have h1 := norm_integral_le_of_ae_bound_db (hint_X.mul_const e_fac)
          (fun _ ↦ mul_nonneg (Real.rpow_nonneg (posPart_nonneg _) _) (Real.exp_pos _).le) hae_y'
        rw [Real.norm_of_nonneg (hJ_nn z), integral_mul_const] at h1
        exact h1
      have hstep0 := hratio_step hz (ω_val := 0)
        (by linarith [show 0 ≤ 2 * K * (l : ℝ) * m_bd by positivity]) le_rfl
      dsimp only at hstep0
      simp only [mul_zero, sub_zero, Real.one_rpow, one_mul, div_one, Real.exp_zero,
        mul_one] at hstep0
      have hcJ_le : c_scale * J_raw z ≤ K_common * e_fac := by
        calc c_scale * J_raw z
            ≤ c_scale * ((∫ y' in S_m', posPart (1 - (B₀ / n) * W_Nl_free K ε Φ y' -
                (B₀ / n) * W_Nl_cross K ε Φ (Fin.snoc x₀ z) y') ^ (n - (k₁ + 1))) * e_fac) :=
              mul_le_mul_of_nonneg_left hJ_le hc_scale_nn
          _ = (D_Nkl_pow N (k₁ + 1) (l + 1) K ε Φ R (Fin.snoc x₀ z) B₀ *
                (C_Nkl N k₀ l K ε Φ R B₀) ^ (-(n - k₁))) * e_fac := by
              dsimp only [c_scale, m']; rw [D_Nkl_pow_def]; ring
          _ ≤ K_common * e_fac := mul_le_mul_of_nonneg_right hstep0 (Real.exp_pos _).le
      have hω_max_lb : 2 * K * max (Φ ‖ζ_i‖) 0 - 2 * K * (l : ℝ) * m_bd ≤
          omegaNl K ε Φ x₀ z := by
        rcases le_or_gt 0 (Φ ‖ζ_i‖) with hΦ_nn | hΦ_neg
        · rw [max_eq_left hΦ_nn, omegaNl_def, ← Finset.add_sum_erase Finset.univ _
            (Finset.mem_univ i), ← hζ_norm]
          have hmul := mul_le_mul_of_nonneg_left her (by positivity : 0 ≤ 2 * K)
          linarith
        · rw [max_eq_right hΦ_neg.le, mul_zero, zero_sub]
          linarith [show 0 ≤ 2 * K * (l : ℝ) * m_bd by positivity]
      have he_fac_le : e_fac ≤
          Real.exp (B₀ * K * (l : ℝ) * m_bd / M_X1) * Real.exp (-c₀ * max (Φ ‖ζ_i‖) 0) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hhalf : n / 2 ≤ n - (k₁ + 1) := by dsimp only [k₁, n]; linarith
        have h1 : (B₀ / (2 * M_X1)) * omegaNl K ε Φ x₀ z ≤
            ((B₀ / n) * omegaNl K ε Φ x₀ z / M_X1) * (n - (k₁ + 1)) := by
          have hcoeff : 0 ≤ (B₀ / n) * omegaNl K ε Φ x₀ z / M_X1 := by positivity
          calc (B₀ / (2 * M_X1)) * omegaNl K ε Φ x₀ z
              = ((B₀ / (2 * M_X1)) * omegaNl K ε Φ x₀ z) * (n * n⁻¹) := by
                rw [mul_inv_cancel₀ hn_pos.ne', mul_one]
            _ = ((B₀ / n) * omegaNl K ε Φ x₀ z / M_X1) * (n / 2) := by
                rw [div_mul_eq_div_div_swap]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hhalf hcoeff
        have h2 := mul_le_mul_of_nonneg_left hω_max_lb (by positivity : 0 ≤ B₀ / (2 * M_X1))
        have h3 : -(B₀ / (2 * M_X1)) * (2 * K * max (Φ ‖ζ_i‖) 0 - 2 * K * (l : ℝ) * m_bd) =
            B₀ * K * (l : ℝ) * m_bd / M_X1 + (-c₀ * max (Φ ‖ζ_i‖) 0) := by
          rw [div_mul_eq_div_div_swap]; dsimp only [c₀]; ring
        rw [neg_div]
        linarith
      have hker_eq : |Φ' ‖ζ_i‖| * Real.exp (-c₀ * max (Φ ‖ζ_i‖) 0) =
          morreyForceExpKernel Φ Φ' c₀ ζ_i := by
        rw [morreyForceExpKernel_def, ite_eq_left hζ_pos]
      calc (c_scale * J_raw z) * |Φ' ‖ζ_i‖|
          ≤ (K_common * (Real.exp (B₀ * K * (l : ℝ) * m_bd / M_X1) *
              Real.exp (-c₀ * max (Φ ‖ζ_i‖) 0))) * |Φ' ‖ζ_i‖| :=
            mul_le_mul_of_nonneg_right
              (hcJ_le.trans (mul_le_mul_of_nonneg_left he_fac_le hK_common_nn)) (abs_nonneg _)
        _ = K_caseA * morreyForceExpKernel Φ Φ' c₀ ζ_i := by
            rw [← hker_eq]; dsimp only [K_caseA]; ring
        _ ≤ Dom_i z := le_add_of_nonneg_right
            (mul_nonneg (by dsimp only [K_caseB]; positivity) (hker_tail_nn _))
    · -- Case B: `omegaNl < 0`
      have hr_ge_core : r_core ≤ ‖ζ_i‖ := by
        by_contra hlt; push Not at hlt
        have hΦi_gt := hcore_Φ hζ_pos hlt
        rw [hζ_norm] at hΦi_gt
        have hsum_pos : 1 < ∑ j : Fin l, Φ (‖x₀ j - z‖ / ε) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; linarith
        have hω_pos : 0 < omegaNl K ε Φ x₀ z := by
          rw [omegaNl_def]; exact mul_pos (by positivity) (zero_lt_one.trans hsum_pos)
        linarith
      have hω_lb : -C_om ≤ omegaNl K ε Φ x₀ z := by
        rw [omegaNl_def]; dsimp only [C_om]
        have hsum_lb : -((l : ℝ) * m_bd) ≤ ∑ j : Fin l, Φ (‖x₀ j - z‖ / ε) := by
          calc -((l : ℝ) * m_bd) = ∑ _j : Fin l, (-m_bd) := by simp [mul_comm]
            _ ≤ ∑ j : Fin l, Φ (‖x₀ j - z‖ / ε) :=
                Finset.sum_le_sum fun j _ ↦ hm_bd _
                  (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj j).symm)) hε_pos)
        have hmul := mul_le_mul_of_nonneg_left hsum_lb (by positivity : 0 ≤ 2 * K)
        linarith
      let s_om : ℝ := 1 - (B₀ / n) * omegaNl K ε Φ x₀ z
      have hs_om_pos : 0 < s_om := by
        dsimp only [s_om]
        have : (B₀ / n) * omegaNl K ε Φ x₀ z ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_nonneg hB₀.le hn_pos.le) hω_lt.le
        linarith
      let b' : ℝ := B₀ / s_om
      have hJ_eq : volume.real R ^ (-((m' : ℕ) : ℝ)) * J_raw z =
          s_om ^ (n - (k₁ + 1)) *
            D_Nkl_pow N (k₁ + 1) (l + 1) K ε Φ R (Fin.snoc x₀ z) b' := by
        have hint_eq : J_raw z = s_om ^ (n - (k₁ + 1)) *
            ∫ y' in S_m', posPart (1 - (b' / n) * W_Nl_free K ε Φ y' -
              (b' / n) * W_Nl_cross K ε Φ (Fin.snoc x₀ z) y') ^ (n - (k₁ + 1)) := by
          dsimp only [J_raw]; rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
          dsimp only
          have hid : 1 - (B₀ / n) * omegaNl K ε Φ x₀ z -
              (B₀ / n) * W_Nl_free K ε Φ y' -
              (B₀ / n) * W_Nl_cross K ε Φ (Fin.snoc x₀ z) y' =
              s_om * (1 - (b' / n) * W_Nl_free K ε Φ y' -
                (b' / n) * W_Nl_cross K ε Φ (Fin.snoc x₀ z) y') := by
            have hb'_eq : s_om * b' = B₀ := mul_div_cancel₀ B₀ hs_om_pos.ne'
            calc 1 - (B₀ / n) * omegaNl K ε Φ x₀ z -
                    (B₀ / n) * W_Nl_free K ε Φ y' -
                    (B₀ / n) * W_Nl_cross K ε Φ (Fin.snoc x₀ z) y'
                = s_om - ((s_om * b') / n) * W_Nl_free K ε Φ y' -
                    ((s_om * b') / n) * W_Nl_cross K ε Φ (Fin.snoc x₀ z) y' := by
                  rw [hb'_eq]
              _ = s_om * (1 - (b' / n) * W_Nl_free K ε Φ y' -
                    (b' / n) * W_Nl_cross K ε Φ (Fin.snoc x₀ z) y') := by ring
          rw [hid, show n - k₁ - 1 = n - (k₁ + 1) by ring, posPart_def, posPart_def,
            ← mul_zero s_om, ← mul_max_of_nonneg _ 0 hs_om_pos.le,
            Real.mul_rpow hs_om_pos.le (le_max_right _ _), mul_zero]
        rw [hint_eq, D_Nkl_pow_def]; dsimp only [m', n]; ring
      have hstepB := hratio_step hz hω_lb hω_lt.le
      dsimp only at hstepB
      have hcJ_le : c_scale * J_raw z ≤ K_caseB := by
        have h1 : c_scale * J_raw z =
            s_om ^ (n - (k₁ + 1)) *
              D_Nkl_pow N (k₁ + 1) (l + 1) K ε Φ R (Fin.snoc x₀ z) b' *
              (C_Nkl N k₀ l K ε Φ R B₀) ^ (-(n - k₁)) := by
          dsimp only [c_scale]; rw [mul_assoc, hJ_eq]; ring
        have hexp_om : Real.exp (-B₀ * omegaNl K ε Φ x₀ z) ≤ Real.exp (B₀ * C_om) :=
          Real.exp_le_exp.mpr (by
            have hmul := mul_le_mul_of_nonneg_left hω_lb hB₀.le
            linarith only [hmul])
        rw [h1]
        exact hstepB.trans (mul_le_mul_of_nonneg_left hexp_om hK_common_nn)
      have hker_eq : |Φ' ‖ζ_i‖| = tailForceKernel Φ' r_core ζ_i := by
        rw [tailForceKernel_def, ite_eq_left hr_ge_core]
      calc (c_scale * J_raw z) * |Φ' ‖ζ_i‖|
          ≤ K_caseB * tailForceKernel Φ' r_core ζ_i := by
            rw [← hker_eq]; exact mul_le_mul_of_nonneg_right hcJ_le (abs_nonneg _)
        _ ≤ Dom_i z := le_add_of_nonneg_left
            (mul_nonneg (by dsimp only [K_caseA]; positivity) (hker_exp_nn _))
  have hint_norm := norm_integral_le_of_ae_bound_db hDom_int hDom_nn hae_z
  have hgrad_eq : gradXi_g_Nkl N k₁ l K ε Φ Φ' R x ξ B₀ i =
      (-2 * K * B₀ * (1 - k₁ / n) * ((m_free : ℕ) : ℝ) * (volume.real R)⁻¹) •
        ∫ z in R, c_scale •
          (J_raw z • ((Φ' (‖x₀ i - z‖ / ε) * ‖x₀ i - z‖⁻¹) • (x₀ i - z))) := by
    rw [gradXi_g_Nkl_def, gradXi_D_Nkl_pow_def]
    dsimp only [c_scale, J_raw, m_free, m', S_m', n, x₀]
    rw [hvol_split, ← integral_smul]
    simp_rw [smul_smul]
    rw [← integral_smul, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [smul_smul]; congr 1; ring
  rw [hgrad_eq, norm_smul, Real.norm_eq_abs]
  have h1k_pos : 0 < 1 - k₁ / n := sub_pos.mpr
    ((div_lt_one hn_pos).mpr (by dsimp only [k₁, n]; linarith))
  have h1k_le1 : 1 - k₁ / n ≤ 1 := sub_le_self 1 (div_nonneg hk₁_pos.le hn_pos.le)
  have habs_pref : |-2 * K * B₀ * (1 - k₁ / n) * ((m_free : ℕ) : ℝ) * (volume.real R)⁻¹| ≤
      2 * K * B₀ * (N : ℝ) * (volume.real R)⁻¹ := by
    rw [show -2 * K * B₀ * (1 - k₁ / n) * ((m_free : ℕ) : ℝ) * (volume.real R)⁻¹ =
      -(2 * K * B₀ * (1 - k₁ / n) * ((m_free : ℕ) : ℝ) * (volume.real R)⁻¹) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
    have hm_le : ((m_free : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N l
    calc 2 * K * B₀ * (1 - k₁ / n) * ((m_free : ℕ) : ℝ) * (volume.real R)⁻¹
        ≤ 2 * K * B₀ * 1 * (N : ℝ) * (volume.real R)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (inv_pos.mpr hR_pos).le
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1k_le1 (by positivity)) hm_le
            (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  calc |-2 * K * B₀ * (1 - k₁ / n) * ((m_free : ℕ) : ℝ) * (volume.real R)⁻¹| *
        ‖∫ z in R, c_scale • (J_raw z • ((Φ' (‖x₀ i - z‖ / ε) * ‖x₀ i - z‖⁻¹) • (x₀ i - z)))‖
      ≤ (2 * K * B₀ * (N : ℝ) * (volume.real R)⁻¹) *
          (ε ^ 3 * (K_caseA * I_exp + K_caseB * I_tail)) :=
        mul_le_mul habs_pref (hint_norm.trans hDom_bound) (norm_nonneg _) (by positivity)
    _ = 2 * K * B₀ * ((N : ℝ) * ε ^ 3 * (volume.real R)⁻¹) *
          (K_caseA * I_exp + K_caseB * I_tail) := by ring
    _ = (2 * K * B₀ * ρ_over_D) * (K_caseA * I_exp + K_caseB * I_tail) := by
        rw [hε3, mul_inv_cancel_right₀ hR_pos.ne']

/-- Uniform gradient bound `(6.33)`–`(6.37)`: under `C_{N,0,l} → C` with `C(ρ₀, B₀) > 0`,
`HasDerivAt (C ρ₀) C_b B₀`, and the `(l + 1)`-point correlation bound `(6.3)` around `B₀`,
`ξ' ↦ g_{N, k₁, l}(x, ξ'; B₀)` (`k₁ = (3l + 5)/2`) is everywhere differentiable in `ξ'` and its
Fréchet derivative is uniformly bounded across `x ∈ Gx` and `ξ ∈ Gξ` for large `m`. -/
theorem fderiv_g_Nkl_xi_uniform_bound {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (l : ℕ)
    {K D ρ₀ B₀ C_b δ_b m_corr_succ M_corr_succ : ℝ} (hK : 0 ≤ K) (hD : 0 < D) (hρ₀ : 0 < ρ₀)
    (hB₀ : 0 < B₀) (hδ_b : 0 < δ_b) (_hm_succ_pos : 0 < m_corr_succ)
    {R : Set Space3} (hR_meas : MeasurableSet R) (hR_pos : 0 < volume.real R)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {C : ℝ → ℝ → ℝ}
    (hlim : ∀ Kset : Set (ℝ × ℝ), Kset ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 → IsCompact Kset →
      TendstoUniformlyOn (fun m (p : ℝ × ℝ) ↦ C_Nkl_rho (φ m) 0 l K D Φ R p.1 p.2)
        (fun p ↦ C p.1 p.2) atTop Kset)
    (hC_pos : 0 < C ρ₀ B₀) (hCb : HasDerivAt (C ρ₀) C_b B₀)
    {Gx : Set Space3} {Gξ : Set (Fin l → Space3)}
    (hGx_in_R : ∀ᶠ m in atTop,
      let εm := (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      ∀ x ∈ Gx, ∀ ξ ∈ Gξ, ∀ j : Fin l, x + εm • ξ j ∈ R)
    (hg_bd_succ : ∀ᶠ m in atTop,
      let εm := (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      let k₁_succ := (3 * ((l + 1 : ℕ) : ℝ) + 5) / 2
      ∀ (x : Space3) (ξ₁ : Fin (l + 1) → Space3),
        (∀ j : Fin (l + 1), x + εm • ξ₁ j ∈ R) →
        ∀ b : ℝ, |b - B₀| ≤ δ_b →
          m_corr_succ ≤ g_Nkl (φ m) k₁_succ (l + 1) K εm Φ R x ξ₁ b ∧
            g_Nkl (φ m) k₁_succ (l + 1) K εm Φ R x ξ₁ b ≤ M_corr_succ) :
    ∃ M_grad ≥ 0, ∀ᶠ m in atTop,
      let εm := (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
      let k₁ := (3 * (l : ℝ) + 5) / 2
      (∀ (x : Space3) (ξ : Fin l → Space3),
        DifferentiableAt ℝ (fun ξ' ↦ g_Nkl (φ m) k₁ l K εm Φ R x ξ' B₀) ξ) ∧
      (∀ x ∈ Gx, ∀ ξ ∈ Gξ,
        ‖fderiv ℝ (fun ξ' ↦ g_Nkl (φ m) k₁ l K εm Φ R x ξ' B₀) ξ‖ ≤ M_grad) := by
  let k₀ : ℝ := 5 / 2
  let k₁ : ℝ := (3 * (l : ℝ) + 5) / 2
  let k₁_succ : ℝ := (3 * ((l + 1 : ℕ) : ℝ) + 5) / 2
  have hl_nn : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  let n : ℕ → ℝ := fun m ↦ 3 * (φ m : ℝ) / 2
  let εm : ℕ → ℝ := fun m ↦ (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ)
  have hn_lim : Tendsto n atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp hφ).const_mul_atTop (by norm_num)).atTop_div_const
      (by norm_num)
  rcases hK.eq_or_lt with rfl | hK_pos
  · refine ⟨0, le_rfl, ?_⟩
    filter_upwards [hφ.eventually_ge_atTop (l + 1), hn_lim.eventually_gt_atTop (k₁ + 2)]
      with m hmN hnk
    have hε_pos : 0 < εm m := by
      dsimp only [εm]; exact Real.rpow_pos_of_pos (div_pos (mul_pos hρ₀ hR_pos)
        (mul_pos (Nat.cast_pos.mpr (by omega)) hD)) _
    have hfd : ∀ (x : Space3) (ξ : Fin l → Space3),
        HasFDerivAt (fun ξ' ↦ g_Nkl (φ m) k₁ l 0 (εm m) Φ R x ξ' B₀)
          (∑ i : Fin l, embedDualCoord i (gradXi_g_Nkl (φ m) k₁ l 0 (εm m) Φ Φ' R x ξ B₀ i)) ξ :=
      fun x ξ ↦ hasFDerivAt_g_Nkl_xi hΦ (by omega) (by omega) (by dsimp only [n] at hnk; linarith)
        le_rfl hε_pos hB₀.le hR_pos x ξ
    refine ⟨fun x ξ ↦ (hfd x ξ).differentiableAt, fun x _ ξ _ ↦ ?_⟩
    rw [(hfd x ξ).fderiv]
    have h0 : (∑ i : Fin l, embedDualCoord i (gradXi_g_Nkl (φ m) k₁ l 0 (εm m) Φ Φ' R x ξ B₀ i)) =
        0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [gradXi_g_Nkl_def, gradXi_D_Nkl_pow_def]; dsimp only
      simp only [mul_zero, zero_mul, zero_smul, smul_zero, map_zero]
    rw [h0, norm_zero]
  obtain ⟨hs, _, _, _, hΦ_zero, _, _, _, _⟩ :=
    (hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ
  obtain ⟨m_bd, hm_bd_nn, hm_bd⟩ := hasMorreyPairPotential_bddBelow hΦ
  obtain ⟨L_D1, hLD1_nn, hW_lb_D1, hsq_D1⟩ := D_Nkl_pow_squeeze_db hΦ (l + 1)
  obtain ⟨C_mk, hC_mk_nn, hC_succ_le⟩ := C_Nkl_pow_succ_le_mul_shifted hΦ hK_pos.le hD hρ₀
  let M_X1 : ℝ := 1 + (2 / 3 : ℝ) * B₀ * K * L_D1
  have hMX1_pos : 0 < M_X1 := by dsimp only [M_X1]; positivity
  let c₀ : ℝ := B₀ * K / M_X1
  obtain ⟨δ_core, hδ_core, hδ_core_sub⟩ :=
    (nhdsGT_basis_Ioc (0 : ℝ)).mem_iff.mp (hΦ_zero (eventually_ge_atTop ((l : ℝ) * m_bd + 2)))
  let r_core : ℝ := min (δ_core / 2) (1 / 2)
  have hr_core : 0 < r_core := lt_min (half_pos hδ_core) (by norm_num)
  have hcore_Φ : ∀ {r : ℝ}, 0 < r → r < r_core → (l : ℝ) * m_bd + 1 < Φ r := fun {r} hr0 hlt ↦ by
    have hr_δ : r ≤ δ_core := hlt.le.trans ((min_le_left _ _).trans (half_lt_self hδ_core).le)
    have hr_1 : r ≤ 1 := hlt.le.trans ((min_le_right _ _).trans (by norm_num))
    have hrs_ge : (l : ℝ) * m_bd + 2 ≤ r ^ s * Φ r := hδ_core_sub ⟨hr0, hr_δ⟩
    have hlm_nn : 0 ≤ (l : ℝ) * m_bd := mul_nonneg hl_nn hm_bd_nn
    have hrs_pos : 0 < r ^ s := Real.rpow_pos_of_pos hr0 s
    have hΦ_pos : 0 < Φ r := (mul_pos_iff_of_pos_left hrs_pos).mp (by linarith)
    have hrs_le1 : r ^ s ≤ 1 := Real.rpow_le_one hr0.le hr_1 (by linarith)
    have hle : r ^ s * Φ r ≤ Φ r := (mul_le_mul_of_nonneg_right hrs_le1 hΦ_pos.le).trans_eq
      (one_mul _)
    linarith
  let I_exp : ℝ := ∫ ζ : Space3, morreyForceExpKernel Φ Φ' c₀ ζ
  let I_tail : ℝ := ∫ ζ : Space3, tailForceKernel Φ' r_core ζ
  have hI_exp_nn : 0 ≤ I_exp := integral_nonneg fun ζ ↦ by
    rw [morreyForceExpKernel_def]; split_ifs <;> positivity
  have hI_tail_nn : 0 ≤ I_tail := integral_nonneg fun ζ ↦ by
    rw [tailForceKernel_def]; split_ifs <;> positivity
  have hC_cont := C_limit_continuousOn hΦ hK_pos.le hD hR_pos hφ hlim
  have hb_cont : ContinuousAt (C ρ₀) B₀ := by
    have hmem : Set.Ioi (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ∈ 𝓝 (ρ₀, B₀) := by
      rw [nhds_prod_eq]; exact Filter.prod_mem_prod (Ioi_mem_nhds hρ₀) (Ici_mem_nhds hB₀)
    exact ((hC_cont.continuousWithinAt
      (Set.mk_mem_prod (Set.mem_Ioi.mpr hρ₀) (Set.mem_Ici.mpr hB₀.le))).continuousAt hmem).comp
      (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨δ_c, hδ_c, hδ_cb⟩ := Metric.continuousAt_iff.mp hb_cont (C ρ₀ B₀ / 2) (half_pos hC_pos)
  let r₀ : ℝ := min (min δ_b (B₀ / 2)) (δ_c / 2)
  have hr₀ : 0 < r₀ := lt_min (lt_min hδ_b (half_pos hB₀)) (half_pos hδ_c)
  let a₁ : ℝ := B₀ - r₀; let d₁ : ℝ := B₀ + r₀
  have ha₁_pos : 0 < a₁ := by
    have : r₀ ≤ B₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [a₁]; linarith
  have hB₀_in : B₀ ∈ Ioo a₁ d₁ := ⟨by dsimp only [a₁]; linarith, by dsimp only [d₁]; linarith⟩
  have hKsub : ({ρ₀} : Set ℝ) ×ˢ Icc a₁ d₁ ⊆ Set.Ioi 0 ×ˢ Set.Ici 0 := fun p hp ↦
    ⟨by rw [mem_singleton_iff.mp hp.1]; exact hρ₀, ha₁_pos.le.trans hp.2.1⟩
  have hCk_unif := tendstoUniformlyOn_C_Nkl_rho_of_zero hΦ k₀ l hK_pos.le hD hR_pos hφ hlim
    ({ρ₀} ×ˢ Icc a₁ d₁) hKsub (isCompact_singleton.prod isCompact_Icc)
  have hCk_unif_unit : TendstoUniformlyOn
      (fun m (q : Unit × ℝ) ↦ C_Nkl_rho (φ m) k₀ l K D Φ R ρ₀ q.2)
      (fun q ↦ C ρ₀ q.2) atTop ((Set.univ : Set Unit) ×ˢ Icc a₁ d₁) := by
    rw [Metric.tendstoUniformlyOn_iff] at hCk_unif ⊢; intro ε hε
    filter_upwards [hCk_unif ε hε] with m hm q hq using hm (ρ₀, q.2) ⟨mem_singleton ρ₀, hq.2⟩
  have hconv_C : ∀ᶠ m in atTop, ∀ (u_pt : Unit), u_pt ∈ Set.univ →
      ConvexOn ℝ (Icc a₁ d₁) (C_Nkl_rho (φ m) k₀ l K D Φ R ρ₀) := by
    filter_upwards [hφ.eventually_ge_atTop 1, hn_lim.eventually_gt_atTop (k₀ + 1)]
      with m hm1 hm2 _ _
    exact (convexOn_C_Nkl_rho hΦ hm1 (by dsimp only [n] at hm2; linarith) hK_pos.le hD hρ₀
      hR_pos).subset (fun b hb ↦ Set.mem_Ici.mpr (ha₁_pos.le.trans hb.1)) (convex_Icc a₁ d₁)
  obtain ⟨δ_inc, hδ_inc, hinc_ev⟩ := convex_increment_bound_unif hconv_C hCk_unif_unit hB₀_in hCb
    zero_lt_one
  let r_eff : ℝ := min r₀ (δ_inc / 2)
  have hr_eff : 0 < r_eff := lt_min hr₀ (half_pos hδ_inc)
  have hC_lb_ev : ∀ᶠ m in atTop, ∀ b ∈ Icc a₁ d₁,
      C ρ₀ B₀ / 4 ≤ C_Nkl (φ m) k₀ l K (εm m) Φ R b := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hCk_unif (C ρ₀ B₀ / 4) (by positivity)]
      with m hm b hb
    have h1 := abs_lt.mp (by
      simpa only [Real.dist_eq, C_Nkl_rho_def, εm] using hm (ρ₀, b) ⟨mem_singleton ρ₀, hb⟩)
    have hdt : dist b B₀ < δ_c := by
      have : |b - B₀| ≤ r₀ := abs_sub_le_iff.mpr ⟨by dsimp only [d₁] at hb; linarith [hb.2],
        by dsimp only [a₁] at hb; linarith [hb.1]⟩
      rw [Real.dist_eq]
      exact this.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_c))
    have h2 := abs_lt.mp (by simpa [Real.dist_eq] using hδ_cb hdt)
    linarith
  let C_om : ℝ := 2 * K * (l : ℝ) * m_bd
  have hC_om_nn : 0 ≤ C_om := by dsimp only [C_om]; positivity
  let M_shift : ℝ := B₀ ^ 2 * C_om + B₀ ^ 2 * C_mk
  let K_inc : ℝ := (|C_b| + 1) * M_shift / (C ρ₀ B₀ / 4)
  let M_succ_cap : ℝ := max M_corr_succ 1
  let K_common : ℝ :=
    M_X1 ^ (1 / 2 : ℝ) * M_succ_cap * 2 * Real.exp (B₀ * C_mk) *
      (C ρ₀ B₀ / 4) ^ (-(3 / 2 : ℝ)) * Real.exp K_inc
  have hK_common_nn : 0 ≤ K_common := by dsimp only [K_common, M_succ_cap]; positivity
  let K_caseA : ℝ := K_common * Real.exp (B₀ * K * (l : ℝ) * m_bd / M_X1)
  let K_caseB : ℝ := K_common * Real.exp (B₀ * C_om)
  let M_grad : ℝ :=
    (l : ℝ) * ((2 * K * B₀ * (ρ₀ / D)) * (K_caseA * I_exp + K_caseB * I_tail))
  refine ⟨M_grad, by dsimp only [M_grad, K_caseA, K_caseB]; positivity, ?_⟩
  filter_upwards [hφ.eventually_ge_atTop (l + 2),
    hn_lim.eventually_gt_atTop (max (2 * (k₁ + 1)) (max (k₁_succ + 1) (M_shift / r_eff + 1))),
    hinc_ev, hC_lb_ev, hGx_in_R, hg_bd_succ]
    with m hmN hnk hinc hmC_lb hGx_m hg_succ_m
  have hN1 : 1 ≤ φ m := by omega
  have hl_le : l ≤ φ m := by omega
  have hl1_le : l + 1 ≤ φ m := by omega
  have hnk_2 : 2 * (k₁ + 1) < n m := (le_max_left _ _).trans_lt hnk
  have hnk_succ : k₁_succ + 1 < n m := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hnk
  have hnk_sh : M_shift / r_eff + 1 < n m :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hnk
  have hk₁_pos : 0 < k₁ := by dsimp only [k₁]; positivity
  have hn_pos : 0 < n m := by linarith
  have hnk1_gt1 : 1 < n m - k₁ := by linarith
  have hnk0_pos : 0 < n m - k₀ := by dsimp only [k₀, k₁] at hnk_2 ⊢; linarith
  have hnk_s_pos : 0 < n m - k₁_succ := by linarith
  have hε_pos : 0 < εm m := by
    dsimp only [εm]; exact Real.rpow_pos_of_pos (div_pos (mul_pos hρ₀ hR_pos)
      (mul_pos (Nat.cast_pos.mpr (by omega)) hD)) _
  have hε3 : (φ m : ℝ) * (εm m) ^ 3 = (ρ₀ / D) * volume.real R := by
    dsimp only [εm]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
    field_simp [(Nat.cast_pos.mpr (by omega) : (0 : ℝ) < φ m).ne', hD.ne']
  have hfd : ∀ (x : Space3) (ξ : Fin l → Space3),
      HasFDerivAt (fun ξ' ↦ g_Nkl (φ m) k₁ l K (εm m) Φ R x ξ' B₀)
        (∑ i : Fin l, embedDualCoord i (gradXi_g_Nkl (φ m) k₁ l K (εm m) Φ Φ' R x ξ B₀ i)) ξ :=
    fun x ξ ↦ hasFDerivAt_g_Nkl_xi hΦ hN1 hl_le hnk1_gt1 hK_pos.le hε_pos hB₀.le hR_pos x ξ
  refine ⟨fun x ξ ↦ (hfd x ξ).differentiableAt, fun x hx ξ hξ ↦ ?_⟩
  rw [(hfd x ξ).fderiv]
  let x₀ : Config3 l := fun j ↦ x + εm m • ξ j
  have hx₀_in_R : ∀ j : Fin l, x₀ j ∈ R := hGx_m x hx ξ hξ
  have hCB0_pos : 0 < C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ :=
    (div_pos hC_pos (by norm_num)).trans_le (hmC_lb B₀ (Ioo_subset_Icc_self hB₀_in))
  have hratio_step : ∀ {z : Space3} (hz : z ∈ R) {ω_val : ℝ}
      (hω_lb : -C_om ≤ ω_val) (hω_ub : ω_val ≤ 0),
      let b' := B₀ / (1 - (B₀ / n m) * ω_val)
      (1 - (B₀ / n m) * ω_val) ^ (n m - (k₁ + 1)) *
          D_Nkl_pow (φ m) (k₁ + 1) (l + 1) K (εm m) Φ R (Fin.snoc x₀ z) b' *
          (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (-(n m - k₁)) ≤
        K_common * Real.exp (-B₀ * ω_val) := by
    intro z hz ω_val hω_lb hω_ub b'
    obtain ⟨_, _, hB'_pos, hB'_le, hB'_diff, _, hB''_le, _, hB''_diff⟩ :=
      b_double_shift_bound hB₀ hn_pos hC_om_nn hC_mk_nn hω_lb hω_ub
    let s_om : ℝ := 1 - (B₀ / n m) * ω_val
    let s_mk' : ℝ := 1 + (b' / n m) * C_mk
    let b'' : ℝ := b' / s_mk'
    have hshift_lt_r : M_shift / n m < r_eff := (div_lt_iff₀ hn_pos).mpr (by
      have := mul_lt_mul_of_pos_right hnk_sh hr_eff
      rw [add_mul, div_mul_cancel₀ _ hr_eff.ne', one_mul] at this; linarith)
    have hb'_dist : |b' - B₀| ≤ δ_b := by
      rw [abs_of_nonpos (by linarith), neg_sub]
      have h1 : B₀ - b' ≤ M_shift / n m := hB'_diff.trans (by
        dsimp only [M_shift]; rw [add_div]
        linarith [div_nonneg (mul_nonneg (sq_nonneg B₀) hC_mk_nn) hn_pos.le])
      exact h1.trans (hshift_lt_r.le.trans ((min_le_left _ _).trans
        ((min_le_left _ _).trans (min_le_left _ _))))
    have hb''_in : b'' ∈ Icc a₁ d₁ := by
      have h1 : B₀ - b'' < r₀ := (hB''_diff.trans_lt hshift_lt_r).trans_le (min_le_left _ _)
      exact ⟨by dsimp only [a₁]; linarith, by dsimp only [d₁]; linarith [hr₀]⟩
    have hb''_inc : |b'' - B₀| < δ_inc := by
      rw [abs_of_nonpos (by linarith), neg_sub]
      exact (hB''_diff.trans_lt hshift_lt_r).trans_le
        ((min_le_right _ _).trans (half_lt_self hδ_inc).le)
    let ξ₁ : Fin (l + 1) → Space3 := Fin.snoc ξ ((εm m)⁻¹ • (z - x))
    have hx₁_eq : (fun j : Fin (l + 1) ↦ x + εm m • ξ₁ j) = Fin.snoc x₀ z := by
      ext j; refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · dsimp only [ξ₁]
        rw [Fin.snoc_last, Fin.snoc_last, smul_inv_smul₀ hε_pos.ne', add_sub_cancel]
      · dsimp only [ξ₁, x₀]
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hx₁_in_R : ∀ j : Fin (l + 1), x + εm m • ξ₁ j ∈ R := fun j ↦ by
      rw [congrFun hx₁_eq j]
      exact Fin.lastCases (by simpa only [Fin.snoc_last] using hz)
        (fun j₀ ↦ by simpa only [Fin.snoc_castSucc] using hx₀_in_R j₀) j
    have hg_bounds := hg_succ_m x ξ₁ hx₁_in_R b' hb'_dist
    have hCk_succ_ne : (C_Nkl (φ m) k₀ (l + 1) K (εm m) Φ R b') ^ (n m - k₁_succ) ≠ 0 := by
      intro h0
      have hg0 : g_Nkl (φ m) k₁_succ (l + 1) K (εm m) Φ R x ξ₁ b' = 0 := by
        rw [g_Nkl_def, gamma_Nkl_def]
        change D_Nkl_pow (φ m) k₁_succ (l + 1) K (εm m) Φ R _ b' /
          (C_Nkl (φ m) k₀ (l + 1) K (εm m) Φ R b') ^ (n m - k₁_succ) = 0
        rw [h0, div_zero]
      linarith only [_hm_succ_pos, hg0, hg_bounds.1]
    have hD_succ_le : D_Nkl_pow (φ m) k₁_succ (l + 1) K (εm m) Φ R (Fin.snoc x₀ z) b' ≤
        M_succ_cap * (C_Nkl (φ m) k₀ (l + 1) K (εm m) Φ R b') ^ (n m - k₁_succ) := by
      have h1 : D_Nkl_pow (φ m) k₁_succ (l + 1) K (εm m) Φ R (Fin.snoc x₀ z) b' =
          g_Nkl (φ m) k₁_succ (l + 1) K (εm m) Φ R x ξ₁ b' *
            (C_Nkl (φ m) k₀ (l + 1) K (εm m) Φ R b') ^ (n m - k₁_succ) := by
        rw [← hx₁_eq, g_Nkl_def, gamma_Nkl_def]
        exact (div_mul_cancel₀ _ hCk_succ_ne).symm
      rw [h1]
      exact mul_le_mul_of_nonneg_right (hg_bounds.2.trans (le_max_left _ _))
        (Real.rpow_nonneg (C_Nkl_nonneg ..) _)
    have hD_k1_le : D_Nkl_pow (φ m) (k₁ + 1) (l + 1) K (εm m) Φ R (Fin.snoc x₀ z) b' ≤
        M_X1 ^ (1 / 2 : ℝ) * M_succ_cap *
          (C_Nkl (φ m) k₀ (l + 1) K (εm m) Φ R b') ^ (n m - k₁_succ) := by
      have hk_le : k₁ + 1 ≤ k₁_succ := by dsimp only [k₁, k₁_succ]; push_cast; linarith only []
      have hk_diff : k₁_succ - (k₁ + 1) = 1 / 2 := by
        dsimp only [k₁, k₁_succ]; push_cast; ring
      have hsq := hsq_D1 (Fin.snoc x₀ z) hN1 hl1_le hk_le
        ((lt_add_one k₁_succ).trans hnk_succ) hK_pos.le hε_pos hB'_pos.le hR_pos
      have hbase_le : 1 + (2 / 3) * b' * K * L_D1 ≤ M_X1 := by
        dsimp only [M_X1]
        have h1 : (2 / 3) * b' * (K * L_D1) ≤ (2 / 3) * B₀ * (K * L_D1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB'_le (by norm_num))
            (mul_nonneg hK_pos.le hLD1_nn)
        linarith only [h1]
      rw [hk_diff] at hsq
      calc D_Nkl_pow (φ m) (k₁ + 1) (l + 1) K (εm m) Φ R (Fin.snoc x₀ z) b'
          ≤ (1 + (2 / 3) * b' * K * L_D1) ^ (1 / 2 : ℝ) *
              D_Nkl_pow (φ m) k₁_succ (l + 1) K (εm m) Φ R (Fin.snoc x₀ z) b' := hsq
        _ ≤ M_X1 ^ (1 / 2 : ℝ) *
              (M_succ_cap * (C_Nkl (φ m) k₀ (l + 1) K (εm m) Φ R b') ^ (n m - k₁_succ)) :=
            mul_le_mul (Real.rpow_le_rpow (by positivity) hbase_le (by norm_num)) hD_succ_le
              (D_Nkl_pow_nonneg ..) (by positivity)
        _ = _ := by ring
    have hC_step := hC_succ_le (l := l) (k := k₀) (b := b') (R := R) hl1_le
      (by dsimp only [n] at hnk0_pos; linarith) hB'_pos.le hR_pos
    dsimp only at hC_step
    have hC_rpow := Real.rpow_le_rpow (C_Nkl_pow_nonneg ..) hC_step (inv_nonneg.mpr hnk0_pos.le)
    have hs_mk'_pos : 0 < s_mk' := by dsimp only [s_mk']; positivity
    have hC_rpow_eq : (2 * s_mk' ^ (n m - k₀) *
        C_Nkl_pow (φ m) k₀ l K (εm m) Φ R b'') ^ (n m - k₀)⁻¹ =
        2 ^ (n m - k₀)⁻¹ * s_mk' * C_Nkl (φ m) k₀ l K (εm m) Φ R b'' := by
      rw [Real.mul_rpow (by positivity) (C_Nkl_pow_nonneg ..),
        Real.mul_rpow zero_le_two (Real.rpow_nonneg hs_mk'_pos.le _),
        ← Real.rpow_mul hs_mk'_pos.le, mul_inv_cancel₀ hnk0_pos.ne', Real.rpow_one, C_Nkl_def]
    rw [← C_Nkl_def, show (ρ₀ * volume.real R / ((φ m : ℝ) * D)) ^ (1 / 3 : ℝ) = εm m from rfl,
      show 3 * (φ m : ℝ) / 2 = n m from rfl, hC_rpow_eq] at hC_rpow
    have hC_succ_pow_le : (C_Nkl (φ m) k₀ (l + 1) K (εm m) Φ R b') ^ (n m - k₁_succ) ≤
        2 * Real.exp (B₀ * C_mk) * (C ρ₀ B₀ / 4) ^ (-(3 / 2 : ℝ)) *
          (C_Nkl (φ m) k₀ l K (εm m) Φ R b'') ^ (n m - k₁) := by
      have hr1 := Real.rpow_le_rpow (C_Nkl_nonneg ..) hC_rpow hnk_s_pos.le
      rw [Real.mul_rpow (by positivity) (C_Nkl_nonneg ..),
        Real.mul_rpow (by positivity) hs_mk'_pos.le,
        ← Real.rpow_mul zero_le_two, inv_mul_eq_div] at hr1
      have h2_le : (2 : ℝ) ^ ((n m - k₁_succ) / (n m - k₀)) ≤ 2 := by
        have hexp_le1 : (n m - k₁_succ) / (n m - k₀) ≤ 1 :=
          (div_le_one hnk0_pos).mpr (by dsimp only [k₀, k₁_succ]; push_cast; linarith)
        exact (Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le1).trans_eq (Real.rpow_one 2)
      have hsmk_le : s_mk' ^ (n m - k₁_succ) ≤ Real.exp (B₀ * C_mk) := by
        have h1 : s_mk' ≤ Real.exp ((b' / n m) * C_mk) := by
          dsimp only [s_mk']; linarith [Real.add_one_le_exp ((b' / n m) * C_mk)]
        have h2 := (Real.rpow_le_rpow hs_mk'_pos.le h1 hnk_s_pos.le).trans_eq
          (Real.exp_mul _ _).symm
        refine h2.trans (Real.exp_le_exp.mpr ?_)
        have hnk_le_n : n m - k₁_succ ≤ n m := by dsimp only [k₁_succ]; push_cast; linarith
        calc (b' / n m) * C_mk * (n m - k₁_succ)
            ≤ (B₀ / n m) * C_mk * n m :=
              mul_le_mul (mul_le_mul_of_nonneg_right
                ((div_le_div_iff_of_pos_right hn_pos).mpr hB'_le) hC_mk_nn)
                hnk_le_n hnk_s_pos.le (by positivity)
          _ = B₀ * C_mk := by field_simp [hn_pos.ne']
      have hCb''_pos : C ρ₀ B₀ / 4 ≤ C_Nkl (φ m) k₀ l K (εm m) Φ R b'' := hmC_lb b'' hb''_in
      have hCb''_split : (C_Nkl (φ m) k₀ l K (εm m) Φ R b'') ^ (n m - k₁_succ) ≤
          (C ρ₀ B₀ / 4) ^ (-(3 / 2 : ℝ)) *
            (C_Nkl (φ m) k₀ l K (εm m) Φ R b'') ^ (n m - k₁) := by
        have hexp_eq : n m - k₁_succ = -(3 / 2 : ℝ) + (n m - k₁) := by
          dsimp only [k₁_succ, k₁]; push_cast; ring
        have hpos_b'' : 0 < C_Nkl (φ m) k₀ l K (εm m) Φ R b'' :=
          (div_pos hC_pos (by norm_num)).trans_le hCb''_pos
        rw [hexp_eq, Real.rpow_add hpos_b'']
        have hinv_le : (C_Nkl (φ m) k₀ l K (εm m) Φ R b'') ^ (-(3 / 2 : ℝ)) ≤
            (C ρ₀ B₀ / 4) ^ (-(3 / 2 : ℝ)) := by
          rw [Real.rpow_neg hpos_b''.le, Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) hCb''_pos (by norm_num))
        exact mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg hpos_b''.le _)
      calc (C_Nkl (φ m) k₀ (l + 1) K (εm m) Φ R b') ^ (n m - k₁_succ)
          ≤ 2 ^ ((n m - k₁_succ) / (n m - k₀)) * s_mk' ^ (n m - k₁_succ) *
              (C_Nkl (φ m) k₀ l K (εm m) Φ R b'') ^ (n m - k₁_succ) := hr1
        _ ≤ 2 * Real.exp (B₀ * C_mk) *
              ((C ρ₀ B₀ / 4) ^ (-(3 / 2 : ℝ)) *
                (C_Nkl (φ m) k₀ l K (εm m) Φ R b'') ^ (n m - k₁)) :=
            mul_le_mul (mul_le_mul h2_le hsmk_le (by positivity) zero_le_two) hCb''_split
              (Real.rpow_nonneg (C_Nkl_nonneg ..) _) (by positivity)
        _ = _ := by ring
    have hC_ratio_le : (C_Nkl (φ m) k₀ l K (εm m) Φ R b'') ^ (n m - k₁) *
        (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (-(n m - k₁)) ≤ Real.exp K_inc := by
      have h1 := (hinc () (Set.mem_univ _) (b'' - B₀) hb''_inc).2
      rw [show B₀ + (b'' - B₀) = b'' by ring] at h1
      have hdiff_le : C_Nkl (φ m) k₀ l K (εm m) Φ R b'' -
          C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ ≤ (|C_b| + 1) * (M_shift / n m) := by
        have hcb_le : C_b * (b'' - B₀) ≤ |C_b| * |b'' - B₀| :=
          (le_abs_self _).trans_eq (abs_mul C_b (b'' - B₀))
        have hdist_sh : |b'' - B₀| ≤ M_shift / n m := by
          rw [abs_of_nonpos (sub_nonpos.mpr hB''_le), neg_sub]; exact hB''_diff
        have hmul := mul_le_mul_of_nonneg_left hdist_sh (by positivity : 0 ≤ |C_b| + 1)
        have h1' : C_Nkl (φ m) k₀ l K (εm m) Φ R b'' - C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ -
            C_b * (b'' - B₀) ≤ |b'' - B₀| :=
          (le_abs_self _).trans (by simpa only [C_Nkl_rho_def, εm, one_mul] using h1)
        linarith only [hcb_le, hmul, h1']
      have hCB0_lb : C ρ₀ B₀ / 4 ≤ C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ :=
        hmC_lb B₀ (Ioo_subset_Icc_self hB₀_in)
      have hquot_le : C_Nkl (φ m) k₀ l K (εm m) Φ R b'' / C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ ≤
          1 + K_inc / n m := by
        have hsub_div : C_Nkl (φ m) k₀ l K (εm m) Φ R b'' / C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ - 1 =
            (C_Nkl (φ m) k₀ l K (εm m) Φ R b'' - C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) /
              C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ := by field_simp [hCB0_pos.ne']
        have hdiv2 : (C_Nkl (φ m) k₀ l K (εm m) Φ R b'' - C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) /
            C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ ≤ K_inc / n m := by
          calc (C_Nkl (φ m) k₀ l K (εm m) Φ R b'' - C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) /
                C_Nkl (φ m) k₀ l K (εm m) Φ R B₀
              ≤ ((|C_b| + 1) * (M_shift / n m)) / C_Nkl (φ m) k₀ l K (εm m) Φ R B₀ :=
                div_le_div_of_nonneg_right hdiff_le hCB0_pos.le
            _ ≤ ((|C_b| + 1) * (M_shift / n m)) / (C ρ₀ B₀ / 4) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hCB0_lb
            _ = K_inc / n m := by dsimp only [K_inc]; ring
        linarith only [hsub_div, hdiv2]
      have hq_exp : (C_Nkl (φ m) k₀ l K (εm m) Φ R b'' / C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^
          (n m - k₁) ≤ Real.exp K_inc := by
        have h1_exp : 1 + K_inc / n m ≤ Real.exp (K_inc / n m) := by
          linarith [Real.add_one_le_exp (K_inc / n m)]
        have h2_exp := (Real.rpow_le_rpow (div_nonneg (C_Nkl_nonneg ..) hCB0_pos.le)
          (hquot_le.trans h1_exp) (by linarith : 0 ≤ n m - k₁)).trans_eq (Real.exp_mul _ _).symm
        refine h2_exp.trans (Real.exp_le_exp.mpr ?_)
        have hK_nn : 0 ≤ K_inc := by dsimp only [K_inc, M_shift]; positivity
        calc (K_inc / n m) * (n m - k₁) ≤ (K_inc / n m) * n m :=
              mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hK_nn hn_pos.le)
          _ = K_inc := div_mul_cancel₀ _ hn_pos.ne'
      rwa [Real.div_rpow (C_Nkl_nonneg ..) hCB0_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg hCB0_pos.le] at hq_exp
    have hs_om_pos : 0 < s_om := by
      dsimp only [s_om]
      have : (B₀ / n m) * ω_val ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg hB₀.le hn_pos.le) hω_ub
      linarith
    have hs_om_pow : s_om ^ (n m - (k₁ + 1)) ≤ Real.exp (-B₀ * ω_val) := by
      have h1 : s_om ≤ Real.exp (-(B₀ / n m) * ω_val) := by
        dsimp only [s_om]; linarith [Real.add_one_le_exp (-(B₀ / n m) * ω_val)]
      have h2 := (Real.rpow_le_rpow hs_om_pos.le h1 (by linarith : 0 ≤ n m - (k₁ + 1))).trans_eq
        (Real.exp_mul _ _).symm
      refine h2.trans (Real.exp_le_exp.mpr ?_)
      have hu_nn : 0 ≤ -(B₀ / n m) * ω_val :=
        mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (div_nonneg hB₀.le hn_pos.le)) hω_ub
      calc -(B₀ / n m) * ω_val * (n m - (k₁ + 1))
          ≤ -(B₀ / n m) * ω_val * n m := mul_le_mul_of_nonneg_left (by linarith) hu_nn
        _ = (-B₀ * ω_val) * (n m * (n m)⁻¹) := by ring
        _ = -B₀ * ω_val := by rw [mul_inv_cancel₀ hn_pos.ne', mul_one]
    calc s_om ^ (n m - (k₁ + 1)) *
          D_Nkl_pow (φ m) (k₁ + 1) (l + 1) K (εm m) Φ R (Fin.snoc x₀ z) b' *
          (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (-(n m - k₁))
        ≤ Real.exp (-B₀ * ω_val) *
            (M_X1 ^ (1 / 2 : ℝ) * M_succ_cap *
              (2 * Real.exp (B₀ * C_mk) * (C ρ₀ B₀ / 4) ^ (-(3 / 2 : ℝ)) *
                (C_Nkl (φ m) k₀ l K (εm m) Φ R b'') ^ (n m - k₁))) *
            (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (-(n m - k₁)) := by
          have hp1 := mul_le_mul hs_om_pow (hD_k1_le.trans
            (mul_le_mul_of_nonneg_left hC_succ_pow_le (by dsimp only [M_succ_cap]; positivity)))
            (D_Nkl_pow_nonneg ..) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right hp1 (Real.rpow_nonneg hCB0_pos.le _)
      _ = M_X1 ^ (1 / 2 : ℝ) * M_succ_cap * 2 * Real.exp (B₀ * C_mk) *
            (C ρ₀ B₀ / 4) ^ (-(3 / 2 : ℝ)) *
            ((C_Nkl (φ m) k₀ l K (εm m) Φ R b'') ^ (n m - k₁) *
              (C_Nkl (φ m) k₀ l K (εm m) Φ R B₀) ^ (-(n m - k₁))) *
            Real.exp (-B₀ * ω_val) := by ring
      _ ≤ K_common * Real.exp (-B₀ * ω_val) := by
          dsimp only [K_common]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hC_ratio_le (by dsimp only [M_succ_cap]; positivity))
            (Real.exp_pos _).le
  have hcoord_bd : ∀ i : Fin l,
      ‖gradXi_g_Nkl (φ m) k₁ l K (εm m) Φ Φ' R x ξ B₀ i‖ ≤
        (2 * K * B₀ * (ρ₀ / D)) * (K_caseA * I_exp + K_caseB * I_tail) := fun i ↦
    norm_gradXi_g_Nkl_le_db hΦ hmN hnk_2 hK_pos hε_pos hB₀ hR_meas hR_pos hε3 hm_bd_nn hm_bd
      hr_core hcore_Φ hLD1_nn (fun x₁ ↦ hW_lb_D1 x₁ hN1 hl1_le hK_pos.le hε_pos) hCB0_pos
      hK_common_nn hratio_step i
  calc ‖∑ i : Fin l, embedDualCoord i (gradXi_g_Nkl (φ m) k₁ l K (εm m) Φ Φ' R x ξ B₀ i)‖
      ≤ ∑ i : Fin l, ‖embedDualCoord i (gradXi_g_Nkl (φ m) k₁ l K (εm m) Φ Φ' R x ξ B₀ i)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin l, ‖gradXi_g_Nkl (φ m) k₁ l K (εm m) Φ Φ' R x ξ B₀ i‖ :=
        Finset.sum_le_sum fun i _ ↦ ((embedDualCoord i).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_embedDualCoord_le i))
    _ ≤ ∑ _i : Fin l, ((2 * K * B₀ * (ρ₀ / D)) * (K_caseA * I_exp + K_caseB * I_tail)) :=
        Finset.sum_le_sum fun i _ ↦ hcoord_bd i
    _ = M_grad := by dsimp only [M_grad]; simp

end Papers.arxiv_2608_10612
