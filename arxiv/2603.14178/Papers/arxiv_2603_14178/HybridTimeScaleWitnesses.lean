module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Abbas, Abdelhalim Azzouz, Gauhar
   Rahman, Khidir Shaib Mohamed, "A fractional variational problem on a continuous-discrete time
   scale: coercivity and weak solvability", arXiv:2603.14178v2, https://arxiv.org/abs/2603.14178.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».arxiv_2603_14178.HybridTimeScaleGalerkin

/-!
# Explicit Non-Vacuity Witnesses on $\mathbb{T} = [0, 1] \cup \{2, 3\}$ (Section 5.2)

This module proves explicit non-vacuity witnesses for the two-node variational problem and its
reduced Galerkin subspace from Section 5 of Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, and
Khidir Shaib Mohamed, *A fractional variational problem on a continuous-discrete time scale:
coercivity and weak solvability* (`arXiv:2603.14178v2`): a constant equilibrium solution under
uniform constant data, and a non-constant affine state with strictly positive continuous,
interface, discrete, and total hybrid energies.

## Main declarations

- `Papers.«arxiv-2603.14178».nonvacuity_constant_equilibrium`: global minimum and weak-solution
  witness for constant data $(f_0, F, G) = (c_0, c_0, c_0)$ in $\mathcal{X}_{\mathrm{red}}$.
- `Papers.«arxiv-2603.14178».nonvacuity_nonconstant_hybrid_energy_pos`: strict positivity of
  `energyCC`, `energyCD`, `energyDD`, and `hybridEnergy` on $u = (x \mapsto x, 2, 3)$.

## Source correspondence

Complements Section 5.1–5.2 (`HybridTimeScaleExample` and `HybridTimeScaleGalerkin`, lines
774–829 of `A_non_local_transmission.tex`) of Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, and
Khidir Shaib Mohamed, *A fractional variational problem on a continuous-discrete time scale:
coercivity and weak solvability* (`arXiv:2603.14178v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_14178

open MeasureTheory

/-! ### 5. Explicit constant and non-constant non-vacuity witnesses -/

/-- Non-vacuity witness on $\mathbb{T} = [0, 1] \cup \{2, 3\}$: for any $\alpha < 1$,
$\lambda > 0$, and $c_0 \in \mathbb{R}$, under constant data $(f_0, F, G) = (c_0, c_0, c_0)$, the
constant equilibrium state $u_0 = (c_0 / \lambda, c_0 / \lambda, c_0 / \lambda)$ lies in
$\mathcal{X}_{\mathrm{red}}$, solves the coupled continuous-discrete system, and attains the
global minimum of $\mathcal{J}$ on $\mathcal{H}_\alpha(\mathbb{T})$. -/
theorem nonvacuity_constant_equilibrium {α : ℝ} (hα₁ : α < 1)
    {lam : ℝ} (hlam : 0 < lam) (c₀ : ℝ) :
    let f₀ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) :=
      (affineGagliardoH hα₁ 0 c₀).toLp
    let u₀ : HybridSpace 2 α :=
      mkTimeScaleElement α (affineGagliardoH hα₁ 0 (c₀ / lam)) (c₀ / lam) (c₀ / lam)
    u₀ ∈ reducedGalerkinSubspace hα₁ ∧
      (∀ w : HybridSpace 2 α,
        timeScaleFunctional α lam f₀ c₀ c₀ u₀ ≤ timeScaleFunctional α lam f₀ c₀ c₀ w) := by
  intro f₀ u₀
  have hu₀_ae : (u₀.cont.toLp : ℝ → ℝ) =ᵐ[
      (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ c₀ / lam := by
    have h := GagliardoH.coeFn_ofLipschitzWith (Ω := Set.Ioo (0 : ℝ) 1) hα₁
      (Metric.isBounded_Ioo 0 1) (affineLipschitzWith 0 (c₀ / lam))
    filter_upwards [h] with x hx
    dsimp only [u₀]
    rw [mkTimeScaleElement_cont, affineGagliardoH_def, hx]
    ring
  have hf₀_ae : (f₀ : ℝ → ℝ) =ᵐ[
      (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ c₀ := by
    have h := GagliardoH.coeFn_ofLipschitzWith (Ω := Set.Ioo (0 : ℝ) 1) hα₁
      (Metric.isBounded_Ioo 0 1) (affineLipschitzWith 0 c₀)
    filter_upwards [h] with x hx
    dsimp only [f₀]
    rw [affineGagliardoH_def, hx]
    ring
  have hc2 : u₀.coeff 2 = c₀ / lam := mkTimeScaleElement_coeff_two _ _ _ _
  have hc3 : u₀.coeff 3 = c₀ / lam := mkTimeScaleElement_coeff_three _ _ _ _
  refine ⟨(mem_reducedGalerkinSubspace_iff hα₁ u₀).mpr ⟨0, c₀ / lam, c₀ / lam, c₀ / lam, rfl⟩, ?_⟩
  refine (example_minimizer_iff_weak hlam f₀ c₀ c₀ u₀).mpr ?_
  refine (example_weak_iff_splitting α lam f₀ c₀ c₀ u₀).mpr ⟨?_, ?_, ?_⟩
  · intro ψ
    have hgb : gagliardoBilin α (Set.Ioo (0 : ℝ) 1) u₀.cont ψ = 0 := by
      rw [gagliardoBilin_real_eq_integral]
      have houter : (fun x : ℝ ↦ ∫ y in Set.Ioo (0 : ℝ) 1,
          ((u₀.cont.toLp : ℝ → ℝ) x - (u₀.cont.toLp : ℝ → ℝ) y) *
            ((ψ.toLp : ℝ → ℝ) x - (ψ.toLp : ℝ → ℝ) y) /
            |x - y| ^ (1 + 2 * α)) =ᵐ[
          (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
        filter_upwards [hu₀_ae] with x hx
        have hinner : (fun y : ℝ ↦
            ((u₀.cont.toLp : ℝ → ℝ) x - (u₀.cont.toLp : ℝ → ℝ) y) *
              ((ψ.toLp : ℝ → ℝ) x - (ψ.toLp : ℝ → ℝ) y) /
              |x - y| ^ (1 + 2 * α)) =ᵐ[
            (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
          filter_upwards [hu₀_ae] with y hy
          simp [hx, hy]
        rw [integral_congr_ae hinner]
        simp
      rw [integral_congr_ae houter]
      simp
    have hi2 : (∫ x in Set.Ioo (0 : ℝ) 1,
        (u₀.coeff 2 - (u₀.cont.toLp : ℝ → ℝ) x) * (ψ.toLp : ℝ → ℝ) x /
          |(2 : ℝ) - x| ^ (1 + 2 * α)) = 0 := by
      have hae : (fun x ↦
          (u₀.coeff 2 - (u₀.cont.toLp : ℝ → ℝ) x) * (ψ.toLp : ℝ → ℝ) x /
            |(2 : ℝ) - x| ^ (1 + 2 * α)) =ᵐ[
          (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
        filter_upwards [hu₀_ae] with x hx
        simp [hc2, hx]
      rw [integral_congr_ae hae]
      simp
    have hi3 : (∫ x in Set.Ioo (0 : ℝ) 1,
        (u₀.coeff 3 - (u₀.cont.toLp : ℝ → ℝ) x) * (ψ.toLp : ℝ → ℝ) x /
          |(3 : ℝ) - x| ^ (1 + 2 * α)) = 0 := by
      have hae : (fun x ↦
          (u₀.coeff 3 - (u₀.cont.toLp : ℝ → ℝ) x) * (ψ.toLp : ℝ → ℝ) x /
            |(3 : ℝ) - x| ^ (1 + 2 * α)) =ᵐ[
          (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
        filter_upwards [hu₀_ae] with x hx
        simp [hc3, hx]
      rw [integral_congr_ae hae]
      simp
    have hmass : lam * (∫ x in Set.Ioo (0 : ℝ) 1,
        (u₀.cont.toLp : ℝ → ℝ) x * (ψ.toLp : ℝ → ℝ) x) =
        ∫ x in Set.Ioo (0 : ℝ) 1, (f₀ : ℝ → ℝ) x * (ψ.toLp : ℝ → ℝ) x := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hu₀_ae, hf₀_ae] with x hux hfx
      rw [hux, hfx, ← mul_assoc, mul_div_cancel₀ c₀ hlam.ne']
    rw [hgb, hi2, hi3, hmass]
    ring
  · have hi2 : (∫ x in Set.Ioo (0 : ℝ) 1,
        (u₀.coeff 2 - (u₀.cont.toLp : ℝ → ℝ) x) / |(2 : ℝ) - x| ^ (1 + 2 * α)) = 0 := by
      have hae : (fun x ↦
          (u₀.coeff 2 - (u₀.cont.toLp : ℝ → ℝ) x) / |(2 : ℝ) - x| ^ (1 + 2 * α)) =ᵐ[
          (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
        filter_upwards [hu₀_ae] with x hx
        simp [hc2, hx]
      rw [integral_congr_ae hae]
      simp
    rw [hi2, hc2, hc3, sub_self, mul_zero, zero_add, mul_div_cancel₀ c₀ hlam.ne', zero_add]
  · have hi3 : (∫ x in Set.Ioo (0 : ℝ) 1,
        (u₀.coeff 3 - (u₀.cont.toLp : ℝ → ℝ) x) / |(3 : ℝ) - x| ^ (1 + 2 * α)) = 0 := by
      have hae : (fun x ↦
          (u₀.coeff 3 - (u₀.cont.toLp : ℝ → ℝ) x) / |(3 : ℝ) - x| ^ (1 + 2 * α)) =ᵐ[
          (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
        filter_upwards [hu₀_ae] with x hx
        simp [hc3, hx]
      rw [integral_congr_ae hae]
      simp
    rw [hi3, hc2, hc3, sub_self, mul_zero, zero_add, mul_div_cancel₀ c₀ hlam.ne', zero_add]

/-- Non-constant non-vacuity witness on $\mathbb{T} = [0, 1] \cup \{2, 3\}$: for any
$\alpha < 1$, the non-constant element $u = (x \mapsto x, 2, 3) \in \mathcal{X}_{\mathrm{red}}$
has strictly positive continuous, continuous-discrete interface, discrete-discrete, and total
hybrid energies. -/
theorem nonvacuity_nonconstant_hybrid_energy_pos {α : ℝ} (hα₁ : α < 1) :
    let u : HybridSpace 2 α := mkTimeScaleElement α (affineGagliardoH hα₁ 1 0) 2 3
    u ∈ reducedGalerkinSubspace hα₁ ∧
      0 < energyCC α u.cont ∧
      0 < energyCD α u ∧
      0 < energyDD α u.disc ∧
      0 < hybridEnergy α u := by
  intro u
  have hmem : u ∈ reducedGalerkinSubspace hα₁ :=
    (mem_reducedGalerkinSubspace_iff hα₁ u).mpr ⟨1, 0, 2, 3, rfl⟩
  have hid_eq : affineGagliardoH hα₁ 1 0 =
      GagliardoH.ofLipschitzWith hα₁ (Metric.isBounded_Ioo 0 1) LipschitzWith.id := by
    apply GagliardoH.toLp_injective
    apply Lp.ext
    have h1 := GagliardoH.coeFn_ofLipschitzWith (Ω := Set.Ioo (0 : ℝ) 1) hα₁
      (Metric.isBounded_Ioo 0 1) (affineLipschitzWith 1 0)
    have h2 := GagliardoH.coeFn_ofLipschitzWith (Ω := Set.Ioo (0 : ℝ) 1) hα₁
      (Metric.isBounded_Ioo 0 1) LipschitzWith.id
    filter_upwards [h1, h2] with x hx1 hx2
    rw [affineGagliardoH_def, hx1, hx2, id_eq]
    ring
  have hcc : 0 < energyCC α u.cont := by
    dsimp only [u]
    rw [energyCC_def, mkTimeScaleElement_cont, hid_eq]
    exact gagliardoSeminormSq_id_Ioo_pos hα₁
  have hcd : 0 < energyCD α u := by
    rw [energyCD_def, Fin.sum_univ_two]
    have h1_nn : 0 ≤ ∫ x in Set.Ioo (0 : ℝ) 1,
        |u.disc 1 - (u.cont.toLp : ℝ → ℝ) x| ^ 2 / |hybridNode (1 : Fin 2) - x| ^ (1 + 2 * α) :=
      integral_nonneg fun _ ↦ by positivity
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
    have hfin : IsFiniteMeasure μ₀ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
    let c : ℝ := (max (1 : ℝ) ((2 : ℝ) ^ (1 + 2 * α)))⁻¹
    have hc_pos : 0 < c :=
      inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    let m : ℝ := min (1 : ℝ) ((2 : ℝ) ^ (1 + 2 * α))
    have hm_pos : 0 < m := lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _)
    have hu_ae : (u.cont.toLp : ℝ → ℝ) =ᵐ[μ₀] fun x : ℝ ↦ x := by
      have h := GagliardoH.coeFn_ofLipschitzWith (Ω := Set.Ioo (0 : ℝ) 1) hα₁
        (Metric.isBounded_Ioo 0 1) (affineLipschitzWith 1 0)
      filter_upwards [h] with x hx
      dsimp only [u]
      rw [mkTimeScaleElement_cont, affineGagliardoH_def, hx]
      ring
    have haesm : AEStronglyMeasurable
        (fun x : ℝ ↦
          |u.disc 0 - (u.cont.toLp : ℝ → ℝ) x| ^ 2 / |hybridNode (0 : Fin 2) - x| ^ (1 + 2 * α))
        μ₀ := by
      simp_rw [div_eq_mul_inv]
      exact (by fun_prop : AEStronglyMeasurable
          (fun x : ℝ ↦ |u.disc 0 - (u.cont.toLp : ℝ → ℝ) x| ^ 2) μ₀).mul
        (by fun_prop : Measurable
          (fun x : ℝ ↦ (|hybridNode (0 : Fin 2) - x| ^ (1 + 2 * α))⁻¹)).aestronglyMeasurable
    have h0_int : Integrable
        (fun x : ℝ ↦
          |u.disc 0 - (u.cont.toLp : ℝ → ℝ) x| ^ 2 / |hybridNode (0 : Fin 2) - x| ^ (1 + 2 * α))
        μ₀ := by
      refine (integrable_const ((4 : ℝ) * m⁻¹)).mono' haesm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hu_ae] with x hx hux
      have hnode0 : hybridNode (0 : Fin 2) = 2 := by rw [hybridNode_def]; norm_num
      have hdisc0 : u.disc 0 = 2 := by
        dsimp only [u]
        rw [mkTimeScaleElement_disc]
        rfl
      have hlo : 1 ≤ |(2 : ℝ) - x| := (by linarith [hx.2] : 1 ≤ (2 : ℝ) - x).trans (le_abs_self _)
      have hhi : |(2 : ℝ) - x| ≤ (2 : ℝ) := by
        rw [abs_of_pos (by linarith [hx.2])]; linarith [hx.1]
      have hrpow_ge : m ≤ |(2 : ℝ) - x| ^ (1 + 2 * α) := by
        rcases le_or_gt 0 (1 + 2 * α) with he | he
        · exact (min_le_left _ _).trans
            (by simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hlo he)
        · exact (min_le_right _ _).trans
            (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hlo) hhi he.le)
      have hsq_le : |(2 : ℝ) - x| ^ 2 ≤ 4 := by nlinarith
      rw [hnode0, hdisc0, hux, Real.norm_eq_abs, abs_div, abs_pow, abs_abs,
        abs_of_pos (lt_of_lt_of_le hm_pos hrpow_ge), div_eq_mul_inv]
      exact mul_le_mul hsq_le (inv_anti₀ hm_pos hrpow_ge) (inv_nonneg.mpr (by positivity))
        (by positivity)
    have h0_ge : c ≤ ∫ x in Set.Ioo (0 : ℝ) 1,
        |u.disc 0 - (u.cont.toLp : ℝ → ℝ) x| ^ 2 / |hybridNode (0 : Fin 2) - x| ^ (1 + 2 * α) := by
      have hc_int : Integrable (fun _ : ℝ ↦ c) μ₀ := integrable_const c
      have hmono : (∫ _ : ℝ in Set.Ioo (0 : ℝ) 1, c) ≤
          ∫ x in Set.Ioo (0 : ℝ) 1,
            |u.disc 0 - (u.cont.toLp : ℝ → ℝ) x| ^ 2 /
              |hybridNode (0 : Fin 2) - x| ^ (1 + 2 * α) := by
        refine integral_mono_ae hc_int h0_int ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hu_ae] with x hx hux
        have hnode0 : hybridNode (0 : Fin 2) = 2 := by rw [hybridNode_def]; norm_num
        have hdisc0 : u.disc 0 = 2 := by
          dsimp only [u]
          rw [mkTimeScaleElement_disc]
          rfl
        have hlo : 1 ≤ |(2 : ℝ) - x| := (by linarith [hx.2] : 1 ≤ (2 : ℝ) - x).trans (le_abs_self _)
        have hhi : |(2 : ℝ) - x| ≤ (2 : ℝ) := by
          rw [abs_of_pos (by linarith [hx.2])]; linarith [hx.1]
        have hrpow_le : |(2 : ℝ) - x| ^ (1 + 2 * α) ≤ max (1 : ℝ) ((2 : ℝ) ^ (1 + 2 * α)) := by
          rcases le_or_gt 0 (1 + 2 * α) with he | he
          · exact (Real.rpow_le_rpow (abs_nonneg _) hhi he).trans (le_max_right _ _)
          · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one hlo he.le).trans
              (by simpa only [Real.one_rpow] using le_max_left (1 : ℝ) ((2 : ℝ) ^ (1 + 2 * α)))
        have hsq_ge : (1 : ℝ) ≤ |(2 : ℝ) - x| ^ 2 := by nlinarith
        rw [hnode0, hdisc0, hux, div_eq_mul_inv]
        have hinv_ge : c ≤ (|(2 : ℝ) - x| ^ (1 + 2 * α))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlo) _) hrpow_le
        calc c = 1 * c := (one_mul c).symm
          _ ≤ |(2 : ℝ) - x| ^ 2 * (|(2 : ℝ) - x| ^ (1 + 2 * α))⁻¹ :=
              mul_le_mul hsq_ge hinv_ge hc_pos.le (sq_nonneg _)
      have hc_val : (∫ _ : ℝ in Set.Ioo (0 : ℝ) 1, c) = c := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo]
        norm_num
      linarith
    linarith
  have hdd : 0 < energyDD α u.disc := by
    rw [energyDD_def, Finset.sum_filter, Finset.sum_product, Fin.sum_univ_two]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_ne_one,
      not_false_eq_true, one_ne_zero, zero_add, add_zero]
    have hn0 : hybridNode (0 : Fin 2) = 2 := by rw [hybridNode_def]; norm_num
    have hn1 : hybridNode (1 : Fin 2) = 3 := by rw [hybridNode_def]; norm_num
    have hd0 : u.disc 0 = 2 := by
      dsimp only [u]
      rw [mkTimeScaleElement_disc]
      rfl
    have hd1 : u.disc 1 = 3 := by
      dsimp only [u]
      rw [mkTimeScaleElement_disc]
      rfl
    rw [hn0, hn1, hd0, hd1]
    have h23 : |(2 : ℝ) - 3| = 1 := by norm_num
    have h32 : |(3 : ℝ) - 2| = 1 := by norm_num
    rw [h23, h32, Real.one_rpow]
    norm_num
  have htot : 0 < hybridEnergy α u := by
    rw [hybridEnergy_decomposition]
    linarith
  exact ⟨hmem, hcc, hcd, hdd, htot⟩

end Papers.arxiv_2603_14178
