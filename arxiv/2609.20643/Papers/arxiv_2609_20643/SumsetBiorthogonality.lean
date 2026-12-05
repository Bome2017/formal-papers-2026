module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Papers.arxiv_2609_20643.BilinearIdentity
public import Papers.arxiv_2609_20643.EssentialBiorthogonality
public import Papers.arxiv_2609_20643.TerminalPartition

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Terminal Sumset Multiplicity and General Biorthogonality

This module formalizes the geometric sumset multiplicity and general terminal biorthogonality
theorems of Section 3.1 (`30_direct_general_RGM-EN.tex:32-199`) of `arXiv:2609.20643`:

- `terminalSumset` and `ConvexPlanarCurve.RotatedGraphChart.terminal_sumset_multiplicity`
  (Lemma `lem:terminal-sumset-multiplicity`, proving both the combinatorial index-cluster bound
  up to summand interchange and uniform $O_{\Gamma, D, A}(1)$ multiplicity of
  $\{\mathcal{S}_{I, J}\}$).
- `ConvexPlanarCurve.RotatedGraphChart.biortho_general` (Proposition `prop:biortho-general`).

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace FourierTransform Pointwise
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

/-! ### 1. Geometric Multiplicity of Terminal Sumsets (`lem:terminal-sumset-multiplicity`) -/

/-- Thickened sumset $\mathcal{S}_{i, j} = \gamma(I_i) + \gamma(I_j) + B(0, 2 A R^{-1})$
associated to an ordered pair of caps in `P R` (`30_direct_general_RGM-EN.tex:37-39`). -/
noncomputable def terminalSumset (Γ : ConvexPlanarCurve) {a₀ b₀ : ℝ}
    (P : ℝ → OrderedCapPartition a₀ b₀) (R A : ℝ) (i j : ℕ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  (Γ.pos '' (P R).capIcc i) + (Γ.pos '' (P R).capIcc j) + Metric.ball 0 (2 * A * R⁻¹)

/-- Definitional unfolding of `terminalSumset`. -/
lemma terminalSumset_def (Γ : ConvexPlanarCurve) {a₀ b₀ : ℝ}
    (P : ℝ → OrderedCapPartition a₀ b₀) (R A : ℝ) (i j : ℕ) :
    terminalSumset Γ P R A i j =
      (Γ.pos '' (P R).capIcc i) + (Γ.pos '' (P R).capIcc j) +
        Metric.ball 0 (2 * A * R⁻¹) := by rfl

/-- Sumset inclusion $(\Omega_i) + (\Omega_j) \subseteq \mathcal{S}_{i, j}$ for
$\Omega_i = \gamma(I_i) + B(0, A R^{-1})$. -/
lemma add_cap_ball_subset_terminalSumset (Γ : ConvexPlanarCurve) {a₀ b₀ : ℝ}
    (P : ℝ → OrderedCapPartition a₀ b₀) (R A : ℝ) (i j : ℕ) :
    ((Γ.pos '' (P R).capIcc i) + Metric.ball 0 (A * R⁻¹)) +
        ((Γ.pos '' (P R).capIcc j) + Metric.ball 0 (A * R⁻¹)) ⊆
      terminalSumset Γ P R A i j := by
  rintro _ ⟨_, ⟨p₁, hp₁, e₁, he₁, rfl⟩, _, ⟨p₂, hp₂, e₂, he₂, rfl⟩, rfl⟩
  rw [terminalSumset_def]
  refine ⟨p₁ + p₂, ⟨p₁, hp₁, p₂, hp₂, rfl⟩, e₁ + e₂, ?_, by
    ext m; simp [PiLp.add_apply]; ring⟩
  rw [Metric.mem_ball, dist_zero_right] at he₁ he₂ ⊢
  calc ‖e₁ + e₂‖ ≤ ‖e₁‖ + ‖e₂‖ := norm_add_le _ _
    _ < A * R⁻¹ + A * R⁻¹ := add_lt_add he₁ he₂
    _ = 2 * A * R⁻¹ := by ring

namespace AdmissibleTerminalPartition

/-- Iterating `consecutive_comparable` bounds cap lengths and angular widths across bounded
combinatorial index distance `|i - j| ≤ M`. -/
lemma comparable_of_natAbs_le {Γ : ConvexPlanarCurve} {a₀ b₀ : ℝ}
    {P : ℝ → OrderedCapPartition a₀ b₀}
    (adm : AdmissibleTerminalPartition Γ a₀ b₀ P) {R : ℝ} (hR : 1 ≤ R)
    {i j M : ℕ} (hi : i < (P R).n) (hj : j < (P R).n)
    (hdist : Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ M) :
    (P R).capLen j ≤ adm.C_adj ^ M * (P R).capLen i ∧
      (P R).alpha Γ j ≤ adm.C_adj ^ M * (P R).alpha Γ i := by
  have hCad_pos : 0 < adm.C_adj := lt_of_lt_of_le zero_lt_one adm.one_le_adj
  have hstep : ∀ d : ℕ, ∀ a b : ℕ, a < (P R).n → b < (P R).n →
      Int.natAbs ((a : ℤ) - (b : ℤ)) = d →
      (P R).capLen b ≤ adm.C_adj ^ d * (P R).capLen a ∧
        (P R).alpha Γ b ≤ adm.C_adj ^ d * (P R).alpha Γ a := by
    intro d
    induction d with
    | zero =>
      intro a b _ _ hd
      have hab : a = b := by omega
      subst hab; simp
    | succ m ih =>
      intro a b ha hb hd
      rcases le_or_gt a b with hab | hba
      · have hb_pos : 1 ≤ b := by omega
        have hb1 : b - 1 < (P R).n := by omega
        have hd' : Int.natAbs ((a : ℤ) - ((b - 1 : ℕ) : ℤ)) = m := by omega
        have hprev := ih a (b - 1) ha hb1 hd'
        have hc := adm.consecutive_comparable hR (b - 1) (by omega)
        have hbm1 : b - 1 + 1 = b := by omega
        rw [hbm1] at hc
        refine ⟨?_, ?_⟩
        · calc (P R).capLen b ≤ adm.C_adj * (P R).capLen (b - 1) := hc.1.2
            _ ≤ adm.C_adj * (adm.C_adj ^ m * (P R).capLen a) :=
                mul_le_mul_of_nonneg_left hprev.1 hCad_pos.le
            _ = adm.C_adj ^ (m + 1) * (P R).capLen a := by rw [pow_succ', mul_assoc]
        · calc (P R).alpha Γ b ≤ adm.C_adj * (P R).alpha Γ (b - 1) := hc.2.2
            _ ≤ adm.C_adj * (adm.C_adj ^ m * (P R).alpha Γ a) :=
                mul_le_mul_of_nonneg_left hprev.2 hCad_pos.le
            _ = adm.C_adj ^ (m + 1) * (P R).alpha Γ a := by rw [pow_succ', mul_assoc]
      · have hb1 : b + 1 < (P R).n := by omega
        have hd' : Int.natAbs ((a : ℤ) - ((b + 1 : ℕ) : ℤ)) = m := by omega
        have hprev := ih a (b + 1) ha hb1 hd'
        have hc := adm.consecutive_comparable hR b hb1
        have hlen_le : (P R).capLen b ≤ adm.C_adj * (P R).capLen (b + 1) := by
          have := mul_le_mul_of_nonneg_left hc.1.1 hCad_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hCad_pos.ne', one_mul] at this
        have halpha_le : (P R).alpha Γ b ≤ adm.C_adj * (P R).alpha Γ (b + 1) := by
          have := mul_le_mul_of_nonneg_left hc.2.1 hCad_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hCad_pos.ne', one_mul] at this
        refine ⟨?_, ?_⟩
        · calc (P R).capLen b ≤ adm.C_adj * (P R).capLen (b + 1) := hlen_le
            _ ≤ adm.C_adj * (adm.C_adj ^ m * (P R).capLen a) :=
                mul_le_mul_of_nonneg_left hprev.1 hCad_pos.le
            _ = adm.C_adj ^ (m + 1) * (P R).capLen a := by rw [pow_succ', mul_assoc]
        · calc (P R).alpha Γ b ≤ adm.C_adj * (P R).alpha Γ (b + 1) := halpha_le
            _ ≤ adm.C_adj * (adm.C_adj ^ m * (P R).alpha Γ a) :=
                mul_le_mul_of_nonneg_left hprev.2 hCad_pos.le
            _ = adm.C_adj ^ (m + 1) * (P R).alpha Γ a := by rw [pow_succ', mul_assoc]
  set d := Int.natAbs ((i : ℤ) - (j : ℤ))
  have h1 := hstep d i j hi hj rfl
  have hpow : adm.C_adj ^ d ≤ adm.C_adj ^ M := pow_le_pow_right₀ adm.one_le_adj hdist
  exact ⟨h1.1.trans (mul_le_mul_of_nonneg_right hpow ((P R).capLen_pos hi).le),
    h1.2.trans (mul_le_mul_of_nonneg_right hpow
      (by rw [OrderedCapPartition.alpha_def]; exact Metric.diam_nonneg))⟩

end AdmissibleTerminalPartition

namespace ConvexPlanarCurve

namespace RotatedGraphChart

variable {Γ : ConvexPlanarCurve} (ch : Γ.RotatedGraphChart)

/-- On `[x(a), x(b)]`, `ch.phi` is `1`-Lipschitz (`|φ'(x)| ≤ 1`). -/
lemma phi_lipschitz {x y : ℝ}
    (hx : x ∈ Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b))
    (hy : y ∈ Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)) :
    |ch.phi x - ch.phi y| ≤ |x - y| := by
  have hxab : ch.xCoord ch.a < ch.xCoord ch.b :=
    ch.xCoord_strictMono ⟨le_rfl, ch.hab.le⟩ ⟨ch.hab.le, le_rfl⟩ ch.hab
  have huniq : UniqueDiffOn ℝ (Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)) :=
    uniqueDiffOn_Icc hxab
  have hord : ∀ u v, u ∈ Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b) →
      v ∈ Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b) → u ≤ v →
      |ch.phi v - ch.phi u| ≤ v - u := by
    intro u v hu hv huv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ch.phi
        (derivWithin ch.phi (Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b))) hlt
        (ch.contDiff_phi.continuousOn.mono (Set.Icc_subset_Icc hu.1 hv.2))
        (fun z hz ↦ by
          have hz_in : z ∈ Set.Ioo (ch.xCoord ch.a) (ch.xCoord ch.b) :=
            ⟨lt_of_le_of_lt hu.1 hz.1, lt_of_lt_of_le hz.2 hv.2⟩
          have hd := ch.hasDeriv_phi z (Set.Ioo_subset_Icc_self hz_in)
          rw [hd.derivWithin (huniq z (Set.Ioo_subset_Icc_self hz_in))]
          exact hd.hasDerivAt (Icc_mem_nhds hz_in.1 hz_in.2))
      have hξ_mem : ξ ∈ Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b) :=
        ⟨hu.1.trans hξ.1.le, hξ.2.le.trans hv.2⟩
      have hbd := ch.abs_deriv_phi_le ξ hξ_mem
      have hpos : 0 < v - u := sub_pos.mpr hlt
      have heq : ch.phi v - ch.phi u =
          derivWithin ch.phi (Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)) ξ * (v - u) :=
        ((eq_div_iff hpos.ne').mp hslope).symm
      rw [heq, abs_mul, abs_of_pos hpos]
      exact mul_le_of_le_one_left hpos.le hbd
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hord x y hx hy hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hord y x hy hx hyx

/-- Convexity inequality for `qPhi` on `J_x`: when `0 ≤ r₁ ≤ r₂` and `[xBar - r₂, xBar + r₂] ⊆ J_x`,
`(r₂ - r₁) * qPhiDerivWithin ch.phi J_x xBar r₁ ≤ qPhi ch.phi xBar r₂ - qPhi ch.phi xBar r₁`. -/
lemma mul_qPhiDerivWithin_le_qPhi_sub {xBar r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂)
    (hsub : Set.Icc (xBar - r₂) (xBar + r₂) ⊆ Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)) :
    (r₂ - r₁) *
        qPhiDerivWithin ch.phi (Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)) xBar r₁ ≤
      qPhi ch.phi xBar r₂ - qPhi ch.phi xBar r₁ := by
  rcases eq_or_lt_of_le hr₁₂ with rfl | hlt
  · simp
  · set J_x := Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)
    have hxab : ch.xCoord ch.a < ch.xCoord ch.b :=
      ch.xCoord_strictMono ⟨le_rfl, ch.hab.le⟩ ⟨ch.hab.le, le_rfl⟩ ch.hab
    have huniq : UniqueDiffOn ℝ J_x := uniqueDiffOn_Icc hxab
    have hphi'_eq : ∀ y ∈ J_x,
        derivWithin ch.phi J_x y = Real.tan (Γ.angle (ch.sOfX y) - ch.θ₀) := fun y hy ↦
      (ch.hasDeriv_phi y hy).derivWithin (huniq y hy)
    have hphi'_cont : ContinuousOn (derivWithin ch.phi J_x) J_x :=
      ch.contDiff_phi.continuousOn_derivWithin huniq (by norm_num)
    have hmap_p : Set.MapsTo (fun r : ℝ ↦ xBar + r) (Set.Icc r₁ r₂) J_x :=
      fun r hr ↦ hsub ⟨by linarith [hr.1, hr.2], by linarith [hr.2]⟩
    have hmap_m : Set.MapsTo (fun r : ℝ ↦ xBar - r) (Set.Icc r₁ r₂) J_x :=
      fun r hr ↦ hsub ⟨by linarith [hr.2], by linarith [hr.1, hr.2]⟩
    have hc_add : Continuous (fun r : ℝ ↦ xBar + r) := continuous_const.add continuous_id
    have hc_sub : Continuous (fun r : ℝ ↦ xBar - r) := continuous_const.sub continuous_id
    have hA_cont : ContinuousOn (fun r ↦ qPhiDerivWithin ch.phi J_x xBar r) (Set.Icc r₁ r₂) := by
      rw [show (fun r ↦ qPhiDerivWithin ch.phi J_x xBar r) =
        fun r ↦ derivWithin ch.phi J_x (xBar + r) - derivWithin ch.phi J_x (xBar - r) from
        funext (qPhiDerivWithin_def _ _ _)]
      exact (hphi'_cont.comp hc_add.continuousOn hmap_p).sub
        (hphi'_cont.comp hc_sub.continuousOn hmap_m)
    have hq_cont : ContinuousOn (fun r ↦ qPhi ch.phi xBar r) (Set.Icc r₁ r₂) := by
      rw [show (fun r ↦ qPhi ch.phi xBar r) =
        fun r ↦ ch.phi (xBar + r) + ch.phi (xBar - r) - 2 * ch.phi xBar from
        funext (qPhi_def _ _)]
      have hc := ch.contDiff_phi.continuousOn
      exact ((hc.comp hc_add.continuousOn hmap_p).add
        (hc.comp hc_sub.continuousOn hmap_m)).sub continuousOn_const
    have hint_A : IntervalIntegrable (fun r ↦ qPhiDerivWithin ch.phi J_x xBar r) volume r₁ r₂ := by
      apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hlt.le]
    have hftc : ∫ r in r₁..r₂, qPhiDerivWithin ch.phi J_x xBar r =
        qPhi ch.phi xBar r₂ - qPhi ch.phi xBar r₁ := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hq_cont
      · intro r hr
        have hp_in : xBar + r ∈ Set.Ioo (ch.xCoord ch.a) (ch.xCoord ch.b) :=
          ⟨lt_of_le_of_lt (hsub ⟨le_rfl, by linarith⟩).1 (by linarith [hr.1, hr.2]),
            lt_of_lt_of_le (by linarith [hr.2]) (hsub ⟨by linarith, le_rfl⟩).2⟩
        have hm_in : xBar - r ∈ Set.Ioo (ch.xCoord ch.a) (ch.xCoord ch.b) :=
          ⟨lt_of_le_of_lt (hsub ⟨le_rfl, by linarith⟩).1 (by linarith [hr.2]),
            lt_of_lt_of_le (by linarith [hr.1, hr.2]) (hsub ⟨by linarith, le_rfl⟩).2⟩
        have hd_p : HasDerivAt ch.phi (derivWithin ch.phi J_x (xBar + r)) (xBar + r) := by
          rw [hphi'_eq _ (Set.Ioo_subset_Icc_self hp_in)]
          exact (ch.hasDeriv_phi _ (Set.Ioo_subset_Icc_self hp_in)).hasDerivAt
            (Icc_mem_nhds hp_in.1 hp_in.2)
        have hd_m : HasDerivAt ch.phi (derivWithin ch.phi J_x (xBar - r)) (xBar - r) := by
          rw [hphi'_eq _ (Set.Ioo_subset_Icc_self hm_in)]
          exact (ch.hasDeriv_phi _ (Set.Ioo_subset_Icc_self hm_in)).hasDerivAt
            (Icc_mem_nhds hm_in.1 hm_in.2)
        have hcomp_p := hd_p.comp r ((hasDerivAt_id r).const_add xBar)
        have hcomp_m := hd_m.comp r ((hasDerivAt_const r xBar).sub (hasDerivAt_id r))
        have hcomb := (hcomp_p.add hcomp_m).sub_const (2 * ch.phi xBar)
        have hval : derivWithin ch.phi J_x (xBar + r) * 1 +
            derivWithin ch.phi J_x (xBar - r) * (0 - 1) =
            qPhiDerivWithin ch.phi J_x xBar r := by
          rw [qPhiDerivWithin_def]; ring
        rw [hval] at hcomb
        rw [show (fun s ↦ qPhi ch.phi xBar s) =
          fun x ↦ ch.phi (xBar + x) + ch.phi (xBar - x) - 2 * ch.phi xBar from
          funext (qPhi_def ch.phi xBar)]
        exact hcomb
      · exact hint_A
    have htan_mono : ∀ u v : ℝ, u ∈ J_x → v ∈ J_x → u ≤ v →
        derivWithin ch.phi J_x u ≤ derivWithin ch.phi J_x v := by
      intro u v hu hv huv
      rw [hphi'_eq u hu, hphi'_eq v hv]
      have hsu := ch.sOfX_mapsTo hu
      have hsv := ch.sOfX_mapsTo hv
      have hle_s := ch.sOfX_strictMono_and_lipschitz.1.monotoneOn hu hv huv
      have hle_ang := Γ.strictMonoOn_angle.monotoneOn (ch.sub_domain hsu) (ch.sub_domain hsv) hle_s
      have hpos_u : 0 < Real.cos (Γ.angle (ch.sOfX u) - ch.θ₀) :=
        lt_of_lt_of_le (by positivity) (ch.cos_bounds _ hsu).1
      have hpos_v : 0 < Real.cos (Γ.angle (ch.sOfX v) - ch.θ₀) :=
        lt_of_lt_of_le (by positivity) (ch.cos_bounds _ hsv).1
      have hdiff_tan : Real.tan (Γ.angle (ch.sOfX v) - ch.θ₀) -
          Real.tan (Γ.angle (ch.sOfX u) - ch.θ₀) =
          Real.sin (Γ.angle (ch.sOfX v) - Γ.angle (ch.sOfX u)) /
            (Real.cos (Γ.angle (ch.sOfX u) - ch.θ₀) *
              Real.cos (Γ.angle (ch.sOfX v) - ch.θ₀)) := by
        rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
          div_sub_div _ _ hpos_v.ne' hpos_u.ne',
          show Real.sin (Γ.angle (ch.sOfX v) - ch.θ₀) *
              Real.cos (Γ.angle (ch.sOfX u) - ch.θ₀) -
            Real.cos (Γ.angle (ch.sOfX v) - ch.θ₀) *
              Real.sin (Γ.angle (ch.sOfX u) - ch.θ₀) =
            Real.sin ((Γ.angle (ch.sOfX v) - ch.θ₀) - (Γ.angle (ch.sOfX u) - ch.θ₀)) from
              (Real.sin_sub _ _).symm,
          show (Γ.angle (ch.sOfX v) - ch.θ₀) - (Γ.angle (ch.sOfX u) - ch.θ₀) =
            Γ.angle (ch.sOfX v) - Γ.angle (ch.sOfX u) by ring,
          mul_comm (Real.cos (Γ.angle (ch.sOfX v) - ch.θ₀))]
      have hδ_le : Γ.angle (ch.sOfX v) - Γ.angle (ch.sOfX u) ≤ Real.pi := by
        have h1 := Γ.strictMonoOn_angle.monotoneOn (ch.sub_domain ⟨le_rfl, ch.hab.le⟩)
          (ch.sub_domain hsu) hsu.1
        have h2 := Γ.strictMonoOn_angle.monotoneOn (ch.sub_domain hsv)
          (ch.sub_domain ⟨ch.hab.le, le_rfl⟩) hsv.2
        linarith [ch.angle_range, Real.pi_pos]
      have hnn : 0 ≤ Real.tan (Γ.angle (ch.sOfX v) - ch.θ₀) -
          Real.tan (Γ.angle (ch.sOfX u) - ch.θ₀) := by
        rw [hdiff_tan]
        exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hle_ang) hδ_le)
          (mul_pos hpos_u hpos_v).le
      linarith
    rw [← hftc]
    calc (r₂ - r₁) * qPhiDerivWithin ch.phi J_x xBar r₁
        = ∫ _r in r₁..r₂, qPhiDerivWithin ch.phi J_x xBar r₁ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ∫ r in r₁..r₂, qPhiDerivWithin ch.phi J_x xBar r :=
          intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const hint_A fun r hr ↦ by
            rw [qPhiDerivWithin_def, qPhiDerivWithin_def]
            exact sub_le_sub
              (htan_mono _ _ (hsub ⟨by linarith [hr.1], by linarith [hr.1, hr.2]⟩)
                (hsub ⟨by linarith [hr.1, hr.2], by linarith [hr.2]⟩) (by linarith [hr.1]))
              (htan_mono _ _ (hsub ⟨by linarith [hr.2], by linarith [hr.1, hr.2]⟩)
                (hsub ⟨by linarith [hr.1, hr.2], by linarith [hr.1]⟩) (by linarith [hr.1]))

/-- Center-shifting comparison for `qPhiDerivWithin` under `|xBar - xBar'| ≤ r / 2`
(`30_direct_general_RGM-EN.tex:119-130`). -/
lemma qPhiDerivWithin_shift_center {D : ℝ} (hD : Γ.IsLocallyDoubling D) :
    ∃ c_shift > 0, ∀ {xBar xBar' r : ℝ}, 0 ≤ r →
      Set.Icc (xBar - r) (xBar + r) ⊆ Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b) →
      Set.Icc (xBar' - r) (xBar' + r) ⊆ Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b) →
      |xBar - xBar'| ≤ r / 2 →
      let J_x := Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)
      c_shift * qPhiDerivWithin ch.phi J_x xBar' r ≤ qPhiDerivWithin ch.phi J_x xBar r := by
  have hsr_pos : 0 < Γ.structuralRadius := Γ.structuralRadius_pos
  set c_frac : ℝ := 3 / (4 * Real.sqrt 2)
  have hc_frac_pos : 0 < c_frac := by positivity
  have hc_frac_le1 : c_frac ≤ 1 := by
    dsimp [c_frac]
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  obtain ⟨c_dbl, hc_dbl_pos, hsub_dbl_all⟩ :=
    ConvexPlanarCurve.doubling_local_comparison_subarcs
      ((Γ.isLocallyDoubling_iff D).mp hD).1 hc_frac_pos hc_frac_le1
  set r_min := (c_frac / 2) * Γ.structuralRadius
  have hr_min_pos : 0 < r_min := by positivity
  have hr_min_le : r_min ≤ 4 * Γ.structuralRadius := by
    dsimp [r_min]; nlinarith
  obtain ⟨m_sub, hm_sub_pos, hm_sub⟩ := Γ.exists_pos_le_terminalProd hr_min_pos hr_min_le
  set c_ang := min c_dbl (4 * m_sub / (Real.pi * r_min))
  have hc_ang_pos : 0 < c_ang := lt_min hc_dbl_pos (by positivity)
  refine ⟨c_ang / Real.pi, by positivity, fun {xBar xBar' r} hr hsub hsub' hdisp ↦ ?_⟩
  dsimp only
  set J_x := Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [qPhiDerivWithin_def]
  · set xL := max (xBar - r) (xBar' - r)
    set xR := min (xBar + r) (xBar' + r)
    have hx_len : (3 / 2 : ℝ) * r ≤ xR - xL := by
      dsimp [xL, xR]
      have h := abs_le.mp hdisp
      rcases le_total xBar xBar' with hle | hle
      · rw [max_eq_right (by linarith), min_eq_left (by linarith)]; linarith
      · rw [max_eq_left (by linarith), min_eq_right (by linarith)]; linarith
    have hxLR : xL ≤ xR := by linarith
    have hsub_inter : Set.Icc xL xR ⊆ J_x :=
      (Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)).trans hsub
    set s₁ := ch.sOfX (xBar - r)
    set s₂ := ch.sOfX (xBar + r)
    set s₁' := ch.sOfX (xBar' - r)
    set s₂' := ch.sOfX (xBar' + r)
    set sa := ch.sOfX xL
    set sb := ch.sOfX xR
    have hlip := ch.sOfX_strictMono_and_lipschitz
    have hsa_ge1 : s₁ ≤ sa :=
      hlip.1.monotoneOn (hsub ⟨le_rfl, by linarith⟩) (hsub_inter ⟨le_rfl, hxLR⟩) (le_max_left _ _)
    have hsb_le2 : sb ≤ s₂ :=
      hlip.1.monotoneOn (hsub_inter ⟨hxLR, le_rfl⟩) (hsub ⟨by linarith, le_rfl⟩) (min_le_left _ _)
    have hsa_ge1' : s₁' ≤ sa :=
      hlip.1.monotoneOn (hsub' ⟨le_rfl, by linarith⟩) (hsub_inter ⟨le_rfl, hxLR⟩)
        (le_max_right _ _)
    have hsb_le2' : sb ≤ s₂' :=
      hlip.1.monotoneOn (hsub_inter ⟨hxLR, le_rfl⟩) (hsub' ⟨by linarith, le_rfl⟩)
        (min_le_right _ _)
    have hsab : sa ≤ sb :=
      hlip.1.monotoneOn (hsub_inter ⟨le_rfl, hxLR⟩) (hsub_inter ⟨hxLR, le_rfl⟩) hxLR
    have hs_inter_len : (3 / 2 : ℝ) * r ≤ sb - sa :=
      hx_len.trans (hlip.2 xL (hsub_inter ⟨le_rfl, hxLR⟩) xR (hsub_inter ⟨hxLR, le_rfl⟩) hxLR).1
    have hs'_len : s₂' - s₁' ≤ 2 * Real.sqrt 2 * r := by
      have h := (hlip.2 (xBar' - r) (hsub' ⟨le_rfl, by linarith⟩) (xBar' + r)
        (hsub' ⟨by linarith, le_rfl⟩) (by linarith)).2
      linarith
    have hs'_dom : Set.Icc s₁' s₂' ⊆ Γ.paramDomain :=
      (Set.Icc_subset_Icc (ch.sOfX_mapsTo (hsub' ⟨le_rfl, by linarith⟩)).1
        (ch.sOfX_mapsTo (hsub' ⟨by linarith, le_rfl⟩)).2).trans ch.sub_domain
    have hang_inter : c_ang * (Γ.angle s₂' - Γ.angle s₁') ≤ Γ.angle sb - Γ.angle sa := by
      by_cases hsmall : s₂' - s₁' ≤ Γ.structuralRadius
      · have hfrac : c_frac * (s₂' - s₁') ≤ sb - sa := by
          calc c_frac * (s₂' - s₁')
              ≤ c_frac * (2 * Real.sqrt 2 * r) :=
                mul_le_mul_of_nonneg_left hs'_len hc_frac_pos.le
            _ = (3 / 2 : ℝ) * r := by
                dsimp [c_frac]; field_simp; ring
            _ ≤ sb - sa := hs_inter_len
        have hdbl := hsub_dbl_all Γ hD hs'_dom hsa_ge1' hsab hsb_le2' hsmall hfrac
        have hnn : 0 ≤ Γ.angle s₂' - Γ.angle s₁' := sub_nonneg.mpr
          (Γ.strictMonoOn_angle.monotoneOn (hs'_dom ⟨le_rfl, by linarith⟩)
            (hs'_dom ⟨by linarith, le_rfl⟩) (by linarith))
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hnn).trans hdbl
      · rw [not_le] at hsmall
        have hr_ge : r_min ≤ (sb - sa) / 2 := by
          have h1 : Γ.structuralRadius < 2 * Real.sqrt 2 * r := hsmall.trans_le hs'_len
          have hdiv : Γ.structuralRadius / (2 * Real.sqrt 2) ≤ r :=
            (div_le_iff₀' (by positivity)).mpr h1.le
          have h2 : c_frac * Γ.structuralRadius ≤ (3 / 2 : ℝ) * r := by
            calc c_frac * Γ.structuralRadius
                = (3 / 2 : ℝ) * (Γ.structuralRadius / (2 * Real.sqrt 2)) := by
                  dsimp [c_frac]; ring
              _ ≤ (3 / 2 : ℝ) * r := mul_le_mul_of_nonneg_left hdiv (by norm_num)
          dsimp [r_min]; linarith
        set mid := (sa + sb) / 2
        have hsub_ab : Set.Icc sa sb ⊆ Γ.paramDomain :=
          (Set.Icc_subset_Icc hsa_ge1' hsb_le2').trans hs'_dom
        rcases le_or_gt (sb - sa) (8 * Γ.structuralRadius) with hle8 | hgt8
        · have hmid := Γ.turningMeasure_ball_midpoint_paramDomain hsub_ab hsab hle8
          have hmono_b : (Γ.turningMeasure (Γ.intrinsicBall (Γ.pos mid) r_min)).toReal ≤
              Γ.angle sb - Γ.angle sa := by
            rw [← hmid.2]
            exact ENNReal.toReal_mono (Γ.turningMeasure_ne_top _)
              (measure_mono (Γ.intrinsicBall_mono hr_ge))
          have hm := hm_sub (Γ.pos mid) hmid.1
          rw [ConvexPlanarCurve.terminalProd_def] at hm
          have hturn_ge : m_sub / r_min ≤ Γ.angle sb - Γ.angle sa :=
            ((div_le_iff₀' hr_min_pos).mpr hm).trans hmono_b
          have hang_le : Γ.angle s₂' - Γ.angle s₁' ≤ Real.pi / 4 := by
            have hmono := Γ.strictMonoOn_angle.monotoneOn
            have h1 := hmono (ch.sub_domain ⟨le_rfl, ch.hab.le⟩)
              (hs'_dom ⟨le_rfl, by linarith⟩)
              (ch.sOfX_mapsTo (hsub' ⟨le_rfl, by linarith⟩)).1
            have h2 := hmono (hs'_dom ⟨by linarith, le_rfl⟩)
              (ch.sub_domain ⟨ch.hab.le, le_rfl⟩)
              (ch.sOfX_mapsTo (hsub' ⟨by linarith, le_rfl⟩)).2
            linarith [ch.angle_range]
          calc c_ang * (Γ.angle s₂' - Γ.angle s₁')
              ≤ (4 * m_sub / (Real.pi * r_min)) * (Real.pi / 4) :=
                mul_le_mul (min_le_right _ _) hang_le
                  (sub_nonneg.mpr (Γ.strictMonoOn_angle.monotoneOn
                    (hs'_dom ⟨le_rfl, by linarith⟩) (hs'_dom ⟨by linarith, le_rfl⟩) (by linarith)))
                  (by positivity)
            _ = m_sub / r_min := by field_simp
            _ ≤ Γ.angle sb - Γ.angle sa := hturn_ge
        · set sb' := sa + 2 * r_min
          have hsb'_le : sb' ≤ sb := by dsimp [sb', r_min, c_frac] at *; nlinarith
          have hsub_ab' : Set.Icc sa sb' ⊆ Γ.paramDomain :=
            (Set.Icc_subset_Icc le_rfl hsb'_le).trans hsub_ab
          have hmid := Γ.turningMeasure_ball_midpoint_paramDomain hsub_ab'
            (by dsimp [sb']; linarith)
            (by dsimp [sb', r_min]; nlinarith [hc_frac_le1, hsr_pos])
          have hrad_eq : (sb' - sa) / 2 = r_min := by dsimp [sb']; ring
          rw [hrad_eq] at hmid
          have hm := hm_sub _ hmid.1
          rw [ConvexPlanarCurve.terminalProd_def, hmid.2] at hm
          have hturn_ge : m_sub / r_min ≤ Γ.angle sb - Γ.angle sa := by
            have h1 : m_sub / r_min ≤ Γ.angle sb' - Γ.angle sa :=
              (div_le_iff₀' hr_min_pos).mpr hm
            have h2 : Γ.angle sb' ≤ Γ.angle sb :=
              Γ.strictMonoOn_angle.monotoneOn (hsub_ab ⟨by dsimp [sb']; linarith, hsb'_le⟩)
                (hsub_ab ⟨hsab, le_rfl⟩) hsb'_le
            linarith
          have hang_le : Γ.angle s₂' - Γ.angle s₁' ≤ Real.pi / 4 := by
            have hmono := Γ.strictMonoOn_angle.monotoneOn
            have h1 := hmono (ch.sub_domain ⟨le_rfl, ch.hab.le⟩)
              (hs'_dom ⟨le_rfl, by linarith⟩)
              (ch.sOfX_mapsTo (hsub' ⟨le_rfl, by linarith⟩)).1
            have h2 := hmono (hs'_dom ⟨by linarith, le_rfl⟩)
              (ch.sub_domain ⟨ch.hab.le, le_rfl⟩)
              (ch.sOfX_mapsTo (hsub' ⟨by linarith, le_rfl⟩)).2
            linarith [ch.angle_range]
          calc c_ang * (Γ.angle s₂' - Γ.angle s₁')
              ≤ (4 * m_sub / (Real.pi * r_min)) * (Real.pi / 4) :=
                mul_le_mul (min_le_right _ _) hang_le
                  (sub_nonneg.mpr (Γ.strictMonoOn_angle.monotoneOn
                    (hs'_dom ⟨le_rfl, by linarith⟩) (hs'_dom ⟨by linarith, le_rfl⟩) (by linarith)))
                  (by positivity)
            _ = m_sub / r_min := by field_simp
            _ ≤ Γ.angle sb - Γ.angle sa := hturn_ge
    have hs_dom : Set.Icc s₁ s₂ ⊆ Γ.paramDomain :=
      (Set.Icc_subset_Icc (ch.sOfX_mapsTo (hsub ⟨le_rfl, by linarith⟩)).1
        (ch.sOfX_mapsTo (hsub ⟨by linarith, le_rfl⟩)).2).trans ch.sub_domain
    have hang_le_s : Γ.angle sb - Γ.angle sa ≤ Γ.angle s₂ - Γ.angle s₁ := by
      have hmono := Γ.strictMonoOn_angle.monotoneOn
      have h1 := hmono (hs_dom ⟨le_rfl, by linarith⟩) (hs_dom ⟨hsa_ge1, hsab.trans hsb_le2⟩) hsa_ge1
      have h2 := hmono (hs_dom ⟨hsa_ge1.trans hsab, hsb_le2⟩) (hs_dom ⟨by linarith, le_rfl⟩) hsb_le2
      linarith
    have hb := (ch.qPhiDerivWithin_bounds hr hsub).1.1
    have hb' := (ch.qPhiDerivWithin_bounds hr hsub').1.2
    calc (c_ang / Real.pi) * qPhiDerivWithin ch.phi J_x xBar' r
        ≤ (c_ang / Real.pi) * (2 * (Γ.angle s₂' - Γ.angle s₁')) :=
          mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = (2 / Real.pi) * (c_ang * (Γ.angle s₂' - Γ.angle s₁')) := by ring
      _ ≤ (2 / Real.pi) * (Γ.angle s₂ - Γ.angle s₁) :=
          mul_le_mul_of_nonneg_left (hang_inter.trans hang_le_s) (by positivity)
      _ ≤ qPhiDerivWithin ch.phi J_x xBar r := hb

private lemma xCoord_mem_chart_Icc {t : ℝ} (ht : t ∈ Set.Icc ch.a ch.b) :
    ch.xCoord t ∈ Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b) := by
  rw [← ch.xCoord_image]; exact ⟨t, ht, rfl⟩

/-- For index-neighboring caps (`|i' - j'| ≤ n_nb`) with ordered parameters `u' ≤ v'`, the
shifted transverse defect `qPhi ch.phi xBar xTilde'` is $O_{\Gamma, D}(R^{-1})$. -/
private lemma qPhi_le_of_neighbor_caps {D a₀ b₀ : ℝ}
    {P : ℝ → OrderedCapPartition a₀ b₀}
    (hD : Γ.IsLocallyDoubling D)
    (adm : AdmissibleTerminalPartition Γ a₀ b₀ P)
    (hchart_sub : Set.Icc a₀ b₀ ⊆ Set.Icc ch.a ch.b)
    {c_shift : ℝ} (hc_shift_pos : 0 < c_shift)
    {R : ℝ} (hR : 1 ≤ R)
    {i' j' : ℕ} (hi' : i' < (P R).n) (hj' : j' < (P R).n)
    (hnb : Int.natAbs ((i' : ℤ) - (j' : ℤ)) ≤ adm.n_nb)
    {u' v' xBar : ℝ} (hu' : u' ∈ (P R).capIcc i') (hv' : v' ∈ (P R).capIcc j')
    (hu'v' : u' ≤ v')
    (hsub_x_t' : Set.Icc (xBar - (ch.xCoord v' - ch.xCoord u') / 2)
      (xBar + (ch.xCoord v' - ch.xCoord u') / 2) ⊆
      Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b))
    (hshift_hi : c_shift *
        qPhiDerivWithin ch.phi (Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b))
          xBar ((ch.xCoord v' - ch.xCoord u') / 2) ≤
      qPhiDerivWithin ch.phi (Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b))
        ((ch.xCoord u' + ch.xCoord v') / 2) ((ch.xCoord v' - ch.xCoord u') / 2)) :
    qPhi ch.phi xBar ((ch.xCoord v' - ch.xCoord u') / 2) ≤
      (((Real.pi / 2) / c_shift) * ((adm.n_nb + 1 : ℕ) : ℝ) ^ 2 *
        adm.C_adj ^ (2 * adm.n_nb) * adm.C_prod) * R⁻¹ := by
  have hCad_pos : 0 < adm.C_adj := lt_of_lt_of_le zero_lt_one adm.one_le_adj
  have hC_prod_pos : 0 < adm.C_prod := adm.C_prod_pos
  have hu'_ab0 : u' ∈ Set.Icc a₀ b₀ := (P R).capIcc_subset_Icc hi' hu'
  have hv'_ab0 : v' ∈ Set.Icc a₀ b₀ := (P R).capIcc_subset_Icc hj' hv'
  have hu'_ch : u' ∈ Set.Icc ch.a ch.b := hchart_sub hu'_ab0
  have hv'_ch : v' ∈ Set.Icc ch.a ch.b := hchart_sub hv'_ab0
  set J_x := Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)
  set xu' := ch.xCoord u'
  set xv' := ch.xCoord v'
  have hxu'_J : xu' ∈ J_x := ch.xCoord_mem_chart_Icc hu'_ch
  have hxv'_J : xv' ∈ J_x := ch.xCoord_mem_chart_Icc hv'_ch
  have hxuv' : xu' ≤ xv' := ch.xCoord_strictMono.monotoneOn hu'_ch hv'_ch hu'v'
  set xBar' := (xu' + xv') / 2
  set xTilde' := (xv' - xu') / 2
  have hxT'_nn : 0 ≤ xTilde' := by dsimp [xTilde']; linarith
  have hsub_x' : Set.Icc (xBar' - xTilde') (xBar' + xTilde') ⊆ J_x := by
    rw [show xBar' - xTilde' = xu' by dsimp [xBar', xTilde']; ring,
      show xBar' + xTilde' = xv' by dsimp [xBar', xTilde']; ring]
    exact Set.Icc_subset_Icc hxu'_J.1 hxv'_J.2
  have hq'_ub : qPhi ch.phi xBar xTilde' ≤ xTilde' * qPhiDerivWithin ch.phi J_x xBar xTilde' :=
    ((ch.qPhi_asymp_doubling hD).choose_spec.2 hxT'_nn hsub_x_t').1.2
  set lo_i := min i' j'
  set hi_i := max i' j'
  have hhi_lt : hi_i < (P R).n := max_lt hi' hj'
  have hxT'_nb : xTilde' ≤
      (((adm.n_nb + 1 : ℕ) : ℝ) / 2) * adm.C_adj ^ adm.n_nb * (P R).capLen i' := by
    have hu'_lo : (P R).knot lo_i ≤ u' := by
      have hk_le : (P R).knot lo_i ≤ (P R).knot i' :=
        (P R).knot_mono_on (min_le_left _ _) hi'.le
      have hu'_k := hu'; rw [OrderedCapPartition.capIcc_def] at hu'_k
      exact hk_le.trans hu'_k.1
    have hv'_hi : v' ≤ (P R).knot (hi_i + 1) := by
      have hk_ge : (P R).knot (j' + 1) ≤ (P R).knot (hi_i + 1) :=
        (P R).knot_mono_on (Nat.add_le_add_right (le_max_right _ _) 1)
          (Nat.succ_le_of_lt hhi_lt)
      have hv'_k := hv'; rw [OrderedCapPartition.capIcc_def] at hv'_k
      exact hv'_k.2.trans hk_ge
    have h2xT' : 2 * xTilde' ≤ v' - u' := by
      have h := (ch.sOfX_strictMono_and_lipschitz.2 xu' hxu'_J xv' hxv'_J hxuv').1
      rw [ch.sOfX_xCoord u' hu'_ch, ch.sOfX_xCoord v' hv'_ch] at h
      dsimp [xTilde']; linarith
    have htele : (P R).knot (hi_i + 1) - (P R).knot lo_i =
        ∑ k ∈ Finset.Ico lo_i (hi_i + 1), (P R).capLen k := by
      rw [Finset.sum_congr rfl fun k _ ↦ OrderedCapPartition.capLen_def _ k]
      exact (Finset.sum_Ico_sub (P R).knot (Nat.le_succ_of_le min_le_max)).symm
    have hcard_ico : (Finset.Ico lo_i (hi_i + 1)).card ≤ adm.n_nb + 1 := by
      rw [Nat.card_Ico]; omega
    have hsum_le : ∑ k ∈ Finset.Ico lo_i (hi_i + 1), (P R).capLen k ≤
        ((adm.n_nb + 1 : ℕ) : ℝ) * (adm.C_adj ^ adm.n_nb * (P R).capLen i') := by
      calc ∑ k ∈ Finset.Ico lo_i (hi_i + 1), (P R).capLen k
          ≤ ∑ _k ∈ Finset.Ico lo_i (hi_i + 1), (adm.C_adj ^ adm.n_nb * (P R).capLen i') := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_Ico] at hk
            exact (adm.comparable_of_natAbs_le hR hi' (lt_of_lt_of_le hk.2 hhi_lt) (by omega)).1
        _ = ((Finset.Ico lo_i (hi_i + 1)).card : ℝ) *
              (adm.C_adj ^ adm.n_nb * (P R).capLen i') := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((adm.n_nb + 1 : ℕ) : ℝ) * (adm.C_adj ^ adm.n_nb * (P R).capLen i') :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ico)
              (mul_nonneg (by positivity) ((P R).capLen_pos hi').le)
    linarith
  have hqd_nb : qPhiDerivWithin ch.phi J_x xBar xTilde' ≤
      (Real.pi / c_shift) * ((adm.n_nb + 1 : ℕ) : ℝ) *
        adm.C_adj ^ adm.n_nb * (P R).alpha Γ i' := by
    have hs_u' : ch.sOfX (xBar' - xTilde') = u' := by
      rw [show xBar' - xTilde' = xu' by dsimp [xBar', xTilde']; ring]
      exact ch.sOfX_xCoord u' hu'_ch
    have hs_v' : ch.sOfX (xBar' + xTilde') = v' := by
      rw [show xBar' + xTilde' = xv' by dsimp [xBar', xTilde']; ring]
      exact ch.sOfX_xCoord v' hv'_ch
    have hb' := (ch.qPhiDerivWithin_bounds hxT'_nn hsub_x').1.2
    rw [hs_u', hs_v'] at hb'
    have hmono_a := Γ.strictMonoOn_angle.monotoneOn
    have hdom_k : ∀ m ≤ (P R).n, (P R).knot m ∈ Γ.paramDomain := fun m hm ↦
      adm.sub_domain ⟨(P R).knot_zero.symm.le.trans ((P R).knot_mono_on (Nat.zero_le m) hm),
        ((P R).knot_mono_on hm le_rfl).trans (P R).knot_last.le⟩
    have hu'_ge : Γ.angle ((P R).knot lo_i) ≤ Γ.angle u' := by
      have hk_le : (P R).knot lo_i ≤ (P R).knot i' :=
        (P R).knot_mono_on (min_le_left _ _) hi'.le
      have hu'_k := hu'; rw [OrderedCapPartition.capIcc_def] at hu'_k
      exact hmono_a (hdom_k lo_i (min_lt_iff.mpr (Or.inl hi')).le)
        (adm.sub_domain hu'_ab0) (hk_le.trans hu'_k.1)
    have hv'_le : Γ.angle v' ≤ Γ.angle ((P R).knot (hi_i + 1)) := by
      have hk_ge : (P R).knot (j' + 1) ≤ (P R).knot (hi_i + 1) :=
        (P R).knot_mono_on (Nat.add_le_add_right (le_max_right _ _) 1)
          (Nat.succ_le_of_lt hhi_lt)
      have hv'_k := hv'; rw [OrderedCapPartition.capIcc_def] at hv'_k
      exact hmono_a (adm.sub_domain hv'_ab0)
        (hdom_k (hi_i + 1) (Nat.succ_le_of_lt hhi_lt)) (hv'_k.2.trans hk_ge)
    have hang_tele : Γ.angle ((P R).knot (hi_i + 1)) - Γ.angle ((P R).knot lo_i) =
        ∑ k ∈ Finset.Ico lo_i (hi_i + 1),
          (Γ.angle ((P R).knot (k + 1)) - Γ.angle ((P R).knot k)) :=
      (Finset.sum_Ico_sub (fun k ↦ Γ.angle ((P R).knot k))
        (Nat.le_succ_of_le min_le_max)).symm
    have hcard_ico : (Finset.Ico lo_i (hi_i + 1)).card ≤ adm.n_nb + 1 := by
      rw [Nat.card_Ico]; omega
    have hang_sum_le : Γ.angle v' - Γ.angle u' ≤
        (Real.pi / 2) * (((adm.n_nb + 1 : ℕ) : ℝ) *
          (adm.C_adj ^ adm.n_nb * (P R).alpha Γ i')) := by
      have h1 : Γ.angle v' - Γ.angle u' ≤
          ∑ k ∈ Finset.Ico lo_i (hi_i + 1), (Real.pi / 2) * (P R).alpha Γ k := by
        refine (show Γ.angle v' - Γ.angle u' ≤
          Γ.angle ((P R).knot (hi_i + 1)) - Γ.angle ((P R).knot lo_i) by linarith).trans ?_
        rw [hang_tele]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        have hk_lt : k < (P R).n := lt_of_lt_of_le hk.2 hhi_lt
        have hsub_k : Set.Icc ((P R).knot k) ((P R).knot (k + 1)) ⊆ Γ.paramDomain := by
          rw [← OrderedCapPartition.capIcc_def]
          exact ((P R).capIcc_subset_Icc hk_lt).trans adm.sub_domain
        have hd := (Γ.normal_diam_bounds hsub_k ((P R).knot_strictMono k hk_lt).le (by
          have ha1 := hmono_a (adm.sub_domain ⟨le_rfl, (P R).lt_endpoints.le⟩)
            (hdom_k k hk_lt.le)
            ((P R).knot_zero.symm.le.trans ((P R).knot_mono_on (Nat.zero_le k) hk_lt.le))
          have ha2 := hmono_a (hdom_k (k + 1) hk_lt)
            (adm.sub_domain ⟨(P R).lt_endpoints.le, le_rfl⟩)
            (((P R).knot_mono_on hk_lt le_rfl).trans (P R).knot_last.le)
          linarith [adm.angle_range, Real.pi_pos])).1
        rw [← OrderedCapPartition.capIcc_def, ← OrderedCapPartition.alpha_def] at hd
        have hm := mul_le_mul_of_nonneg_left hd (show 0 ≤ Real.pi / 2 by positivity)
        have hc : (Real.pi / 2) * (2 / Real.pi) = 1 := by field_simp
        rwa [← mul_assoc, hc, one_mul] at hm
      rw [← Finset.mul_sum] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc ∑ k ∈ Finset.Ico lo_i (hi_i + 1), (P R).alpha Γ k
          ≤ ∑ _k ∈ Finset.Ico lo_i (hi_i + 1),
              (adm.C_adj ^ adm.n_nb * (P R).alpha Γ i') := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_Ico] at hk
            exact (adm.comparable_of_natAbs_le hR hi' (lt_of_lt_of_le hk.2 hhi_lt) (by omega)).2
        _ = ((Finset.Ico lo_i (hi_i + 1)).card : ℝ) *
              (adm.C_adj ^ adm.n_nb * (P R).alpha Γ i') := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((adm.n_nb + 1 : ℕ) : ℝ) * (adm.C_adj ^ adm.n_nb * (P R).alpha Γ i') :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ico)
              (mul_nonneg (by positivity)
                (by rw [OrderedCapPartition.alpha_def]; exact Metric.diam_nonneg))
    have hqd'_le : qPhiDerivWithin ch.phi J_x xBar' xTilde' ≤
        Real.pi * (((adm.n_nb + 1 : ℕ) : ℝ) * (adm.C_adj ^ adm.n_nb * (P R).alpha Γ i')) :=
      by linarith
    have hm := (le_div_iff₀' hc_shift_pos).mpr hshift_hi
    calc qPhiDerivWithin ch.phi J_x xBar xTilde'
        ≤ qPhiDerivWithin ch.phi J_x xBar' xTilde' / c_shift := hm
      _ ≤ (Real.pi * (((adm.n_nb + 1 : ℕ) : ℝ) *
            (adm.C_adj ^ adm.n_nb * (P R).alpha Γ i'))) / c_shift :=
          div_le_div_of_nonneg_right hqd'_le hc_shift_pos.le
      _ = (Real.pi / c_shift) * ((adm.n_nb + 1 : ℕ) : ℝ) *
            adm.C_adj ^ adm.n_nb * (P R).alpha Γ i' := by ring
  have hqd_nn : 0 ≤ qPhiDerivWithin ch.phi J_x xBar xTilde' :=
    (mul_nonneg (by positivity) (norm_nonneg _)).trans
      (ch.qPhiDerivWithin_bounds hxT'_nn hsub_x_t').2.1
  have hlen_i'_pos := (P R).capLen_pos hi'
  have hprod_i' := (adm.terminal_prod hR i' hi').2
  calc qPhi ch.phi xBar xTilde'
      ≤ xTilde' * qPhiDerivWithin ch.phi J_x xBar xTilde' := hq'_ub
    _ ≤ ((((adm.n_nb + 1 : ℕ) : ℝ) / 2) * adm.C_adj ^ adm.n_nb * (P R).capLen i') *
          ((Real.pi / c_shift) * ((adm.n_nb + 1 : ℕ) : ℝ) *
            adm.C_adj ^ adm.n_nb * (P R).alpha Γ i') :=
        mul_le_mul hxT'_nb hqd_nb hqd_nn (by positivity)
    _ = (((Real.pi / 2) / c_shift) * ((adm.n_nb + 1 : ℕ) : ℝ) ^ 2 *
          adm.C_adj ^ (2 * adm.n_nb)) * ((P R).capLen i' * (P R).alpha Γ i') := by
        rw [two_mul, pow_add]; ring
    _ ≤ (((Real.pi / 2) / c_shift) * ((adm.n_nb + 1 : ℕ) : ℝ) ^ 2 *
          adm.C_adj ^ (2 * adm.n_nb)) * (adm.C_prod * R⁻¹) :=
        mul_le_mul_of_nonneg_left hprod_i' (by positivity)
    _ = (((Real.pi / 2) / c_shift) * ((adm.n_nb + 1 : ℕ) : ℝ) ^ 2 *
          adm.C_adj ^ (2 * adm.n_nb) * adm.C_prod) * R⁻¹ := by ring

/-- Near-diagonal regime index-cluster bound (`qPhi ≤ C_diag * R⁻¹` on both pairs). -/
private lemma near_diagonal_regime_cluster {D a₀ b₀ : ℝ}
    {P : ℝ → OrderedCapPartition a₀ b₀}
    (hD : Γ.IsLocallyDoubling D)
    (adm : AdmissibleTerminalPartition Γ a₀ b₀ P)
    (hchart_sub : Set.Icc a₀ b₀ ⊆ Set.Icc ch.a ch.b)
    (C_diag : ℝ) {B : ℝ} (hB_nn : 0 ≤ B) :
    ∃ N_near : ℕ, ∀ {R : ℝ}, 1 ≤ R →
      ∀ {i j i' j' : ℕ}, i < (P R).n → j < (P R).n → i' < (P R).n → j' < (P R).n →
      ∀ {u v u' v' : ℝ},
        u ∈ (P R).capIcc i → v ∈ (P R).capIcc j →
        u' ∈ (P R).capIcc i' → v' ∈ (P R).capIcc j' →
        u ≤ v → u' ≤ v' →
        |(ch.xCoord u + ch.xCoord v) / 2 - (ch.xCoord u' + ch.xCoord v') / 2| ≤
          (B / 2) * R⁻¹ →
        qPhi ch.phi ((ch.xCoord u + ch.xCoord v) / 2)
          ((ch.xCoord v - ch.xCoord u) / 2) ≤ C_diag * R⁻¹ →
        qPhi ch.phi ((ch.xCoord u' + ch.xCoord v') / 2)
          ((ch.xCoord v' - ch.xCoord u') / 2) ≤ C_diag * R⁻¹ →
        Int.natAbs ((i : ℤ) - (i' : ℤ)) ≤ N_near ∧
          Int.natAbs ((j : ℤ) - (j' : ℤ)) ≤ N_near := by
  have hc_prod_pos : 0 < adm.c_prod := adm.c_prod_pos
  obtain ⟨N_diag, hnear⟩ := ch.near_diagonal_few_caps hD adm C_diag
  obtain ⟨A_cen, hA_cen_def⟩ : ∃ x : ℝ, x =
      1 + (Real.sqrt 2 * B / 2) * (Real.pi / (4 * adm.c_prod)) := ⟨_, rfl⟩
  have hA_cen_ge1 : 1 ≤ A_cen := hA_cen_def ▸ by
    have : 0 ≤ (Real.sqrt 2 * B / 2) * (Real.pi / (4 * adm.c_prod)) := by positivity
    linarith
  obtain ⟨N_cen, hcen_enl⟩ := adm.natAbs_sub_le_of_enlarged hA_cen_ge1
  refine ⟨2 * N_diag + 4 + N_cen,
    fun {R} hR {i j i' j'} hi hj hi' hj' {u v u'} {v'} hu hv hu' hv' huv hu'v'
      hcenter_close hq1_le hq2_le ↦ ?_⟩
  have hu_ab0 : u ∈ Set.Icc a₀ b₀ := (P R).capIcc_subset_Icc hi hu
  have hv_ab0 : v ∈ Set.Icc a₀ b₀ := (P R).capIcc_subset_Icc hj hv
  have hu'_ab0 : u' ∈ Set.Icc a₀ b₀ := (P R).capIcc_subset_Icc hi' hu'
  have hv'_ab0 : v' ∈ Set.Icc a₀ b₀ := (P R).capIcc_subset_Icc hj' hv'
  have hu_ch : u ∈ Set.Icc ch.a ch.b := hchart_sub hu_ab0
  have hv_ch : v ∈ Set.Icc ch.a ch.b := hchart_sub hv_ab0
  have hu'_ch : u' ∈ Set.Icc ch.a ch.b := hchart_sub hu'_ab0
  have hv'_ch : v' ∈ Set.Icc ch.a ch.b := hchart_sub hv'_ab0
  set J_x := Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)
  set xu := ch.xCoord u; set xv := ch.xCoord v
  set xu' := ch.xCoord u'; set xv' := ch.xCoord v'
  have hxu_J : xu ∈ J_x := by
    change xu ∈ Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)
    rw [← ch.xCoord_image]; exact ⟨u, hu_ch, rfl⟩
  have hxv_J : xv ∈ J_x := by
    change xv ∈ Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)
    rw [← ch.xCoord_image]; exact ⟨v, hv_ch, rfl⟩
  have hxu'_J : xu' ∈ J_x := by
    change xu' ∈ Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)
    rw [← ch.xCoord_image]; exact ⟨u', hu'_ch, rfl⟩
  have hxv'_J : xv' ∈ J_x := by
    change xv' ∈ Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)
    rw [← ch.xCoord_image]; exact ⟨v', hv'_ch, rfl⟩
  have hxuv : xu ≤ xv := ch.xCoord_strictMono.monotoneOn hu_ch hv_ch huv
  have hxuv' : xu' ≤ xv' := ch.xCoord_strictMono.monotoneOn hu'_ch hv'_ch hu'v'
  set xBar := (xu + xv) / 2; set xTilde := (xv - xu) / 2
  set xBar' := (xu' + xv') / 2; set xTilde' := (xv' - xu') / 2
  have hxT_nn : 0 ≤ xTilde := by dsimp [xTilde]; linarith
  have hxT'_nn : 0 ≤ xTilde' := by dsimp [xTilde']; linarith
  have hsub_x : Set.Icc (xBar - xTilde) (xBar + xTilde) ⊆ J_x := by
    rw [show xBar - xTilde = xu by dsimp [xBar, xTilde]; ring,
      show xBar + xTilde = xv by dsimp [xBar, xTilde]; ring]
    exact Set.Icc_subset_Icc hxu_J.1 hxv_J.2
  have hsub_x' : Set.Icc (xBar' - xTilde') (xBar' + xTilde') ⊆ J_x := by
    rw [show xBar' - xTilde' = xu' by dsimp [xBar', xTilde']; ring,
      show xBar' + xTilde' = xv' by dsimp [xBar', xTilde']; ring]
    exact Set.Icc_subset_Icc hxu'_J.1 hxv'_J.2
  have hxBar_J : xBar ∈ J_x := hsub_x ⟨by linarith, by linarith⟩
  have hxBar'_J : xBar' ∈ J_x := hsub_x' ⟨by linarith, by linarith⟩
  have hs_u : ch.sOfX (xBar - xTilde) = u := by
    rw [show xBar - xTilde = xu by dsimp [xBar, xTilde]; ring]; exact ch.sOfX_xCoord u hu_ch
  have hs_v : ch.sOfX (xBar + xTilde) = v := by
    rw [show xBar + xTilde = xv by dsimp [xBar, xTilde]; ring]; exact ch.sOfX_xCoord v hv_ch
  have hs_u' : ch.sOfX (xBar' - xTilde') = u' := by
    rw [show xBar' - xTilde' = xu' by dsimp [xBar', xTilde']; ring]; exact ch.sOfX_xCoord u' hu'_ch
  have hs_v' : ch.sOfX (xBar' + xTilde') = v' := by
    rw [show xBar' + xTilde' = xv' by dsimp [xBar', xTilde']; ring]; exact ch.sOfX_xCoord v' hv'_ch
  have hn1 := (hnear hR hxT_nn hsub_x hq1_le).2 i hi j hj (by rwa [hs_u]) (by rwa [hs_v])
  have hn2 := (hnear hR hxT'_nn hsub_x' hq2_le).2 i' hi' j' hj' (by rwa [hs_u']) (by rwa [hs_v'])
  set sBar := ch.sOfX xBar; set sBar' := ch.sOfX xBar'
  have hsBar_uv : u ≤ sBar ∧ sBar ≤ v := by
    rw [← hs_u, ← hs_v]
    exact ⟨ch.sOfX_strictMono_and_lipschitz.1.monotoneOn
        (hsub_x ⟨le_rfl, by linarith⟩) hxBar_J (by linarith),
      ch.sOfX_strictMono_and_lipschitz.1.monotoneOn
        hxBar_J (hsub_x ⟨by linarith, le_rfl⟩) (by linarith)⟩
  have hsBar'_uv' : u' ≤ sBar' ∧ sBar' ≤ v' := by
    rw [← hs_u', ← hs_v']
    exact ⟨ch.sOfX_strictMono_and_lipschitz.1.monotoneOn
        (hsub_x' ⟨le_rfl, by linarith⟩) hxBar'_J (by linarith),
      ch.sOfX_strictMono_and_lipschitz.1.monotoneOn
        hxBar'_J (hsub_x' ⟨by linarith, le_rfl⟩) (by linarith)⟩
  have hsBar_ab0 : sBar ∈ Set.Icc a₀ b₀ := ⟨hu_ab0.1.trans hsBar_uv.1, hsBar_uv.2.trans hv_ab0.2⟩
  have hsBar'_ab0 : sBar' ∈ Set.Icc a₀ b₀ :=
    ⟨hu'_ab0.1.trans hsBar'_uv'.1, hsBar'_uv'.2.trans hv'_ab0.2⟩
  have hex_cap : ∀ s ∈ Set.Icc a₀ b₀, ∃ m < (P R).n, s ∈ (P R).capIcc m := fun s hs ↦ by
    rw [← (P R).biUnion_cap, Set.mem_iUnion₂] at hs
    obtain ⟨m, hm, hsm⟩ := hs
    exact ⟨m, Finset.mem_range.mp hm, (P R).cap_subset_capIcc m hsm⟩
  obtain ⟨i₀, hi₀, hsBar_i₀⟩ := hex_cap sBar hsBar_ab0
  obtain ⟨i₀', hi₀', hsBar'_i₀'⟩ := hex_cap sBar' hsBar'_ab0
  have hord_idx : ∀ {a b : ℕ} {x y : ℝ}, a < (P R).n → b < (P R).n →
      x ∈ (P R).capIcc a → y ∈ (P R).capIcc b → x ≤ y → a ≤ b + 1 := by
    intro a b x y ha _ hxa hyb hxy
    rw [OrderedCapPartition.capIcc_def] at hxa hyb
    by_contra hgt; rw [not_le] at hgt
    have hlt_k := (P R).knot_strictMono_on hgt ha.le
    linarith only [hlt_k, hxa.1, hyb.2, hxy]
  have hi_i₀ : i ≤ i₀ + 1 := hord_idx hi hi₀ hu hsBar_i₀ hsBar_uv.1
  have hi₀_j : i₀ ≤ j + 1 := hord_idx hi₀ hj hsBar_i₀ hv hsBar_uv.2
  have hi'_i₀' : i' ≤ i₀' + 1 := hord_idx hi' hi₀' hu' hsBar'_i₀' hsBar'_uv'.1
  have hi₀'_j' : i₀' ≤ j' + 1 := hord_idx hi₀' hj' hsBar'_i₀' hv' hsBar'_uv'.2
  have hsBar_diff : |sBar - sBar'| ≤ Real.sqrt 2 * ((B / 2) * R⁻¹) := by
    have hlip_s : |sBar - sBar'| ≤ Real.sqrt 2 * |xBar - xBar'| := by
      rcases le_total xBar xBar' with hle | hle
      · have h := (ch.sOfX_strictMono_and_lipschitz.2 xBar hxBar_J xBar' hxBar'_J hle).2
        have hs_le := ch.sOfX_strictMono_and_lipschitz.1.monotoneOn hxBar_J hxBar'_J hle
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs_le),
          abs_sub_comm xBar xBar', abs_of_nonneg (sub_nonneg.mpr hle)]
        exact h
      · have h := (ch.sOfX_strictMono_and_lipschitz.2 xBar' hxBar'_J xBar hxBar_J hle).2
        have hs_le := ch.sOfX_strictMono_and_lipschitz.1.monotoneOn hxBar'_J hxBar_J hle
        rw [abs_of_nonneg (sub_nonneg.mpr hs_le), abs_of_nonneg (sub_nonneg.mpr hle)]
        exact h
    exact hlip_s.trans (mul_le_mul_of_nonneg_left hcenter_close (Real.sqrt_nonneg 2))
  have hinvR_i₀ : R⁻¹ ≤ (Real.pi / (4 * adm.c_prod)) * (P R).capLen i₀ := by
    have h := adm.inv_R_le_capLen hR hi₀
    have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ Real.pi / (4 * adm.c_prod) by positivity)
    have hc : (Real.pi / (4 * adm.c_prod)) * (4 * adm.c_prod / Real.pi) = 1 := by
      field_simp [hc_prod_pos.ne']
    rwa [← mul_assoc, hc, one_mul] at hm
  have hsBar'_enl : sBar' ∈ (P R).enlarged i₀ A_cen := by
    rw [OrderedCapPartition.enlarged_def]
    refine ⟨hsBar'_ab0, ?_⟩
    rw [Set.mem_ofPred_eq]
    have hrep_i₀ := (P R).rep_mem i₀ hi₀
    have hsBar_i₀' := hsBar_i₀
    rw [OrderedCapPartition.capIcc_def] at hsBar_i₀'
    have hs_rep : |sBar - (P R).rep i₀| ≤ (P R).capLen i₀ := by
      rw [OrderedCapPartition.capLen_def, abs_le]
      have h1 := hsBar_i₀'.1; have h2 := hsBar_i₀'.2
      have h3 := hrep_i₀.1; have h4 := hrep_i₀.2
      exact ⟨by linarith only [h1, h4], by linarith only [h2, h3]⟩
    calc |sBar' - (P R).rep i₀|
        ≤ |sBar' - sBar| + |sBar - (P R).rep i₀| := abs_sub_le _ _ _
      _ = |sBar - sBar'| + |sBar - (P R).rep i₀| := by rw [abs_sub_comm]
      _ ≤ Real.sqrt 2 * ((B / 2) * R⁻¹) + (P R).capLen i₀ := add_le_add hsBar_diff hs_rep
      _ ≤ Real.sqrt 2 * ((B / 2) * ((Real.pi / (4 * adm.c_prod)) * (P R).capLen i₀)) +
            (P R).capLen i₀ :=
          add_le_add_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hinvR_i₀ (by positivity))
              (Real.sqrt_nonneg 2)) _
      _ = A_cen * (P R).capLen i₀ := by rw [hA_cen_def]; ring
  have hi₀_close := hcen_enl hR i₀ hi₀ i₀' hi₀' ⟨sBar', hsBar'_i₀', hsBar'_enl⟩
  exact ⟨by omega, by omega⟩

/-- Combinatorial cluster lemma for ordered pairs on a rotated convex graph chart
(`lem:terminal-sumset-multiplicity`, core ordered-pair form). -/
lemma ordered_pair_cluster_of_sum_close {D a₀ b₀ : ℝ}
    {P : ℝ → OrderedCapPartition a₀ b₀}
    (hD : Γ.IsLocallyDoubling D)
    (adm : AdmissibleTerminalPartition Γ a₀ b₀ P)
    (hchart_sub : Set.Icc a₀ b₀ ⊆ Set.Icc ch.a ch.b)
    {B : ℝ} (hB : 1 ≤ B) :
    ∃ K_ord : ℕ, ∀ {R : ℝ}, 1 ≤ R →
      ∀ {i j i' j' : ℕ}, i < (P R).n → j < (P R).n → i' < (P R).n → j' < (P R).n →
      ∀ {u v u' v' : ℝ},
        u ∈ (P R).capIcc i → v ∈ (P R).capIcc j →
        u' ∈ (P R).capIcc i' → v' ∈ (P R).capIcc j' →
        u ≤ v → u' ≤ v' →
        ‖(Γ.pos u + Γ.pos v) - (Γ.pos u' + Γ.pos v')‖ ≤ B * R⁻¹ →
        Int.natAbs ((i : ℤ) - (i' : ℤ)) ≤ K_ord ∧
          Int.natAbs ((j : ℤ) - (j' : ℤ)) ≤ K_ord := by
  obtain ⟨c_shift, hc_shift_pos, hshift⟩ := ch.qPhiDerivWithin_shift_center hD
  have hCad_pos : 0 < adm.C_adj := lt_of_lt_of_le zero_lt_one adm.one_le_adj
  have hc_prod_pos : 0 < adm.c_prod := adm.c_prod_pos
  have hC_prod_pos : 0 < adm.C_prod := adm.C_prod_pos
  have hc_sep_pos : 0 < adm.c_sep := adm.c_sep_pos
  -- Threshold constant `C_tr` ruling out neighbor pairs `(i', j')` in the transverse regime:
  obtain ⟨C_nb_prod, hC_nb_def⟩ : ∃ x : ℝ, x =
      ((Real.pi / 2) / c_shift) * ((adm.n_nb + 1 : ℕ) : ℝ) ^ 2 *
        adm.C_adj ^ (2 * adm.n_nb) * adm.C_prod := ⟨_, rfl⟩
  have hC_nb_pos : 0 < C_nb_prod := hC_nb_def ▸ by positivity
  obtain ⟨C_tr, hC_tr_def⟩ : ∃ x : ℝ, x = max (2 * B) (C_nb_prod + 1) := ⟨_, rfl⟩
  have hC_tr_ge_2B : 2 * B ≤ C_tr := hC_tr_def ▸ le_max_left _ _
  have hC_tr_gt_nb : C_nb_prod < C_tr := hC_tr_def ▸ lt_of_lt_of_le (by linarith) (le_max_right _ _)
  -- Near-diagonal cap bound:
  obtain ⟨C_diag, hC_diag_def⟩ : ∃ x : ℝ, x = C_tr + 6 * B := ⟨_, rfl⟩
  obtain ⟨N_near, hnear_cl⟩ := ch.near_diagonal_regime_cluster hD adm hchart_sub C_diag
    (B := B) (by linarith)
  -- Enlargement factor for endpoint comparison in transverse regime:
  set c_sep_q := c_shift * (2 / Real.pi) * adm.c_sep
  have hc_sep_q_pos : 0 < c_sep_q := by positivity
  obtain ⟨A_tr, hA_tr_def⟩ : ∃ x : ℝ, x =
      1 + Real.sqrt 2 *
        ((B / 2) * (Real.pi / (4 * adm.c_prod)) + 4 * B / (c_sep_q * adm.c_prod)) := ⟨_, rfl⟩
  have hA_tr_ge1 : 1 ≤ A_tr := hA_tr_def ▸ by
    have : 0 ≤ Real.sqrt 2 *
        ((B / 2) * (Real.pi / (4 * adm.c_prod)) + 4 * B / (c_sep_q * adm.c_prod)) := by positivity
    linarith
  obtain ⟨N_tr, htr_enl⟩ := adm.natAbs_sub_le_of_enlarged hA_tr_ge1
  set K_ord := max N_near N_tr
  -- Prove the symmetric `xTilde' ≤ xTilde` core first, then apply `le_total`!
  have hcore : ∀ {R : ℝ}, 1 ≤ R →
      ∀ {i j i' j' : ℕ}, i < (P R).n → j < (P R).n → i' < (P R).n → j' < (P R).n →
      ∀ {u v u' v' : ℝ},
        u ∈ (P R).capIcc i → v ∈ (P R).capIcc j →
        u' ∈ (P R).capIcc i' → v' ∈ (P R).capIcc j' →
        u ≤ v → u' ≤ v' →
        (ch.xCoord v' - ch.xCoord u') / 2 ≤ (ch.xCoord v - ch.xCoord u) / 2 →
        ‖(Γ.pos u + Γ.pos v) - (Γ.pos u' + Γ.pos v')‖ ≤ B * R⁻¹ →
        Int.natAbs ((i : ℤ) - (i' : ℤ)) ≤ K_ord ∧
          Int.natAbs ((j : ℤ) - (j' : ℤ)) ≤ K_ord := by
    intro R hR i j i' j' hi hj hi' hj' u v u' v' hu hv hu' hv' huv hu'v' hTilde hclose
    have hRpos : 0 < R := by linarith
    have hδ_pos : 0 < R⁻¹ := inv_pos.mpr hRpos
    have hu_ab0 : u ∈ Set.Icc a₀ b₀ := (P R).capIcc_subset_Icc hi hu
    have hv_ab0 : v ∈ Set.Icc a₀ b₀ := (P R).capIcc_subset_Icc hj hv
    have hu'_ab0 : u' ∈ Set.Icc a₀ b₀ := (P R).capIcc_subset_Icc hi' hu'
    have hv'_ab0 : v' ∈ Set.Icc a₀ b₀ := (P R).capIcc_subset_Icc hj' hv'
    have hu_ch : u ∈ Set.Icc ch.a ch.b := hchart_sub hu_ab0
    have hv_ch : v ∈ Set.Icc ch.a ch.b := hchart_sub hv_ab0
    have hu'_ch : u' ∈ Set.Icc ch.a ch.b := hchart_sub hu'_ab0
    have hv'_ch : v' ∈ Set.Icc ch.a ch.b := hchart_sub hv'_ab0
    set J_x := Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)
    set xu := ch.xCoord u
    set xv := ch.xCoord v
    set xu' := ch.xCoord u'
    set xv' := ch.xCoord v'
    have hxu_J : xu ∈ J_x := by
      change xu ∈ Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)
      rw [← ch.xCoord_image]; exact ⟨u, hu_ch, rfl⟩
    have hxv_J : xv ∈ J_x := by
      change xv ∈ Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)
      rw [← ch.xCoord_image]; exact ⟨v, hv_ch, rfl⟩
    have hxu'_J : xu' ∈ J_x := by
      change xu' ∈ Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)
      rw [← ch.xCoord_image]; exact ⟨u', hu'_ch, rfl⟩
    have hxv'_J : xv' ∈ J_x := by
      change xv' ∈ Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)
      rw [← ch.xCoord_image]; exact ⟨v', hv'_ch, rfl⟩
    have hxuv : xu ≤ xv := ch.xCoord_strictMono.monotoneOn hu_ch hv_ch huv
    have hxuv' : xu' ≤ xv' := ch.xCoord_strictMono.monotoneOn hu'_ch hv'_ch hu'v'
    set xBar := (xu + xv) / 2
    set xTilde := (xv - xu) / 2
    set xBar' := (xu' + xv') / 2
    set xTilde' := (xv' - xu') / 2
    have hxT'_nn : 0 ≤ xTilde' := by dsimp [xTilde']; linarith
    have hxT_nn : 0 ≤ xTilde := hxT'_nn.trans hTilde
    have hsub_x : Set.Icc (xBar - xTilde) (xBar + xTilde) ⊆ J_x := by
      rw [show xBar - xTilde = xu by dsimp [xBar, xTilde]; ring,
        show xBar + xTilde = xv by dsimp [xBar, xTilde]; ring]
      exact Set.Icc_subset_Icc hxu_J.1 hxv_J.2
    have hsub_x_t' : Set.Icc (xBar - xTilde') (xBar + xTilde') ⊆ J_x :=
      (Set.Icc_subset_Icc (by linarith) (by linarith)).trans hsub_x
    have hsub_x' : Set.Icc (xBar' - xTilde') (xBar' + xTilde') ⊆ J_x := by
      rw [show xBar' - xTilde' = xu' by dsimp [xBar', xTilde']; ring,
        show xBar' + xTilde' = xv' by dsimp [xBar', xTilde']; ring]
      exact Set.Icc_subset_Icc hxu'_J.1 hxv'_J.2
    -- Coordinate projections of `hclose`:
    have hy_eq : ∀ s ∈ Set.Icc ch.a ch.b,
        ⟪Γ.pos s, normalVec ch.θ₀⟫_ℝ = ch.phi (ch.xCoord s) := fun s hs ↦ by
      rw [← ch.yCoord_eq, ch.phi_eq, ch.sOfX_xCoord s hs]
    have hx_sum_close : |(xu + xv) - (xu' + xv')| ≤ B * R⁻¹ := by
      have hproj : (xu + xv) - (xu' + xv') =
          ⟪(Γ.pos u + Γ.pos v) - (Γ.pos u' + Γ.pos v'), unitVec ch.θ₀⟫_ℝ := by
        simp [xu, xv, xu', xv', ch.xCoord_eq, inner_sub_left, inner_add_left]
      rw [hproj]
      calc |⟪(Γ.pos u + Γ.pos v) - (Γ.pos u' + Γ.pos v'), unitVec ch.θ₀⟫_ℝ|
          ≤ ‖(Γ.pos u + Γ.pos v) - (Γ.pos u' + Γ.pos v')‖ * ‖unitVec ch.θ₀‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖(Γ.pos u + Γ.pos v) - (Γ.pos u' + Γ.pos v')‖ := by rw [norm_unitVec, mul_one]
        _ ≤ B * R⁻¹ := hclose
    have hy_sum_close : |(ch.phi xu + ch.phi xv) - (ch.phi xu' + ch.phi xv')| ≤ B * R⁻¹ := by
      have hproj : (ch.phi xu + ch.phi xv) - (ch.phi xu' + ch.phi xv') =
          ⟪(Γ.pos u + Γ.pos v) - (Γ.pos u' + Γ.pos v'), normalVec ch.θ₀⟫_ℝ := by
        simp [xu, xv, xu', xv', ← hy_eq u hu_ch, ← hy_eq v hv_ch, ← hy_eq u' hu'_ch,
          ← hy_eq v' hv'_ch, inner_sub_left, inner_add_left]
      rw [hproj]
      calc |⟪(Γ.pos u + Γ.pos v) - (Γ.pos u' + Γ.pos v'), normalVec ch.θ₀⟫_ℝ|
          ≤ ‖(Γ.pos u + Γ.pos v) - (Γ.pos u' + Γ.pos v')‖ * ‖normalVec ch.θ₀‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖(Γ.pos u + Γ.pos v) - (Γ.pos u' + Γ.pos v')‖ := by rw [norm_normalVec, mul_one]
        _ ≤ B * R⁻¹ := hclose
    have hcenter_close : |xBar - xBar'| ≤ (B / 2) * R⁻¹ := by
      have heq : (xu + xv) - (xu' + xv') = 2 * (xBar - xBar') := by dsimp [xBar, xBar']; ring
      rw [heq, abs_mul, abs_of_pos two_pos] at hx_sum_close
      linarith
    have hxBar_J : xBar ∈ J_x := hsub_x_t' ⟨by linarith, by linarith⟩
    have hxBar'_J : xBar' ∈ J_x := hsub_x' ⟨by linarith, by linarith⟩
    have hq_pair_close : |qPhi ch.phi xBar xTilde - qPhi ch.phi xBar' xTilde'| ≤ 2 * B * R⁻¹ := by
      have h1 : qPhi ch.phi xBar xTilde - qPhi ch.phi xBar' xTilde' =
          ((ch.phi xu + ch.phi xv) - (ch.phi xu' + ch.phi xv')) -
            2 * (ch.phi xBar - ch.phi xBar') := by
        rw [qPhi_def, qPhi_def,
          show xBar + xTilde = xv by dsimp [xBar, xTilde]; ring,
          show xBar - xTilde = xu by dsimp [xBar, xTilde]; ring,
          show xBar' + xTilde' = xv' by dsimp [xBar', xTilde']; ring,
          show xBar' - xTilde' = xu' by dsimp [xBar', xTilde']; ring]
        ring
      have hlip_b := ch.phi_lipschitz hxBar_J hxBar'_J
      rw [h1]
      calc |((ch.phi xu + ch.phi xv) - (ch.phi xu' + ch.phi xv')) -
              2 * (ch.phi xBar - ch.phi xBar')|
          ≤ |(ch.phi xu + ch.phi xv) - (ch.phi xu' + ch.phi xv')| +
              |2 * (ch.phi xBar - ch.phi xBar')| := abs_sub _ _
        _ = |(ch.phi xu + ch.phi xv) - (ch.phi xu' + ch.phi xv')| +
              2 * |ch.phi xBar - ch.phi xBar'| := by
            rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        _ ≤ B * R⁻¹ + 2 * ((B / 2) * R⁻¹) :=
            add_le_add hy_sum_close (mul_le_mul_of_nonneg_left
              (hlip_b.trans hcenter_close) two_pos.le)
        _ = 2 * B * R⁻¹ := by ring
    have hq_shift_close : |qPhi ch.phi xBar xTilde' - qPhi ch.phi xBar' xTilde'| ≤
        2 * B * R⁻¹ := by
      have h1 : qPhi ch.phi xBar xTilde' - qPhi ch.phi xBar' xTilde' =
          (ch.phi (xBar + xTilde') - ch.phi (xBar' + xTilde')) +
            (ch.phi (xBar - xTilde') - ch.phi (xBar' - xTilde')) -
            2 * (ch.phi xBar - ch.phi xBar') := by
        rw [qPhi_def, qPhi_def]; ring
      have hp1 := ch.phi_lipschitz (hsub_x_t' ⟨by linarith, le_rfl⟩)
        (hsub_x' ⟨by linarith, le_rfl⟩)
      have hm1 := ch.phi_lipschitz (hsub_x_t' ⟨le_rfl, by linarith⟩)
        (hsub_x' ⟨le_rfl, by linarith⟩)
      have hb1 := ch.phi_lipschitz hxBar_J hxBar'_J
      rw [show (xBar + xTilde') - (xBar' + xTilde') = xBar - xBar' by ring] at hp1
      rw [show (xBar - xTilde') - (xBar' - xTilde') = xBar - xBar' by ring] at hm1
      rw [h1]
      calc |(ch.phi (xBar + xTilde') - ch.phi (xBar' + xTilde')) +
              (ch.phi (xBar - xTilde') - ch.phi (xBar' - xTilde')) -
              2 * (ch.phi xBar - ch.phi xBar')|
          ≤ |(ch.phi (xBar + xTilde') - ch.phi (xBar' + xTilde')) +
              (ch.phi (xBar - xTilde') - ch.phi (xBar' - xTilde'))| +
              |2 * (ch.phi xBar - ch.phi xBar')| := abs_sub _ _
        _ ≤ |ch.phi (xBar + xTilde') - ch.phi (xBar' + xTilde')| +
              |ch.phi (xBar - xTilde') - ch.phi (xBar' - xTilde')| +
              2 * |ch.phi xBar - ch.phi xBar'| := by
            rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
            linarith [abs_add_le (ch.phi (xBar + xTilde') - ch.phi (xBar' + xTilde'))
              (ch.phi (xBar - xTilde') - ch.phi (xBar' - xTilde'))]
        _ ≤ 4 * |xBar - xBar'| := by linarith
        _ ≤ 4 * ((B / 2) * R⁻¹) := mul_le_mul_of_nonneg_left hcenter_close (by norm_num)
        _ = 2 * B * R⁻¹ := by ring
    have hq_same_close : |qPhi ch.phi xBar xTilde - qPhi ch.phi xBar xTilde'| ≤ 4 * B * R⁻¹ := by
      calc |qPhi ch.phi xBar xTilde - qPhi ch.phi xBar xTilde'|
          = |(qPhi ch.phi xBar xTilde - qPhi ch.phi xBar' xTilde') -
              (qPhi ch.phi xBar xTilde' - qPhi ch.phi xBar' xTilde')| := by ring_nf
        _ ≤ |qPhi ch.phi xBar xTilde - qPhi ch.phi xBar' xTilde'| +
              |qPhi ch.phi xBar xTilde' - qPhi ch.phi xBar' xTilde'| := abs_sub _ _
        _ ≤ 2 * B * R⁻¹ + 2 * B * R⁻¹ := add_le_add hq_pair_close hq_shift_close
        _ = 4 * B * R⁻¹ := by ring
    -- Split into the near-diagonal and transverse regimes:
    by_cases hregime : min (qPhi ch.phi xBar xTilde) (qPhi ch.phi xBar xTilde') ≤ C_tr * R⁻¹
    · -- Regime 1: Near-diagonal regime!
      have hq1_tight : qPhi ch.phi xBar xTilde ≤ (C_tr + 4 * B) * R⁻¹ := by
        have hd2 := (abs_le.mp hq_same_close).2
        rcases min_cases (qPhi ch.phi xBar xTilde) (qPhi ch.phi xBar xTilde') with ⟨hm, _⟩ |
          ⟨hm, _⟩
        · rw [hm] at hregime
          exact hregime.trans (mul_le_mul_of_nonneg_right (by linarith only [hB]) hδ_pos.le)
        · rw [hm] at hregime
          calc qPhi ch.phi xBar xTilde
              ≤ qPhi ch.phi xBar xTilde' + 4 * B * R⁻¹ := by linarith only [hd2]
            _ ≤ C_tr * R⁻¹ + 4 * B * R⁻¹ := add_le_add hregime le_rfl
            _ = (C_tr + 4 * B) * R⁻¹ := by ring
      have hq1_le : qPhi ch.phi xBar xTilde ≤ C_diag * R⁻¹ := by
        calc qPhi ch.phi xBar xTilde ≤ (C_tr + 4 * B) * R⁻¹ := hq1_tight
          _ ≤ C_diag * R⁻¹ := mul_le_mul_of_nonneg_right
              (by rw [hC_diag_def]; linarith only [hB]) hδ_pos.le
      have hq2_le : qPhi ch.phi xBar' xTilde' ≤ C_diag * R⁻¹ := by
        have hd1 := (abs_le.mp hq_pair_close).1
        calc qPhi ch.phi xBar' xTilde'
            ≤ qPhi ch.phi xBar xTilde + 2 * B * R⁻¹ := by linarith only [hd1]
          _ ≤ (C_tr + 4 * B) * R⁻¹ + 2 * B * R⁻¹ := add_le_add hq1_tight le_rfl
          _ = C_diag * R⁻¹ := by rw [hC_diag_def]; ring
      have hcl_near := hnear_cl hR hi hj hi' hj' hu hv hu' hv' huv hu'v'
        hcenter_close hq1_le hq2_le
      have hK_ge : N_near ≤ K_ord := le_max_left _ _
      exact ⟨hcl_near.1.trans hK_ge, hcl_near.2.trans hK_ge⟩
    · -- Regime 2: Transverse regime (`C_tr * R⁻¹ < qPhi ch.phi xBar xTilde` and `< ... xTilde'`)!
      rw [not_le, lt_min_iff] at hregime
      obtain ⟨hq_gt, hq'_gt⟩ := hregime
      have hqd_le_two : qPhiDerivWithin ch.phi J_x xBar xTilde' ≤ 2 := by
        have hb := (ch.qPhiDerivWithin_bounds hxT'_nn hsub_x_t').1.2
        have hs1 := ch.sOfX_mapsTo (hsub_x_t' ⟨le_rfl, by linarith⟩)
        have hs2 := ch.sOfX_mapsTo (hsub_x_t' ⟨by linarith, le_rfl⟩)
        have hmono := Γ.strictMonoOn_angle.monotoneOn
        have h1 := hmono (ch.sub_domain ⟨le_rfl, ch.hab.le⟩) (ch.sub_domain hs1) hs1.1
        have h2 := hmono (ch.sub_domain hs2) (ch.sub_domain ⟨ch.hab.le, le_rfl⟩) hs2.2
        have hpi := Real.pi_le_four
        linarith [ch.angle_range]
      have hq'_ub : qPhi ch.phi xBar xTilde' ≤ xTilde' * qPhiDerivWithin ch.phi J_x xBar xTilde' :=
        ((ch.qPhi_asymp_doubling hD).choose_spec.2 hxT'_nn hsub_x_t').1.2
      have hxT'_gt : B * R⁻¹ < xTilde' := by
        have h1 : C_tr * R⁻¹ < 2 * xTilde' := by
          have hqd_nn : 0 ≤ qPhiDerivWithin ch.phi J_x xBar xTilde' :=
            (mul_nonneg (by positivity) (norm_nonneg _)).trans
              (ch.qPhiDerivWithin_bounds hxT'_nn hsub_x_t').2.1
          calc C_tr * R⁻¹ < qPhi ch.phi xBar xTilde' := hq'_gt
            _ ≤ xTilde' * qPhiDerivWithin ch.phi J_x xBar xTilde' := hq'_ub
            _ ≤ xTilde' * 2 := mul_le_mul_of_nonneg_left hqd_le_two hxT'_nn
            _ = 2 * xTilde' := mul_comm _ _
        have h2 : 2 * B * R⁻¹ ≤ C_tr * R⁻¹ :=
          mul_le_mul_of_nonneg_right hC_tr_ge_2B hδ_pos.le
        linarith
      have hdisp_half : |xBar - xBar'| ≤ xTilde' / 2 := by linarith [hcenter_close, hxT'_gt]
      have hshift_lo := hshift hxT'_nn hsub_x_t' hsub_x' hdisp_half
      have hshift_hi := hshift hxT'_nn hsub_x' hsub_x_t' (by rwa [abs_sub_comm])
      -- Rule out `Int.natAbs ((i' : ℤ) - j') ≤ adm.n_nb`:
      have hfar_i'j' : adm.n_nb < Int.natAbs ((i' : ℤ) - (j' : ℤ)) := by
        by_contra hnb
        rw [not_lt] at hnb
        have hq_le_nb : qPhi ch.phi xBar xTilde' ≤ C_nb_prod * R⁻¹ := by
          rw [hC_nb_def]
          exact ch.qPhi_le_of_neighbor_caps hD adm hchart_sub hc_shift_pos hR hi' hj' hnb
            hu' hv' hu'v' hsub_x_t' hshift_hi
        have hlt_c : C_nb_prod * R⁻¹ < C_tr * R⁻¹ :=
          mul_lt_mul_of_pos_right hC_tr_gt_nb hδ_pos
        linarith
      -- Non-neighbor pairs `(i', j')`: use angular separation and `mul_qPhiDerivWithin_le_qPhi_sub`
      have hsep_n := adm.angular_separation hR i' hi' j' hj' hfar_i'j' u' hu' v' hv'
      have hs_u' : ch.sOfX (xBar' - xTilde') = u' := by
        rw [show xBar' - xTilde' = xu' by dsimp [xBar', xTilde']; ring]
        exact ch.sOfX_xCoord u' hu'_ch
      have hs_v' : ch.sOfX (xBar' + xTilde') = v' := by
        rw [show xBar' + xTilde' = xv' by dsimp [xBar', xTilde']; ring]
        exact ch.sOfX_xCoord v' hv'_ch
      have hb'_n := (ch.qPhiDerivWithin_bounds hxT'_nn hsub_x').2.1
      rw [hs_u', hs_v'] at hb'_n
      have hqd_ge_sep : c_sep_q * ((P R).alpha Γ i' + (P R).alpha Γ j') ≤
          qPhiDerivWithin ch.phi J_x xBar xTilde' := by
        calc c_sep_q * ((P R).alpha Γ i' + (P R).alpha Γ j')
            = c_shift * ((2 / Real.pi) *
                (adm.c_sep * ((P R).alpha Γ i' + (P R).alpha Γ j'))) := by
              dsimp [c_sep_q]; ring
          _ ≤ c_shift * ((2 / Real.pi) * ‖Γ.normal u' - Γ.normal v'‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsep_n (by positivity)) hc_shift_pos.le
          _ ≤ c_shift * qPhiDerivWithin ch.phi J_x xBar' xTilde' :=
              mul_le_mul_of_nonneg_left hb'_n hc_shift_pos.le
          _ ≤ qPhiDerivWithin ch.phi J_x xBar xTilde' := hshift_lo
      have hsep_tr : (xTilde - xTilde') *
          (c_sep_q * ((P R).alpha Γ i' + (P R).alpha Γ j')) ≤ 4 * B * R⁻¹ := by
        have h1 := ch.mul_qPhiDerivWithin_le_qPhi_sub hxT'_nn hTilde hsub_x
        have h2 : qPhi ch.phi xBar xTilde - qPhi ch.phi xBar xTilde' ≤ 4 * B * R⁻¹ :=
          (le_abs_self _).trans hq_same_close
        exact (mul_le_mul_of_nonneg_left hqd_ge_sep (sub_nonneg.mpr hTilde)).trans (h1.trans h2)
      have hαi'_pos := (adm.alpha_bounds R hi').1
      have hαj'_pos := (adm.alpha_bounds R hj').1
      have htT_diff : ∀ k < (P R).n, (P R).alpha Γ k ≤ (P R).alpha Γ i' + (P R).alpha Γ j' →
          xTilde - xTilde' ≤ (4 * B / (c_sep_q * adm.c_prod)) * (P R).capLen k := by
        intro k hk hα_le
        have hpos_d : 0 < c_sep_q * ((P R).alpha Γ i' + (P R).alpha Γ j') := by positivity
        have h1 : xTilde - xTilde' ≤
            (4 * B * R⁻¹) / (c_sep_q * ((P R).alpha Γ i' + (P R).alpha Γ j')) :=
          (le_div_iff₀ hpos_d).mpr hsep_tr
        have hαk_pos := (adm.alpha_bounds R hk).1
        have hprod_k := (adm.terminal_prod hR k hk).1
        have hinv_le : R⁻¹ ≤ ((P R).capLen k * (P R).alpha Γ k) / adm.c_prod :=
          (le_div_iff₀' adm.c_prod_pos).mpr hprod_k
        calc xTilde - xTilde'
            ≤ (4 * B * R⁻¹) / (c_sep_q * (P R).alpha Γ k) :=
              h1.trans (div_le_div_of_nonneg_left (by positivity)
                (mul_pos hc_sep_q_pos hαk_pos)
                (mul_le_mul_of_nonneg_left hα_le hc_sep_q_pos.le))
          _ ≤ (4 * B * (((P R).capLen k * (P R).alpha Γ k) / adm.c_prod)) /
                (c_sep_q * (P R).alpha Γ k) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hinv_le (by positivity)) (by positivity)
          _ = (4 * B / (c_sep_q * adm.c_prod)) * (P R).capLen k := by
              field_simp [hc_sep_q_pos.ne', adm.c_prod_pos.ne', hαk_pos.ne']
      have hinvR_cap : ∀ k < (P R).n,
          R⁻¹ ≤ (Real.pi / (4 * adm.c_prod)) * (P R).capLen k := by
        intro k hk
        have h := adm.inv_R_le_capLen hR hk
        have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ Real.pi / (4 * adm.c_prod) by positivity)
        have hc : (Real.pi / (4 * adm.c_prod)) * (4 * adm.c_prod / Real.pi) = 1 := by
          field_simp [adm.c_prod_pos.ne']
        rwa [← mul_assoc, hc, one_mul] at hm
      -- Bound `|u - u'|` in terms of `capLen i'` and `|v - v'|` in terms of `capLen j'`:
      have hxu_diff : |xu - xu'| ≤
          ((B / 2) * (Real.pi / (4 * adm.c_prod)) + 4 * B / (c_sep_q * adm.c_prod)) *
            (P R).capLen i' := by
        have heq : xu - xu' = (xBar - xBar') - (xTilde - xTilde') := by
          dsimp [xBar, xBar', xTilde, xTilde']; ring
        rw [heq]
        calc |(xBar - xBar') - (xTilde - xTilde')|
            ≤ |xBar - xBar'| + |xTilde - xTilde'| := abs_sub _ _
          _ = |xBar - xBar'| + (xTilde - xTilde') := by
              rw [abs_of_nonneg (sub_nonneg.mpr hTilde)]
          _ ≤ (B / 2) * ((Real.pi / (4 * adm.c_prod)) * (P R).capLen i') +
                (4 * B / (c_sep_q * adm.c_prod)) * (P R).capLen i' :=
              add_le_add (hcenter_close.trans
                (mul_le_mul_of_nonneg_left (hinvR_cap i' hi') (by positivity)))
                (htT_diff i' hi' (by linarith))
          _ = ((B / 2) * (Real.pi / (4 * adm.c_prod)) + 4 * B / (c_sep_q * adm.c_prod)) *
                (P R).capLen i' := by ring
      have hxv_diff : |xv - xv'| ≤
          ((B / 2) * (Real.pi / (4 * adm.c_prod)) + 4 * B / (c_sep_q * adm.c_prod)) *
            (P R).capLen j' := by
        have heq : xv - xv' = (xBar - xBar') + (xTilde - xTilde') := by
          dsimp [xBar, xBar', xTilde, xTilde']; ring
        rw [heq]
        calc |(xBar - xBar') + (xTilde - xTilde')|
            ≤ |xBar - xBar'| + |xTilde - xTilde'| := abs_add_le _ _
          _ = |xBar - xBar'| + (xTilde - xTilde') := by
              rw [abs_of_nonneg (sub_nonneg.mpr hTilde)]
          _ ≤ (B / 2) * ((Real.pi / (4 * adm.c_prod)) * (P R).capLen j') +
                (4 * B / (c_sep_q * adm.c_prod)) * (P R).capLen j' :=
              add_le_add (hcenter_close.trans
                (mul_le_mul_of_nonneg_left (hinvR_cap j' hj') (by positivity)))
                (htT_diff j' hj' (by linarith))
          _ = ((B / 2) * (Real.pi / (4 * adm.c_prod)) + 4 * B / (c_sep_q * adm.c_prod)) *
                (P R).capLen j' := by ring
      have hs_lip_pair : ∀ s t : ℝ, s ∈ Set.Icc ch.a ch.b → t ∈ Set.Icc ch.a ch.b →
          |s - t| ≤ Real.sqrt 2 * |ch.xCoord s - ch.xCoord t| := by
        intro s t hs ht
        have hxs : ch.xCoord s ∈ J_x := by
          change ch.xCoord s ∈ Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)
          rw [← ch.xCoord_image]; exact ⟨s, hs, rfl⟩
        have hxt : ch.xCoord t ∈ J_x := by
          change ch.xCoord t ∈ Set.Icc (ch.xCoord ch.a) (ch.xCoord ch.b)
          rw [← ch.xCoord_image]; exact ⟨t, ht, rfl⟩
        rcases le_total s t with hle | hle
        · have hx_le := ch.xCoord_strictMono.monotoneOn hs ht hle
          have h := (ch.sOfX_strictMono_and_lipschitz.2 _ hxs _ hxt hx_le).2
          rw [ch.sOfX_xCoord s hs, ch.sOfX_xCoord t ht] at h
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle),
            abs_sub_comm (ch.xCoord s), abs_of_nonneg (sub_nonneg.mpr hx_le)]
          exact h
        · have hx_le := ch.xCoord_strictMono.monotoneOn ht hs hle
          have h := (ch.sOfX_strictMono_and_lipschitz.2 _ hxt _ hxs hx_le).2
          rw [ch.sOfX_xCoord s hs, ch.sOfX_xCoord t ht] at h
          rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hx_le)]
          exact h
      have hu_enl : u ∈ (P R).enlarged i' A_tr := by
        rw [OrderedCapPartition.enlarged_def]
        refine ⟨hu_ab0, ?_⟩
        rw [Set.mem_ofPred_eq]
        have hrep_i' := (P R).rep_mem i' hi'
        have hu'_k := hu'; rw [OrderedCapPartition.capIcc_def] at hu'_k
        have hu'_rep : |u' - (P R).rep i'| ≤ (P R).capLen i' := by
          rw [OrderedCapPartition.capLen_def, abs_le]
          have h1 := hu'_k.1; have h2 := hu'_k.2; have h3 := hrep_i'.1; have h4 := hrep_i'.2
          exact ⟨by linarith only [h1, h4], by linarith only [h2, h3]⟩
        calc |u - (P R).rep i'|
            ≤ |u - u'| + |u' - (P R).rep i'| := abs_sub_le _ _ _
          _ ≤ Real.sqrt 2 * |xu - xu'| + (P R).capLen i' :=
              add_le_add (hs_lip_pair u u' hu_ch hu'_ch) hu'_rep
          _ ≤ Real.sqrt 2 *
                (((B / 2) * (Real.pi / (4 * adm.c_prod)) + 4 * B / (c_sep_q * adm.c_prod)) *
                  (P R).capLen i') + (P R).capLen i' :=
              add_le_add_left (mul_le_mul_of_nonneg_left hxu_diff (Real.sqrt_nonneg 2)) _
          _ = A_tr * (P R).capLen i' := by rw [hA_tr_def]; ring
      have hv_enl : v ∈ (P R).enlarged j' A_tr := by
        rw [OrderedCapPartition.enlarged_def]
        refine ⟨hv_ab0, ?_⟩
        rw [Set.mem_ofPred_eq]
        have hrep_j' := (P R).rep_mem j' hj'
        have hv'_k := hv'; rw [OrderedCapPartition.capIcc_def] at hv'_k
        have hv'_rep : |v' - (P R).rep j'| ≤ (P R).capLen j' := by
          rw [OrderedCapPartition.capLen_def, abs_le]
          have h1 := hv'_k.1; have h2 := hv'_k.2; have h3 := hrep_j'.1; have h4 := hrep_j'.2
          exact ⟨by linarith only [h1, h4], by linarith only [h2, h3]⟩
        calc |v - (P R).rep j'|
            ≤ |v - v'| + |v' - (P R).rep j'| := abs_sub_le _ _ _
          _ ≤ Real.sqrt 2 * |xv - xv'| + (P R).capLen j' :=
              add_le_add (hs_lip_pair v v' hv_ch hv'_ch) hv'_rep
          _ ≤ Real.sqrt 2 *
                (((B / 2) * (Real.pi / (4 * adm.c_prod)) + 4 * B / (c_sep_q * adm.c_prod)) *
                  (P R).capLen j') + (P R).capLen j' :=
              add_le_add_left (mul_le_mul_of_nonneg_left hxv_diff (Real.sqrt_nonneg 2)) _
          _ = A_tr * (P R).capLen j' := by rw [hA_tr_def]; ring
      have hi_bound := htr_enl hR i' hi' i hi ⟨u, hu, hu_enl⟩
      have hj_bound := htr_enl hR j' hj' j hj ⟨v, hv, hv_enl⟩
      have hK_ge : N_tr ≤ K_ord := le_max_right _ _
      constructor <;> omega
  refine ⟨K_ord, fun {R} hR {i j i' j'} hi hj hi' hj' {u v u' v'} hu hv hu' hv' huv hu'v' hcl ↦ ?_⟩
  rcases le_total ((ch.xCoord v' - ch.xCoord u') / 2) ((ch.xCoord v - ch.xCoord u) / 2) with
    hT | hT
  · exact hcore hR hi hj hi' hj' hu hv hu' hv' huv hu'v' hT hcl
  · have hcl' : ‖(Γ.pos u' + Γ.pos v') - (Γ.pos u + Γ.pos v)‖ ≤ B * R⁻¹ := by
      rwa [norm_sub_rev]
    have hsym := hcore hR hi' hj' hi hj hu' hv' hu hv hu'v' huv hT hcl'
    exact ⟨by omega, by omega⟩

/-- Lemma `lem:terminal-sumset-multiplicity`: for any admissible terminal partition `P` on a
subinterval `[a₀, b₀] ⊆ [ch.a, ch.b]` of a rotated convex graph chart `ch` with local doubling,
and any `A ≥ 1`:
1. if two terminal pairs `(i, j)` and `(i', j')` produce sums within `4 * A * R⁻¹`, then their
   indices lie at combinatorial distance at most `K_mult` up to summand interchange;
2. the family $\{\mathcal{S}_{i, j}\}_{i, j < (P R).n}$ of thickened sumsets has uniformly
   bounded multiplicity at most `M_mult = 2 * (2 * K_mult + 1) ^ 2`. -/
theorem terminal_sumset_multiplicity {D a₀ b₀ : ℝ}
    {P : ℝ → OrderedCapPartition a₀ b₀}
    (hD : Γ.IsLocallyDoubling D)
    (adm : AdmissibleTerminalPartition Γ a₀ b₀ P)
    (hchart_sub : Set.Icc a₀ b₀ ⊆ Set.Icc ch.a ch.b)
    {A : ℝ} (hA : 1 ≤ A) :
    ∃ K_mult M_mult : ℕ, 0 < M_mult ∧
      (∀ {R : ℝ}, 1 ≤ R →
        ∀ {i j i' j' : ℕ}, i < (P R).n → j < (P R).n → i' < (P R).n → j' < (P R).n →
        ∀ {u v u' v' : ℝ},
          u ∈ (P R).capIcc i → v ∈ (P R).capIcc j →
          u' ∈ (P R).capIcc i' → v' ∈ (P R).capIcc j' →
          ‖(Γ.pos u + Γ.pos v) - (Γ.pos u' + Γ.pos v')‖ ≤ 4 * A * R⁻¹ →
          (Int.natAbs ((i : ℤ) - (i' : ℤ)) ≤ K_mult ∧
            Int.natAbs ((j : ℤ) - (j' : ℤ)) ≤ K_mult) ∨
          (Int.natAbs ((i : ℤ) - (j' : ℤ)) ≤ K_mult ∧
            Int.natAbs ((j : ℤ) - (i' : ℤ)) ≤ K_mult)) ∧
      (∀ {R : ℝ}, 1 ≤ R → ∀ ζ : EuclideanSpace ℝ (Fin 2),
        ∀ F : Finset (ℕ × ℕ), F ⊆ Finset.range (P R).n ×ˢ Finset.range (P R).n →
          (∀ p ∈ F, ζ ∈ terminalSumset Γ P R A p.1 p.2) →
          F.card ≤ M_mult) := by
  obtain ⟨K_ord, hord⟩ := ch.ordered_pair_cluster_of_sum_close hD adm hchart_sub
    (B := 4 * A) (by linarith)
  set M_mult := 2 * (2 * K_ord + 1) ^ 2
  have hcluster : ∀ {R : ℝ}, 1 ≤ R →
      ∀ {i j i' j' : ℕ}, i < (P R).n → j < (P R).n → i' < (P R).n → j' < (P R).n →
      ∀ {u v u' v' : ℝ},
        u ∈ (P R).capIcc i → v ∈ (P R).capIcc j →
        u' ∈ (P R).capIcc i' → v' ∈ (P R).capIcc j' →
        ‖(Γ.pos u + Γ.pos v) - (Γ.pos u' + Γ.pos v')‖ ≤ 4 * A * R⁻¹ →
        (Int.natAbs ((i : ℤ) - (i' : ℤ)) ≤ K_ord ∧
          Int.natAbs ((j : ℤ) - (j' : ℤ)) ≤ K_ord) ∨
        (Int.natAbs ((i : ℤ) - (j' : ℤ)) ≤ K_ord ∧
          Int.natAbs ((j : ℤ) - (i' : ℤ)) ≤ K_ord) := by
    intro R hR i j i' j' hi hj hi' hj' u v u' v' hu hv hu' hv' hcl
    rcases le_total u v with huv | hvu
    · rcases le_total u' v' with hu'v' | hv'u'
      · exact Or.inl (hord hR hi hj hi' hj' hu hv hu' hv' huv hu'v' hcl)
      · have hcl' : ‖(Γ.pos u + Γ.pos v) - (Γ.pos v' + Γ.pos u')‖ ≤ 4 * A * R⁻¹ := by
          rwa [add_comm (Γ.pos v')]
        exact Or.inr (hord hR hi hj hj' hi' hu hv hv' hu' huv hv'u' hcl')
    · rcases le_total u' v' with hu'v' | hv'u'
      · have hcl' : ‖(Γ.pos v + Γ.pos u) - (Γ.pos u' + Γ.pos v')‖ ≤ 4 * A * R⁻¹ := by
          rwa [add_comm (Γ.pos v)]
        have h := hord hR hj hi hi' hj' hv hu hu' hv' hvu hu'v' hcl'
        exact Or.inr ⟨h.2, h.1⟩
      · have hcl' : ‖(Γ.pos v + Γ.pos u) - (Γ.pos v' + Γ.pos u')‖ ≤ 4 * A * R⁻¹ := by
          rwa [add_comm (Γ.pos v), add_comm (Γ.pos v')]
        have h := hord hR hj hi hj' hi' hv hu hv' hu' hvu hv'u' hcl'
        exact Or.inl ⟨h.2, h.1⟩
  refine ⟨K_ord, M_mult, by positivity, hcluster, fun {R} hR ζ F hF_sub hF_mem ↦ ?_⟩
  by_cases hne : F.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    obtain ⟨hp₀1, hp₀2⟩ := Finset.mem_product.mp (hF_sub hp₀)
    replace hp₀1 := Finset.mem_range.mp hp₀1
    replace hp₀2 := Finset.mem_range.mp hp₀2
    have hζ₀ := hF_mem p₀ hp₀
    rw [terminalSumset_def] at hζ₀
    rcases hζ₀ with ⟨_, ⟨_, ⟨u₀, hu₀, rfl⟩, _, ⟨v₀, hv₀, rfl⟩, rfl⟩, e₀, he₀, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at he₀
    let B₁ := Finset.Icc (p₀.1 - K_ord) (p₀.1 + K_ord) ×ˢ
      Finset.Icc (p₀.2 - K_ord) (p₀.2 + K_ord)
    let B₂ := Finset.Icc (p₀.2 - K_ord) (p₀.2 + K_ord) ×ˢ
      Finset.Icc (p₀.1 - K_ord) (p₀.1 + K_ord)
    have hF_in : F ⊆ B₁ ∪ B₂ := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (hF_sub hp)
      replace hp1 := Finset.mem_range.mp hp1
      replace hp2 := Finset.mem_range.mp hp2
      have hζ := hF_mem p hp
      rw [terminalSumset_def] at hζ
      rcases hζ with ⟨_, ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩, e, he, heq⟩
      rw [Metric.mem_ball, dist_zero_right] at he
      have hdiff_eq : (Γ.pos u + Γ.pos v) - (Γ.pos u₀ + Γ.pos v₀) = e₀ - e := by
        ext m
        have hm := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w m) heq
        simp only [PiLp.add_apply, PiLp.sub_apply] at hm ⊢
        linarith
      have hcl : ‖(Γ.pos u + Γ.pos v) - (Γ.pos u₀ + Γ.pos v₀)‖ ≤ 4 * A * R⁻¹ := by
        rw [hdiff_eq]
        calc ‖e₀ - e‖ ≤ ‖e₀‖ + ‖e‖ := norm_sub_le _ _
          _ ≤ 2 * A * R⁻¹ + 2 * A * R⁻¹ := add_le_add he₀.le he.le
          _ = 4 * A * R⁻¹ := by ring
      rw [Finset.mem_union]
      rcases hcluster hR hp1 hp2 hp₀1 hp₀2 hu hv hu₀ hv₀ hcl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · right
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have hB₁_card : B₁.card ≤ (2 * K_ord + 1) ^ 2 := by
      dsimp [B₁]
      rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hB₂_card : B₂.card ≤ (2 * K_ord + 1) ^ 2 := by
      dsimp [B₂]
      rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    calc F.card ≤ (B₁ ∪ B₂).card := Finset.card_le_card hF_in
      _ ≤ B₁.card + B₂.card := Finset.card_union_le _ _
      _ ≤ (2 * K_ord + 1) ^ 2 + (2 * K_ord + 1) ^ 2 := add_le_add hB₁_card hB₂_card
      _ = M_mult := by dsimp [M_mult]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-! ### 3. Essential Biorthogonality on Terminal Partitions (`prop:biortho-general`) -/

/-- Proposition `prop:biortho-general`: for any admissible terminal partition `P` on a subinterval
`[a₀, b₀] ⊆ [ch.a, ch.b]` of a rotated convex graph chart `ch` with local doubling, and any fixed
factor `A ≥ 1`, the frequency neighborhoods $\Omega_j = \gamma(I_j) + B(0, A R^{-1})$ are
essentially biorthogonal with a structural constant `C_bio > 0`, and any family `{H_j}` with
$\mathrm{supp}\, \widehat{H_j} \subseteq \Omega_j$ satisfies
$\|\sum_j H_j\|_4^4 \le C_{\mathrm{bio}} \sum_{i, j} \|H_i H_j\|_2^2$. -/
theorem biortho_general {D a₀ b₀ : ℝ}
    {P : ℝ → OrderedCapPartition a₀ b₀}
    (hD : Γ.IsLocallyDoubling D)
    (adm : AdmissibleTerminalPartition Γ a₀ b₀ P)
    (hchart_sub : Set.Icc a₀ b₀ ⊆ Set.Icc ch.a ch.b)
    {A : ℝ} (hA : 1 ≤ A) :
    ∃ C_bio : ℝ, 0 < C_bio ∧
      (∀ {R : ℝ}, 1 ≤ R →
        IsEssentiallyBiorthogonal (Finset.range (P R).n)
          (fun j ↦ (Γ.pos '' (P R).capIcc j) + Metric.ball 0 (A * R⁻¹)) C_bio) ∧
      (∀ {R : ℝ}, 1 ≤ R →
        ∀ {H : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ},
          (∀ j < (P R).n, Continuous (H j)) →
          (∀ j < (P R).n, Integrable (H j) volume) →
          (∀ j < (P R).n, Integrable (𝓕 (H j)) volume) →
          (∀ j < (P R).n, MemLp (𝓕 (H j)) 2 volume) →
          (∀ j < (P R).n,
            Function.support (𝓕 (H j)) ⊆
              (Γ.pos '' (P R).capIcc j) + Metric.ball 0 (A * R⁻¹)) →
          ∫⁻ x, ENNReal.ofReal (‖∑ j ∈ Finset.range (P R).n, H j x‖ ^ 4) ≤
            ENNReal.ofReal C_bio *
              ∑ p ∈ Finset.range (P R).n ×ˢ Finset.range (P R).n,
                ∫⁻ x, ENNReal.ofReal (‖H p.1 x * H p.2 x‖ ^ 2)) := by
  obtain ⟨_, M_mult, hM_pos, _, hmult⟩ := ch.terminal_sumset_multiplicity hD adm hchart_sub hA
  have hbio : ∀ {R : ℝ}, 1 ≤ R →
      IsEssentiallyBiorthogonal (Finset.range (P R).n)
        (fun j ↦ (Γ.pos '' (P R).capIcc j) + Metric.ball 0 (A * R⁻¹)) (M_mult : ℝ) := by
    intro R hR
    rw [isEssentiallyBiorthogonal_iff]
    refine ⟨Nat.cast_nonneg _, fun ζ ↦ ?_⟩
    let Ω : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun j ↦ (Γ.pos '' (P R).capIcc j) + Metric.ball 0 (A * R⁻¹)
    have hcard := hmult hR ζ (sumsetFiber (Finset.range (P R).n) Ω ζ)
      (fun p hp ↦ by
        obtain ⟨h1, h2, _⟩ := (mem_sumsetFiber (Finset.range (P R).n) Ω ζ p).mp hp
        exact Finset.mem_product.mpr ⟨h1, h2⟩)
      (fun p hp ↦ by
        obtain ⟨_, _, hmem⟩ := (mem_sumsetFiber (Finset.range (P R).n) Ω ζ p).mp hp
        exact add_cap_ball_subset_terminalSumset Γ P R A p.1 p.2 hmem)
    exact_mod_cast hcard
  refine ⟨(M_mult : ℝ), Nat.cast_pos.mpr hM_pos, hbio,
    fun {R} hR {H} hcont hint hF_int hF_l2 hsupp ↦ ?_⟩
  exact (hbio hR).lintegral_norm_sum_pow_four_le
    (fun j hj ↦ hcont j (Finset.mem_range.mp hj))
    (fun j hj ↦ hint j (Finset.mem_range.mp hj))
    (fun j hj ↦ hF_int j (Finset.mem_range.mp hj))
    (fun j hj ↦ hF_l2 j (Finset.mem_range.mp hj))
    (fun j hj ↦ hsupp j (Finset.mem_range.mp hj))

end RotatedGraphChart

end ConvexPlanarCurve

end Papers.arxiv_2609_20643
