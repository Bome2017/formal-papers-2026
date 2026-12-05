module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "Shock wavefronts for parabolic equations with sign-changing diffusivity", arXiv:2604.19595,
   https://arxiv.org/abs/2604.19595. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19595.RightTravelTime

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Right Semi-Wavefront Existence, Reachability, and Shift Uniqueness

This module proves under standard Lean axioms that `rightSemiWavefrontProfile` is a regular
semi-wavefront from $1$ to $\beta$ on $(-\infty, 0)$ for every wave speed $c \in \mathbb{R}$,
proves reachability to every intermediate state $\sigma \in [\beta, 1)$ on $(-\infty, a)$ via
`rightSemiWavefrontShifted`, and establishes exact shift uniqueness of every regular semi-wavefront
from $1$ to $\sigma \in [\beta, 1)$.

## Main declarations

- `isRegularSemiWavefrontFrom1To_rightSemiWavefrontProfile`: existence of the canonical regular
  semi-wavefront from $1$ to $\beta$ on $(-\infty, 0)$ for all $c \in \mathbb{R}$.
- `rightSemiWavefrontShifted`, `isRegularSemiWavefrontFrom1To_shifted`: shifted semi-wavefront
  reaching $\sigma \in [\beta, 1)$ at $\xi \to a^-$.
- `eqOn_shifted_of_isRegularSemiWavefrontFrom1To`,
  `eq_shift_of_isRegularSemiWavefrontFrom1To_beta`: exact uniqueness up to horizontal shift.

## Source correspondence

- Proposition 4.1, part (1) existence and uniqueness; Section 5.2 gluing
  component $\hat{\varphi}$.

## Formalization Notes

None in the statements and proofs formalized in this module.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Interval Pointwise Topology

namespace Papers.arxiv_2604_19595

noncomputable section

section RightSemiWavefront

variable {P g : ℝ → ℝ} {α γ β c : ℝ}

/-- For every wave speed $c \in \mathbb{R}$, `rightSemiWavefrontProfile P g β c` is a regular
semi-wavefront from $1$ to $\beta$ on $(-\infty, 0)$. -/
theorem isRegularSemiWavefrontFrom1To_rightSemiWavefrontProfile
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β)
    (hG : IsConditionG g γ) (c : ℝ) :
    IsRegularSemiWavefrontFrom1To P g 0 β c (rightSemiWavefrontProfile P g β c) := by
  let φ₀ := rightSemiWavefrontProfile P g β c
  let T := rightTravelTime P g β c
  let z := rightFluxSol P g β c
  have hanti : AntitoneOn φ₀ (Iio 0) := antitoneOn_rightSemiWavefrontProfile hR hord hP hG c
  have hcont : ContinuousOn φ₀ (Iio 0) := continuousOn_rightSemiWavefrontProfile hR hord hP hG c
  have hrng : ∀ ξ ∈ Iio (0 : ℝ), φ₀ ξ ∈ Icc (0 : ℝ) 1 := fun ξ hξ ↦
    ⟨(hord.1.trans (hord.2.1.trans hord.2.2.1)).le.trans
      (rightSemiWavefrontProfile_mem_Ioc hR hord hP hG c hξ).1.le,
      (rightSemiWavefrontProfile_mem_Ioc hR hord hP hG c hξ).2⟩
  have hprof : IsWaveProfile (Iio 0) φ₀ := by
    refine ⟨hrng, ?_, fun ξ hξ ↦ hcont.continuousAt (isOpen_Iio.mem_nhds hξ.1),
      fun ξ hξ ↦ (hcont.continuousAt (isOpen_Iio.mem_nhds hξ)).tendsto.mono_left
        nhdsWithin_le_nhds⟩
    have hemp : jumpPoints (Iio 0) φ₀ = ∅ := by
      ext ξ
      simp only [mem_jumpPoints_iff, mem_empty_iff_false, iff_false, not_and]
      intro hξ ⟨_, _, hne, hl, hr⟩
      have hca := (hcont.continuousAt (isOpen_Iio.mem_nhds hξ)).tendsto
      exact hne ((tendsto_nhds_unique hl (hca.mono_left nhdsWithin_le_nhds)).trans
        (tendsto_nhds_unique hr (hca.mono_left nhdsWithin_le_nhds)).symm)
    rw [hemp]
    exact finite_empty
  have htw : IsTravelingWave P g (Iio 0) c φ₀ := by
    refine ⟨isOpenInterval_Iio 0, hprof, fun ψ hψd hψs hψI ↦ ?_⟩
    by_cases hK_ne : (tsupport ψ).Nonempty
    · have hK_bd_lo : BddBelow (tsupport ψ) := hψs.isBounded.bddBelow
      have hK_bd_hi : BddAbove (tsupport ψ) := hψs.isBounded.bddAbove
      let m₁ := sInf (tsupport ψ)
      let m₂ := sSup (tsupport ψ)
      let a := m₁ - 1
      let b := m₂ / 2
      have hm₁_mem : m₁ ∈ tsupport ψ := hψs.isClosed.csInf_mem hK_ne hK_bd_lo
      have hm₂_mem : m₂ ∈ tsupport ψ := hψs.isClosed.csSup_mem hK_ne hK_bd_hi
      have hm₁₂ : m₁ ≤ m₂ := csInf_le_csSup hK_ne hK_bd_lo hK_bd_hi
      have hm₂_neg : m₂ < 0 := hψI hm₂_mem
      have hab : a < b := by dsimp [a, b]; linarith
      have ha_m₁ : a < m₁ := by dsimp [a]; linarith
      have hm₂_b : m₂ < b := by dsimp [b]; linarith
      have hb_neg : b < 0 := by dsimp [b]; linarith
      have hsub_Iio : Icc a b ⊆ Iio 0 := fun x hx ↦ hx.2.trans_lt hb_neg
      have hout : ∀ x, x ∉ Ioo a b → x ∉ tsupport ψ := fun x hx hmem ↦ by
        have h1 : m₁ ≤ x := csInf_le hK_bd_lo hmem
        have h2 : x ≤ m₂ := le_csSup hK_bd_hi hmem
        exact hx ⟨ha_m₁.trans_le h1, h2.trans_lt hm₂_b⟩
      have hψa : ψ a = 0 := image_eq_zero_of_notMem_tsupport (hout a (by simp))
      have hψb : ψ b = 0 := image_eq_zero_of_notMem_tsupport (hout b (by simp))
      have hdψa : deriv ψ a = 0 := deriv_of_notMem_tsupport (hout a (by simp))
      have hdψb : deriv ψ b = 0 := deriv_of_notMem_tsupport (hout b (by simp))
      let F : ℝ → ℝ := fun x ↦ P (φ₀ x) * iteratedDeriv 2 ψ x -
        c * φ₀ x * deriv ψ x + g (φ₀ x) * ψ x
      have hF_zero : ∫ x in a..b, F x = 0 := by
        by_cases hbdd : BddAbove (T '' Ico β 1)
        · let L := sSup (T '' Ico β 1)
          have hT_mid : 0 < T ((β + 1) / 2) :=
            rightTravelTime_pos hR hord hP hG c ⟨by linarith [hord.2.2.2], by linarith [hord.2.2.2]⟩
          have hL_pos : 0 < L := hT_mid.trans_le (le_csSup hbdd ⟨(β + 1) / 2,
            ⟨by linarith [hord.2.2.2], by linarith [hord.2.2.2]⟩, rfl⟩)
          have hact_eq : ∀ x, -L < x → x < 0 → x ∈ rightActiveDomain P g β c := fun x hLx hx0 ↦ by
            obtain ⟨_, ⟨u, hu, rfl⟩, hux⟩ :=
              exists_lt_of_lt_csSup ⟨T β, mem_image_of_mem T (left_mem_Ico.mpr hord.2.2.2)⟩
                (by linarith : -x < L)
            exact mem_rightActiveDomain_iff.mpr ⟨hx0, u, hu, hux⟩
          have hconst_le : ∀ x, x ≤ -L → φ₀ x = 1 := fun x hxL ↦ by
            have hx0 : x < 0 := hxL.trans_lt (neg_lt_zero.mpr hL_pos)
            refine rightSemiWavefrontProfile_eq_one_of_not_ex hx0 ?_
            rintro ⟨u, hu, hu_lt⟩
            exact hu_lt.not_ge ((le_csSup hbdd ⟨u, hu, rfl⟩).trans (by linarith))
          rcases le_or_gt b (-L) with hbL | hLb
          · have heq := intervalIntegral_const_one_ibp (P := P) (β := β) hG c hψd hab.le
              fun x hx ↦ hconst_le x (hx.2.trans hbL)
            dsimp only [F]; rw [heq, hψa, hψb, hdψa, hdψb]; ring
          · rcases lt_or_ge (-L) a with hLa | haL
            · have heq := intervalIntegral_active_ibp hR hord hP hG c hψd hab.le fun x hx ↦
                hact_eq x (hLa.trans_le hx.1) (hsub_Iio hx)
              dsimp only [F]; rw [heq, hψa, hψb, hdψa, hdψb]; ring
            · have hF_cont : ContinuousOn F (Icc a b) := by
                have hφ_sub : ContinuousOn φ₀ (Icc a b) := hcont.mono hsub_Iio
                have hP_sub : ContinuousOn (P ∘ φ₀) (Icc a b) :=
                  hR.1.continuousOn.comp hφ_sub fun x hx ↦ hrng x (hsub_Iio hx)
                have hg_sub : ContinuousOn (fun x ↦ g (φ₀ x)) (Icc a b) :=
                  hR.2.1.comp hφ_sub fun x hx ↦ hrng x (hsub_Iio hx)
                have hψ'_d1 : ContDiff ℝ 1 (deriv ψ) :=
                  (contDiff_infty_iff_deriv.mp hψd).2.of_le (by simp)
                exact ((hP_sub.mul (hψ'_d1.continuous_deriv le_rfl |>.congr fun x ↦ by
                    rw [iteratedDeriv_succ, iteratedDeriv_one]).continuousOn).sub
                  ((continuousOn_const.mul hφ_sub).mul
                    (hψd.of_le (by simp) |>.continuous_deriv le_rfl).continuousOn)).add
                  (hg_sub.mul hψd.continuous.continuousOn)
              have hint_left : ∫ x in a..(-L), F x = P 1 * deriv ψ (-L) - c * ψ (-L) := by
                have h1 := intervalIntegral_const_one_ibp (P := P) (β := β) hG c hψd haL
                  fun x hx ↦ hconst_le x hx.2
                dsimp only [F]; rw [h1, hψa, hdψa]; ring
              have hten_rem : Tendsto (fun x ↦ ∫ t in (-L)..x, F t) (𝓝[>] (-L)) (𝓝 0) := by
                have hi_Lb : IntervalIntegrable F volume (-L) b :=
                  (hF_cont.mono (Icc_subset_Icc haL le_rfl)).intervalIntegrable_of_Icc hLb.le
                have hprim := intervalIntegral.continuousOn_primitive_interval' hi_Lb
                  (show -L ∈ uIcc (-L) b by rw [uIcc_of_le hLb.le]; exact left_mem_Icc.mpr hLb.le)
                have hten := (hprim (-L) (by
                  rw [uIcc_of_le hLb.le]; exact left_mem_Icc.mpr hLb.le)).tendsto
                rw [intervalIntegral.integral_same] at hten
                refine hten.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
                filter_upwards [Ioo_mem_nhdsGT hLb] with x hx
                rw [uIcc_of_le hLb.le]; exact Ioo_subset_Icc_self hx
              have hten_bnd : Tendsto (fun x ↦ ∫ t in x..b, F t) (𝓝[>] (-L))
                  (𝓝 (-(P 1 * deriv ψ (-L) - c * ψ (-L)))) := by
                let G_bnd : ℝ → ℝ := fun x ↦ -(P (φ₀ x) * deriv ψ x - (z (φ₀ x) + c * φ₀ x) * ψ x)
                have hev_eq : (fun x ↦ ∫ t in x..b, F t) =ᶠ[𝓝[>] (-L)] G_bnd := by
                  filter_upwards [Ioo_mem_nhdsGT hLb] with x hx
                  have heq := intervalIntegral_active_ibp hR hord hP hG c hψd hx.2.le
                    fun t ht ↦ hact_eq t (hx.1.trans_le ht.1) (ht.2.trans_lt hb_neg)
                  dsimp only [F, G_bnd]; rw [heq, hψb, hdψb]; ring
                have hten_φ : Tendsto φ₀ (𝓝[>] (-L)) (𝓝 1) := by
                  have hca :=
                    (hcont.continuousAt (isOpen_Iio.mem_nhds (neg_lt_zero.mpr hL_pos))).tendsto
                  rw [hconst_le (-L) le_rfl] at hca
                  exact hca.mono_left nhdsWithin_le_nhds
                have hten_φ_Icc : Tendsto φ₀ (𝓝[>] (-L)) (𝓝[Icc β 1] 1) :=
                  tendsto_nhdsWithin_iff.mpr ⟨hten_φ, by
                    filter_upwards [Ioo_mem_nhdsGT hLb] with x hx
                    have hx_Ioc := rightSemiWavefrontProfile_mem_Ioc hR hord hP hG c
                      (hx.2.trans hb_neg)
                    exact ⟨hx_Ioc.1.le, hx_Ioc.2⟩⟩
                have hten_φ_01 : Tendsto φ₀ (𝓝[>] (-L)) (𝓝[Icc (0 : ℝ) 1] 1) :=
                  tendsto_nhdsWithin_iff.mpr ⟨hten_φ, by
                    filter_upwards [Ioo_mem_nhdsGT hLb] with x hx
                    exact hrng x (hx.2.trans hb_neg)⟩
                have hten_P : Tendsto (fun x ↦ P (φ₀ x)) (𝓝[>] (-L)) (𝓝 (P 1)) :=
                  (hR.1.continuousOn 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp hten_φ_01
                have hten_z : Tendsto (fun x ↦ z (φ₀ x)) (𝓝[>] (-L)) (𝓝 0) := by
                  have hc := (continuousOn_rightFluxSol hR hord hP hG c 1
                    (right_mem_Icc.mpr hord.2.2.2.le)).tendsto
                  rw [rightFluxSol_one] at hc
                  exact hc.comp hten_φ_Icc
                have hten_dψ : Tendsto (deriv ψ) (𝓝[>] (-L)) (𝓝 (deriv ψ (-L))) :=
                  (hψd.of_le (by simp) |>.continuous_deriv le_rfl).continuousAt.tendsto.mono_left
                    nhdsWithin_le_nhds
                have hten_ψ : Tendsto ψ (𝓝[>] (-L)) (𝓝 (ψ (-L))) :=
                  hψd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
                have hten_G : Tendsto G_bnd (𝓝[>] (-L))
                    (𝓝 (-(P 1 * deriv ψ (-L) - (0 + c * 1) * ψ (-L)))) :=
                  ((hten_P.mul hten_dψ).sub ((hten_z.add (tendsto_const_nhds.mul hten_φ)).mul
                    hten_ψ)).neg
                rw [zero_add, mul_one] at hten_G
                exact hten_G.congr' hev_eq.symm
              have hev_const : (fun _ : ℝ ↦ ∫ t in a..b, F t) =ᶠ[𝓝[>] (-L)]
                  fun x ↦ (∫ t in a..(-L), F t) + ((∫ t in (-L)..x, F t) + ∫ t in x..b, F t) := by
                filter_upwards [Ioo_mem_nhdsGT hLb] with x hx
                have hi_aL : IntervalIntegrable F volume a (-L) :=
                  (hF_cont.mono (Icc_subset_Icc le_rfl hLb.le)).intervalIntegrable_of_Icc haL
                have hi_Lx : IntervalIntegrable F volume (-L) x :=
                  (hF_cont.mono (Icc_subset_Icc haL hx.2.le)).intervalIntegrable_of_Icc hx.1.le
                have hi_xb : IntervalIntegrable F volume x b :=
                  (hF_cont.mono (Icc_subset_Icc (haL.trans hx.1.le) le_rfl)
                    ).intervalIntegrable_of_Icc hx.2.le
                linarith [intervalIntegral.integral_add_adjacent_intervals hi_aL hi_Lx,
                  intervalIntegral.integral_add_adjacent_intervals (hi_aL.trans hi_Lx) hi_xb]
              have hten_sum : Tendsto (fun x ↦
                    (∫ t in a..(-L), F t) + ((∫ t in (-L)..x, F t) + ∫ t in x..b, F t))
                  (𝓝[>] (-L)) (𝓝 0) := by
                have h := (tendsto_const_nhds (x := ∫ t in a..(-L), F t)).add
                  (hten_rem.add hten_bnd)
                have heq0 :
                    (∫ t in a..(-L), F t) + (0 + -(P 1 * deriv ψ (-L) - c * ψ (-L))) = 0 := by
                  rw [hint_left]; ring
                exact heq0 ▸ h
              exact tendsto_nhds_unique tendsto_const_nhds (hten_sum.congr' hev_const.symm)
        · have hact : ∀ x ∈ Icc a b, x ∈ rightActiveDomain P g β c := fun x hx ↦ by
            obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ := not_bddAbove_iff.mp hbdd (-x)
            exact mem_rightActiveDomain_iff.mpr ⟨hsub_Iio hx, y, hy, hyx⟩
          have heq := intervalIntegral_active_ibp hR hord hP hG c hψd hab.le hact
          dsimp only [F]; rw [heq, hψa, hψb, hdψa, hdψb]; ring
      have hcongr_int : ∀ (G : ℝ → ℝ) (hG_cont : ContinuousOn G (Icc a b)),
          (∀ x, x ∉ tsupport ψ → G x = 0) →
          ∫ x, G x = ∫ x in a..b, G x := fun G _ hG0 ↦ by
        have heq1 : ∫ x, G x = ∫ x in Ioc a b, G x :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b) fun x hx ↦
            hG0 x fun hmem ↦
              hx ⟨ha_m₁.trans_le (csInf_le hK_bd_lo hmem),
                (le_csSup hK_bd_hi hmem).trans hm₂_b.le⟩).symm
        rw [heq1, intervalIntegral.integral_of_le hab.le]
      have hP_cont : ContinuousOn (fun x ↦ P (φ₀ x) * iteratedDeriv 2 ψ x) (Icc a b) :=
        (hR.1.continuousOn.comp (hcont.mono hsub_Iio) fun x hx ↦ hrng x (hsub_Iio hx)).mul
          ((hψd.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).continuous_iteratedDeriv 2 le_rfl).continuousOn
      have hg_cont : ContinuousOn (fun x ↦ g (φ₀ x) * ψ x) (Icc a b) :=
        (hR.2.1.comp (hcont.mono hsub_Iio) fun x hx ↦ hrng x (hsub_Iio hx)).mul
          hψd.continuous.continuousOn
      have hd_cont : ContinuousOn (fun x ↦ φ₀ x * deriv ψ x) (Icc a b) :=
        (hcont.mono hsub_Iio).mul
          (hψd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞) |>.continuous_deriv le_rfl).continuousOn
      have hI1 : ∫ ξ, P (φ₀ ξ) * iteratedDeriv 2 ψ ξ =
          ∫ ξ in a..b, P (φ₀ ξ) * iteratedDeriv 2 ψ ξ :=
        hcongr_int _ hP_cont fun x hx ↦ by
          rw [iteratedDeriv_succ, iteratedDeriv_one,
            deriv_of_notMem_tsupport fun h ↦ hx (tsupport_deriv_subset h), mul_zero]
      have hI2 : ∫ ξ, φ₀ ξ * deriv ψ ξ = ∫ ξ in a..b, φ₀ ξ * deriv ψ ξ :=
        hcongr_int _ hd_cont fun x hx ↦ by
          rw [deriv_of_notMem_tsupport hx, mul_zero]
      have hI3 : ∫ ξ, g (φ₀ ξ) * ψ ξ = ∫ ξ in a..b, g (φ₀ ξ) * ψ ξ :=
        hcongr_int _ hg_cont fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
      have hint1 : IntervalIntegrable (fun x ↦ P (φ₀ x) * iteratedDeriv 2 ψ x) volume a b :=
        (uIcc_of_le hab.le ▸ hP_cont).intervalIntegrable
      have hint2 : IntervalIntegrable (fun x ↦ c * (φ₀ x * deriv ψ x)) volume a b :=
        (uIcc_of_le hab.le ▸ (continuousOn_const.mul hd_cont)).intervalIntegrable
      have hint3 : IntervalIntegrable (fun x ↦ g (φ₀ x) * ψ x) volume a b :=
        (uIcc_of_le hab.le ▸ hg_cont).intervalIntegrable
      have hsplit : ∫ x in a..b, F x =
          (∫ x in a..b, P (φ₀ x) * iteratedDeriv 2 ψ x) -
          c * (∫ x in a..b, φ₀ x * deriv ψ x) +
          (∫ x in a..b, g (φ₀ x) * ψ x) := by
        have hF_eq : ∫ x in a..b, F x =
            ∫ x in a..b, (P (φ₀ x) * iteratedDeriv 2 ψ x - c * (φ₀ x * deriv ψ x) +
              g (φ₀ x) * ψ x) :=
          intervalIntegral.integral_congr fun x _ ↦ by dsimp only [F]; ring
        rw [hF_eq, intervalIntegral.integral_add (hint1.sub hint2) hint3,
          intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]
      rw [hI1, hI2, hI3]; linarith
    · rw [not_nonempty_iff_eq_empty] at hK_ne
      have hψ0 : ∀ x, ψ x = 0 := fun x ↦
        image_eq_zero_of_notMem_tsupport (by rw [hK_ne]; exact notMem_empty x)
      have hd0 : ∀ x, deriv ψ x = 0 := fun x ↦ by
        rw [show ψ = fun _ ↦ 0 from funext hψ0, deriv_const]
      have hd20 : ∀ x, iteratedDeriv 2 ψ x = 0 := fun x ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv ψ = fun _ ↦ 0 from funext hd0,
          deriv_const]
      simp [hψ0, hd0, hd20]
  have hnc : ∃ ξ₁ ∈ Iio (0 : ℝ), ∃ ξ₂ ∈ Iio (0 : ℝ), φ₀ ξ₁ ≠ φ₀ ξ₂ := by
    let u₁ : ℝ := (β + 1) / 2
    have hu₁ : u₁ ∈ Ioo β 1 :=
      ⟨by dsimp [u₁]; linarith [hord.2.2.2], by dsimp [u₁]; linarith [hord.2.2.2]⟩
    let u₂ : ℝ := (u₁ + 1) / 2
    have hu₂ : u₂ ∈ Ioo β 1 :=
      ⟨hu₁.1.trans (by dsimp [u₂]; linarith [hu₁.2]), by dsimp [u₂]; linarith [hu₁.2]⟩
    have hT1 : 0 < T u₁ := rightTravelTime_pos hR hord hP hG c hu₁
    have hT12 : T u₁ < T u₂ := strictMonoOn_rightTravelTime hR hord hP hG c
      (Ioo_subset_Ico_self hu₁) (Ioo_subset_Ico_self hu₂) (by dsimp [u₂]; linarith [hu₁.2])
    have hm1 := rightSemiWavefrontProfile_mem_and_travelTime hR hord hP hG c
      (neg_lt_zero.mpr hT1) ⟨u₂, Ioo_subset_Ico_self hu₂, by dsimp [T]; linarith⟩
    have hφ_eq1 : φ₀ (-T u₁) = u₁ :=
      (strictMonoOn_rightTravelTime hR hord hP hG c).injOn (Ioo_subset_Ico_self hm1.1)
        (Ioo_subset_Ico_self hu₁) (hm1.2.trans (neg_neg (T u₁)))
    have hm2 := rightSemiWavefrontProfile_mem_and_travelTime hR hord hP hG c
      (neg_lt_zero.mpr (half_pos hT1)) ⟨u₁, Ioo_subset_Ico_self hu₁, by dsimp [T]; linarith⟩
    have hm2_T : T (φ₀ (-(T u₁ / 2))) < T u₁ := by
      have heq := hm2.2
      rw [neg_neg] at heq
      change T (φ₀ (-(T u₁ / 2))) = T u₁ / 2 at heq
      rw [heq]; linarith
    have hlt : φ₀ (-(T u₁ / 2)) < φ₀ (-T u₁) := by
      rw [hφ_eq1]
      exact (strictMonoOn_rightTravelTime hR hord hP hG c).lt_iff_lt
        (Ioo_subset_Ico_self hm2.1) (Ioo_subset_Ico_self hu₁) |>.mp hm2_T
    exact ⟨-(T u₁ / 2), neg_lt_zero.mpr (half_pos hT1), -T u₁, neg_lt_zero.mpr hT1, hlt.ne⟩
  exact ⟨⟨⟨htw, hcont⟩, Or.inr hanti, hnc, tendsto_rightSemiWavefrontProfile_atBot hR hord hP hG c⟩,
    tendsto_rightSemiWavefrontProfile_nhdsLT_zero hR hord hP hG c⟩

/-- Shifted canonical right semi-wavefront reaching $\sigma \in [\beta, 1)$ at $\xi \to a^-$ on
$(-\infty, a)$. When $\sigma = \beta$, $T_\beta(\beta) = 0$ so this reduces to
$\xi \mapsto \text{rightSemiWavefrontProfile}\,P\,g\,\beta\,c\,(\xi - a)$. -/
def rightSemiWavefrontShifted (P g : ℝ → ℝ) (β σ c a ξ : ℝ) : ℝ :=
  rightSemiWavefrontProfile P g β c (ξ - (a + rightTravelTime P g β c σ))

theorem rightSemiWavefrontShifted_def (P g : ℝ → ℝ) (β σ c a : ℝ) :
    rightSemiWavefrontShifted P g β σ c a =
      fun ξ ↦ rightSemiWavefrontProfile P g β c (ξ - (a + rightTravelTime P g β c σ)) := by
  rfl

theorem rightSemiWavefrontShifted_beta (P g : ℝ → ℝ) (c a ξ : ℝ) :
    rightSemiWavefrontShifted P g β β c a ξ =
      rightSemiWavefrontProfile P g β c (ξ - a) := by
  simp [rightSemiWavefrontShifted, rightTravelTime_beta]

theorem isRegularSemiWavefrontFrom1To_shifted (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {a σ : ℝ} (hσ : σ ∈ Ico β 1) (c : ℝ) :
    IsRegularSemiWavefrontFrom1To P g a σ c (rightSemiWavefrontShifted P g β σ c a) := by
  have h0 := isRegularSemiWavefrontFrom1To_rightSemiWavefrontProfile hR hord hP hG c
  let T := rightTravelTime P g β c
  let τ : ℝ := a + T σ
  have hTσ_nn : 0 ≤ T σ := rightTravelTime_nonneg hR hord hP hG c hσ
  have hpre_eq : ((fun ξ : ℝ ↦ ξ - τ) ⁻¹' Iio 0) = Iio τ := by
    ext ξ; simp only [mem_preimage, mem_Iio, sub_neg]
  have htw_τ : IsRegularTravelingWave P g (Iio τ) c (rightSemiWavefrontShifted P g β σ c a) := by
    have h := h0.1.1.comp_sub_const τ
    rwa [hpre_eq] at h
  have hsub : Iio a ⊆ Iio τ := fun ξ hξ ↦ hξ.trans_le (le_add_of_nonneg_right hTσ_nn)
  have htw_a : IsRegularTravelingWave P g (Iio a) c (rightSemiWavefrontShifted P g β σ c a) :=
    htw_τ.mono (isOpenInterval_Iio a) hsub
  have hanti : AntitoneOn (rightSemiWavefrontShifted P g β σ c a) (Iio a) :=
    fun ξ₁ hξ₁ ξ₂ hξ₂ hle ↦
      h0.1.antitoneOn (mem_Iio.mpr (sub_neg.mpr (hsub hξ₁)))
        (mem_Iio.mpr (sub_neg.mpr (hsub hξ₂))) (sub_le_sub_right hle τ)
  have hlim_bot : Tendsto (rightSemiWavefrontShifted P g β σ c a) atBot (𝓝 1) :=
    h0.1.2.2.2.comp (tendsto_atBot_atBot.mpr fun b ↦ ⟨b + τ, fun x hx ↦ by linarith⟩)
  have hlim_a : Tendsto (rightSemiWavefrontShifted P g β σ c a) (𝓝[<] a) (𝓝 σ) := by
    have hmap : Tendsto (fun ξ : ℝ ↦ ξ - τ) (𝓝[<] a) (𝓝[<] (-T σ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun ξ : ℝ ↦ ξ - τ) a :=
          (continuous_id.sub continuous_const).continuousAt
        have hc' := hc.tendsto
        rw [show a - τ = -T σ by dsimp [τ]; ring] at hc'
        exact hc'.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ξ hξ
        change ξ - (a + T σ) < -T σ
        linarith [show ξ < a from hξ]
    rcases hσ.1.eq_or_lt with rfl | hβσ
    · rw [show rightSemiWavefrontShifted P g β β c a =
          fun ξ ↦ rightSemiWavefrontProfile P g β c (ξ - (a + T β)) from rfl,
        show T β = 0 from rightTravelTime_beta P g β c, add_zero]
      have hmap0 : Tendsto (fun ξ : ℝ ↦ ξ - a) (𝓝[<] a) (𝓝[<] 0) := by
        simpa [τ, show T β = 0 from rightTravelTime_beta P g β c] using hmap
      exact h0.2.comp hmap0
    · have hTσ_pos : 0 < T σ := rightTravelTime_pos hR hord hP hG c ⟨hβσ, hσ.2⟩
      let u : ℝ := (σ + 1) / 2
      have hu : u ∈ Ioo β 1 :=
        ⟨hβσ.trans (by dsimp [u]; linarith [hσ.2]), by dsimp [u]; linarith [hσ.2]⟩
      have hTu : T σ < T u := strictMonoOn_rightTravelTime hR hord hP hG c hσ
        (Ioo_subset_Ico_self hu) (by dsimp [u]; linarith [hσ.2])
      have hex : ∃ v ∈ Ico β 1, -(-T σ) < T v := ⟨u, Ioo_subset_Ico_self hu, by linarith⟩
      have hm := rightSemiWavefrontProfile_mem_and_travelTime hR hord hP hG c
        (neg_lt_zero.mpr hTσ_pos) hex
      have hval : rightSemiWavefrontProfile P g β c (-T σ) = σ :=
        (strictMonoOn_rightTravelTime hR hord hP hG c).injOn (Ioo_subset_Ico_self hm.1) hσ
          (hm.2.trans (neg_neg (T σ)))
      have hca := ((continuousOn_rightSemiWavefrontProfile hR hord hP hG c).continuousAt
        (isOpen_Iio.mem_nhds (neg_lt_zero.mpr hTσ_pos))).tendsto
      rw [hval] at hca
      exact hca.comp (hmap.mono_right nhdsWithin_le_nhds)
  have hnc : ∃ ξ₁ ∈ Iio a, ∃ ξ₂ ∈ Iio a,
      rightSemiWavefrontShifted P g β σ c a ξ₁ ≠ rightSemiWavefrontShifted P g β σ c a ξ₂ := by
    let δ := (1 - σ) / 4
    have hδ : 0 < δ := by dsimp [δ]; linarith [hσ.2]
    obtain ⟨ξ₁, hξ₁⟩ := ((hlim_bot.eventually (Ioi_mem_nhds (by linarith : 1 - δ < 1))).and
      (eventually_lt_atBot a)).exists
    obtain ⟨ξ₂, hξ₂⟩ := ((hlim_a.eventually (Iio_mem_nhds (by linarith : σ < σ + δ))).and
      (Ioo_mem_nhdsLT (by linarith : a - 1 < a))).exists
    dsimp [δ] at hξ₁ hξ₂
    exact ⟨ξ₁, hξ₁.2, ξ₂, hξ₂.2.2, ne_of_gt (by linarith [hξ₁.1, hξ₂.1, hσ.2])⟩
  exact ⟨⟨htw_a, Or.inr hanti, hnc, hlim_bot⟩, hlim_a⟩

theorem eqOn_shifted_of_isRegularSemiWavefrontFrom1To (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {a σ : ℝ} (hσ : σ ∈ Ico β 1) {φ : ℝ → ℝ}
    (hsw : IsRegularSemiWavefrontFrom1To P g a σ c φ) :
    EqOn φ (rightSemiWavefrontShifted P g β σ c a) (Iio a) := by
  let T := rightTravelTime P g β c
  let z := rightFluxSol P g β c
  have hanti : AntitoneOn φ (Iio a) := hsw.1.antitoneOn
  have hcont : ContinuousOn φ (Iio a) := hsw.1.1.2
  have hφ_gt : ∀ ξ ∈ Iio a, σ < φ ξ ∧ φ ξ ≤ 1 := by
    intro ξ hξ
    have hle1 : φ ξ ≤ 1 := (hsw.1.1.1.2.1.1 ξ hξ).2
    have hgeσ : σ ≤ φ ξ := by
      refine le_of_tendsto_of_tendsto hsw.2 tendsto_const_nhds ?_
      filter_upwards [Ioo_mem_nhdsLT hξ] with x hx
      exact hanti hξ hx.2 hx.1.le
    refine ⟨lt_of_le_of_ne hgeσ ?_, hle1⟩
    intro heq
    have hconst : EqOn φ (fun _ ↦ σ) (Ioo ξ a) := fun x hx ↦
      le_antisymm (heq ▸ hanti hξ hx.2 hx.1.le)
        (le_of_tendsto_of_tendsto hsw.2 tendsto_const_nhds <| by
          filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
          exact hanti hx.2 hy.2 hy.1.le)
    have hg0 : g σ = 0 :=
      hsw.1.1.1.reaction_eq_zero_of_eqOn_const hξ Ioo_subset_Iio_self hconst
    exact (hG.2.2.2 σ ⟨hord.2.2.1.trans_le hσ.1, hσ.2⟩).ne' hg0
  let J : Set ℝ := {ξ ∈ Iio a | φ ξ < 1}
  have hJ_sub : J ⊆ Iio a := fun _ h ↦ h.1
  have hJ_conv : Convex ℝ J := by
    rw [convex_iff_ordConnected]
    refine ⟨fun ξ₁ h₁ ξ₂ h₂ x hx ↦ ?_⟩
    have hx_a : x ∈ Iio a := (ordConnected_Iio (a := a)).out h₁.1 h₂.1 hx
    exact ⟨hx_a, (hanti h₁.1 hx_a hx.1).trans_lt h₁.2⟩
  have hJ_ev : ∀ᶠ ξ in 𝓝[<] a, ξ ∈ J := by
    have hlt1 := hsw.2.eventually (Iio_mem_nhds hσ.2)
    filter_upwards [self_mem_nhdsWithin, hlt1] with ξ hξ hφ1
    exact ⟨hξ, hφ1⟩
  obtain ⟨ξ_seed, hξ_seed⟩ := hJ_ev.exists
  have hJ_deriv : ∀ ξ ∈ J, HasDerivAt (fun x ↦ T (φ x) + x) 0 ξ := by
    intro ξ hξ
    have hφξ_Ioo : φ ξ ∈ Ioo β 1 := ⟨hσ.1.trans_lt (hφ_gt ξ hξ.1).1, hξ.2⟩
    have hξ_pos : ξ ∈ posDiffLocus P (Iio a) φ :=
      ⟨mem_contLocus_of_isRegularTravelingWave hsw.1.1 hξ.1, hP.1 (φ ξ) (Or.inr hφξ_Ioo)⟩
    have hξ_reg : ξ ∈ regLocus P (Iio a) φ := mem_regLocus_iff.mpr (Or.inl (Or.inr hξ_pos))
    have hreg_open : IsOpen (regLocus P (Iio a) φ) :=
      isOpen_regLocus isOpen_Iio hsw.1.1.1.2.1 hR.1
    have hφ_da : HasDerivAt φ (deriv φ ξ) ξ :=
      (((hsw.1.1.1.contDiffOn_regLocus hR).differentiableOn (by simp) ξ hξ_reg).differentiableAt
        (hreg_open.mem_nhds hξ_reg)).hasDerivAt
    have hT_da : HasDerivAt T (diffusivity P (φ ξ) / (-z (φ ξ))) (φ ξ) :=
      hasDerivAt_rightTravelTime hR hord hP hG c hφξ_Ioo
    have hz_eq := (hsw.extendedFluxProfile_eqOn_rightFluxSol hR hord hP hG hσ).1
      ⟨(hφ_gt ξ hξ.1).1.le, (hφ_gt ξ hξ.1).2⟩
    have hz_pot := hsw.1.1.extendedFluxProfile_comp_eq_deriv_potential hR.1 hR.2.1 (Or.inr hanti)
      hξ.1
    have hD_prod : diffusivity P (φ ξ) * deriv φ ξ = z (φ ξ) := by
      rw [← hsw.1.1.1.deriv_potential_comp_eq_of_mem_regLocus hR hξ_reg, ← hz_pot, hz_eq]
    have hz_ne : z (φ ξ) ≠ 0 := (rightFluxSol_neg hR hord hP hG c (φ ξ) hφξ_Ioo).ne
    have hcomp := (hT_da.comp ξ hφ_da).fun_add (hasDerivAt_id ξ)
    have hval : diffusivity P (φ ξ) / (-z (φ ξ)) * deriv φ ξ + 1 = 0 := by
      have h1 : diffusivity P (φ ξ) / (-z (φ ξ)) * deriv φ ξ =
          (diffusivity P (φ ξ) * deriv φ ξ) / (-z (φ ξ)) := by ring
      rw [h1, hD_prod, div_neg, div_self hz_ne, neg_add_cancel]
    exact hcomp.congr_deriv hval
  have hJ_const : ∀ ξ₁ ∈ J, ∀ ξ₂ ∈ J, T (φ ξ₁) + ξ₁ = T (φ ξ₂) + ξ₂ := by
    intro ξ₁ h₁ ξ₂ h₂
    wlog h12 : ξ₁ ≤ ξ₂ generalizing ξ₁ ξ₂
    · exact (this ξ₂ h₂ ξ₁ h₁ (le_of_not_ge h12)).symm
    rcases h12.eq_or_lt with rfl | hlt
    · rfl
    have hsub_J : Icc ξ₁ ξ₂ ⊆ J := fun x hx ↦ hJ_conv.ordConnected.out h₁ h₂ hx
    have hsub_a : Icc ξ₁ ξ₂ ⊆ Iio a := hsub_J.trans hJ_sub
    have hcont_seg : ContinuousOn (fun x ↦ T (φ x) + x) (Icc ξ₁ ξ₂) :=
      ((continuousOn_rightTravelTime hR hord hP hG c).comp (hcont.mono hsub_a) fun x hx ↦
        ⟨hσ.1.trans (hφ_gt x (hsub_a hx)).1.le, (hsub_J hx).2⟩).add continuousOn_id
    obtain ⟨θ, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ T (φ x) + x) (fun _ ↦ 0) hlt
      hcont_seg fun x hx ↦ hJ_deriv x (hsub_J (Ioo_subset_Icc_self hx))
    have hdiv : ((T (φ ξ₂) + ξ₂) - (T (φ ξ₁) + ξ₁)) / (ξ₂ - ξ₁) = 0 := hslope.symm
    have hsub0 : (T (φ ξ₂) + ξ₂) - (T (φ ξ₁) + ξ₁) = 0 :=
      (div_eq_zero_iff.mp hdiv).resolve_right (sub_ne_zero.mpr hlt.ne')
    linarith
  have hJ_formula : ∀ ξ ∈ J, T (φ ξ) + ξ = T σ + a := fun ξ hξ ↦ by
    have hten1 : Tendsto (fun x ↦ T (φ x) + x) (𝓝[<] a) (𝓝 (T (φ ξ) + ξ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hJ_ev] with x hx using (hJ_const ξ hξ x hx)
    have hten_φ : Tendsto φ (𝓝[<] a) (𝓝[Ico β 1] σ) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsw.2, by
        filter_upwards [hJ_ev] with x hx
        exact ⟨hσ.1.trans (hφ_gt x hx.1).1.le, hx.2⟩⟩
    have hten2 : Tendsto (fun x ↦ T (φ x) + x) (𝓝[<] a) (𝓝 (T σ + a)) :=
      ((continuousOn_rightTravelTime hR hord hP hG c σ hσ).tendsto.comp hten_φ).add
        (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    exact tendsto_nhds_unique hten1 hten2
  intro ξ hξ
  let η : ℝ := ξ - (a + T σ)
  have hη_neg : η < 0 := by
    dsimp [η]; linarith [show ξ < a from hξ, rightTravelTime_nonneg hR hord hP hG c hσ]
  by_cases hξJ : ξ ∈ J
  · have hT_eq : T (φ ξ) = -η := by dsimp [η]; linarith [hJ_formula ξ hξJ]
    have hφξ_Ioo : φ ξ ∈ Ioo β 1 := ⟨hσ.1.trans_lt (hφ_gt ξ hξ).1, hξJ.2⟩
    let u : ℝ := (φ ξ + 1) / 2
    have hu_Ioo : u ∈ Ioo β 1 :=
      ⟨hφξ_Ioo.1.trans (by dsimp [u]; linarith [hφξ_Ioo.2]), by dsimp [u]; linarith [hφξ_Ioo.2]⟩
    have hTu : -η < T u := by
      rw [← hT_eq]
      exact strictMonoOn_rightTravelTime hR hord hP hG c (Ioo_subset_Ico_self hφξ_Ioo)
        (Ioo_subset_Ico_self hu_Ioo) (by dsimp [u]; linarith [hφξ_Ioo.2])
    have hm := rightSemiWavefrontProfile_mem_and_travelTime hR hord hP hG c hη_neg
      ⟨u, Ioo_subset_Ico_self hu_Ioo, hTu⟩
    rw [rightSemiWavefrontShifted_def]
    exact (strictMonoOn_rightTravelTime hR hord hP hG c).injOn (Ioo_subset_Ico_self hφξ_Ioo)
      (Ioo_subset_Ico_self hm.1) (hT_eq.trans hm.2.symm)
  · have hφξ_eq1 : φ ξ = 1 := by
      have h1 : ¬ φ ξ < 1 := fun hlt ↦ hξJ ⟨hξ, hlt⟩
      linarith [(hφ_gt ξ hξ).2]
    have hnex : ¬ ∃ u ∈ Ico β 1, -η < T u := by
      rintro ⟨u, hu, hu_gt⟩
      have hξ_lt_seed : ξ < ξ_seed := by
        by_contra! hle
        exact hξJ ⟨hξ, (hanti hξ_seed.1 hξ hle).trans_lt hξ_seed.2⟩
      let w : ℝ := (max u (φ ξ_seed) + 1) / 2
      have hw_gt_seed : φ ξ_seed < w := by
        have : φ ξ_seed ≤ max u (φ ξ_seed) := le_max_right _ _
        have : max u (φ ξ_seed) < 1 := max_lt hu.2 hξ_seed.2
        dsimp [w]; linarith
      have hw_gt_u : u < w := by
        have : u ≤ max u (φ ξ_seed) := le_max_left _ _
        have : max u (φ ξ_seed) < 1 := max_lt hu.2 hξ_seed.2
        dsimp [w]; linarith
      have hw_lt_1 : w < 1 := by
        have : max u (φ ξ_seed) < 1 := max_lt hu.2 hξ_seed.2
        dsimp [w]; linarith
      have hw_Ioo : w ∈ Ioo β 1 := ⟨hu.1.trans_lt hw_gt_u, hw_lt_1⟩
      have hsub_seed : Icc ξ ξ_seed ⊆ Iio a := fun x hx ↦ hx.2.trans_lt hξ_seed.1
      obtain ⟨y, hy_Icc, hy_eq⟩ := intermediate_value_Icc' hξ_lt_seed.le (hcont.mono hsub_seed)
        ⟨hw_gt_seed.le, hφξ_eq1 ▸ hw_lt_1.le⟩
      have hy_J : y ∈ J := ⟨hsub_seed hy_Icc, hy_eq ▸ hw_lt_1⟩
      have hy_gt_ξ : ξ < y := by
        rcases hy_Icc.1.eq_or_lt with rfl | hlt
        · exfalso; linarith
        · exact hlt
      have hTw : T w = -(y - (a + T σ)) := by rw [← hy_eq]; linarith [hJ_formula y hy_J]
      have hTuw : T u < T w :=
        strictMonoOn_rightTravelTime hR hord hP hG c hu (Ioo_subset_Ico_self hw_Ioo) hw_gt_u
      dsimp [η] at hu_gt
      linarith
    rw [rightSemiWavefrontShifted_def]
    exact hφξ_eq1.trans (rightSemiWavefrontProfile_eq_one_of_not_ex hη_neg hnex).symm

theorem eq_shift_of_isRegularSemiWavefrontFrom1To_beta (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {a₁ a₂ c : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hsw₁ : IsRegularSemiWavefrontFrom1To P g a₁ β c φ₁)
    (hsw₂ : IsRegularSemiWavefrontFrom1To P g a₂ β c φ₂) :
    ∀ ξ ∈ Iio a₂, φ₂ ξ = φ₁ (ξ - (a₂ - a₁)) := by
  have hβ : β ∈ Ico β 1 := left_mem_Ico.mpr hord.2.2.2
  have h1 := eqOn_shifted_of_isRegularSemiWavefrontFrom1To hR hord hP hG hβ hsw₁
  have h2 := eqOn_shifted_of_isRegularSemiWavefrontFrom1To hR hord hP hG hβ hsw₂
  intro ξ hξ
  have hξ' : ξ - (a₂ - a₁) ∈ Iio a₁ := by change ξ - (a₂ - a₁) < a₁; linarith [show ξ < a₂ from hξ]
  rw [h2 hξ, h1 hξ']
  simp only [rightSemiWavefrontShifted_beta]
  congr 1; ring

end RightSemiWavefront

end

end Papers.arxiv_2604_19595
