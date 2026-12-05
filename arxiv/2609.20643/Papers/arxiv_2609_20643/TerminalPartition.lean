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

public import Papers.arxiv_2609_20643.TerminalAdmissible

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Construction of Admissible Terminal Partitions (`lem:terminal-partition-general`)

This module formalizes Section 2.6 (`20_terminal_geometry_RGM-EN.tex`) of `arXiv:2609.20643`:

- `ConvexPlanarCurve.exists_terminal_partition` (Lemma `lem:terminal-partition-general` and
  Equations `eq:terminal-cap-general`, `eq:angular-separation-general`, together with
  admissibility under Definition `def:terminal-admissible`).

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

namespace ConvexPlanarCurve

private noncomputable def greedyKnotStep (Γ : ConvexPlanarCurve) (b₀ R x : ℝ) : ℝ :=
  if b₀ - x ≤ Γ.terminalScale R (Γ.pos x) then b₀
  else x + (1 / 2 : ℝ) * Γ.terminalScale R (Γ.pos x)

private noncomputable def greedyKnotSeq (Γ : ConvexPlanarCurve) (a₀ b₀ R : ℝ) : ℕ → ℝ
  | 0 => a₀
  | k + 1 => greedyKnotStep Γ b₀ R (greedyKnotSeq Γ a₀ b₀ R k)

private lemma greedyKnotSeq_mem_Icc (Γ : ConvexPlanarCurve) {a₀ b₀ : ℝ}
    (hab : a₀ < b₀) (hsub : Set.Icc a₀ b₀ ⊆ Γ.paramDomain) (R : ℝ) :
    ∀ k : ℕ, greedyKnotSeq Γ a₀ b₀ R k ∈ Set.Icc a₀ b₀
  | 0 => ⟨le_rfl, hab.le⟩
  | k + 1 => by
      have hk := greedyKnotSeq_mem_Icc Γ hab hsub R k
      dsimp [greedyKnotSeq, greedyKnotStep]
      split_ifs with hstop
      · exact ⟨hab.le, le_rfl⟩
      · rw [not_le] at hstop
        have hr_pos : 0 < Γ.terminalScale R (Γ.pos (greedyKnotSeq Γ a₀ b₀ R k)) :=
          Γ.terminalScale_pos R (Γ.pos_mem_carrier_of_paramDomain (hsub hk))
        exact ⟨by linarith [hk.1], by linarith⟩

/-- Any family `P : ℝ → OrderedCapPartition a₀ b₀` on an arc-length interval `[a₀, b₀] ⊆
Γ.paramDomain` of angular range at most `π / 4` whose cap lengths and normal-image diameters are
pointwise comparable to `Γ.terminalScale R` and `Γ.terminalCutoff R` is automatically an
`AdmissibleTerminalPartition` with `n_nb = 3` under `Γ.IsLocallyDoubling D`. -/
theorem admissible_of_pointwise_terminal (Γ : ConvexPlanarCurve) {D a₀ b₀ : ℝ}
    (hD : Γ.IsLocallyDoubling D) (hab : a₀ < b₀)
    (hsub : Set.Icc a₀ b₀ ⊆ Γ.paramDomain)
    (hang : Γ.angle b₀ - Γ.angle a₀ ≤ Real.pi / 4)
    (P : ℝ → OrderedCapPartition a₀ b₀)
    {c_cap C_cap : ℝ} (hc_cap_pos : 0 < c_cap) (hc_cap_le1 : c_cap ≤ 1)
    (hC_cap_ge1 : 1 ≤ C_cap)
    (hcap_all : ∀ {R : ℝ}, 1 ≤ R → ∀ j < (P R).n,
      (c_cap * Γ.terminalScale R (Γ.pos ((P R).rep j)) ≤ (P R).capLen j ∧
        (P R).capLen j ≤ C_cap * Γ.terminalScale R (Γ.pos ((P R).rep j))) ∧
      (c_cap * (P R).rho Γ R j ≤ (P R).alpha Γ j ∧
        (P R).alpha Γ j ≤ C_cap * (P R).rho Γ R j) ∧
      (∀ t ∈ (P R).capIcc j,
        (c_cap * Γ.terminalScale R (Γ.pos t) ≤ (P R).capLen j ∧
          (P R).capLen j ≤ C_cap * Γ.terminalScale R (Γ.pos t)) ∧
        (c_cap * Γ.terminalCutoff R (Γ.pos t) ≤ (P R).alpha Γ j ∧
          (P R).alpha Γ j ≤ C_cap * Γ.terminalCutoff R (Γ.pos t)))) :
    ∃ adm : AdmissibleTerminalPartition Γ a₀ b₀ P, adm.n_nb = 3 := by
  have hC_cap_pos : 0 < C_cap := lt_of_lt_of_le zero_lt_one hC_cap_ge1
  have hc_div_C_le1 : c_cap / C_cap ≤ 1 := (div_le_one hC_cap_pos).mpr (hc_cap_le1.trans hC_cap_ge1)
  have hrep_cap : ∀ R j, j < (P R).n → (P R).rep j ∈ (P R).capIcc j := fun R j hj ↦ by
    rw [OrderedCapPartition.capIcc_def]; exact (P R).rep_mem j hj
  obtain ⟨C_adj, hC_adj_def⟩ : ∃ x : ℝ, x = C_cap / c_cap := ⟨_, rfl⟩
  have hC_adj_ge1 : 1 ≤ C_adj := hC_adj_def ▸
    (one_le_div hc_cap_pos).mpr (hc_cap_le1.trans hC_cap_ge1)
  have hC_adj_pos : 0 < C_adj := lt_of_lt_of_le zero_lt_one hC_adj_ge1
  have hconsec : ∀ {R : ℝ}, 1 ≤ R → ∀ j, j + 1 < (P R).n →
      (C_adj⁻¹ * (P R).capLen j ≤ (P R).capLen (j + 1) ∧
        (P R).capLen (j + 1) ≤ C_adj * (P R).capLen j) ∧
      (C_adj⁻¹ * (P R).alpha Γ j ≤ (P R).alpha Γ (j + 1) ∧
        (P R).alpha Γ (j + 1) ≤ C_adj * (P R).alpha Γ j) := by
    intro R hR j hj1
    have hj : j < (P R).n := Nat.lt_of_succ_lt hj1
    set tk := (P R).knot (j + 1)
    have htk_j : tk ∈ (P R).capIcc j := by
      rw [OrderedCapPartition.capIcc_def]
      exact ⟨((P R).knot_strictMono j hj).le, le_rfl⟩
    have htk_j1 : tk ∈ (P R).capIcc (j + 1) := by
      rw [OrderedCapPartition.capIcc_def]
      exact ⟨le_rfl, ((P R).knot_strictMono (j + 1) hj1).le⟩
    have hbj := (hcap_all hR j hj).2.2 tk htk_j
    have hbj1 := (hcap_all hR (j + 1) hj1).2.2 tk htk_j1
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · calc C_adj⁻¹ * (P R).capLen j = (c_cap / C_cap) * (P R).capLen j := by
            rw [hC_adj_def, inv_div]
        _ ≤ (c_cap / C_cap) * (C_cap * Γ.terminalScale R (Γ.pos tk)) :=
            mul_le_mul_of_nonneg_left hbj.1.2 (by positivity)
        _ = c_cap * Γ.terminalScale R (Γ.pos tk) := by field_simp [hC_cap_pos.ne']
        _ ≤ (P R).capLen (j + 1) := hbj1.1.1
    · calc (P R).capLen (j + 1) ≤ C_cap * Γ.terminalScale R (Γ.pos tk) := hbj1.1.2
        _ = C_adj * (c_cap * Γ.terminalScale R (Γ.pos tk)) := by
            rw [hC_adj_def]; field_simp [hc_cap_pos.ne']
        _ ≤ C_adj * (P R).capLen j := mul_le_mul_of_nonneg_left hbj.1.1 hC_adj_pos.le
    · calc C_adj⁻¹ * (P R).alpha Γ j = (c_cap / C_cap) * (P R).alpha Γ j := by
            rw [hC_adj_def, inv_div]
        _ ≤ (c_cap / C_cap) * (C_cap * Γ.terminalCutoff R (Γ.pos tk)) :=
            mul_le_mul_of_nonneg_left hbj.2.2 (by positivity)
        _ = c_cap * Γ.terminalCutoff R (Γ.pos tk) := by field_simp [hC_cap_pos.ne']
        _ ≤ (P R).alpha Γ (j + 1) := hbj1.2.1
    · calc (P R).alpha Γ (j + 1) ≤ C_cap * Γ.terminalCutoff R (Γ.pos tk) := hbj1.2.2
        _ = C_adj * (c_cap * Γ.terminalCutoff R (Γ.pos tk)) := by
            rw [hC_adj_def]; field_simp [hc_cap_pos.ne']
        _ ≤ C_adj * (P R).alpha Γ j := mul_le_mul_of_nonneg_left hbj.2.1 hC_adj_pos.le
  have hsep_all : ∀ {R : ℝ}, 1 ≤ R → ∀ i < (P R).n, ∀ j < (P R).n,
      3 < Int.natAbs ((i : ℤ) - (j : ℤ)) →
        ∀ u ∈ (P R).capIcc i, ∀ v ∈ (P R).capIcc j,
          (2 / (Real.pi * C_adj)) * ((P R).alpha Γ i + (P R).alpha Γ j) ≤
            ‖Γ.normal u - Γ.normal v‖ := by
    intro R hR i hi j hj hfar u hu v hv
    have hsep_ord : ∀ {a b : ℕ} (ha : a < (P R).n) (hb : b < (P R).n)
        (hab4 : a + 4 ≤ b) {x y : ℝ},
        x ∈ (P R).capIcc a → y ∈ (P R).capIcc b →
          (2 / (Real.pi * C_adj)) * ((P R).alpha Γ a + (P R).alpha Γ b) ≤
            ‖Γ.normal x - Γ.normal y‖ := by
      intro a b ha hb hab4 x y hx hy
      have ha1_lt : a + 1 < (P R).n := by omega
      have hb1_lt : b - 1 < (P R).n := by omega
      have hx_Icc : x ∈ Set.Icc a₀ b₀ := (P R).capIcc_subset_Icc ha hx
      have hy_Icc : y ∈ Set.Icc a₀ b₀ := (P R).capIcc_subset_Icc hb hy
      rw [OrderedCapPartition.capIcc_def] at hx hy
      have hk_ord : (P R).knot (a + 2) ≤ (P R).knot (b - 1) :=
        (P R).knot_mono_on (by omega) (by omega)
      have hmono := Γ.strictMonoOn_angle.monotoneOn
      have hdom_k : ∀ m ≤ (P R).n, (P R).knot m ∈ Γ.paramDomain := fun m hm ↦
        hsub ⟨(P R).knot_zero.symm.le.trans ((P R).knot_mono_on (Nat.zero_le m) hm),
          ((P R).knot_mono_on hm le_rfl).trans (P R).knot_last.le⟩
      have hx_le : Γ.angle x ≤ Γ.angle ((P R).knot (a + 1)) :=
        hmono (hsub hx_Icc) (hdom_k (a + 1) ha1_lt.le) hx.2
      have hmid_le : Γ.angle ((P R).knot (a + 2)) ≤ Γ.angle ((P R).knot (b - 1)) :=
        hmono (hdom_k (a + 2) (by omega)) (hdom_k (b - 1) (by omega)) hk_ord
      have hy_ge : Γ.angle ((P R).knot b) ≤ Γ.angle y :=
        hmono (hdom_k b hb.le) (hsub hy_Icc) hy.1
      have hbm1 : b - 1 + 1 = b := by omega
      have hang_a1 : (P R).alpha Γ (a + 1) ≤
          Γ.angle ((P R).knot (a + 2)) - Γ.angle ((P R).knot (a + 1)) := by
        have hsub_a1 : Set.Icc ((P R).knot (a + 1)) ((P R).knot (a + 2)) ⊆ Γ.paramDomain := by
          rw [← OrderedCapPartition.capIcc_def]
          exact ((P R).capIcc_subset_Icc ha1_lt).trans hsub
        have hd := (Γ.normal_diam_bounds hsub_a1
          ((P R).knot_strictMono (a + 1) ha1_lt).le (by
            have h1 := hmono (hsub ⟨le_rfl, hab.le⟩) (hdom_k (a + 1) ha1_lt.le)
              ((P R).knot_zero.symm.le.trans ((P R).knot_mono_on (Nat.zero_le _) ha1_lt.le))
            have h2 := hmono (hdom_k (a + 2) (by omega)) (hsub ⟨hab.le, le_rfl⟩)
              (((P R).knot_mono_on (by omega) le_rfl).trans (P R).knot_last.le)
            linarith [hang, Real.pi_pos])).2
        rwa [← OrderedCapPartition.capIcc_def, ← OrderedCapPartition.alpha_def] at hd
      have hang_b1 : (P R).alpha Γ (b - 1) ≤
          Γ.angle ((P R).knot b) - Γ.angle ((P R).knot (b - 1)) := by
        have hsub_b1 :
            Set.Icc ((P R).knot (b - 1)) ((P R).knot (b - 1 + 1)) ⊆ Γ.paramDomain := by
          rw [← OrderedCapPartition.capIcc_def]
          exact ((P R).capIcc_subset_Icc hb1_lt).trans hsub
        have hd := (Γ.normal_diam_bounds hsub_b1
          ((P R).knot_strictMono (b - 1) hb1_lt).le (by
            have h1 := hmono (hsub ⟨le_rfl, hab.le⟩) (hdom_k (b - 1) hb1_lt.le)
              ((P R).knot_zero.symm.le.trans ((P R).knot_mono_on (Nat.zero_le _) hb1_lt.le))
            have h2 := hmono (hdom_k (b - 1 + 1) (by omega)) (hsub ⟨hab.le, le_rfl⟩)
              (((P R).knot_mono_on (by omega) le_rfl).trans (P R).knot_last.le)
            linarith [hang, Real.pi_pos])).2
        rw [← OrderedCapPartition.capIcc_def, ← OrderedCapPartition.alpha_def, hbm1] at hd
        exact hd
      have hca := (hconsec hR a ha1_lt).2.1
      have hcb_raw := (hconsec hR (b - 1) (by omega : b - 1 + 1 < (P R).n)).2.2
      rw [hbm1] at hcb_raw
      have hcb : C_adj⁻¹ * (P R).alpha Γ b ≤ (P R).alpha Γ (b - 1) := by
        have := mul_le_mul_of_nonneg_left hcb_raw (inv_nonneg.mpr hC_adj_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hC_adj_pos.ne', one_mul] at this
      have hang_diff_ge : C_adj⁻¹ * ((P R).alpha Γ a + (P R).alpha Γ b) ≤
          Γ.angle y - Γ.angle x := by linarith
      have hang_diff_nn : 0 ≤ Γ.angle y - Γ.angle x :=
        le_trans (mul_nonneg (inv_nonneg.mpr hC_adj_pos.le) (add_nonneg
          (by rw [OrderedCapPartition.alpha_def]; exact Metric.diam_nonneg)
          (by rw [OrderedCapPartition.alpha_def]; exact Metric.diam_nonneg))) hang_diff_ge
      have hang_diff_pi : |Γ.angle x - Γ.angle y| ≤ Real.pi := by
        rw [abs_sub_comm, abs_of_nonneg hang_diff_nn]
        have h1 := hmono (hsub ⟨le_rfl, hab.le⟩) (hsub hx_Icc) hx_Icc.1
        have h2 := hmono (hsub hy_Icc) (hsub ⟨hab.le, le_rfl⟩) hy_Icc.2
        linarith [hang, Real.pi_pos]
      have hnb := (norm_normalVec_sub_bounds hang_diff_pi).1
      rw [abs_sub_comm, abs_of_nonneg hang_diff_nn, ← ConvexPlanarCurve.normal_def,
        ← ConvexPlanarCurve.normal_def] at hnb
      calc (2 / (Real.pi * C_adj)) * ((P R).alpha Γ a + (P R).alpha Γ b)
          = (2 / Real.pi) * (C_adj⁻¹ * ((P R).alpha Γ a + (P R).alpha Γ b)) := by field_simp
        _ ≤ (2 / Real.pi) * (Γ.angle y - Γ.angle x) :=
            mul_le_mul_of_nonneg_left hang_diff_ge (by positivity)
        _ ≤ ‖Γ.normal x - Γ.normal y‖ := hnb
    rcases le_or_gt i j with hij | hji
    · exact hsep_ord hi hj (by omega) hu hv
    · rw [norm_sub_rev, add_comm ((P R).alpha Γ i)]
      exact hsep_ord hj hi (by omega) hv hu
  have henl_all : ∀ A : ℝ, 1 ≤ A →
      ∃ (N_enl : ℕ) (C_enl : ℝ), 1 ≤ C_enl ∧
        ∀ {R : ℝ}, 1 ≤ R → ∀ j < (P R).n,
          ((P R).enlargedCapSet j A).card ≤ N_enl ∧
          ∀ k < (P R).n, ((P R).capIcc k ∩ (P R).enlarged j A).Nonempty →
            (C_enl⁻¹ * (P R).capLen j ≤ (P R).capLen k ∧
              (P R).capLen k ≤ C_enl * (P R).capLen j) ∧
            (C_enl⁻¹ * (P R).alpha Γ j ≤ (P R).alpha Γ k ∧
              (P R).alpha Γ k ≤ C_enl * (P R).alpha Γ j) := by
    intro A hA
    have hAC_ge1 : 1 ≤ A * C_cap := one_le_mul_of_one_le_of_one_le hA hC_cap_ge1
    obtain ⟨C_svA, hCsvA_pos, hsvA⟩ := Γ.slow_variation_terminalScale hD hAC_ge1
    have hCsvA_ge1 : 1 ≤ C_svA := by
      have h0 := Γ.pos_mem_carrier_of_paramDomain (hsub ⟨le_rfl, hab.le⟩)
      have hb := (hsvA (R := 1) le_rfl (Γ.pos a₀) h0 (Γ.pos a₀) h0
        (by simp [ConvexPlanarCurve.intrinsicDist_def,
          mul_nonneg (zero_le_one.trans hAC_ge1) (Γ.terminalScale_pos 1 h0).le])).1.2
      exact le_of_mul_le_mul_right (by simpa using hb) (Γ.terminalScale_pos 1 h0)
    obtain ⟨C_enl, hC_enl_def⟩ : ∃ x : ℝ, x = C_adj ^ 2 * C_svA := ⟨_, rfl⟩
    have hC_enl_ge1 : 1 ≤ C_enl := hC_enl_def ▸
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC_adj_ge1) hCsvA_ge1
    have hC_enl_pos : 0 < C_enl := lt_of_lt_of_le zero_lt_one hC_enl_ge1
    have hC_enl_inv : C_enl⁻¹ = (c_cap / C_cap) * (c_cap / (C_cap * C_svA)) := by
      rw [hC_enl_def, hC_adj_def]
      field_simp [hc_cap_pos.ne', hC_cap_pos.ne', hCsvA_pos.ne']
    have hC_enl_mul : C_enl * c_cap = C_adj * (C_cap * C_svA) := by
      rw [hC_enl_def, hC_adj_def]
      field_simp [hc_cap_pos.ne']
    set N_enl := ⌈2 * (A + C_enl) * C_enl⌉₊
    refine ⟨N_enl, C_enl, hC_enl_ge1, fun {R} hR j hj ↦ ?_⟩
    have hcomp_k : ∀ k < (P R).n, ((P R).capIcc k ∩ (P R).enlarged j A).Nonempty →
        (C_enl⁻¹ * (P R).capLen j ≤ (P R).capLen k ∧
          (P R).capLen k ≤ C_enl * (P R).capLen j) ∧
        (C_enl⁻¹ * (P R).alpha Γ j ≤ (P R).alpha Γ k ∧
          (P R).alpha Γ k ≤ C_enl * (P R).alpha Γ j) := by
      intro k hk ⟨u, hu_cap, hu_enl⟩
      rw [OrderedCapPartition.enlarged_def] at hu_enl
      have hrep_dom := hsub ((P R).capIcc_subset_Icc hj (hrep_cap R j hj))
      have hu_dom := hsub hu_enl.1
      have hrep_car := Γ.pos_mem_carrier_of_paramDomain hrep_dom
      have hu_car := Γ.pos_mem_carrier_of_paramDomain hu_dom
      have hbj := hcap_all hR j hj
      have hbk := (hcap_all hR k hk).2.2 u hu_cap
      have hdist : Γ.intrinsicDist (Γ.pos ((P R).rep j)) (Γ.pos u) ≤
          (A * C_cap) * Γ.terminalScale R (Γ.pos ((P R).rep j)) := by
        refine (Γ.intrinsicDist_pos_le_abs hrep_dom hu_dom).trans ?_
        rw [abs_sub_comm]
        calc |u - (P R).rep j| ≤ A * (P R).capLen j := hu_enl.2
          _ ≤ A * (C_cap * Γ.terminalScale R (Γ.pos ((P R).rep j))) :=
              mul_le_mul_of_nonneg_left hbj.1.2 (by linarith)
          _ = (A * C_cap) * Γ.terminalScale R (Γ.pos ((P R).rep j)) := by ring
      have hsv_u := hsvA hR _ hrep_car _ hu_car hdist
      have hr_rep_nn := (Γ.terminalScale_pos R hrep_car).le
      have hρ_rep_nn : 0 ≤ (P R).rho Γ R j := by
        rw [OrderedCapPartition.rho_def]
        exact (Γ.terminalCutoff_pos (R := R) (by linarith) hrep_car).le
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · calc C_enl⁻¹ * (P R).capLen j
            ≤ C_enl⁻¹ * (C_cap * Γ.terminalScale R (Γ.pos ((P R).rep j))) :=
              mul_le_mul_of_nonneg_left hbj.1.2 (by positivity)
          _ = (c_cap / C_cap) *
                (c_cap * (C_svA⁻¹ * Γ.terminalScale R (Γ.pos ((P R).rep j)))) := by
              rw [hC_enl_inv]; field_simp [hC_cap_pos.ne', hCsvA_pos.ne']
          _ ≤ c_cap * (C_svA⁻¹ * Γ.terminalScale R (Γ.pos ((P R).rep j))) :=
              mul_le_of_le_one_left (by positivity) hc_div_C_le1
          _ ≤ c_cap * Γ.terminalScale R (Γ.pos u) :=
              mul_le_mul_of_nonneg_left hsv_u.1.1 hc_cap_pos.le
          _ ≤ (P R).capLen k := hbk.1.1
      · calc (P R).capLen k ≤ C_cap * Γ.terminalScale R (Γ.pos u) := hbk.1.2
          _ ≤ C_cap * (C_svA * Γ.terminalScale R (Γ.pos ((P R).rep j))) :=
              mul_le_mul_of_nonneg_left hsv_u.1.2 hC_cap_pos.le
          _ ≤ C_adj * (C_cap * (C_svA * Γ.terminalScale R (Γ.pos ((P R).rep j)))) :=
              le_mul_of_one_le_left (by positivity) hC_adj_ge1
          _ = C_enl * (c_cap * Γ.terminalScale R (Γ.pos ((P R).rep j))) := by
              rw [← mul_assoc C_enl, hC_enl_mul]; ring
          _ ≤ C_enl * (P R).capLen j := mul_le_mul_of_nonneg_left hbj.1.1 hC_enl_pos.le
      · calc C_enl⁻¹ * (P R).alpha Γ j
            ≤ C_enl⁻¹ * (C_cap * (P R).rho Γ R j) :=
              mul_le_mul_of_nonneg_left hbj.2.1.2 (by positivity)
          _ = (c_cap / C_cap) * (c_cap * (C_svA⁻¹ * (P R).rho Γ R j)) := by
              rw [hC_enl_inv]; field_simp [hC_cap_pos.ne', hCsvA_pos.ne']
          _ ≤ c_cap * (C_svA⁻¹ * (P R).rho Γ R j) :=
              mul_le_of_le_one_left (by positivity) hc_div_C_le1
          _ ≤ c_cap * Γ.terminalCutoff R (Γ.pos u) := by
              rw [OrderedCapPartition.rho_def]
              exact mul_le_mul_of_nonneg_left hsv_u.2.1 hc_cap_pos.le
          _ ≤ (P R).alpha Γ k := hbk.2.1
      · calc (P R).alpha Γ k ≤ C_cap * Γ.terminalCutoff R (Γ.pos u) := hbk.2.2
          _ ≤ C_cap * (C_svA * (P R).rho Γ R j) := by
              rw [OrderedCapPartition.rho_def]
              exact mul_le_mul_of_nonneg_left hsv_u.2.2 hC_cap_pos.le
          _ ≤ C_adj * (C_cap * (C_svA * (P R).rho Γ R j)) :=
              le_mul_of_one_le_left (by positivity) hC_adj_ge1
          _ = C_enl * (c_cap * (P R).rho Γ R j) := by
              rw [← mul_assoc C_enl, hC_enl_mul]; ring
          _ ≤ C_enl * (P R).alpha Γ j := mul_le_mul_of_nonneg_left hbj.2.1.1 hC_enl_pos.le
    refine ⟨?_, hcomp_k⟩
    set S := (P R).enlargedCapSet j A
    have hS_sub : S ⊆ Finset.range (P R).n := fun k hk ↦
      Finset.mem_range.mpr (((P R).mem_enlargedCapSet j A k).mp hk).1
    have hlen_pos := (P R).capLen_pos hj
    have hsum_ub : ∑ k ∈ S, (P R).capLen k ≤ 2 * (A + C_enl) * (P R).capLen j := by
      have hAB_le : (P R).rep j - (A + C_enl) * (P R).capLen j ≤
          (P R).rep j + (A + C_enl) * (P R).capLen j := by
        have hnn : 0 ≤ (A + C_enl) * (P R).capLen j :=
          mul_nonneg (by linarith) hlen_pos.le
        linarith
      rw [Finset.sum_congr rfl fun k _ ↦ OrderedCapPartition.capLen_def _ k]
      refine (sum_sub_le_of_monotone_range (fun k hk ↦ ((P R).knot_strictMono k hk).le)
        hS_sub hAB_le ?_).trans_eq (by ring)
      intro k hk
      obtain ⟨hk_lt, u, hu_cap, hu_enl⟩ := ((P R).mem_enlargedCapSet j A k).mp hk
      have hlen_k := (hcomp_k k hk_lt ⟨u, hu_cap, hu_enl⟩).1.2
      rw [OrderedCapPartition.capIcc_def] at hu_cap
      rw [OrderedCapPartition.enlarged_def] at hu_enl
      have hu_abs := abs_le.mp (Set.mem_ofPred.mp hu_enl.2)
      have hdiff_k : (P R).knot (k + 1) - (P R).knot k ≤ C_enl * (P R).capLen j := by
        rwa [← OrderedCapPartition.capLen_def]
      exact ⟨by linarith [hu_cap.1, hu_cap.2, hu_abs.1],
        by linarith [hu_cap.1, hu_cap.2, hu_abs.2]⟩
    have hsum_lb : (S.card : ℝ) * (C_enl⁻¹ * (P R).capLen j) ≤ ∑ k ∈ S, (P R).capLen k := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      obtain ⟨hk_lt, hmeet⟩ := ((P R).mem_enlargedCapSet j A k).mp hk
      exact (hcomp_k k hk_lt hmeet).1.1
    have hcard_real : (S.card : ℝ) ≤ 2 * (A + C_enl) * C_enl := by
      have h1 := hsum_lb.trans hsum_ub
      have hpos_rhs : 0 < C_enl⁻¹ * (P R).capLen j := by positivity
      have h2 := (le_div_iff₀ hpos_rhs).mpr h1
      have hc : (2 * (A + C_enl) * (P R).capLen j) / (C_enl⁻¹ * (P R).capLen j) =
          2 * (A + C_enl) * C_enl := by
        field_simp [hC_enl_pos.ne', hlen_pos.ne']
      rwa [hc] at h2
    exact Nat.cast_le.mp (hcard_real.trans (Nat.le_ceil _))
  refine ⟨{
    sub_domain := hsub
    angle_range := hang
    n_nb := 3
    three_le_nb := le_rfl
    c_prod := c_cap ^ 2
    C_prod := C_cap ^ 2
    C_adj := C_adj
    c_sep := 2 / (Real.pi * C_adj)
    c_prod_pos := by positivity
    C_prod_pos := by positivity
    one_le_adj := hC_adj_ge1
    c_sep_pos := by positivity
    terminal_prod := fun {R} hR j hj ↦ by
      have hRpos : 0 < R := by linarith
      have hrep_car := Γ.pos_mem_carrier_of_paramDomain
        (hsub ((P R).capIcc_subset_Icc hj (hrep_cap R j hj)))
      have hr_pos := Γ.terminalScale_pos R hrep_car
      have hρ_pos : 0 < (P R).rho Γ R j := by
        rw [OrderedCapPartition.rho_def]; exact Γ.terminalCutoff_pos (R := R) hRpos hrep_car
      have hprod_id : Γ.terminalScale R (Γ.pos ((P R).rep j)) * (P R).rho Γ R j = R⁻¹ := by
        rw [OrderedCapPartition.rho_def, ConvexPlanarCurve.terminalCutoff_def,
          mul_div_cancel₀ _ hr_pos.ne']
      have hb := hcap_all hR j hj
      refine ⟨?_, ?_⟩
      · calc c_cap ^ 2 * R⁻¹
            = (c_cap * Γ.terminalScale R (Γ.pos ((P R).rep j))) *
                (c_cap * (P R).rho Γ R j) := by rw [← hprod_id]; ring
          _ ≤ (P R).capLen j * (P R).alpha Γ j :=
              mul_le_mul hb.1.1 hb.2.1.1 (by positivity) ((P R).capLen_pos hj).le
      · calc (P R).capLen j * (P R).alpha Γ j
            ≤ (C_cap * Γ.terminalScale R (Γ.pos ((P R).rep j))) *
                (C_cap * (P R).rho Γ R j) :=
              mul_le_mul hb.1.2 hb.2.1.2
                (by rw [OrderedCapPartition.alpha_def]; exact Metric.diam_nonneg)
                (by positivity)
          _ = C_cap ^ 2 * R⁻¹ := by rw [← hprod_id]; ring
    consecutive_comparable := fun {R} hR j hj1 ↦ hconsec hR j hj1
    angular_separation := fun {R} hR i hi j hj hfar u hu v hv ↦
      hsep_all hR i hi j hj hfar u hu v hv
    local_enlargement := henl_all
  }, rfl⟩

/-- Lemma `lem:terminal-partition-general` and Equations `eq:terminal-cap-general`,
`eq:angular-separation-general`, and admissibility (`def:terminal-admissible`):
for any arc-length chart interval `[a₀, b₀] ⊆ Γ.paramDomain` of angular range at most `π / 4` on
a curve `Γ` with `Γ.IsLocallyDoubling D`, one can construct a family of midpoint-centered
ordered cap partitions `P : ℝ → OrderedCapPartition a₀ b₀` that is an `AdmissibleTerminalPartition`
with `n_nb = 3` and satisfies all pointwise scale and cutoff comparabilities uniformly in
`R ≥ 1`. -/
theorem exists_terminal_partition (Γ : ConvexPlanarCurve) {D a₀ b₀ : ℝ}
    (hD : Γ.IsLocallyDoubling D) (hab : a₀ < b₀)
    (hsub : Set.Icc a₀ b₀ ⊆ Γ.paramDomain)
    (hang : Γ.angle b₀ - Γ.angle a₀ ≤ Real.pi / 4) :
    ∃ (P : ℝ → OrderedCapPartition a₀ b₀)
      (adm : AdmissibleTerminalPartition Γ a₀ b₀ P)
      (c_cap C_cap : ℝ),
      adm.n_nb = 3 ∧ 0 < c_cap ∧ 0 < C_cap ∧
      (∀ R j, (P R).rep j = ((P R).knot j + (P R).knot (j + 1)) / 2) ∧
      (∀ {R : ℝ}, 1 ≤ R → ∀ j < (P R).n,
        (c_cap * (P R).rho Γ R j ≤ (P R).alpha Γ j ∧
          (P R).alpha Γ j ≤ C_cap * (P R).rho Γ R j) ∧
        (c_cap * ((P R).rho Γ R j)⁻¹ ≤ R * (P R).capLen j ∧
          R * (P R).capLen j ≤ C_cap * ((P R).rho Γ R j)⁻¹) ∧
        ∀ t ∈ (P R).capIcc j,
          (c_cap * Γ.terminalScale R (Γ.pos t) ≤ (P R).capLen j ∧
            (P R).capLen j ≤ C_cap * Γ.terminalScale R (Γ.pos t)) ∧
          (c_cap * Γ.terminalCutoff R (Γ.pos t) ≤ (P R).alpha Γ j ∧
            (P R).alpha Γ j ≤ C_cap * Γ.terminalCutoff R (Γ.pos t))) := by
  classical
  have hsr_pos : 0 < Γ.structuralRadius := Γ.structuralRadius_pos
  set L₀ := b₀ - a₀
  have hL₀_pos : 0 < L₀ := sub_pos.mpr hab
  obtain ⟨C_sv1, hCsv1_pos, hsv1⟩ := Γ.slow_variation_terminalScale hD (A := 1) le_rfl
  have hCsv1_ge1 : 1 ≤ C_sv1 := by
    have h0 := Γ.pos_mem_carrier_of_paramDomain (hsub ⟨le_rfl, hab.le⟩)
    have hb := (hsv1 (R := 1) le_rfl (Γ.pos a₀) h0 (Γ.pos a₀) h0
      (by simp [ConvexPlanarCurve.intrinsicDist_def, (Γ.terminalScale_pos 1 h0).le])).1.2
    exact le_of_mul_le_mul_right (by simpa using hb) (Γ.terminalScale_pos 1 h0)
  set r_chart := min (L₀ / 4) (Γ.structuralRadius / (2 * C_sv1))
  have hr_chart_pos : 0 < r_chart :=
    lt_min (by positivity) (div_pos hsr_pos (mul_pos (by norm_num) hCsv1_pos))
  have hr_chart_le_sr : r_chart ≤ Γ.structuralRadius :=
    (min_le_right _ _).trans (div_le_self hsr_pos.le (by linarith))
  obtain ⟨m_chart, hm_chart_pos, hm_chart⟩ := Γ.exists_pos_le_terminalProd hr_chart_pos
    (hr_chart_le_sr.trans (by linarith))
  set R_chart := max Γ.terminalThreshold (2 / m_chart)
  have hR_chart_geT : Γ.terminalThreshold ≤ R_chart := le_max_left _ _
  have hR_chart_ge1 : 1 ≤ R_chart := Γ.one_le_terminalThreshold.trans hR_chart_geT
  have hR_chart_pos : 0 < R_chart := by linarith
  have hscale_le_r_chart : ∀ {R : ℝ}, R_chart < R → ∀ ξ ∈ Γ.carrier,
      Γ.terminalScale R ξ ≤ r_chart := by
    intro R hR ξ hξ
    have hR_geT : Γ.terminalThreshold ≤ R := hR_chart_geT.trans hR.le
    have hRpos : 0 < R := by linarith
    have hlt_m : R⁻¹ < m_chart := by
      have h1 : 2 / m_chart < R := lt_of_le_of_lt (le_max_right _ _) hR
      have h2 : m_chart⁻¹ < R := lt_trans (by
        rw [inv_eq_one_div]; exact div_lt_div_of_pos_right one_lt_two hm_chart_pos) h1
      exact (inv_lt_comm₀ hm_chart_pos hRpos).mp h2
    have hprod_lt : Γ.terminalProd ξ (Γ.terminalScale R ξ) < Γ.terminalProd ξ r_chart := by
      rw [Γ.terminalProd_terminalScale_eq hR_geT hξ]
      exact lt_of_lt_of_le hlt_m (hm_chart ξ hξ)
    by_contra hgt
    rw [not_le] at hgt
    have hmono := Γ.strictMonoOn_terminalProd hξ
      ⟨hr_chart_pos.le, hr_chart_le_sr.trans (by linarith)⟩
      ⟨(Γ.terminalScale_pos R hξ).le, (Γ.terminalScale_le_structuralRadius R hξ).trans
        (by linarith)⟩ hgt
    dsimp only at hmono; linarith
  set M_tot := (Γ.turningMeasure Set.univ).toReal
  have hM_tot_pos : 0 < M_tot := by
    have h0 : Γ.pos a₀ ∈ Γ.carrier := Γ.pos_mem_carrier_of_paramDomain (hsub ⟨le_rfl, hab.le⟩)
    exact ENNReal.toReal_pos
      (lt_of_lt_of_le (Γ.turningMeasure_intrinsicBall_pos_of_pos h0 hsr_pos)
        (measure_mono (Set.subset_univ _))).ne' (Γ.turningMeasure_ne_top _)
  -- Termination of `greedyKnotSeq` for `R > R_chart`.
  have hex_stop : ∀ R : ℝ, R_chart < R →
      ∃ k : ℕ, b₀ - greedyKnotSeq Γ a₀ b₀ R k ≤
        Γ.terminalScale R (Γ.pos (greedyKnotSeq Γ a₀ b₀ R k)) := by
    intro R hR
    by_contra hnostop
    push Not at hnostop
    set r_min := (max R Γ.terminalThreshold * M_tot)⁻¹
    have hmax_pos : 0 < max R Γ.terminalThreshold :=
      lt_of_lt_of_le (by linarith : 0 < R) (le_max_left _ _)
    have hr_min_pos : 0 < r_min := inv_pos.mpr (mul_pos hmax_pos hM_tot_pos)
    have hadv : ∀ k : ℕ, a₀ + (k : ℝ) * (r_min / 2) ≤ greedyKnotSeq Γ a₀ b₀ R k := by
      intro k
      induction k with
      | zero => simp [greedyKnotSeq]
      | succ m ih =>
        have hm_mem := greedyKnotSeq_mem_Icc Γ hab hsub R m
        have hns : ¬ (b₀ - greedyKnotSeq Γ a₀ b₀ R m ≤
            Γ.terminalScale R (Γ.pos (greedyKnotSeq Γ a₀ b₀ R m))) := not_le.mpr (hnostop m)
        have hstep_eq : greedyKnotSeq Γ a₀ b₀ R (m + 1) =
            greedyKnotSeq Γ a₀ b₀ R m +
              (1 / 2 : ℝ) * Γ.terminalScale R (Γ.pos (greedyKnotSeq Γ a₀ b₀ R m)) := by
          dsimp [greedyKnotSeq, greedyKnotStep]; simp only [hns, ↓reduceIte]
        have hlb := Γ.terminalScale_ge_inv_mul R (Γ.pos_mem_carrier_of_paramDomain (hsub hm_mem))
        rw [hstep_eq]; push_cast; linarith
    set K := ⌈2 * (b₀ - a₀) / r_min⌉₊ + 1
    have hK_gt : b₀ < a₀ + (K : ℝ) * (r_min / 2) := by
      have h1 : 2 * (b₀ - a₀) / r_min ≤ (⌈2 * (b₀ - a₀) / r_min⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : 2 * (b₀ - a₀) / r_min < (K : ℝ) := by dsimp [K]; push_cast; linarith
      rw [div_lt_iff₀ hr_min_pos] at h2
      linarith
    have hle_b₀ := (greedyKnotSeq_mem_Icc Γ hab hsub R K).2
    linarith [hadv K]
  -- Define the partition `P R` for all `R : ℝ`.
  let singlePart : OrderedCapPartition a₀ b₀ := {
    n := 1
    n_pos := zero_lt_one
    knot := fun j ↦ if j = 0 then a₀ else b₀
    knot_zero := by simp
    knot_last := by simp
    knot_strictMono := fun j hj ↦ by
      have hj0 : j = 0 := by omega
      subst hj0; simpa using hab
    rep := fun j ↦ ((if j = 0 then a₀ else b₀) + (if j + 1 = 0 then a₀ else b₀)) / 2
    rep_mem := fun j hj ↦ by
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [↓reduceIte, zero_add, one_ne_zero, mem_Icc]
      exact ⟨by linarith, by linarith⟩
  }
  let multiPart : ∀ (R : ℝ) (hR : R_chart < R), OrderedCapPartition a₀ b₀ := fun R hR ↦
    let m := Nat.find (hex_stop R hR)
    let knotFn : ℕ → ℝ := fun j ↦ if j ≤ m then greedyKnotSeq Γ a₀ b₀ R j else b₀
    { n := m + 1
      n_pos := Nat.succ_pos m
      knot := knotFn
      knot_zero := by simp [knotFn, greedyKnotSeq]
      knot_last := by simp [knotFn]
      knot_strictMono := fun j hj ↦ by
        have hm_pos : 1 ≤ m := by
          by_contra hm0
          have hm_eq0 : m = 0 := by omega
          have hspec := Nat.find_spec (hex_stop R hR)
          change b₀ - greedyKnotSeq Γ a₀ b₀ R m ≤
            Γ.terminalScale R (Γ.pos (greedyKnotSeq Γ a₀ b₀ R m)) at hspec
          rw [hm_eq0] at hspec
          dsimp [greedyKnotSeq] at hspec
          have hr_le := hscale_le_r_chart hR (Γ.pos a₀)
            (Γ.pos_mem_carrier_of_paramDomain (hsub ⟨le_rfl, hab.le⟩))
          have hr_lt : r_chart ≤ (b₀ - a₀) / 4 := min_le_left _ _
          linarith
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt_m | rfl
        · have hj_le : j ≤ m := hlt_m.le
          have hj1_le : j + 1 ≤ m := hlt_m
          simp only [knotFn, hj_le, hj1_le, ↓reduceIte]
          have hns := Nat.find_min (hex_stop R hR) hlt_m
          dsimp [greedyKnotSeq, greedyKnotStep]
          simp only [hns, ↓reduceIte]
          have hmem := greedyKnotSeq_mem_Icc Γ hab hsub R j
          have hr_pos := Γ.terminalScale_pos R (Γ.pos_mem_carrier_of_paramDomain (hsub hmem))
          linarith
        · have hnot : ¬ (m + 1 ≤ m) := by omega
          simp only [knotFn, le_rfl, hnot, ↓reduceIte]
          have hprev_lt : m - 1 < m := by omega
          have hns := Nat.find_min (hex_stop R hR) hprev_lt
          have hstep_eq : greedyKnotSeq Γ a₀ b₀ R m =
              greedyKnotSeq Γ a₀ b₀ R (m - 1) +
                (1 / 2 : ℝ) * Γ.terminalScale R (Γ.pos (greedyKnotSeq Γ a₀ b₀ R (m - 1))) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega]
            dsimp [greedyKnotSeq, greedyKnotStep]
            simp only [hns, ↓reduceIte]
          rw [not_le] at hns
          have hmem := greedyKnotSeq_mem_Icc Γ hab hsub R (m - 1)
          have hr_pos := Γ.terminalScale_pos R (Γ.pos_mem_carrier_of_paramDomain (hsub hmem))
          linarith
      rep := fun j ↦ (knotFn j + knotFn (j + 1)) / 2
      rep_mem := fun j hj ↦ by
        have hlt : knotFn j < knotFn (j + 1) := by
          by_cases hjm : j < m
          · have hj_le : j ≤ m := hjm.le
            have hj1_le : j + 1 ≤ m := hjm
            simp only [knotFn, hj_le, hj1_le, ↓reduceIte]
            have hns := Nat.find_min (hex_stop R hR) hjm
            dsimp [greedyKnotSeq, greedyKnotStep]
            simp only [hns, ↓reduceIte]
            have hmem := greedyKnotSeq_mem_Icc Γ hab hsub R j
            linarith [Γ.terminalScale_pos R (Γ.pos_mem_carrier_of_paramDomain (hsub hmem))]
          · have hjeq : j = m := by omega
            subst hjeq
            have hm_pos : 1 ≤ m := by
              by_contra hm0
              have hm_eq0 : m = 0 := by omega
              have hspec := Nat.find_spec (hex_stop R hR)
              change b₀ - greedyKnotSeq Γ a₀ b₀ R m ≤
                Γ.terminalScale R (Γ.pos (greedyKnotSeq Γ a₀ b₀ R m)) at hspec
              rw [hm_eq0] at hspec; dsimp [greedyKnotSeq] at hspec
              have hr_le := hscale_le_r_chart hR (Γ.pos a₀)
                (Γ.pos_mem_carrier_of_paramDomain (hsub ⟨le_rfl, hab.le⟩))
              have hr_lt : r_chart ≤ (b₀ - a₀) / 4 := min_le_left _ _
              linarith
            have hnot : ¬ (m + 1 ≤ m) := by omega
            simp only [knotFn, le_rfl, hnot, ↓reduceIte]
            have hns := Nat.find_min (hex_stop R hR) (show m - 1 < m by omega)
            have hstep_eq : greedyKnotSeq Γ a₀ b₀ R m =
                greedyKnotSeq Γ a₀ b₀ R (m - 1) +
                  (1 / 2 : ℝ) * Γ.terminalScale R (Γ.pos (greedyKnotSeq Γ a₀ b₀ R (m - 1))) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega]
              dsimp [greedyKnotSeq, greedyKnotStep]; simp only [hns, ↓reduceIte]
            rw [not_le] at hns
            have hmem := greedyKnotSeq_mem_Icc Γ hab hsub R (m - 1)
            linarith [Γ.terminalScale_pos R (Γ.pos_mem_carrier_of_paramDomain (hsub hmem))]
        exact ⟨by linarith, by linarith⟩ }
  obtain ⟨P, hP_multi, hP_single⟩ : ∃ P : ℝ → OrderedCapPartition a₀ b₀,
      (∀ R (hR : R_chart < R), P R = multiPart R hR) ∧
        (∀ R, ¬ R_chart < R → P R = singlePart) :=
    ⟨fun R ↦ if hR : R_chart < R then multiPart R hR else singlePart,
      fun R hR ↦ by simp [hR], fun R hR ↦ by simp [hR]⟩
  have hrep_eq : ∀ R j, (P R).rep j = ((P R).knot j + (P R).knot (j + 1)) / 2 := by
    intro R j
    by_cases hR : R_chart < R
    · rw [hP_multi R hR]
    · rw [hP_single R hR]
  have hrep_cap : ∀ R j, j < (P R).n → (P R).rep j ∈ (P R).capIcc j := fun R j hj ↦ by
    rw [OrderedCapPartition.capIcc_def]; exact (P R).rep_mem j hj
  have hmulti_len_knot : ∀ {R : ℝ} (hR : R_chart < R), ∀ j < (P R).n,
      (2 * C_sv1)⁻¹ * Γ.terminalScale R (Γ.pos ((P R).knot j)) ≤ (P R).capLen j ∧
        (P R).capLen j ≤ Γ.terminalScale R (Γ.pos ((P R).knot j)) := by
    intro R hR j hj
    have hR1 : 1 ≤ R := hR_chart_ge1.trans hR.le
    rw [hP_multi R hR] at hj ⊢
    set m := Nat.find (hex_stop R hR)
    change j < m + 1 at hj
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hm_eq0 : m = 0 := by omega
      have hspec := Nat.find_spec (hex_stop R hR)
      change b₀ - greedyKnotSeq Γ a₀ b₀ R m ≤
        Γ.terminalScale R (Γ.pos (greedyKnotSeq Γ a₀ b₀ R m)) at hspec
      rw [hm_eq0] at hspec; dsimp [greedyKnotSeq] at hspec
      have hr_le := hscale_le_r_chart hR (Γ.pos a₀)
        (Γ.pos_mem_carrier_of_paramDomain (hsub ⟨le_rfl, hab.le⟩))
      have hr_lt : r_chart ≤ (b₀ - a₀) / 4 := min_le_left _ _
      linarith
    rw [OrderedCapPartition.capLen_def]
    change (2 * C_sv1)⁻¹ * Γ.terminalScale R
          (Γ.pos (if j ≤ m then greedyKnotSeq Γ a₀ b₀ R j else b₀)) ≤
        (if j + 1 ≤ m then greedyKnotSeq Γ a₀ b₀ R (j + 1) else b₀) -
          (if j ≤ m then greedyKnotSeq Γ a₀ b₀ R j else b₀) ∧
      (if j + 1 ≤ m then greedyKnotSeq Γ a₀ b₀ R (j + 1) else b₀) -
          (if j ≤ m then greedyKnotSeq Γ a₀ b₀ R j else b₀) ≤
        Γ.terminalScale R (Γ.pos (if j ≤ m then greedyKnotSeq Γ a₀ b₀ R j else b₀))
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt_m | rfl
    · have hj_le : j ≤ m := hlt_m.le
      have hj1_le : j + 1 ≤ m := hlt_m
      simp only [hj_le, hj1_le, ↓reduceIte]
      have hns := Nat.find_min (hex_stop R hR) hlt_m
      have hstep_eq : greedyKnotSeq Γ a₀ b₀ R (j + 1) - greedyKnotSeq Γ a₀ b₀ R j =
          (1 / 2 : ℝ) * Γ.terminalScale R (Γ.pos (greedyKnotSeq Γ a₀ b₀ R j)) := by
        dsimp [greedyKnotSeq, greedyKnotStep]; simp only [hns, ↓reduceIte]; ring
      rw [hstep_eq]
      have hmem := greedyKnotSeq_mem_Icc Γ hab hsub R j
      have hr_pos := Γ.terminalScale_pos R (Γ.pos_mem_carrier_of_paramDomain (hsub hmem))
      have hinv_le : (2 * C_sv1)⁻¹ ≤ (1 / 2 : ℝ) := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
      exact ⟨mul_le_mul_of_nonneg_right hinv_le hr_pos.le, by linarith⟩
    · have hnot : ¬ (m + 1 ≤ m) := by omega
      simp only [le_rfl, hnot, ↓reduceIte]
      have hspec : b₀ - greedyKnotSeq Γ a₀ b₀ R m ≤
          Γ.terminalScale R (Γ.pos (greedyKnotSeq Γ a₀ b₀ R m)) :=
        Nat.find_spec (hex_stop R hR)
      refine ⟨?_, hspec⟩
      have hns := Nat.find_min (hex_stop R hR) (show m - 1 < m by omega)
      have hstep_eq : greedyKnotSeq Γ a₀ b₀ R m =
          greedyKnotSeq Γ a₀ b₀ R (m - 1) +
            (1 / 2 : ℝ) * Γ.terminalScale R (Γ.pos (greedyKnotSeq Γ a₀ b₀ R (m - 1))) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        dsimp [greedyKnotSeq, greedyKnotStep]; simp only [hns, ↓reduceIte]
      rw [not_le] at hns
      have hmem_prev := greedyKnotSeq_mem_Icc Γ hab hsub R (m - 1)
      have hmem_m := greedyKnotSeq_mem_Icc Γ hab hsub R m
      have hdist : Γ.intrinsicDist (Γ.pos (greedyKnotSeq Γ a₀ b₀ R (m - 1)))
          (Γ.pos (greedyKnotSeq Γ a₀ b₀ R m)) ≤
          1 * Γ.terminalScale R (Γ.pos (greedyKnotSeq Γ a₀ b₀ R (m - 1))) := by
        refine (Γ.intrinsicDist_pos_le_abs (hsub hmem_prev) (hsub hmem_m)).trans ?_
        have hr_pos := Γ.terminalScale_pos R (Γ.pos_mem_carrier_of_paramDomain (hsub hmem_prev))
        rw [abs_sub_comm, show greedyKnotSeq Γ a₀ b₀ R m - greedyKnotSeq Γ a₀ b₀ R (m - 1) =
          (1 / 2 : ℝ) * Γ.terminalScale R (Γ.pos (greedyKnotSeq Γ a₀ b₀ R (m - 1))) by linarith,
          abs_of_pos (by positivity)]
        linarith
      have hsv_m := (hsv1 hR1 _ (Γ.pos_mem_carrier_of_paramDomain (hsub hmem_prev))
        _ (Γ.pos_mem_carrier_of_paramDomain (hsub hmem_m)) hdist).1.2
      have h1 : (2 * C_sv1)⁻¹ * Γ.terminalScale R (Γ.pos (greedyKnotSeq Γ a₀ b₀ R m)) ≤
          (1 / 2 : ℝ) * Γ.terminalScale R (Γ.pos (greedyKnotSeq Γ a₀ b₀ R (m - 1))) := by
        have := mul_le_mul_of_nonneg_left hsv_m (inv_nonneg.mpr (show 0 ≤ 2 * C_sv1 by positivity))
        have hc : (2 * C_sv1)⁻¹ * (C_sv1 *
            Γ.terminalScale R (Γ.pos (greedyKnotSeq Γ a₀ b₀ R (m - 1)))) =
            (1 / 2 : ℝ) * Γ.terminalScale R (Γ.pos (greedyKnotSeq Γ a₀ b₀ R (m - 1))) := by
          field_simp [hCsv1_pos.ne']
        rwa [hc] at this
      linarith
  set lam_lo := (4 * C_sv1 ^ 2)⁻¹
  set lam_hi := C_sv1 / 2
  have hlam_lo_pos : 0 < lam_lo := by positivity
  have hlam_hi_pos : 0 < lam_hi := by positivity
  obtain ⟨C_blo, hC_blo_pos, hblo_all⟩ :=
    ConvexPlanarCurve.doubling_local_comparison_balls
      ((Γ.isLocallyDoubling_iff D).mp hD).1 (A := 0) hlam_lo_pos
  have hblo := hblo_all Γ hD
  obtain ⟨C_bhi, hC_bhi_pos, hbhi_all⟩ :=
    ConvexPlanarCurve.doubling_local_comparison_balls
      ((Γ.isLocallyDoubling_iff D).mp hD).1 (A := 0) hlam_hi_pos
  have hbhi := hbhi_all Γ hD
  set α_full := Metric.diam (Γ.normal '' Set.Icc a₀ b₀)
  have hα_full_pos : 0 < α_full := by
    have hang_pos : 0 < Γ.angle b₀ - Γ.angle a₀ :=
      sub_pos.mpr (Γ.strictMonoOn_angle (hsub ⟨le_rfl, hab.le⟩) (hsub ⟨hab.le, le_rfl⟩) hab)
    exact lt_of_lt_of_le (mul_pos (div_pos (by norm_num) Real.pi_pos) hang_pos)
      (Γ.normal_diam_bounds hsub hab.le (by linarith [Real.pi_pos])).1
  have hmulti_cap : ∀ {R : ℝ} (hR : R_chart < R), ∀ j < (P R).n,
      let r_rep := Γ.terminalScale R (Γ.pos ((P R).rep j))
      let ρ_rep := (P R).rho Γ R j
      ((2 * C_sv1 ^ 2)⁻¹ * r_rep ≤ (P R).capLen j ∧ (P R).capLen j ≤ C_sv1 * r_rep) ∧
      ((2 / (Real.pi * C_blo)) * ρ_rep ≤ (P R).alpha Γ j ∧ (P R).alpha Γ j ≤ C_bhi * ρ_rep) ∧
      (∀ t ∈ (P R).capIcc j,
        ((2 * C_sv1 ^ 2)⁻¹ * Γ.terminalScale R (Γ.pos t) ≤ (P R).capLen j ∧
          (P R).capLen j ≤ C_sv1 * Γ.terminalScale R (Γ.pos t)) ∧
        ((2 / (Real.pi * C_blo * C_sv1 ^ 2)) * Γ.terminalCutoff R (Γ.pos t) ≤ (P R).alpha Γ j ∧
          (P R).alpha Γ j ≤ C_bhi * C_sv1 ^ 2 * Γ.terminalCutoff R (Γ.pos t))) := by
    intro R hR j hj
    dsimp only
    have hR_geT : Γ.terminalThreshold ≤ R := hR_chart_geT.trans hR.le
    have hR1 : 1 ≤ R := hR_chart_ge1.trans hR.le
    have hlen_k := hmulti_len_knot hR j hj
    have hcap_sub : (P R).capIcc j ⊆ Set.Icc a₀ b₀ := (P R).capIcc_subset_Icc hj
    have hIcc_sub : Set.Icc ((P R).knot j) ((P R).knot (j + 1)) ⊆ Set.Icc a₀ b₀ := by
      rwa [← OrderedCapPartition.capIcc_def]
    have hk_dom : (P R).knot j ∈ Γ.paramDomain :=
      hsub (hIcc_sub ⟨le_rfl, ((P R).knot_strictMono j hj).le⟩)
    have hrep_mem : (P R).rep j ∈ (P R).capIcc j := hrep_cap R j hj
    have hrep_dom : (P R).rep j ∈ Γ.paramDomain := hsub (hcap_sub hrep_mem)
    have hk_car : Γ.pos ((P R).knot j) ∈ Γ.carrier := Γ.pos_mem_carrier_of_paramDomain hk_dom
    have hrep_car : Γ.pos ((P R).rep j) ∈ Γ.carrier := Γ.pos_mem_carrier_of_paramDomain hrep_dom
    have hscale_on_cap : ∀ t ∈ (P R).capIcc j,
        (C_sv1⁻¹ * Γ.terminalScale R (Γ.pos ((P R).knot j)) ≤ Γ.terminalScale R (Γ.pos t) ∧
          Γ.terminalScale R (Γ.pos t) ≤ C_sv1 * Γ.terminalScale R (Γ.pos ((P R).knot j))) ∧
        (C_sv1⁻¹ * Γ.terminalCutoff R (Γ.pos ((P R).knot j)) ≤ Γ.terminalCutoff R (Γ.pos t) ∧
          Γ.terminalCutoff R (Γ.pos t) ≤ C_sv1 * Γ.terminalCutoff R (Γ.pos ((P R).knot j))) := by
      intro t ht
      have ht_dom : t ∈ Γ.paramDomain := hsub (hcap_sub ht)
      have hdist : Γ.intrinsicDist (Γ.pos ((P R).knot j)) (Γ.pos t) ≤
          1 * Γ.terminalScale R (Γ.pos ((P R).knot j)) := by
        refine (Γ.intrinsicDist_pos_le_abs hk_dom ht_dom).trans ?_
        rw [OrderedCapPartition.capIcc_def] at ht
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1), one_mul]
        have : t - (P R).knot j ≤ (P R).capLen j := by
          rw [OrderedCapPartition.capLen_def]; linarith [ht.2]
        exact this.trans hlen_k.2
      exact hsv1 hR1 _ hk_car _ (Γ.pos_mem_carrier_of_paramDomain ht_dom) hdist
    have hrep_sv := hscale_on_cap ((P R).rep j) hrep_mem
    have hlen_rep : (2 * C_sv1 ^ 2)⁻¹ * Γ.terminalScale R (Γ.pos ((P R).rep j)) ≤ (P R).capLen j ∧
        (P R).capLen j ≤ C_sv1 * Γ.terminalScale R (Γ.pos ((P R).rep j)) := by
      constructor
      · have h1 := mul_le_mul_of_nonneg_left hrep_sv.1.2
          (inv_nonneg.mpr (show 0 ≤ 2 * C_sv1 ^ 2 by positivity))
        have hc : (2 * C_sv1 ^ 2)⁻¹ * (C_sv1 * Γ.terminalScale R (Γ.pos ((P R).knot j))) =
            (2 * C_sv1)⁻¹ * Γ.terminalScale R (Γ.pos ((P R).knot j)) := by
          field_simp [hCsv1_pos.ne']
        exact (hc ▸ h1).trans hlen_k.1
      · have h1 := mul_le_mul_of_nonneg_left hrep_sv.1.1 hCsv1_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hCsv1_pos.ne', one_mul] at h1
        exact hlen_k.2.trans h1
    set r_rep := Γ.terminalScale R (Γ.pos ((P R).rep j))
    have hr_rep_pos : 0 < r_rep := Γ.terminalScale_pos R hrep_car
    have hr_rep_le_rc : r_rep ≤ r_chart := hscale_le_r_chart hR _ hrep_car
    have h2C_r_rep : 2 * C_sv1 * r_rep ≤ Γ.structuralRadius := by
      have h1 : r_rep ≤ Γ.structuralRadius / (2 * C_sv1) :=
        hr_rep_le_rc.trans (min_le_right _ _)
      exact (le_div_iff₀' (by positivity)).mp h1
    have hmid_eq : (P R).rep j = ((P R).knot j + (P R).knot (j + 1)) / 2 := hrep_eq R j
    have hlen_le8 : (P R).capLen j ≤ 8 * Γ.structuralRadius := by
      have h1 := hscale_le_r_chart hR _ hk_car
      linarith [hlen_k.2, hr_chart_le_sr]
    have hturn_mid := (Γ.turningMeasure_ball_midpoint_paramDomain (hIcc_sub.trans hsub)
      ((P R).knot_strictMono j hj).le
      (by rw [← OrderedCapPartition.capLen_def]; exact hlen_le8)).2
    rw [← hmid_eq, ← OrderedCapPartition.capLen_def] at hturn_mid
    have hρ_eq_turn : (P R).rho Γ R j =
        (Γ.turningMeasure (Γ.intrinsicBall (Γ.pos ((P R).rep j)) r_rep)).toReal := by
      rw [OrderedCapPartition.rho_def]
      exact Γ.terminalCutoff_eq_turning_of_ge_threshold hR_geT hrep_car
    have hdist_self : Γ.intrinsicDist (Γ.pos ((P R).rep j)) (Γ.pos ((P R).rep j)) ≤ 0 * r_rep := by
      simp [ConvexPlanarCurve.intrinsicDist_def]
    have hlam_lo_le1 : lam_lo ≤ 1 := by
      dsimp [lam_lo]; exact inv_le_one_of_one_le₀ (by nlinarith)
    have hlam_hi_le : lam_hi ≤ C_sv1 := by dsimp [lam_hi]; linarith
    have hrange_lo : 2 * max (max ((0 : ℝ) + 1) (0 + lam_lo)) (max lam_lo 1) * r_rep ≤
        4 * Γ.structuralRadius := by
      have hmax : max (max ((0 : ℝ) + 1) (0 + lam_lo)) (max lam_lo 1) ≤ C_sv1 := by
        simp only [zero_add]
        exact max_le (max_le hCsv1_ge1 (hlam_lo_le1.trans hCsv1_ge1))
          (max_le (hlam_lo_le1.trans hCsv1_ge1) hCsv1_ge1)
      calc 2 * max (max ((0 : ℝ) + 1) (0 + lam_lo)) (max lam_lo 1) * r_rep
          ≤ 2 * C_sv1 * r_rep := by gcongr
        _ ≤ 4 * Γ.structuralRadius := by linarith
    have hrange_hi : 2 * max (max ((0 : ℝ) + 1) (0 + lam_hi)) (max lam_hi 1) * r_rep ≤
        4 * Γ.structuralRadius := by
      have hmax : max (max ((0 : ℝ) + 1) (0 + lam_hi)) (max lam_hi 1) ≤ C_sv1 := by
        simp only [zero_add]
        exact max_le (max_le hCsv1_ge1 hlam_hi_le) (max_le hlam_hi_le hCsv1_ge1)
      calc 2 * max (max ((0 : ℝ) + 1) (0 + lam_hi)) (max lam_hi 1) * r_rep
          ≤ 2 * C_sv1 * r_rep := by gcongr
        _ ≤ 4 * Γ.structuralRadius := by linarith
    have hturn_lo : C_blo⁻¹ * (P R).rho Γ R j ≤
        Γ.angle ((P R).knot (j + 1)) - Γ.angle ((P R).knot j) := by
      have h1 := (hblo _ hrep_car _ hrep_car r_rep hr_rep_pos hdist_self hrange_lo).1
      have hsub_b : Γ.intrinsicBall (Γ.pos ((P R).rep j)) (lam_lo * r_rep) ⊆
          Γ.intrinsicBall (Γ.pos ((P R).rep j)) ((P R).capLen j / 2) := by
        apply Γ.intrinsicBall_mono
        have := hlen_rep.1
        dsimp [lam_lo]
        have heq : (4 * C_sv1 ^ 2)⁻¹ * r_rep = ((2 * C_sv1 ^ 2)⁻¹ * r_rep) / 2 := by ring
        linarith
      have h2 := h1.trans (measure_mono hsub_b)
      have hreal := ENNReal.toReal_mono (Γ.turningMeasure_ne_top _) h2
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hC_blo_pos.le),
        ← hρ_eq_turn, hturn_mid] at hreal
      exact hreal
    have hturn_hi : Γ.angle ((P R).knot (j + 1)) - Γ.angle ((P R).knot j) ≤
        C_bhi * (P R).rho Γ R j := by
      have h1 := (hbhi _ hrep_car _ hrep_car r_rep hr_rep_pos hdist_self hrange_hi).2
      have hsub_b : Γ.intrinsicBall (Γ.pos ((P R).rep j)) ((P R).capLen j / 2) ⊆
          Γ.intrinsicBall (Γ.pos ((P R).rep j)) (lam_hi * r_rep) := by
        apply Γ.intrinsicBall_mono
        have := hlen_rep.2
        dsimp [lam_hi]; linarith
      have h2 := (measure_mono hsub_b).trans h1
      have hreal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Γ.turningMeasure_ne_top _)) h2
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_bhi_pos.le,
        ← hρ_eq_turn, hturn_mid] at hreal
      exact hreal
    have hang_j_le : Γ.angle ((P R).knot (j + 1)) - Γ.angle ((P R).knot j) ≤ Real.pi := by
      have hmono := Γ.strictMonoOn_angle.monotoneOn
      have h1 := hmono (hsub ⟨le_rfl, hab.le⟩) (hsub (hIcc_sub ⟨le_rfl,
        ((P R).knot_strictMono j hj).le⟩)) (hIcc_sub ⟨le_rfl, ((P R).knot_strictMono j hj).le⟩).1
      have h2 := hmono (hsub (hIcc_sub ⟨((P R).knot_strictMono j hj).le, le_rfl⟩))
        (hsub ⟨hab.le, le_rfl⟩) (hIcc_sub ⟨((P R).knot_strictMono j hj).le, le_rfl⟩).2
      linarith [hang, Real.pi_pos]
    have hdiam := Γ.normal_diam_bounds (hIcc_sub.trans hsub) ((P R).knot_strictMono j hj).le
      hang_j_le
    rw [← OrderedCapPartition.capIcc_def, ← OrderedCapPartition.alpha_def] at hdiam
    have halpha_rep : (2 / (Real.pi * C_blo)) * (P R).rho Γ R j ≤ (P R).alpha Γ j ∧
        (P R).alpha Γ j ≤ C_bhi * (P R).rho Γ R j := by
      refine ⟨?_, hdiam.2.trans hturn_hi⟩
      calc (2 / (Real.pi * C_blo)) * (P R).rho Γ R j
          = (2 / Real.pi) * (C_blo⁻¹ * (P R).rho Γ R j) := by field_simp
        _ ≤ (2 / Real.pi) * (Γ.angle ((P R).knot (j + 1)) - Γ.angle ((P R).knot j)) :=
            mul_le_mul_of_nonneg_left hturn_lo (by positivity)
        _ ≤ (P R).alpha Γ j := hdiam.1
    refine ⟨hlen_rep, halpha_rep, fun t ht ↦ ?_⟩
    have hst := hscale_on_cap t ht
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have hm := mul_le_mul_of_nonneg_left hst.1.2
        (inv_nonneg.mpr (show 0 ≤ 2 * C_sv1 ^ 2 by positivity))
      have hc : (2 * C_sv1 ^ 2)⁻¹ * (C_sv1 * Γ.terminalScale R (Γ.pos ((P R).knot j))) =
          (2 * C_sv1)⁻¹ * Γ.terminalScale R (Γ.pos ((P R).knot j)) := by
        field_simp [hCsv1_pos.ne']
      exact (hc ▸ hm).trans hlen_k.1
    · have hm := mul_le_mul_of_nonneg_left hst.1.1 hCsv1_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hCsv1_pos.ne', one_mul] at hm
      exact hlen_k.2.trans hm
    · have hρ_rel : Γ.terminalCutoff R (Γ.pos t) ≤ C_sv1 ^ 2 * (P R).rho Γ R j := by
        rw [OrderedCapPartition.rho_def]
        have h1 := mul_le_mul_of_nonneg_left hrep_sv.2.1 hCsv1_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hCsv1_pos.ne', one_mul] at h1
        calc Γ.terminalCutoff R (Γ.pos t)
            ≤ C_sv1 * Γ.terminalCutoff R (Γ.pos ((P R).knot j)) := hst.2.2
          _ ≤ C_sv1 * (C_sv1 * Γ.terminalCutoff R (Γ.pos ((P R).rep j))) :=
              mul_le_mul_of_nonneg_left h1 hCsv1_pos.le
          _ = C_sv1 ^ 2 * Γ.terminalCutoff R (Γ.pos ((P R).rep j)) := by ring
      calc (2 / (Real.pi * C_blo * C_sv1 ^ 2)) * Γ.terminalCutoff R (Γ.pos t)
          ≤ (2 / (Real.pi * C_blo * C_sv1 ^ 2)) * (C_sv1 ^ 2 * (P R).rho Γ R j) :=
            mul_le_mul_of_nonneg_left hρ_rel (by positivity)
        _ = (2 / (Real.pi * C_blo)) * (P R).rho Γ R j := by field_simp [hCsv1_pos.ne']
        _ ≤ (P R).alpha Γ j := halpha_rep.1
    · have hρ_rel : (P R).rho Γ R j ≤ C_sv1 ^ 2 * Γ.terminalCutoff R (Γ.pos t) := by
        rw [OrderedCapPartition.rho_def]
        have h1 := mul_le_mul_of_nonneg_left hst.2.1 hCsv1_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hCsv1_pos.ne', one_mul] at h1
        calc Γ.terminalCutoff R (Γ.pos ((P R).rep j))
            ≤ C_sv1 * Γ.terminalCutoff R (Γ.pos ((P R).knot j)) := hrep_sv.2.2
          _ ≤ C_sv1 * (C_sv1 * Γ.terminalCutoff R (Γ.pos t)) :=
              mul_le_mul_of_nonneg_left h1 hCsv1_pos.le
          _ = C_sv1 ^ 2 * Γ.terminalCutoff R (Γ.pos t) := by ring
      calc (P R).alpha Γ j ≤ C_bhi * (P R).rho Γ R j := halpha_rep.2
        _ ≤ C_bhi * (C_sv1 ^ 2 * Γ.terminalCutoff R (Γ.pos t)) :=
            mul_le_mul_of_nonneg_left hρ_rel hC_bhi_pos.le
        _ = C_bhi * C_sv1 ^ 2 * Γ.terminalCutoff R (Γ.pos t) := by ring
  obtain ⟨c_cap, hc_cap_def⟩ : ∃ x : ℝ, x =
      min 1 (min ((2 * C_sv1 ^ 2)⁻¹) (min (2 / (Real.pi * C_blo * C_sv1 ^ 2))
        (min (L₀ / Γ.structuralRadius) (α_full / (R_chart * M_tot))))) := ⟨_, rfl⟩
  obtain ⟨C_cap, hC_cap_def⟩ : ∃ x : ℝ, x =
      max 1 (max (C_sv1 ^ 2) (max (C_bhi * C_sv1 ^ 2)
        (max (L₀ * R_chart * M_tot) (α_full * R_chart * Γ.structuralRadius)))) := ⟨_, rfl⟩
  have hc_cap_pos : 0 < c_cap := hc_cap_def ▸
    lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  have hC_cap_ge1 : 1 ≤ C_cap := hC_cap_def ▸ le_max_left _ _
  have hC_cap_pos : 0 < C_cap := lt_of_lt_of_le zero_lt_one hC_cap_ge1
  have hcap_all : ∀ {R : ℝ}, 1 ≤ R → ∀ j < (P R).n,
      (c_cap * Γ.terminalScale R (Γ.pos ((P R).rep j)) ≤ (P R).capLen j ∧
        (P R).capLen j ≤ C_cap * Γ.terminalScale R (Γ.pos ((P R).rep j))) ∧
      (c_cap * (P R).rho Γ R j ≤ (P R).alpha Γ j ∧
        (P R).alpha Γ j ≤ C_cap * (P R).rho Γ R j) ∧
      (∀ t ∈ (P R).capIcc j,
        (c_cap * Γ.terminalScale R (Γ.pos t) ≤ (P R).capLen j ∧
          (P R).capLen j ≤ C_cap * Γ.terminalScale R (Γ.pos t)) ∧
        (c_cap * Γ.terminalCutoff R (Γ.pos t) ≤ (P R).alpha Γ j ∧
          (P R).alpha Γ j ≤ C_cap * Γ.terminalCutoff R (Γ.pos t))) := by
    intro R hR1 j hj
    have hc_le1 : c_cap ≤ (2 * C_sv1 ^ 2)⁻¹ :=
      hc_cap_def ▸ (min_le_right _ _).trans (min_le_left _ _)
    have hc_le2 : c_cap ≤ 2 / (Real.pi * C_blo * C_sv1 ^ 2) :=
      hc_cap_def ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hc_le3 : c_cap ≤ L₀ / Γ.structuralRadius := hc_cap_def ▸
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))
    have hc_le4 : c_cap ≤ α_full / (R_chart * M_tot) := hc_cap_def ▸
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))
    have hC_ge1' : C_sv1 ^ 2 ≤ C_cap :=
      hC_cap_def ▸ (le_max_left _ _).trans (le_max_right _ _)
    have hC_ge2 : C_bhi * C_sv1 ^ 2 ≤ C_cap :=
      hC_cap_def ▸ (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hC_ge3 : L₀ * R_chart * M_tot ≤ C_cap := hC_cap_def ▸
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))
    have hC_ge4 : α_full * R_chart * Γ.structuralRadius ≤ C_cap := hC_cap_def ▸
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))
    by_cases hR : R_chart < R
    · obtain ⟨h1, h2, h3⟩ := hmulti_cap hR j hj
      have hrep_mem : (P R).rep j ∈ (P R).capIcc j := hrep_cap R j hj
      have hpt : ∀ t ∈ (P R).capIcc j,
          (c_cap * Γ.terminalScale R (Γ.pos t) ≤ (P R).capLen j ∧
            (P R).capLen j ≤ C_cap * Γ.terminalScale R (Γ.pos t)) ∧
          (c_cap * Γ.terminalCutoff R (Γ.pos t) ≤ (P R).alpha Γ j ∧
            (P R).alpha Γ j ≤ C_cap * Γ.terminalCutoff R (Γ.pos t)) := by
        intro t ht
        have ht_car := Γ.pos_mem_carrier_of_paramDomain (hsub ((P R).capIcc_subset_Icc hj ht))
        have hr_nn := (Γ.terminalScale_pos R ht_car).le
        have hρ_nn := (Γ.terminalCutoff_pos (R := R) (by linarith) ht_car).le
        have h3t := h3 t ht
        have hCsv_le : C_sv1 ≤ C_cap := (by nlinarith : C_sv1 ≤ C_sv1 ^ 2).trans hC_ge1'
        exact ⟨⟨(mul_le_mul_of_nonneg_right hc_le1 hr_nn).trans h3t.1.1,
          h3t.1.2.trans (mul_le_mul_of_nonneg_right hCsv_le hr_nn)⟩,
          ⟨(mul_le_mul_of_nonneg_right hc_le2 hρ_nn).trans h3t.2.1,
            h3t.2.2.trans (mul_le_mul_of_nonneg_right hC_ge2 hρ_nn)⟩⟩
      have hpt_rep := hpt ((P R).rep j) hrep_mem
      rw [← OrderedCapPartition.rho_def] at hpt_rep
      exact ⟨hpt_rep.1, hpt_rep.2, hpt⟩
    · have hR_le : R ≤ R_chart := not_lt.mp hR
      have hRpos : 0 < R := by linarith
      have hj0 : j = 0 := by
        rw [hP_single R hR] at hj; dsimp [singlePart] at hj; omega
      subst hj0
      have hlen_eq : (P R).capLen 0 = L₀ := by
        rw [OrderedCapPartition.capLen_def, hP_single R hR]; simp [singlePart, L₀]
      have halpha_eq : (P R).alpha Γ 0 = α_full := by
        rw [OrderedCapPartition.alpha_def, OrderedCapPartition.capIcc_def, hP_single R hR]
        simp [singlePart, α_full]
      have hsmall_pt : ∀ t ∈ Set.Icc a₀ b₀,
          (c_cap * Γ.terminalScale R (Γ.pos t) ≤ L₀ ∧
            L₀ ≤ C_cap * Γ.terminalScale R (Γ.pos t)) ∧
          (c_cap * Γ.terminalCutoff R (Γ.pos t) ≤ α_full ∧
            α_full ≤ C_cap * Γ.terminalCutoff R (Γ.pos t)) := by
        intro t ht
        have ht_car := Γ.pos_mem_carrier_of_paramDomain (hsub ht)
        have hr_ub := Γ.terminalScale_le_structuralRadius R ht_car
        have hr_lb : (R_chart * M_tot)⁻¹ ≤ Γ.terminalScale R (Γ.pos t) := by
          have hmax_le : max R Γ.terminalThreshold ≤ R_chart := max_le hR_le hR_chart_geT
          exact (inv_anti₀ (mul_pos (lt_of_lt_of_le hRpos (le_max_left _ _)) hM_tot_pos)
            (mul_le_mul_of_nonneg_right hmax_le hM_tot_pos.le)).trans
              (Γ.terminalScale_ge_inv_mul R ht_car)
        have hρ_lb : (R_chart * Γ.structuralRadius)⁻¹ ≤ Γ.terminalCutoff R (Γ.pos t) := by
          rw [ConvexPlanarCurve.terminalCutoff_def, mul_inv, ← div_eq_mul_inv]
          exact div_le_div₀ (inv_nonneg.mpr hRpos.le) (inv_anti₀ hRpos hR_le)
            (Γ.terminalScale_pos R ht_car) hr_ub
        have hρ_ub : Γ.terminalCutoff R (Γ.pos t) ≤ R_chart * M_tot := by
          rw [ConvexPlanarCurve.terminalCutoff_def]
          have hinv1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
          calc R⁻¹ / Γ.terminalScale R (Γ.pos t)
              ≤ 1 / (R_chart * M_tot)⁻¹ :=
                div_le_div₀ zero_le_one hinv1 (by positivity) hr_lb
            _ = R_chart * M_tot := by rw [one_div, inv_inv]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · calc c_cap * Γ.terminalScale R (Γ.pos t)
              ≤ (L₀ / Γ.structuralRadius) * Γ.structuralRadius :=
                mul_le_mul hc_le3 hr_ub (Γ.terminalScale_pos R ht_car).le (by positivity)
            _ = L₀ := div_mul_cancel₀ _ hsr_pos.ne'
        · calc L₀ = (L₀ * R_chart * M_tot) * (R_chart * M_tot)⁻¹ := by
                field_simp [hR_chart_pos.ne', hM_tot_pos.ne']
            _ ≤ C_cap * Γ.terminalScale R (Γ.pos t) :=
                mul_le_mul hC_ge3 hr_lb (by positivity) hC_cap_pos.le
        · calc c_cap * Γ.terminalCutoff R (Γ.pos t)
              ≤ (α_full / (R_chart * M_tot)) * (R_chart * M_tot) :=
                mul_le_mul hc_le4 hρ_ub
                  (Γ.terminalCutoff_pos (R := R) hRpos ht_car).le (by positivity)
            _ = α_full := div_mul_cancel₀ _ (by positivity)
        · calc α_full = (α_full * R_chart * Γ.structuralRadius) *
                  (R_chart * Γ.structuralRadius)⁻¹ := by
                field_simp [hR_chart_pos.ne', hsr_pos.ne']
            _ ≤ C_cap * Γ.terminalCutoff R (Γ.pos t) :=
                mul_le_mul hC_ge4 hρ_lb (by positivity) hC_cap_pos.le
      have hj_lt : 0 < (P R).n := (P R).n_pos
      have hrep_Icc : (P R).rep 0 ∈ Set.Icc a₀ b₀ :=
        (P R).capIcc_subset_Icc hj_lt (hrep_cap R 0 hj_lt)
      have hb_rep := hsmall_pt ((P R).rep 0) hrep_Icc
      rw [← hlen_eq, ← halpha_eq, ← OrderedCapPartition.rho_def] at hb_rep
      refine ⟨hb_rep.1, hb_rep.2, fun t ht ↦ ?_⟩
      rw [hlen_eq, halpha_eq]
      exact hsmall_pt t ((P R).capIcc_subset_Icc hj_lt ht)
  have hc_cap_le1 : c_cap ≤ 1 := hc_cap_def ▸ min_le_left _ _
  obtain ⟨adm, hadm_nb⟩ :=
    Γ.admissible_of_pointwise_terminal hD hab hsub hang P hc_cap_pos hc_cap_le1 hC_cap_ge1 hcap_all
  refine ⟨P, adm, c_cap, C_cap, hadm_nb, hc_cap_pos, hC_cap_pos, hrep_eq, fun {R} hR j hj ↦ ?_⟩
  have hb := hcap_all hR j hj
  have hRpos : 0 < R := by linarith
  have hrep_car := Γ.pos_mem_carrier_of_paramDomain
    (hsub ((P R).capIcc_subset_Icc hj (hrep_cap R j hj)))
  have hr_pos := Γ.terminalScale_pos R hrep_car
  have hρ_inv_eq : ((P R).rho Γ R j)⁻¹ = R * Γ.terminalScale R (Γ.pos ((P R).rep j)) := by
    rw [OrderedCapPartition.rho_def, ConvexPlanarCurve.terminalCutoff_def, inv_div,
      div_eq_mul_inv, inv_inv, mul_comm]
  refine ⟨hb.2.1, ?_, hb.2.2⟩
  rw [hρ_inv_eq]
  exact ⟨by calc c_cap * (R * Γ.terminalScale R (Γ.pos ((P R).rep j)))
        = R * (c_cap * Γ.terminalScale R (Γ.pos ((P R).rep j))) := by ring
      _ ≤ R * (P R).capLen j := mul_le_mul_of_nonneg_left hb.1.1 hRpos.le,
    by calc R * (P R).capLen j
        ≤ R * (C_cap * Γ.terminalScale R (Γ.pos ((P R).rep j))) :=
          mul_le_mul_of_nonneg_left hb.1.2 hRpos.le
      _ = C_cap * (R * Γ.terminalScale R (Γ.pos ((P R).rep j))) := by ring⟩

end ConvexPlanarCurve

end Papers.arxiv_2609_20643
