module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alvaro H. Salas, "Painlevé Integrability, Hamiltonian Structure and Exact Elliptic Reductions of a
Generalized Nonlinear Wave Equation", arXiv:2609.12006 (v1), https://arxiv.org/abs/2609.12006v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_12006/README.md. -/

public import Papers.arxiv_2609_12006.WeierstrassMap

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification

/-!
# Converse Holomorphic Weierstrass Elliptic Representation

Global converse Weierstrass `℘` representation theorem for nonconstant holomorphic solutions of
quartic traveling-wave equations `(U')^2 = R_4(U)` on open preconnected complex domains `V ⊆ ℂ`
anchored at a simple root `U₀` with nonzero discriminant `Δ(g₂, g₃) ≠ 0`.

## Main declarations

* `Papers.arxiv_2609_12006.exists_complex_weierstrass_rep_of_quartic_ode`: every nonconstant
  holomorphic solution `U` of `(U')^2 = R(U)` (`deg R ≤ 4`, simple root `U₀`, `Δ ≠ 0`) on an open
  preconnected domain `V ⊆ ℂ` admits a period lattice `L` with invariants `(g₂, g₃)` and a phase
  constant `z₀ ∈ ℂ` such that `U(z) = rootWeierstrassMap R U₀ L z₀ z` away from `z₀ + L.lattice`
  and `U(z) = U₀ ↔ z - z₀ ∈ L.lattice`.

## Source correspondence

* `main.tex` (`arXiv:2609.12006v1`):
  * Section 6 (`\label{eq:quartic}`, Theorem 6.1):
    `exists_complex_weierstrass_rep_of_quartic_ode`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Polynomial Set TauCeti
open scoped PeriodPair Topology

namespace Papers.arxiv_2609_12006

/-! ### Converse Complex Holomorphic Weierstrass Representation -/

section ComplexWeierstrassRepresentation

private lemma countable_lattice (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  Set.countable_coe_iff.mp (Equiv.countable_iff L.latticeEquivProd.toEquiv |>.mpr inferInstance)

private lemma not_countable_ball {c : ℂ} {r : ℝ} (hr : 0 < r) :
    ¬ (Metric.ball c r).Countable := by
  intro hcnt
  have hinj : Function.Injective (fun t : ℝ ↦ c + (t : ℂ)) :=
    fun _ _ h ↦ Complex.ofReal_injective (add_left_cancel h)
  have hsub : (fun t : ℝ ↦ c + (t : ℂ)) '' Ioo (-r) r ⊆ Metric.ball c r := by
    rintro _ ⟨t, ht, rfl⟩
    simpa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using abs_lt.mpr ht
  have hIoo := Set.countable_of_injective_of_countable_image hinj.injOn (hcnt.mono hsub)
  rw [Cardinal.Real.Ioo_countable_iff] at hIoo
  linarith

private lemma seg_mem_ball {c p q : ℂ} {r α : ℝ} (hp : p ∈ Metric.ball c r)
    (hq : q ∈ Metric.ball c r) (hα : α ∈ Icc (0 : ℝ) 1) :
    p + (α : ℂ) * (q - p) ∈ Metric.ball c r := by
  have hcomb := (convex_ball c r) hp hq (sub_nonneg.mpr hα.2) hα.1 (sub_add_cancel 1 α)
  convert hcomb using 1
  simp only [Complex.real_smul]
  push_cast
  ring

private lemma isPathConnected_ball_sdiff_of_countable {c : ℂ} {r : ℝ} (hr : 0 < r)
    {S : Set ℂ} (hS : S.Countable) :
    IsPathConnected (Metric.ball c r \ S) := by
  have hne : (Metric.ball c r \ S).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact not_countable_ball hr (hS.mono hempty)
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨x₀, hx₀, fun {y} hy ↦ ?_⟩
  rcases eq_or_ne x₀ y with rfl | hxy
  · exact JoinedIn.refl hx₀
  set m : ℂ := ((1 / 2 : ℝ) : ℂ) * (x₀ + y)
  set v : ℂ := Complex.I * (y - x₀)
  have hv_ne : v ≠ 0 := mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hxy.symm)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hm_ball : m ∈ Metric.ball c r := by
    have hcomb := (convex_ball c r) hx₀.1 hy.1
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert hcomb using 1
    simp only [m, Complex.real_smul]; ring
  rw [Metric.mem_ball, dist_eq_norm] at hm_ball
  set δ : ℝ := (r - ‖m - c‖) / (2 * ‖v‖)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hm_ball) (mul_pos two_pos hv_pos)
  let t₁ : ℂ → ℝ := fun s ↦ (1 / 2 : ℝ) * ((s - x₀) / (y - x₀)).im / ((s - x₀) / (y - x₀)).re
  let t₂ : ℂ → ℝ := fun s ↦ (-1 / 2 : ℝ) * ((s - y) / (y - x₀)).im / ((s - y) / (y - x₀)).re
  have hex : (Ioo (-δ) δ \ (t₁ '' S ∪ t₂ '' S)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have hcnt := ((hS.image t₁).union (hS.image t₂)).mono hempty
    rw [Cardinal.Real.Ioo_countable_iff] at hcnt
    linarith
  obtain ⟨t, ht_mem, ht_not⟩ := hex
  set w : ℂ := m + (t : ℂ) * v
  have hw_ball : w ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hlt : |t| * ‖v‖ < (r - ‖m - c‖) / 2 := by
      calc |t| * ‖v‖ < δ * ‖v‖ := mul_lt_mul_of_pos_right (abs_lt.mpr ht_mem) hv_pos
        _ = (r - ‖m - c‖) / 2 := by simp only [δ]; field_simp [hv_pos.ne']
    calc ‖w - c‖ = ‖(m - c) + (t : ℂ) * v‖ := by congr 1; ring
      _ ≤ ‖m - c‖ + ‖(t : ℂ) * v‖ := norm_add_le _ _
      _ = ‖m - c‖ + |t| * ‖v‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ < ‖m - c‖ + (r - ‖m - c‖) / 2 := by gcongr
      _ < r := by linarith
  have hseg_avoid : ∀ (p : ℂ) (hp : p ∉ S) (s₀ : ℝ) (hs₀ : s₀ ≠ 0)
      (hsub : w - p = ((s₀ : ℂ) + (t : ℂ) * Complex.I) * (y - x₀))
      (ht_fn : ∀ s ∈ S, t ≠ s₀ * ((s - p) / (y - x₀)).im / ((s - p) / (y - x₀)).re),
      ∀ α ∈ Icc (0 : ℝ) 1, p + (α : ℂ) * (w - p) ∉ S := by
    intro p hp s₀ hs₀ hsub ht_fn α hα hs
    rcases eq_or_ne α 0 with rfl | hα0
    · simp only [Complex.ofReal_zero, zero_mul, add_zero] at hs
      exact hp hs
    · have hα_pos : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm hα0)
      have hdiv : (p + (α : ℂ) * (w - p) - p) / (y - x₀) =
          ((α * s₀ : ℝ) : ℂ) + ((α * t : ℝ) : ℂ) * Complex.I := by
        rw [add_sub_cancel_left, hsub, ← mul_assoc,
          mul_div_cancel_right₀ _ (sub_ne_zero.mpr hxy.symm)]
        push_cast; ring
      refine ht_fn _ hs ?_
      simp only [hdiv, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      field_simp [hα_pos.ne', hs₀]
  have hseg1 : ∀ α ∈ Icc (0 : ℝ) 1, x₀ + (α : ℂ) * (w - x₀) ∈ Metric.ball c r \ S :=
    fun α hα ↦ ⟨seg_mem_ball hx₀.1 hw_ball hα,
      hseg_avoid x₀ hx₀.2 (1 / 2) (by norm_num) (by simp [w, m, v]; ring)
        (fun s hs heq ↦ ht_not (Or.inl ⟨s, hs, by simpa [t₁] using heq.symm⟩)) α hα⟩
  have hseg2 : ∀ β ∈ Icc (0 : ℝ) 1, y + (β : ℂ) * (w - y) ∈ Metric.ball c r \ S :=
    fun β hβ ↦ ⟨seg_mem_ball hy.1 hw_ball hβ,
      hseg_avoid y hy.2 (-1 / 2) (by norm_num) (by simp [w, m, v]; ring)
        (fun s hs heq ↦ ht_not (Or.inr ⟨s, hs, by simpa [t₂] using heq.symm⟩)) β hβ⟩
  let segPath : ∀ (p : ℂ) (_ : p ∉ S),
      (∀ α ∈ Icc (0 : ℝ) 1, p + (α : ℂ) * (w - p) ∈ Metric.ball c r \ S) →
      JoinedIn (Metric.ball c r \ S) p w := fun p _ hseg ↦
    ⟨{ toFun := fun s ↦ p + ((s : ℝ) : ℂ) * (w - p)
       continuous_toFun := by fun_prop
       source' := by simp
       target' := by simp }, fun s ↦ hseg s s.2⟩
  exact (segPath x₀ hx₀.2 hseg1).trans (segPath y hy.2 hseg2).symm

private lemma isPreconnected_sdiff_of_countable {V S : Set ℂ}
    (hVo : IsOpen V) (hVc : IsPreconnected V) (hS : S.Countable) :
    IsPreconnected (V \ S) := by
  intro A B hAo hBo hAB hVA hVB
  by_cases hinter : ((V \ S) ∩ (A ∩ B)).Nonempty
  · exact hinter
  have hball_spec : ∀ z ∈ V, ∃ r > 0, Metric.ball z r ⊆ V ∧
      (Metric.ball z r \ S ⊆ A ∨ Metric.ball z r \ S ⊆ B) := by
    intro z hz
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hVo z hz
    refine ⟨r, hr, hrV, ?_⟩
    have hpc : IsPreconnected (Metric.ball z r \ S) :=
      (isPathConnected_ball_sdiff_of_countable hr hS).isConnected.isPreconnected
    by_cases hA_ne : ((Metric.ball z r \ S) ∩ A).Nonempty
    · by_cases hB_ne : ((Metric.ball z r \ S) ∩ B).Nonempty
      · obtain ⟨w, hw_ball, hwA, hwB⟩ := hpc A B hAo hBo
          (fun w hw ↦ hAB ⟨hrV hw.1, hw.2⟩) hA_ne hB_ne
        exact False.elim (hinter ⟨w, ⟨hrV hw_ball.1, hw_ball.2⟩, hwA, hwB⟩)
      · left
        intro w hw
        rcases hAB ⟨hrV hw.1, hw.2⟩ with hwA | hwB
        · exact hwA
        · exact False.elim (hB_ne ⟨w, hw, hwB⟩)
    · right
      intro w hw
      rcases hAB ⟨hrV hw.1, hw.2⟩ with hwA | hwB
      · exact False.elim (hA_ne ⟨w, hw, hwA⟩)
      · exact hwB
  choose r hr_pos hrV hrAB using hball_spec
  let U_A : Set ℂ := ⋃ (z : V) (_ : Metric.ball z.1 (r z.1 z.2) \ S ⊆ A),
    Metric.ball z.1 (r z.1 z.2)
  let U_B : Set ℂ := ⋃ (z : V) (_ : Metric.ball z.1 (r z.1 z.2) \ S ⊆ B),
    Metric.ball z.1 (r z.1 z.2)
  have hUA_open : IsOpen U_A := isOpen_iUnion fun z ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hUB_open : IsOpen U_B := isOpen_iUnion fun z ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hV_cov : V ⊆ U_A ∪ U_B := by
    intro z hz
    rcases hrAB z hz with hsubA | hsubB
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨⟨z, hz⟩, hsubA, Metric.mem_ball_self (hr_pos z hz)⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨⟨z, hz⟩, hsubB, Metric.mem_ball_self (hr_pos z hz)⟩)
  have hVUA : (V ∩ U_A).Nonempty := by
    obtain ⟨w, hwVS, hwA⟩ := hVA
    rcases hrAB w hwVS.1 with hsubA | hsubB
    · exact ⟨w, hwVS.1, Set.mem_iUnion₂.mpr
        ⟨⟨w, hwVS.1⟩, hsubA, Metric.mem_ball_self (hr_pos w hwVS.1)⟩⟩
    · obtain ⟨rA, hrA, hrAA⟩ := Metric.isOpen_iff.mp hAo w hwA
      have hmin : 0 < min (r w hwVS.1) rA := lt_min (hr_pos w hwVS.1) hrA
      obtain ⟨ξ, hξ⟩ := (isPathConnected_ball_sdiff_of_countable hmin hS).nonempty
      have hξ1 : ξ ∈ Metric.ball w (r w hwVS.1) \ S :=
        ⟨Metric.ball_subset_ball (min_le_left _ _) hξ.1, hξ.2⟩
      exact False.elim (hinter ⟨ξ, ⟨hrV w hwVS.1 hξ1.1, hξ1.2⟩,
        hrAA (Metric.ball_subset_ball (min_le_right _ _) hξ.1), hsubB hξ1⟩)
  have hVUB : (V ∩ U_B).Nonempty := by
    obtain ⟨w, hwVS, hwB⟩ := hVB
    rcases hrAB w hwVS.1 with hsubA | hsubB
    · obtain ⟨rB, hrB, hrBB⟩ := Metric.isOpen_iff.mp hBo w hwB
      have hmin : 0 < min (r w hwVS.1) rB := lt_min (hr_pos w hwVS.1) hrB
      obtain ⟨ξ, hξ⟩ := (isPathConnected_ball_sdiff_of_countable hmin hS).nonempty
      have hξ1 : ξ ∈ Metric.ball w (r w hwVS.1) \ S :=
        ⟨Metric.ball_subset_ball (min_le_left _ _) hξ.1, hξ.2⟩
      exact False.elim (hinter ⟨ξ, ⟨hrV w hwVS.1 hξ1.1, hξ1.2⟩, hsubA hξ1,
        hrBB (Metric.ball_subset_ball (min_le_right _ _) hξ.1)⟩)
    · exact ⟨w, hwVS.1, Set.mem_iUnion₂.mpr
        ⟨⟨w, hwVS.1⟩, hsubB, Metric.mem_ball_self (hr_pos w hwVS.1)⟩⟩
  obtain ⟨w, hwV, hwUA, hwUB⟩ := hVc U_A U_B hUA_open hUB_open hV_cov hVUA hVUB
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp
    (hVo.inter (hUA_open.inter hUB_open)) w ⟨hwV, hwUA, hwUB⟩
  obtain ⟨ζ, hζ_ball, hζ_notS⟩ := (isPathConnected_ball_sdiff_of_countable hδ hS).nonempty
  obtain ⟨hζV, hζUA, hζUB⟩ := hδ_sub hζ_ball
  obtain ⟨z₁, hsubA, hζ_b1⟩ := Set.mem_iUnion₂.mp hζUA
  obtain ⟨z₂, hsubB, hζ_b2⟩ := Set.mem_iUnion₂.mp hζUB
  exact ⟨ζ, ⟨hζV, hζ_notS⟩, hsubA ⟨hζ_b1, hζ_notS⟩, hsubB ⟨hζ_b2, hζ_notS⟩⟩

private lemma weierstrassP_not_eventuallyConst (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    ¬ EventuallyConst (℘[L]) (𝓝 w) := by
  intro hconst
  rw [eventuallyConst_iff_exists_eventuallyEq] at hconst
  obtain ⟨c, hc⟩ := hconst
  have hpc : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
    ((countable_lattice L).isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hana : AnalyticOnNhd ℂ (fun ζ ↦ ℘[L] ζ - c) (L.lattice : Set ℂ)ᶜ :=
    fun ζ hζ ↦ (L.analyticOnNhd_weierstrassP ζ hζ).sub analyticAt_const
  have heq : EqOn (fun ζ ↦ ℘[L] ζ - c) 0 (L.lattice : Set ℂ)ᶜ :=
    hana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hpc hw
      (by simpa [EventuallyEq, sub_eq_zero] using hc)
  obtain ⟨z, hz, hz_eq⟩ := L.exists_weierstrassP_eq (c + 1)
  have hzero := heq hz
  simp only [Pi.zero_apply, sub_eq_zero, hz_eq] at hzero
  have : (1 : ℂ) = 0 := by linear_combination hzero
  exact one_ne_zero this

private lemma isOpen_good_weierstrass_locus (L : PeriodPair) (z₀ w₀ : ℂ) :
    IsOpen {z : ℂ | z - z₀ ∉ L.lattice ∧ ℘[L] (z - z₀) ≠ w₀} := by
  have h1 : IsOpen {z : ℂ | z - z₀ ∉ L.lattice} :=
    L.isClosed_lattice.isOpen_compl.preimage (continuous_id.sub continuous_const)
  have hcont : ContinuousOn (fun z : ℂ ↦ ℘[L] (z - z₀)) {z : ℂ | z - z₀ ∉ L.lattice} :=
    fun z hz ↦ ((L.analyticOnNhd_weierstrassP (z - z₀) hz).continuousAt.comp_of_eq
      (continuousAt_id.sub continuousAt_const) rfl).continuousWithinAt
  exact hcont.isOpen_inter_preimage h1 isOpen_ne

private lemma exists_nonroot_nonzero_deriv_complex (U₀ : ℂ)
    {V : Set ℂ} (hVo : IsOpen V) (hVc : IsPreconnected V)
    {U : ℂ → ℂ} (hUd : DifferentiableOn ℂ U V)
    (hUnc : ¬ ∀ x ∈ V, ∀ y ∈ V, U x = U y) :
    ∃ z₁ ∈ V, U z₁ ≠ U₀ ∧ deriv U z₁ ≠ 0 := by
  by_contra hall
  push Not at hall
  have hex_ne : ∃ z_a ∈ V, U z_a ≠ U₀ := by
    by_contra hcon
    push Not at hcon
    exact hUnc fun x hx y hy ↦ (hcon x hx).trans (hcon y hy).symm
  obtain ⟨z_a, hz_a, hUa⟩ := hex_ne
  have hopen_ne : IsOpen {z ∈ V | U z ≠ U₀} :=
    hUd.continuousOn.isOpen_inter_preimage hVo isOpen_ne
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hopen_ne z_a ⟨hz_a, hUa⟩
  have hconst_ball : ∀ z ∈ Metric.ball z_a r, U z = U z_a := by
    intro z hz
    refine Convex.is_const_of_fderivWithin_eq_zero (convex_ball z_a r)
      (fun ξ hξ ↦ (hUd.differentiableAt (hVo.mem_nhds (hr_sub hξ).1)).differentiableWithinAt)
      (fun ξ hξ ↦ ?_) hz (Metric.mem_ball_self hr)
    have hξ_mem := hr_sub hξ
    have hda := hUd.differentiableAt (hVo.mem_nhds hξ_mem.1)
    rw [hda.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hξ)]
    exact ContinuousLinearMap.ext fun v ↦ by simp [hall ξ hξ_mem.1 hξ_mem.2]
  have hana : AnalyticOnNhd ℂ U V := hUd.analyticOnNhd hVo
  have heq_V : EqOn U (fun _ ↦ U z_a) V :=
    hana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hVc hz_a
      (Metric.eventually_nhds_iff.mpr ⟨r, hr, hconst_ball⟩)
  exact hUnc fun x hx y hy ↦ (heq_V hx).trans (heq_V hy).symm

private lemma local_ode_eq_on_ball {R : Polynomial ℂ} {z₁ : ℂ} {δ_V : ℝ}
    (hδ : 0 < δ_V) {U U_map : ℂ → ℂ}
    (hU1 : U z₁ = U_map z₁) (hdU1 : deriv U z₁ = deriv U_map z₁) (hs₀ : deriv U z₁ ≠ 0)
    (hUd : ∀ z ∈ Metric.ball z₁ δ_V, DifferentiableAt ℂ U z ∧ deriv U z ^ 2 = R.eval (U z))
    (hU_map_d : ∀ z ∈ Metric.ball z₁ δ_V,
      DifferentiableAt ℂ U_map z ∧ deriv U_map z ^ 2 = R.eval (U_map z))
    (hUc : ContinuousOn (deriv U) (Metric.ball z₁ δ_V))
    (hU_map_c : ContinuousOn (deriv U_map) (Metric.ball z₁ δ_V)) :
    ∃ r > 0, r ≤ δ_V ∧ ∀ z ∈ Metric.ball z₁ r, U z = U_map z := by
  set s₀ := deriv U z₁
  have hsq : HasStrictDerivAt (fun w : ℂ ↦ w ^ 2) (2 * s₀) s₀ := by
    simpa using hasStrictDerivAt_pow 2 s₀
  have h2s : (2 * s₀) ≠ 0 := mul_ne_zero two_ne_zero hs₀
  set g := hsq.localInverse (fun w : ℂ ↦ w ^ 2) (2 * s₀) s₀ h2s
  have hs₀_sq : s₀ ^ 2 = R.eval (U z₁) := (hUd z₁ (Metric.mem_ball_self hδ)).2
  have hg_deriv : HasStrictDerivAt g (2 * s₀)⁻¹ (R.eval (U z₁)) :=
    hs₀_sq ▸ hsq.to_localInverse h2s
  have hg_ev : ∀ᶠ v in 𝓝 (R.eval (U z₁)), g v ^ 2 = v :=
    hs₀_sq ▸ hsq.eventually_right_inverse h2s
  have hg_val : g (R.eval (U z₁)) = s₀ :=
    hs₀_sq ▸ (hsq.hasStrictFDerivAt_equiv h2s).localInverse_apply_image
  let F : ℂ → ℂ := fun u ↦ g (R.eval u)
  have hF_deriv : HasStrictDerivAt F ((2 * s₀)⁻¹ * R.derivative.eval (U z₁)) (U z₁) :=
    hg_deriv.comp (U z₁) (R.hasStrictDerivAt (U z₁))
  obtain ⟨K, sF, hsF_nhds, hF_lip⟩ := hF_deriv.hasStrictFDerivAt.exists_lipschitzOnWith
  have hF_sq : ∀ᶠ u in 𝓝 (U z₁), F u ^ 2 = R.eval u := R.continuousAt.eventually hg_ev
  have hF_val : F (U z₁) = s₀ := hg_val
  have hU_cont : ContinuousAt U z₁ := (hUd z₁ (Metric.mem_ball_self hδ)).1.continuousAt
  have hF_cont : ContinuousAt F (U z₁) := hF_deriv.hasDerivAt.continuousAt
  have h2s₀_add : s₀ + s₀ ≠ 0 := by rw [← two_mul]; exact h2s
  have hU_nhds : ∀ᶠ z in 𝓝 z₁,
      z ∈ Metric.ball z₁ δ_V ∧ U z ∈ sF ∧ F (U z) ^ 2 = R.eval (U z) ∧
        deriv U z + F (U z) ≠ 0 := by
    have hsum : ContinuousAt (fun z ↦ deriv U z + F (U z)) z₁ :=
      (hUc.continuousAt (Metric.ball_mem_nhds z₁ hδ)).add (hF_cont.comp hU_cont)
    have hsum_ne : deriv U z₁ + F (U z₁) ≠ 0 := by rw [hF_val]; exact h2s₀_add
    filter_upwards [Metric.ball_mem_nhds z₁ hδ, hU_cont.eventually hsF_nhds,
      hU_cont.eventually hF_sq, hsum.eventually_ne hsum_ne] with z hz1 hz2 hz3 hz4
    exact ⟨hz1, hz2, hz3, hz4⟩
  have hU_map_nhds : ∀ᶠ z in 𝓝 z₁,
      U_map z ∈ sF ∧ F (U_map z) ^ 2 = R.eval (U_map z) ∧ deriv U_map z + F (U_map z) ≠ 0 := by
    have hU_map_cont : ContinuousAt U_map z₁ :=
      (hU_map_d z₁ (Metric.mem_ball_self hδ)).1.continuousAt
    have hF_cont' : ContinuousAt F (U_map z₁) := hU1 ▸ hF_cont
    have hsum : ContinuousAt (fun z ↦ deriv U_map z + F (U_map z)) z₁ :=
      (hU_map_c.continuousAt (Metric.ball_mem_nhds z₁ hδ)).add (hF_cont'.comp hU_map_cont)
    have hsum_ne : deriv U_map z₁ + F (U_map z₁) ≠ 0 := by
      rw [← hU1, ← hdU1, hF_val]; exact h2s₀_add
    filter_upwards [hU_map_cont.eventually (hU1 ▸ hsF_nhds),
      hU_map_cont.eventually (hU1 ▸ hF_sq),
      hsum.eventually_ne hsum_ne] with z hz1 hz2 hz3
    exact ⟨hz1, hz2, hz3⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hU_nhds.and hU_map_nhds)
  refine ⟨min r δ_V, lt_min hr hδ, min_le_right _ _, fun z hz ↦ ?_⟩
  rcases eq_or_ne z z₁ with rfl | hzz₁
  · exact hU1
  have hz_r : z ∈ Metric.ball z₁ r := Metric.ball_subset_ball (min_le_left _ _) hz
  rw [Metric.mem_ball, dist_eq_norm] at hz_r
  have hzn : 0 < ‖z - z₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzz₁)
  set T : ℝ := (1 + r / ‖z - z₁‖) / 2
  have hT1 : 1 < T := by
    have : 1 < r / ‖z - z₁‖ := (one_lt_div hzn).mpr hz_r
    dsimp only [T]
    linarith
  have hTr : T * ‖z - z₁‖ < r := by
    have : T * ‖z - z₁‖ = (‖z - z₁‖ + r) / 2 := by
      simp only [T]
      field_simp [hzn.ne']
    linarith
  have hray_mem : ∀ t ∈ Ioo (-T) T, z₁ + (t : ℂ) * (z - z₁) ∈ Metric.ball z₁ r := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    calc |t| * ‖z - z₁‖ < T * ‖z - z₁‖ := mul_lt_mul_of_pos_right (abs_lt.mpr ht) hzn
      _ < r := hTr
  have hray_ode : ∀ (W : ℂ → ℂ),
      (∀ w ∈ Metric.ball z₁ r, DifferentiableAt ℂ W w ∧ deriv W w ^ 2 = R.eval (W w) ∧
        W w ∈ sF ∧ F (W w) ^ 2 = R.eval (W w) ∧ deriv W w + F (W w) ≠ 0) →
      ∀ t ∈ Ioo (-T) T,
        HasDerivAt (fun s : ℝ ↦ W (z₁ + (s : ℂ) * (z - z₁)))
          ((z - z₁) * F (W (z₁ + (t : ℂ) * (z - z₁)))) t ∧
          W (z₁ + (t : ℂ) * (z - z₁)) ∈ sF := by
    intro W hW t ht
    obtain ⟨hWd, hWode, hWsF, hWFsq, hWsum⟩ := hW _ (hray_mem t ht)
    have hd_eq : deriv W (z₁ + (t : ℂ) * (z - z₁)) = F (W (z₁ + (t : ℂ) * (z - z₁))) := by
      have hsq_diff : (deriv W (z₁ + (t : ℂ) * (z - z₁)) - F (W (z₁ + (t : ℂ) * (z - z₁)))) *
          (deriv W (z₁ + (t : ℂ) * (z - z₁)) + F (W (z₁ + (t : ℂ) * (z - z₁)))) = 0 := by
        linear_combination hWode - hWFsq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsq_diff).resolve_right hWsum)
    have hline : HasDerivAt (fun s : ℝ ↦ z₁ + (s : ℂ) * (z - z₁)) (z - z₁) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt.mul_const (z - z₁)).const_add z₁)
    have hcomp := hWd.hasDerivAt.scomp t hline
    rw [hd_eq, smul_eq_mul] at hcomp
    exact ⟨hcomp, hWsF⟩
  have hf_ode := hray_ode U fun w hw ↦ by
    have hw' := hball (Metric.mem_ball.mp hw)
    exact ⟨(hUd w hw'.1.1).1, (hUd w hw'.1.1).2, hw'.1.2.1, hw'.1.2.2.1, hw'.1.2.2.2⟩
  have hg_ode := hray_ode U_map fun w hw ↦ by
    have hw' := hball (Metric.mem_ball.mp hw)
    exact ⟨(hU_map_d w hw'.1.1).1, (hU_map_d w hw'.1.1).2, hw'.2.1, hw'.2.2.1, hw'.2.2.2⟩
  have hvlip : ∀ _t ∈ Ioo (-T) T,
      LipschitzOnWith (‖z - z₁‖₊ * K) (fun w : ℂ ↦ (z - z₁) * F w) sF := by
    refine fun _ _ ↦ lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, ← coe_nnNorm (z - z₁), NNReal.coe_mul,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using hF_lip.dist_le_mul x hx y hy) (norm_nonneg _)
  have heq_ray := ODE_solution_unique_of_mem_Ioo hvlip
    (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Ioo (-T) T)
    hf_ode hg_ode (by simp [hU1])
  simpa using heq_ray (⟨by linarith, hT1⟩ : (1 : ℝ) ∈ Ioo (-T) T)

private lemma exists_seq_tendsto_of_closure {α : Type*} [PseudoMetricSpace α]
    {S : Set α} {z : α} (hz : z ∈ closure S) :
    ∀ r > 0, ∃ t : ℕ → α, (∀ n, t n ∈ S ∧ t n ∈ Metric.ball z r) ∧ Tendsto t atTop (𝓝 z) := by
  intro r hr
  have hex_n : ∀ n : ℕ, ∃ t ∈ S, t ∈ Metric.ball z (min r (1 / ((n : ℝ) + 1))) := fun n ↦ by
    obtain ⟨t, htS, htz⟩ := Metric.mem_closure_iff.mp hz (min r (1 / ((n : ℝ) + 1)))
      (lt_min hr (one_div_pos.mpr (by positivity)))
    exact ⟨t, htS, by rwa [Metric.mem_ball, dist_comm]⟩
  choose t htS ht_ball using hex_n
  refine ⟨t, fun n ↦ ⟨htS n, Metric.ball_subset_ball (min_le_left _ _) (ht_ball n)⟩,
    Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  exact ⟨N, fun n hn ↦ lt_of_lt_of_le (Metric.ball_subset_ball (min_le_right _ _) (ht_ball n))
    ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le)⟩

/-- **Converse complex Weierstrass representation**: if `R : Polynomial ℂ` has degree `≤ 4`,
`U₀` is a simple root of `R`, and `Δ(g₂, g₃) ≠ 0`, then every nonconstant holomorphic solution `U`
of `(U')^2 = R(U)` on an open preconnected domain `V ⊆ ℂ` admits a period lattice `L` with
invariants `(g₂, g₃)` and a phase constant `z₀ ∈ ℂ` such that
`U(z) = rootWeierstrassMap R U₀ L z₀ z` away from `z₀ + L.lattice` and `U(z) = U₀` on
`V ∩ (z₀ + L.lattice)`. -/
theorem exists_complex_weierstrass_rep_of_quartic_ode
    {R : Polynomial ℂ} (hdeg : R.natDegree ≤ 4)
    {U₀ : ℂ} (hroot : R.eval U₀ = 0) (hsimple : R.derivative.eval U₀ ≠ 0)
    (hΔ : weierstrassDiscriminant (quarticWeierstrassG2 R U₀) (quarticWeierstrassG3 R U₀) ≠ 0)
    {V : Set ℂ} (hVopen : IsOpen V) (hVconn : IsPreconnected V)
    {U : ℂ → ℂ} (hUdiff : DifferentiableOn ℂ U V)
    (hUnonconst : ¬ ∀ x ∈ V, ∀ y ∈ V, U x = U y)
    (hUode : ∀ z ∈ V, deriv U z ^ 2 = R.eval (U z)) :
    ∃ (L : PeriodPair) (z₀ : ℂ),
      L.g₂ = quarticWeierstrassG2 R U₀ ∧
      L.g₃ = quarticWeierstrassG3 R U₀ ∧
      (∀ z ∈ V, U z ≠ U₀ →
        z - z₀ ∉ L.lattice ∧
        ℘[L] (z - z₀) ≠ R.derivative.derivative.eval U₀ / 24 ∧
        U z = rootWeierstrassMap R U₀ L z₀ z) ∧
      (∀ z ∈ V, U z = U₀ ↔ z - z₀ ∈ L.lattice) := by
  rw [weierstrassDiscriminant_def] at hΔ
  obtain ⟨L, hg₂, hg₃⟩ := PeriodPair.exists_g₂_g₃_eq hΔ
  obtain ⟨z₁, hz₁V, hU₁, hdU₁⟩ :=
    exists_nonroot_nonzero_deriv_complex U₀ hVopen hVconn hUdiff hUnonconst
  set A := R.derivative.eval U₀
  have hA : A ≠ 0 := hsimple
  set w₀ := R.derivative.derivative.eval U₀ / 24
  set w₁ := A / (4 * (U z₁ - U₀)) + w₀
  set p₁ := -A / (4 * (U z₁ - U₀) ^ 2) * deriv U z₁
  have hU₁_sub : U z₁ - U₀ ≠ 0 := sub_ne_zero.mpr hU₁
  obtain ⟨ζ₁, hζ₁_not, h℘ζ₁, h℘'ζ₁, hw₁_ne, hU₁_inv⟩ :=
    exists_lattice_point_of_quartic_state hdeg hroot hsimple hg₂ hg₃ hU₁ (hUode z₁ hz₁V)
  set z₀ := z₁ - ζ₁
  set U_map := rootWeierstrassMap R U₀ L z₀
  have hU_map_z₁ : U_map z₁ = U z₁ := by
    simp only [U_map, rootWeierstrassMap_def, z₀, sub_sub_cancel, h℘ζ₁]
    exact hU₁_inv
  have hopen_good := isOpen_good_weierstrass_locus L z₀ w₀
  have hz₁_good : z₁ - z₀ ∉ L.lattice ∧ ℘[L] (z₁ - z₀) ≠ w₀ := by
    rw [show z₁ - z₀ = ζ₁ by ring]
    exact ⟨hζ₁_not, h℘ζ₁ ▸ hw₁_ne⟩
  have hdU_map_z₁ : deriv U_map z₁ = deriv U z₁ := by
    rw [deriv_rootWeierstrassMap_eq R U₀ L hz₁_good.1 hz₁_good.2,
      show z₁ - z₀ = ζ₁ by ring, h℘ζ₁, h℘'ζ₁]
    have hw_sub : w₁ - w₀ = A / (4 * (U z₁ - U₀)) := by simp only [w₁, add_sub_cancel_right]
    dsimp only [w₀] at hw_sub
    rw [hw_sub]
    field_simp [hA, hU₁_sub]
    ring
  obtain ⟨δ_V, hδ_V, hδ_sub⟩ := Metric.isOpen_iff.mp (hVopen.inter hopen_good) z₁ ⟨hz₁V, hz₁_good⟩
  have hanaU_map_ball : AnalyticOnNhd ℂ U_map (Metric.ball z₁ δ_V) :=
    fun z hz ↦ analyticAt_rootWeierstrassMap R U₀ L (hδ_sub hz).2.1 (hδ_sub hz).2.2
  obtain ⟨r_loc, hr_loc, _, heq_loc⟩ := local_ode_eq_on_ball (R := R) hδ_V hU_map_z₁.symm
    hdU_map_z₁.symm hdU₁
    (fun z hz ↦ ⟨hUdiff.differentiableAt (hVopen.mem_nhds (hδ_sub hz).1), hUode z (hδ_sub hz).1⟩)
    (fun z hz ↦ ⟨(hanaU_map_ball z hz).differentiableAt,
      (rootWeierstrassMap_solves_quartic_ode hdeg hroot hg₂ hg₃ z₀ z
        (hδ_sub hz).2.1 (hδ_sub hz).2.2).2.1⟩)
    ((hUdiff.analyticOnNhd hVopen).deriv.continuousOn.mono fun z hz ↦ (hδ_sub hz).1)
    hanaU_map_ball.deriv.continuousOn
  let S : Set ℂ := {z : ℂ | z - z₀ ∈ L.lattice} ∪
    {z : ℂ | z - z₀ ∉ L.lattice ∧ ℘[L] (z - z₀) = w₀}
  have hS_count : S.Countable := by
    have h1 : {z : ℂ | z - z₀ ∈ L.lattice}.Countable := by
      have himg : {z : ℂ | z - z₀ ∈ L.lattice} = (fun w ↦ w + z₀) '' (L.lattice : Set ℂ) := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
        exact ⟨fun h ↦ ⟨z - z₀, h, sub_add_cancel z z₀⟩,
          fun ⟨w, hw, hwz⟩ ↦ by simpa [← hwz] using hw⟩
      rw [himg]
      exact (countable_lattice L).image _
    have h2 : {z : ℂ | z - z₀ ∉ L.lattice ∧ ℘[L] (z - z₀) = w₀}.Countable := by
      obtain ⟨B, hBc, hBb⟩ := TopologicalSpace.exists_countable_basis ℂ
      let T : Set ℂ := {z : ℂ | z - z₀ ∉ L.lattice ∧ ℘[L] (z - z₀) = w₀}
      have hiso : ∀ z ∈ T, ∃ b ∈ B, z ∈ b ∧ b ∩ T = {z} := by
        intro z hz
        have hana_sub : AnalyticAt ℂ (fun ξ ↦ ℘[L] (ξ - z₀) - w₀) z :=
          ((L.analyticOnNhd_weierstrassP (z - z₀) hz.1).comp_of_eq
            (analyticAt_id.sub analyticAt_const) rfl).sub analyticAt_const
        have hnot0 : ¬ ((fun ξ ↦ ℘[L] (ξ - z₀) - w₀) =ᶠ[𝓝 z] 0) := by
          intro hev
          apply weierstrassP_not_eventuallyConst L hz.1
          rw [eventuallyConst_iff_exists_eventuallyEq]
          refine ⟨w₀, ?_⟩
          obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hev
          refine Metric.eventually_nhds_iff.mpr ⟨ρ, hρ, fun w hw ↦ ?_⟩
          have hwz : dist (w + z₀) z < ρ := by
            rw [dist_eq_norm] at hw ⊢
            simpa [show (w + z₀) - z = w - (z - z₀) by ring] using hw
          simpa [sub_eq_zero] using hball hwz
        have hne_nhds : ∀ᶠ ξ in 𝓝[≠] z, ℘[L] (ξ - z₀) ≠ w₀ := by
          simpa [sub_eq_zero] using
            (hana_sub.eventually_eq_zero_or_eventually_ne_zero).resolve_left hnot0
        obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp
          (eventually_nhdsWithin_iff.mp hne_nhds)
        obtain ⟨b, hbB, hzb, hb_sub⟩ := hBb.2.isOpen_iff.mp Metric.isOpen_ball z
          (Metric.mem_ball_self hρ)
        refine ⟨b, hbB, hzb, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hzb, hz⟩, fun ξ hξ ↦ ?_⟩⟩
        by_contra hne
        exact hball (hb_sub hξ.1) hne hξ.2.2
      choose b hbB hzb hb_eq using hiso
      have hinj : Function.Injective (fun z : T ↦ (⟨b z.1 z.2, hbB z.1 z.2⟩ : B)) := by
        intro z₁ z₂ heq
        have hbeq : b z₁.1 z₁.2 = b z₂.1 z₂.2 := Subtype.ext_iff.mp heq
        have hmem : z₁.1 ∈ b z₂.1 z₂.2 ∩ T := ⟨hbeq ▸ hzb z₁.1 z₁.2, z₁.2⟩
        rw [hb_eq z₂.1 z₂.2, Set.mem_singleton_iff] at hmem
        exact Subtype.ext hmem
      have : Countable B := hBc.to_subtype
      have : Countable T := hinj.countable
      exact Set.countable_coe_iff.mp this
    exact h1.union h2
  have hVS_conn : IsPreconnected (V \ S) :=
    isPreconnected_sdiff_of_countable hVopen hVconn hS_count
  have hU_ana : AnalyticOnNhd ℂ U (V \ S) :=
    (hUdiff.analyticOnNhd hVopen).mono Set.sdiff_subset
  have hU_map_ana : AnalyticOnNhd ℂ U_map (V \ S) := fun z hz ↦ by
    have hnot : z ∉ S := hz.2
    simp only [S, Set.mem_union, Set.mem_ofPred_eq, not_or, not_and] at hnot
    exact analyticAt_rootWeierstrassMap R U₀ L hnot.1 (hnot.2 hnot.1)
  have hz₁_VS : z₁ ∈ V \ S := ⟨hz₁V, by
    simp only [S, Set.mem_union, Set.mem_ofPred_eq, not_or, not_and]
    exact ⟨hz₁_good.1, fun _ ↦ hz₁_good.2⟩⟩
  have heq_VS : EqOn U U_map (V \ S) :=
    hU_ana.eqOn_of_preconnected_of_eventuallyEq hU_map_ana hVS_conn hz₁_VS
      (Metric.eventually_nhds_iff.mpr ⟨r_loc, hr_loc, fun z hz ↦ heq_loc z hz⟩)
  have hVS_dense : ∀ z ∈ V, ∃ ζ : ℕ → ℂ, (∀ n, ζ n ∈ V \ S) ∧ Tendsto ζ atTop (𝓝 z) := by
    intro z hz
    have hcl : z ∈ closure (V \ S) := Metric.mem_closure_iff.mpr fun ε hε ↦ by
      obtain ⟨r', hr', hr'sub⟩ := Metric.isOpen_iff.mp
        (hVopen.inter Metric.isOpen_ball) z ⟨hz, Metric.mem_ball_self hε⟩
      obtain ⟨w, hw⟩ := (isPathConnected_ball_sdiff_of_countable hr' hS_count).nonempty
      exact ⟨w, ⟨(hr'sub hw.1).1, hw.2⟩, dist_comm w z ▸ Metric.mem_ball.mp (hr'sub hw.1).2⟩
    obtain ⟨ζ, hζ, hlim⟩ := exists_seq_tendsto_of_closure hcl 1 one_pos
    exact ⟨ζ, fun n ↦ (hζ n).1, hlim⟩
  have hnot_pole : ∀ z ∈ V, z - z₀ ∉ L.lattice → ℘[L] (z - z₀) ≠ w₀ := by
    intro z hz hlat_z h℘_z
    obtain ⟨ζ, hζVS, hζ_lim⟩ := hVS_dense z hz
    have hprod_lim : Tendsto
        (fun n ↦ (U (ζ n) - U₀) * (4 * (℘[L] (ζ n - z₀) - w₀))) atTop
        (𝓝 ((U z - U₀) * (4 * (℘[L] (z - z₀) - w₀)))) := by
      have hUc := (hUdiff.continuousOn z hz).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hζ_lim
          (Eventually.of_forall fun n ↦ (hζVS n).1))
      have h℘c : ContinuousAt (fun ξ ↦ ℘[L] (ξ - z₀)) z :=
        (L.analyticOnNhd_weierstrassP (z - z₀) hlat_z).continuousAt.comp_of_eq
          (continuousAt_id.sub continuousAt_const) rfl
      exact (hUc.sub tendsto_const_nhds).mul
        (((h℘c.tendsto.comp hζ_lim).sub tendsto_const_nhds).const_mul 4)
    have hprod_const : ∀ n, (U (ζ n) - U₀) * (4 * (℘[L] (ζ n - z₀) - w₀)) = A := by
      intro n
      have hn := hζVS n
      rw [heq_VS hn]
      simp only [U_map, rootWeierstrassMap_def, A, w₀]
      have hnotS := hn.2
      simp only [S, Set.mem_union, Set.mem_ofPred_eq, not_or, not_and] at hnotS
      have hden_n : 4 * (℘[L] (ζ n - z₀) - R.derivative.derivative.eval U₀ / 24) ≠ 0 :=
        mul_ne_zero (by norm_num) (sub_ne_zero.mpr (hnotS.2 hnotS.1))
      rw [add_sub_cancel_left, div_mul_cancel₀ _ hden_n]
    simp only [hprod_const, tendsto_const_nhds_iff, h℘_z, sub_self, mul_zero] at hprod_lim
    exact hsimple hprod_lim
  have hlat_val : ∀ z ∈ V, z - z₀ ∈ L.lattice → U z = U₀ := by
    intro z hz hlat_z
    set l₀ := z - z₀
    obtain ⟨ζ, hζVS, hζ_lim⟩ := hVS_dense z hz
    have hchart_lim : Tendsto (fun n ↦ rootWeierstrassChart R U₀ L l₀ (ζ n - z₀)) atTop
        (𝓝 (rootWeierstrassChart R U₀ L l₀ l₀)) :=
      ((analyticAt_rootWeierstrassChart R U₀ L l₀).continuousAt.tendsto).comp
        (hζ_lim.sub tendsto_const_nhds)
    rw [rootWeierstrassChart_self] at hchart_lim
    have hev_eq : ∀ᶠ n in atTop,
        rootWeierstrassChart R U₀ L l₀ (ζ n - z₀) = U (ζ n) := by
      have hden_nhds : ∀ᶠ w in 𝓝 l₀, rootWeierstrassDen L l₀ w₀ w ≠ 0 :=
        (continuousAt_rootWeierstrassDen L l₀ w₀).eventually_ne (by simp)
      filter_upwards [(hζ_lim.sub tendsto_const_nhds).eventually hden_nhds] with n hden_n
      have hn := hζVS n
      have hnotS := hn.2
      simp only [S, Set.mem_union, Set.mem_ofPred_eq, not_or, not_and] at hnotS
      have hne_l₀ : ζ n - z₀ ≠ l₀ := fun h ↦ hnotS.1 (h ▸ hlat_z)
      have hchart := (rootWeierstrassChart_eq_map R U₀ L hlat_z z₀ hne_l₀ hden_n).2
      rw [sub_add_cancel] at hchart
      rw [hchart, heq_VS hn]
    have hU_lim : Tendsto (fun n ↦ U (ζ n)) atTop (𝓝 (U z)) :=
      (hUdiff.continuousOn z hz).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hζ_lim
          (Eventually.of_forall fun n ↦ (hζVS n).1))
    exact tendsto_nhds_unique hU_lim (hchart_lim.congr' hev_eq)
  refine ⟨L, z₀, hg₂, hg₃, fun z hz hUz ↦ ?_, fun z hz ↦ ⟨fun hUz ↦ ?_, hlat_val z hz⟩⟩
  · have hlat_z : z - z₀ ∉ L.lattice := fun h ↦ hUz (hlat_val z hz h)
    have hden_z : ℘[L] (z - z₀) ≠ w₀ := hnot_pole z hz hlat_z
    refine ⟨hlat_z, hden_z, heq_VS ⟨hz, ?_⟩⟩
    simp only [S, Set.mem_union, Set.mem_ofPred_eq, not_or, not_and]
    exact ⟨hlat_z, fun _ ↦ hden_z⟩
  · by_contra hlat_z
    have hden_z : ℘[L] (z - z₀) ≠ w₀ := hnot_pole z hz hlat_z
    have hzVS : z ∈ V \ S := ⟨hz, by
      simp only [S, Set.mem_union, Set.mem_ofPred_eq, not_or, not_and]
      exact ⟨hlat_z, fun _ ↦ hden_z⟩⟩
    have hU_eq := heq_VS hzVS
    rw [hUz] at hU_eq
    simp only [U_map, rootWeierstrassMap_def, left_eq_add, div_eq_zero_iff] at hU_eq
    rcases hU_eq with hA0 | hden0
    · exact hsimple hA0
    · exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hden_z) hden0

end ComplexWeierstrassRepresentation

end Papers.arxiv_2609_12006
