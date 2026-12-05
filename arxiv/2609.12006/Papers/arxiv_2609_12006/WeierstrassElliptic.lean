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
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification

/-!
# Real Root-Based Weierstrass Elliptic Representation

Global and local converse root-based Weierstrass `℘` representation theorems for nonconstant real
`C^2` solutions of quartic traveling-wave equations `(U')^2 = R_4(U)` anchored at a simple real
root `U₀` with nonzero discriminant `Δ(g₂, g₃) ≠ 0`.

## Main declarations

* `Papers.arxiv_2609_12006.exists_weierstrass_rep_of_quartic_first_integral`: every nonconstant
  `C^2` solution `U` of `(U')^2 = R(U)` and `2 U'' = R'(U)` (`deg R ≤ 4`, simple root `U₀`,
  `Δ ≠ 0`) on an open preconnected interval `I ⊆ ℝ` admits a period lattice `L` with invariants
  `(g₂, g₃)` and a phase shift `z₀ ∈ ℂ` such that
  `U(z) = rootWeierstrassMap (R.map (algebraMap ℝ ℂ)) (U₀ : ℂ) L z₀ z` away from `z₀ + L.lattice`
  and `U(z) = U₀ ↔ (z : ℂ) - z₀ ∈ L.lattice`.
* `Papers.arxiv_2609_12006.exists_local_weierstrass_rep_of_quartic_ode`: local converse
  Weierstrass representation around any nonstationary point `deriv U z₁ ≠ 0` of a `C^2` solution of
  `(U')^2 = R(U)` without assuming `2 U'' = R'(U)` a priori.

## Source correspondence

* `main.tex` (`arXiv:2609.12006v1`):
  * Section 6 (`\label{eq:quartic}`, Theorem 6.1):
    `exists_weierstrass_rep_of_quartic_first_integral`,
    `exists_local_weierstrass_rep_of_quartic_ode`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Polynomial Set TauCeti
open scoped ContDiff PeriodPair Topology

namespace Papers.arxiv_2609_12006

/-! ### Converse Real `C^2` Weierstrass Representations -/

section RealWeierstrassRepresentation

private lemma eq_of_nhdsNE_continuousAt {f g : ℂ → ℂ} {z : ℂ}
    (hf : ContinuousAt f z) (hg : ContinuousAt g z) (hev : f =ᶠ[𝓝[≠] z] g) : f z = g z :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)

private lemma isOpen_good_weierstrass_locus (L : PeriodPair) (z₀ w₀ : ℂ) :
    IsOpen {z : ℂ | z - z₀ ∉ L.lattice ∧ ℘[L] (z - z₀) ≠ w₀} := by
  have h1 : IsOpen {z : ℂ | z - z₀ ∉ L.lattice} :=
    L.isClosed_lattice.isOpen_compl.preimage (continuous_id.sub continuous_const)
  have hcont : ContinuousOn (fun z : ℂ ↦ ℘[L] (z - z₀)) {z : ℂ | z - z₀ ∉ L.lattice} :=
    fun z hz ↦ ((L.analyticOnNhd_weierstrassP (z - z₀) hz).continuousAt.comp_of_eq
      (continuousAt_id.sub continuousAt_const) rfl).continuousWithinAt
  exact hcont.isOpen_inter_preimage h1 isOpen_ne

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

private lemma contDiffOn_deriv_ball {U : ℝ → ℝ} {c r : ℝ}
    (hU : ContDiffOn ℝ 2 U (Metric.ball c r)) :
    ContDiffOn ℝ 1 (deriv U) (Metric.ball c r) :=
  hU.deriv_of_isOpen Metric.isOpen_ball (by norm_num)

private lemma eval_map_ofReal (P : Polynomial ℝ) (x : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  simpa only [Polynomial.eval_map, RingHom.comp_id, Polynomial.eval₂_id, Complex.coe_algebraMap]
    using (Polynomial.hom_eval₂ P (RingHom.id ℝ) (algebraMap ℝ ℂ) x).symm

private lemma exists_nonroot_nonzero_deriv_real
    {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    {U : ℝ → ℝ} (hUd : ContDiffOn ℝ 2 U I)
    (hUnc : ¬ ∀ x ∈ I, ∀ y ∈ I, U x = U y)
    (U₀ : ℝ) :
    ∃ z₁ ∈ I, U z₁ ≠ U₀ ∧ deriv U z₁ ≠ 0 := by
  have hex_deriv : ∃ z_d ∈ I, deriv U z_d ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hUnc fun x hx y hy ↦ hIc.convex.is_const_of_fderivWithin_eq_zero
      (hUd.differentiableOn (by norm_num)) (fun z hz ↦ ?_) hx hy
    have hda := (hUd.differentiableOn (by norm_num)).differentiableAt (hIo.mem_nhds hz)
    rw [hda.fderivWithin (hIo.uniqueDiffWithinAt hz)]
    exact ContinuousLinearMap.ext fun v ↦ by simp [hcon z hz]
  obtain ⟨z_d, hz_d, hd_ne⟩ := hex_deriv
  obtain ⟨r₀, hr₀, hr₀I⟩ := Metric.isOpen_iff.mp hIo z_d hz_d
  have hd1 : ContDiffOn ℝ 1 (deriv U) (Metric.ball z_d r₀) :=
    contDiffOn_deriv_ball (hUd.mono hr₀I)
  have hopen_ne : IsOpen {z ∈ Metric.ball z_d r₀ | deriv U z ≠ 0} :=
    hd1.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_ne
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hopen_ne z_d
    ⟨Metric.mem_ball_self hr₀, hd_ne⟩
  have hex_u : ∃ z₁ ∈ Metric.ball z_d r, U z₁ ≠ U₀ := by
    by_contra hcon
    push Not at hcon
    have hev : U =ᶠ[𝓝 z_d] fun _ ↦ U₀ :=
      Metric.eventually_nhds_iff.mpr ⟨r, hr, fun z hz ↦ hcon z hz⟩
    rw [hev.deriv_eq, deriv_const] at hd_ne
    exact hd_ne rfl
  obtain ⟨z₁, hz₁_ball, hU₁⟩ := hex_u
  have hz₁_d := hr_sub hz₁_ball
  exact ⟨z₁, hr₀I hz₁_d.1, hU₁, hz₁_d.2⟩

private lemma hasStrictFDerivAt_quarticPhaseVec (Rℂ : Polynomial ℂ) (p : ℂ × ℂ) :
    ∃ (K : NNReal) (s : Set (ℂ × ℂ)), s ∈ 𝓝 p ∧
      LipschitzOnWith K (fun q : ℂ × ℂ ↦ (q.2, (1 / 2 : ℂ) * Rℂ.derivative.eval q.1)) s := by
  have h2 := (((Rℂ.derivative.hasStrictDerivAt p.1).hasStrictFDerivAt.restrictScalars ℝ).const_smul
    (1 / 2 : ℂ)).comp p (ContinuousLinearMap.fst ℝ ℂ ℂ).hasStrictFDerivAt
  simpa [smul_eq_mul] using
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasStrictFDerivAt.prodMk h2).exists_lipschitzOnWith

private lemma rootWeierstrassMap_ode_of_eventuallyEq
    {Rℂ : Polynomial ℂ} (hdegℂ : Rℂ.natDegree ≤ 4) {U₀ℂ : ℂ} (hrootℂ : Rℂ.eval U₀ℂ = 0)
    {L : PeriodPair} (hg₂ : L.g₂ = quarticWeierstrassG2 Rℂ U₀ℂ)
    (hg₃ : L.g₃ = quarticWeierstrassG3 Rℂ U₀ℂ) (z₀ ζ : ℂ)
    (hlat : ζ - z₀ ∉ L.lattice)
    (h℘ : ℘[L] (ζ - z₀) ≠ Rℂ.derivative.derivative.eval U₀ℂ / 24)
    {U_ext : ℂ → ℂ} (hev : U_ext =ᶠ[𝓝 ζ] rootWeierstrassMap Rℂ U₀ℂ L z₀) :
    AnalyticAt ℂ U_ext ζ ∧
      deriv U_ext ζ ^ 2 = Rℂ.eval (U_ext ζ) ∧
      2 * iteratedDeriv 2 U_ext ζ = Rℂ.derivative.eval (U_ext ζ) := by
  have hs := rootWeierstrassMap_solves_quartic_ode hdegℂ hrootℂ hg₂ hg₃ z₀ ζ hlat h℘
  rw [hev.deriv_eq, hev.iteratedDeriv_eq 2, hev.eq_of_nhds]
  exact ⟨hs.1.congr hev.symm, hs.2.1, hs.2.2⟩

private lemma analyticOnNhd_weierstrassExt
    {Rℂ : Polynomial ℂ} (hdegℂ : Rℂ.natDegree ≤ 4)
    {U₀ℂ : ℂ} (hrootℂ : Rℂ.eval U₀ℂ = 0)
    {L : PeriodPair} (hg₂ : L.g₂ = quarticWeierstrassG2 Rℂ U₀ℂ)
    (hg₃ : L.g₃ = quarticWeierstrassG3 Rℂ U₀ℂ) (z₀ : ℂ)
    (U_ext : ℂ → ℂ)
    (hUext_lat : ∀ w, w - z₀ ∈ L.lattice → U_ext w = U₀ℂ)
    (hUext_nlat : ∀ w, w - z₀ ∉ L.lattice → U_ext w = rootWeierstrassMap Rℂ U₀ℂ L z₀ w) :
    let w₀ := Rℂ.derivative.derivative.eval U₀ℂ / 24
    let Ω : Set ℂ := {w : ℂ | w - z₀ ∈ L.lattice ∨ ℘[L] (w - z₀) ≠ w₀}
    ∀ w ∈ Ω, ∃ r > 0, Metric.ball w r ⊆ Ω ∧
      AnalyticOnNhd ℂ U_ext (Metric.ball w r) ∧
      ∀ ζ ∈ Metric.ball w r,
        deriv U_ext ζ ^ 2 = Rℂ.eval (U_ext ζ) ∧
        2 * iteratedDeriv 2 U_ext ζ = Rℂ.derivative.eval (U_ext ζ) := by
  intro w₀ Ω w hw
  by_cases hlat : w - z₀ ∈ L.lattice
  · set l₀ := w - z₀
    have hD_nhds : ∀ᶠ ξ in 𝓝 l₀, rootWeierstrassDen L l₀ w₀ ξ ≠ 0 :=
      (continuousAt_rootWeierstrassDen L l₀ w₀).eventually_ne (by simp)
    have hsub_cont : ContinuousAt (fun ζ : ℂ ↦ ζ - z₀) w :=
      continuousAt_id.sub continuousAt_const
    have hopen_sdiff : IsOpen (L.lattice \ {l₀} : Set ℂ)ᶜ := L.isOpen_compl_lattice_sdiff
    have hmem_nhds :
        {ζ : ℂ | ζ - z₀ ∈ (L.lattice \ {l₀} : Set ℂ)ᶜ ∧
          rootWeierstrassDen L l₀ w₀ (ζ - z₀) ≠ 0} ∈ 𝓝 w :=
      Filter.Eventually.and
        (hsub_cont.preimage_mem_nhds (hopen_sdiff.mem_nhds (by simp [l₀])))
        (hsub_cont.eventually hD_nhds)
    obtain ⟨r, hr, hr_sub⟩ := Metric.eventually_nhds_iff.mp hmem_nhds
    have hball_sub : ∀ ζ ∈ Metric.ball w r,
        ζ - z₀ ∈ (L.lattice \ {l₀} : Set ℂ)ᶜ ∧ rootWeierstrassDen L l₀ w₀ (ζ - z₀) ≠ 0 :=
      fun _ hζ ↦ hr_sub hζ
    have hne_l₀ : ∀ {ζ : ℂ}, ζ ≠ w → ζ - z₀ ≠ l₀ :=
      fun hζw h ↦ hζw (by linear_combination h)
    have heq_chart : ∀ ζ ∈ Metric.ball w r,
        U_ext ζ = rootWeierstrassChart Rℂ U₀ℂ L l₀ (ζ - z₀) := by
      intro ζ hζ
      rcases eq_or_ne ζ w with rfl | hζw
      · simp [hUext_lat _ hlat, rootWeierstrassChart_self, l₀]
      · have hnot_lat : ζ - z₀ ∉ L.lattice :=
          fun hmem ↦ (hball_sub ζ hζ).1 ⟨hmem, hne_l₀ hζw⟩
        have hchart :=
          (rootWeierstrassChart_eq_map Rℂ U₀ℂ L hlat z₀ (hne_l₀ hζw) (hball_sub ζ hζ).2).2
        rw [sub_add_cancel] at hchart
        rw [hUext_nlat _ hnot_lat, hchart]
    have hball_Ω : Metric.ball w r ⊆ Ω := by
      intro ζ hζ
      rcases eq_or_ne ζ w with rfl | hζw
      · exact Or.inl hlat
      · exact Or.inr
          (rootWeierstrassChart_eq_map Rℂ U₀ℂ L hlat z₀ (hne_l₀ hζw) (hball_sub ζ hζ).2).1
    have hball_ana : AnalyticOnNhd ℂ U_ext (Metric.ball w r) := by
      intro ζ hζ
      have hchart_ana : AnalyticAt ℂ (fun ξ ↦ rootWeierstrassChart Rℂ U₀ℂ L l₀ (ξ - z₀)) ζ :=
        (analyticAt_rootWeierstrassChart_of_notMem Rℂ U₀ℂ L l₀
          (hball_sub ζ hζ).1 (hball_sub ζ hζ).2).comp_of_eq
          (analyticAt_id.sub analyticAt_const) rfl
      refine hchart_ana.congr ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hζ] with ξ hξ
      exact (heq_chart ξ hξ).symm
    have hball_ode_ne : ∀ ζ ∈ Metric.ball w r, ζ ≠ w →
        deriv U_ext ζ ^ 2 = Rℂ.eval (U_ext ζ) ∧
        2 * iteratedDeriv 2 U_ext ζ = Rℂ.derivative.eval (U_ext ζ) := by
      intro ζ hζ hζw
      have hnot_lat : ζ - z₀ ∉ L.lattice := fun hm ↦ (hball_sub ζ hζ).1 ⟨hm, hne_l₀ hζw⟩
      have h℘_ne :=
        (rootWeierstrassChart_eq_map Rℂ U₀ℂ L hlat z₀ (hne_l₀ hζw) (hball_sub ζ hζ).2).1
      have hev_eq : U_ext =ᶠ[𝓝 ζ] rootWeierstrassMap Rℂ U₀ℂ L z₀ := by
        obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.inter isOpen_ne)
          ζ ⟨hζ, hζw⟩
        refine Metric.eventually_nhds_iff.mpr ⟨ρ, hρ, fun η hη ↦ ?_⟩
        exact hUext_nlat _ fun hm ↦
          (hball_sub η (hρ_ball hη).1).1 ⟨hm, hne_l₀ (hρ_ball hη).2⟩
      exact (rootWeierstrassMap_ode_of_eventuallyEq hdegℂ hrootℂ hg₂ hg₃ z₀ ζ
        hnot_lat h℘_ne hev_eq).2
    have hball_ode : ∀ ζ ∈ Metric.ball w r,
        deriv U_ext ζ ^ 2 = Rℂ.eval (U_ext ζ) ∧
        2 * iteratedDeriv 2 U_ext ζ = Rℂ.derivative.eval (U_ext ζ) := by
      intro ζ hζ
      rcases eq_or_ne ζ w with rfl | hζw
      · have hev_ne : ∀ᶠ ξ in 𝓝[≠] ζ,
            deriv U_ext ξ ^ 2 = Rℂ.eval (U_ext ξ) ∧
            2 * iteratedDeriv 2 U_ext ξ = Rℂ.derivative.eval (U_ext ξ) := by
          filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds ζ hr),
            self_mem_nhdsWithin] with ξ hξ hξ_ne
          exact hball_ode_ne ξ hξ hξ_ne
        have hana_ζ := hball_ana ζ hζ
        have hcontL2 : ContinuousAt (fun ξ ↦ 2 * iteratedDeriv 2 U_ext ξ) ζ := by
          have h1 : ContinuousAt (fun ξ ↦ 2 * deriv (deriv U_ext) ξ) ζ :=
            continuousAt_const.mul (hball_ana.deriv.deriv ζ hζ).continuousAt
          exact h1.congr
            (Eventually.of_forall fun ξ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one])
        exact ⟨eq_of_nhdsNE_continuousAt (hana_ζ.deriv.continuousAt.pow 2)
            (Rℂ.continuousAt.comp hana_ζ.continuousAt) (hev_ne.mono fun _ h ↦ h.1),
          eq_of_nhdsNE_continuousAt hcontL2
            (Rℂ.derivative.continuousAt.comp hana_ζ.continuousAt) (hev_ne.mono fun _ h ↦ h.2)⟩
      · exact hball_ode_ne ζ hζ hζw
    exact ⟨r, hr, hball_Ω, hball_ana, hball_ode⟩
  · have h℘ : ℘[L] (w - z₀) ≠ w₀ := hw.resolve_left hlat
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp
      (isOpen_good_weierstrass_locus L z₀ w₀) w ⟨hlat, h℘⟩
    have hsolve : ∀ ζ ∈ Metric.ball w r,
        AnalyticAt ℂ U_ext ζ ∧
        deriv U_ext ζ ^ 2 = Rℂ.eval (U_ext ζ) ∧
        2 * iteratedDeriv 2 U_ext ζ = Rℂ.derivative.eval (U_ext ζ) := by
      intro ζ hζ
      obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball ζ hζ
      have hev : U_ext =ᶠ[𝓝 ζ] rootWeierstrassMap Rℂ U₀ℂ L z₀ :=
        Metric.eventually_nhds_iff.mpr ⟨ρ, hρ, fun η hη ↦
          hUext_nlat _ (hr_sub (hρ_ball hη)).1⟩
      exact rootWeierstrassMap_ode_of_eventuallyEq hdegℂ hrootℂ hg₂ hg₃ z₀ ζ
        (hr_sub hζ).1 (hr_sub hζ).2 hev
    exact ⟨r, hr, fun ζ hζ ↦ Or.inr (hr_sub hζ).2,
      fun ζ hζ ↦ (hsolve ζ hζ).1, fun ζ hζ ↦ (hsolve ζ hζ).2⟩

private lemma real_mem_ball_of_dist_lt {t z δ : ℝ} (h : dist t z < δ) :
    (t : ℂ) ∈ Metric.ball (z : ℂ) δ := by
  rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
  exact h

private lemma continuousAt_ofReal_deriv {I : Set ℝ} (hIo : IsOpen I)
    {U : ℝ → ℝ} (hUd : ContDiffOn ℝ 2 U I) {z : ℝ} (hz : z ∈ I) :
    ContinuousAt (fun t : ℝ ↦ (U t : ℂ)) z ∧
      ContinuousAt (fun t : ℝ ↦ ((deriv U t : ℝ) : ℂ)) z := by
  obtain ⟨rI, hrI, hrI_sub⟩ := Metric.isOpen_iff.mp hIo z hz
  have hd1 := contDiffOn_deriv_ball (hUd.mono hrI_sub)
  exact ⟨Complex.continuous_ofReal.continuousAt.comp
      ((hUd.continuousOn z hz).continuousAt (hIo.mem_nhds hz)),
    Complex.continuous_ofReal.continuousAt.comp
      ((hd1.continuousOn z (Metric.mem_ball_self hrI)).continuousAt (Metric.ball_mem_nhds z hrI))⟩

private lemma continuousAt_comp_ofReal {f : ℂ → ℂ} {z r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.ball (z : ℂ) r)) :
    ContinuousAt (fun t : ℝ ↦ f (t : ℂ)) z ∧
      ContinuousAt (fun t : ℝ ↦ deriv f (t : ℂ)) z :=
  ⟨(hf (z : ℂ) (Metric.mem_ball_self hr)).continuousAt.comp Complex.continuous_ofReal.continuousAt,
    (hf.deriv (z : ℂ) (Metric.mem_ball_self hr)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt⟩

/-- **Real Weierstrass representation for quartic traveling-wave solutions**: if `R : Polynomial ℝ`
has degree `≤ 4`, `U₀` is a simple root of `R`, and `Δ(g₂, g₃) ≠ 0`, then every nonconstant `C^2`
solution `U` of `(U')^2 = R(U)` and `2 U'' = R'(U)` on an open interval `I ⊆ ℝ` admits a period
lattice `L` with invariants `(g₂, g₃)` and a phase constant `z₀ ∈ ℂ` such that
`U(z) = rootWeierstrassMap (R.map (algebraMap ℝ ℂ)) (U₀ : ℂ) L z₀ z` away from `z₀ + L.lattice`
and `U(z) = U₀ ↔ (z : ℂ) - z₀ ∈ L.lattice`. -/
theorem exists_weierstrass_rep_of_quartic_first_integral
    {R : Polynomial ℝ} (hdeg : R.natDegree ≤ 4)
    {U₀ : ℝ} (hroot : R.eval U₀ = 0) (hsimple : R.derivative.eval U₀ ≠ 0)
    (hΔ : weierstrassDiscriminant (quarticWeierstrassG2 R U₀) (quarticWeierstrassG3 R U₀) ≠ 0)
    {I : Set ℝ} (hIopen : IsOpen I) (hIconn : IsPreconnected I)
    {U : ℝ → ℝ} (hUdiff : ContDiffOn ℝ 2 U I)
    (hUnonconst : ¬ ∀ x ∈ I, ∀ y ∈ I, U x = U y)
    (hUode : ∀ z ∈ I, deriv U z ^ 2 = R.eval (U z) ∧
      2 * iteratedDeriv 2 U z = R.derivative.eval (U z)) :
    let Rℂ := R.map (algebraMap ℝ ℂ)
    let U₀ℂ := (U₀ : ℂ)
    ∃ (L : PeriodPair) (z₀ : ℂ),
      L.g₂ = ((quarticWeierstrassG2 R U₀ : ℝ) : ℂ) ∧
      L.g₃ = ((quarticWeierstrassG3 R U₀ : ℝ) : ℂ) ∧
      (∀ z ∈ I, U z ≠ U₀ →
        (z : ℂ) - z₀ ∉ L.lattice ∧
        ℘[L] ((z : ℂ) - z₀) ≠ ((R.derivative.derivative.eval U₀ / 24 : ℝ) : ℂ) ∧
        ((U z : ℝ) : ℂ) = rootWeierstrassMap Rℂ U₀ℂ L z₀ (z : ℂ)) ∧
      (∀ z ∈ I, U z = U₀ ↔ (z : ℂ) - z₀ ∈ L.lattice) := by
  classical
  intro Rℂ U₀ℂ
  have hdegℂ : Rℂ.natDegree ≤ 4 := R.natDegree_map_le.trans hdeg
  have hrootℂ : Rℂ.eval U₀ℂ = 0 := by rw [eval_map_ofReal, hroot, Complex.ofReal_zero]
  have hsimpleℂ : Rℂ.derivative.eval U₀ℂ ≠ 0 := by
    rw [Polynomial.derivative_map, eval_map_ofReal]
    exact Complex.ofReal_ne_zero.mpr hsimple
  have hg₂_eq : quarticWeierstrassG2 Rℂ U₀ℂ = ((quarticWeierstrassG2 R U₀ : ℝ) : ℂ) := by
    simp only [quarticWeierstrassG2_def, Rℂ, U₀ℂ, Polynomial.derivative_map, eval_map_ofReal]
    push_cast; rfl
  have hg₃_eq : quarticWeierstrassG3 Rℂ U₀ℂ = ((quarticWeierstrassG3 R U₀ : ℝ) : ℂ) := by
    simp only [quarticWeierstrassG3_def, Rℂ, U₀ℂ, Polynomial.derivative_map, eval_map_ofReal]
    push_cast; rfl
  have hΔℂ : weierstrassDiscriminant (quarticWeierstrassG2 Rℂ U₀ℂ)
      (quarticWeierstrassG3 Rℂ U₀ℂ) ≠ 0 := by
    rw [hg₂_eq, hg₃_eq, weierstrassDiscriminant_def]
    have hcast : ((quarticWeierstrassG2 R U₀ : ℝ) : ℂ) ^ 3 -
        27 * ((quarticWeierstrassG3 R U₀ : ℝ) : ℂ) ^ 2 =
        ((weierstrassDiscriminant (quarticWeierstrassG2 R U₀)
          (quarticWeierstrassG3 R U₀) : ℝ) : ℂ) := by
      rw [weierstrassDiscriminant_def]; push_cast; rfl
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr hΔ
  rw [weierstrassDiscriminant_def] at hΔℂ
  obtain ⟨L, hg₂, hg₃⟩ := PeriodPair.exists_g₂_g₃_eq hΔℂ
  obtain ⟨z₁, hz₁I, hU₁, _⟩ :=
    exists_nonroot_nonzero_deriv_real hIopen hIconn hUdiff hUnonconst U₀
  set A := Rℂ.derivative.eval U₀ℂ
  set w₀ := Rℂ.derivative.derivative.eval U₀ℂ / 24
  have hw₀_cast : w₀ = ((R.derivative.derivative.eval U₀ / 24 : ℝ) : ℂ) := by
    simp only [w₀, Rℂ, U₀ℂ, Polynomial.derivative_map, eval_map_ofReal]; push_cast; rfl
  set w₁ := A / (4 * ((U z₁ : ℂ) - U₀ℂ)) + w₀
  set p₁ := -A / (4 * ((U z₁ : ℂ) - U₀ℂ) ^ 2) * ((deriv U z₁ : ℝ) : ℂ)
  have hU₁_sub : (U z₁ : ℂ) - U₀ℂ ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_injective.ne hU₁)
  have hode₁ : ((deriv U z₁ : ℝ) : ℂ) ^ 2 = Rℂ.eval (U z₁ : ℂ) := by
    rw [eval_map_ofReal, ← Complex.ofReal_pow, (hUode z₁ hz₁I).1]
  obtain ⟨ζ₁, hζ₁_not, h℘ζ₁, h℘'ζ₁, hw₁_ne, hU₁_inv⟩ :=
    exists_lattice_point_of_quartic_state hdegℂ hrootℂ hsimpleℂ hg₂ hg₃
      (Complex.ofReal_injective.ne hU₁) hode₁
  set z₀ := (z₁ : ℂ) - ζ₁
  set U_map := rootWeierstrassMap Rℂ U₀ℂ L z₀
  let Ω : Set ℂ := {w : ℂ | w - z₀ ∈ L.lattice ∨ ℘[L] (w - z₀) ≠ w₀}
  let U_ext : ℂ → ℂ := fun w ↦ if w - z₀ ∈ L.lattice then U₀ℂ else U_map w
  have hΩ_ana := analyticOnNhd_weierstrassExt hdegℂ hrootℂ hg₂ hg₃ z₀ U_ext
    (fun w hw ↦ by simp only [U_ext, hw, ↓reduceIte])
    (fun w hw ↦ by simp only [U_ext, U_map, hw, ↓reduceIte])
  let A_set : Set ℝ := {z ∈ I | (z : ℂ) ∈ Ω ∧ (U z : ℂ) = U_ext (z : ℂ) ∧
    ((deriv U z : ℝ) : ℂ) = deriv U_ext (z : ℂ)}
  have hz₁_not : (z₁ : ℂ) - z₀ ∉ L.lattice := by
    rw [show (z₁ : ℂ) - z₀ = ζ₁ by ring]; exact hζ₁_not
  have hz₁_Ω : (z₁ : ℂ) ∈ Ω :=
    Or.inr (by rw [show (z₁ : ℂ) - z₀ = ζ₁ by ring, h℘ζ₁]; exact hw₁_ne)
  have hz₁A : z₁ ∈ A_set := by
    refine ⟨hz₁I, hz₁_Ω, ?_, ?_⟩
    · simp only [U_ext, show (z₁ : ℂ) - z₀ = ζ₁ by ring, hζ₁_not, ↓reduceIte, U_map,
        rootWeierstrassMap_def, h℘ζ₁]
      exact hU₁_inv.symm
    · have hev_eq : U_ext =ᶠ[𝓝 (z₁ : ℂ)] U_map := by
        have h1 : IsOpen {ζ : ℂ | ζ - z₀ ∉ L.lattice} :=
          L.isClosed_lattice.isOpen_compl.preimage (continuous_id.sub continuous_const)
        obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp h1 (z₁ : ℂ) hz₁_not
        refine Metric.eventually_nhds_iff.mpr ⟨ρ, hρ, fun η hη ↦ ?_⟩
        have hη_not : η - z₀ ∉ L.lattice := hρ_sub hη
        simp only [U_ext, hη_not, ↓reduceIte, U_map]
      have h℘_ne : ℘[L] ((z₁ : ℂ) - z₀) ≠ w₀ := by
        rw [show (z₁ : ℂ) - z₀ = ζ₁ by ring, h℘ζ₁]; exact hw₁_ne
      rw [hev_eq.deriv_eq, deriv_rootWeierstrassMap_eq Rℂ U₀ℂ L hz₁_not h℘_ne,
        show (z₁ : ℂ) - z₀ = ζ₁ by ring, h℘ζ₁, h℘'ζ₁]
      have hw_sub : w₁ - w₀ = A / (4 * ((U z₁ : ℂ) - U₀ℂ)) := by
        simp only [w₁, add_sub_cancel_right]
      dsimp only [w₀] at hw_sub
      rw [hw_sub]
      have hAℂ : A ≠ 0 := hsimpleℂ
      field_simp [hAℂ, hU₁_sub]; ring
  have hA_open : IsOpen A_set := by
    rw [Metric.isOpen_iff]
    intro z hzA
    obtain ⟨_, s, hs_nhds, hs_lip⟩ :=
      hasStrictFDerivAt_quarticPhaseVec Rℂ ((U z : ℂ), ((deriv U z : ℝ) : ℂ))
    obtain ⟨rI, hrI, hrI_sub⟩ := Metric.isOpen_iff.mp hIopen z hzA.1
    obtain ⟨rΩ, hrΩ, hrΩ_sub, hUext_ana, hUext_ode⟩ := hΩ_ana (z : ℂ) hzA.2.1
    obtain ⟨hU_cont, hdU_cont⟩ := continuousAt_ofReal_deriv hIopen hUdiff hzA.1
    obtain ⟨hUext_cont, hdUext_cont⟩ := continuousAt_comp_ofReal hrΩ hUext_ana
    have hd1 : ContDiffOn ℝ 1 (deriv U) (Metric.ball z rI) :=
      contDiffOn_deriv_ball (hUdiff.mono hrI_sub)
    have hpair2_ev : ∀ᶠ t : ℝ in 𝓝 z, (U_ext (t : ℂ), deriv U_ext (t : ℂ)) ∈ s := by
      refine (hUext_cont.prodMk hdUext_cont).eventually ?_
      change s ∈ 𝓝 (U_ext (z : ℂ), deriv U_ext (z : ℂ))
      rw [← hzA.2.2.1, ← hzA.2.2.2]
      exact hs_nhds
    obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.mp
      (((hU_cont.prodMk hdU_cont).eventually hs_nhds).and hpair2_ev)
    set ρ := min r (min rI rΩ)
    have hρ : 0 < ρ := lt_min hr (lt_min hrI hrΩ)
    refine ⟨ρ, hρ, fun t ht ↦ ?_⟩
    have ht_I : t ∈ I :=
      hrI_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) ht)
    have ht_Ω : (t : ℂ) ∈ Ω := hrΩ_sub (real_mem_ball_of_dist_lt
      (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) ht))
    refine ⟨ht_I, ht_Ω, ?_⟩
    have hmem_ball : ∀ τ ∈ Ioo (z - ρ) (z + ρ), τ ∈ Metric.ball z ρ := fun τ hτ ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hsol1 : ∀ τ ∈ Ioo (z - ρ) (z + ρ),
        HasDerivAt (fun ξ : ℝ ↦ ((U ξ : ℂ), ((deriv U ξ : ℝ) : ℂ)))
          (((deriv U τ : ℝ) : ℂ), (1 / 2 : ℂ) * Rℂ.derivative.eval (U τ : ℂ)) τ ∧
        ((U τ : ℂ), ((deriv U τ : ℝ) : ℂ)) ∈ s := by
      intro τ hτ
      have hτ_ball := hmem_ball τ hτ
      have hτ_rI : τ ∈ Metric.ball z rI :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hτ_ball
      have hda := (hUdiff.differentiableOn (by norm_num)).differentiableAt
        (hIopen.mem_nhds (hrI_sub hτ_rI))
      have hdda := (hd1.differentiableOn (by norm_num)).differentiableAt
        (Metric.isOpen_ball.mem_nhds hτ_rI)
      have hd2_c : HasDerivAt (fun ξ : ℝ ↦ ((deriv U ξ : ℝ) : ℂ))
          ((1 / 2 : ℂ) * Rℂ.derivative.eval (U τ : ℂ)) τ := by
        have h1 : ((2 * iteratedDeriv 2 U τ : ℝ) : ℂ) = Rℂ.derivative.eval (U τ : ℂ) := by
          rw [Polynomial.derivative_map, eval_map_ofReal, (hUode τ (hrI_sub hτ_rI)).2]
        push_cast at h1
        rw [show ((1 / 2 : ℂ) * Rℂ.derivative.eval (U τ : ℂ)) =
          ((deriv (deriv U) τ : ℝ) : ℂ) by
            rw [show deriv (deriv U) τ = iteratedDeriv 2 U τ by
              rw [iteratedDeriv_succ, iteratedDeriv_one]]
            linear_combination -h1 / 2]
        exact hdda.hasDerivAt.ofReal_comp
      exact ⟨hda.hasDerivAt.ofReal_comp.prodMk hd2_c,
        (hr_ball (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _) hτ_ball))).1⟩
    have hsol2 : ∀ τ ∈ Ioo (z - ρ) (z + ρ),
        HasDerivAt (fun ξ : ℝ ↦ (U_ext (ξ : ℂ), deriv U_ext (ξ : ℂ)))
          (deriv U_ext (τ : ℂ), (1 / 2 : ℂ) * Rℂ.derivative.eval (U_ext (τ : ℂ))) τ ∧
        (U_ext (τ : ℂ), deriv U_ext (τ : ℂ)) ∈ s := by
      intro τ hτ
      have hτ_ball := hmem_ball τ hτ
      have hτ_Ω : (τ : ℂ) ∈ Metric.ball (z : ℂ) rΩ :=
        real_mem_ball_of_dist_lt
          (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hτ_ball)
      have hana_τ := hUext_ana (τ : ℂ) hτ_Ω
      have hd2_c : HasDerivAt (fun ξ : ℝ ↦ deriv U_ext (ξ : ℂ))
          ((1 / 2 : ℂ) * Rℂ.derivative.eval (U_ext (τ : ℂ))) τ := by
        rw [show (1 / 2 : ℂ) * Rℂ.derivative.eval (U_ext (τ : ℂ)) =
          deriv (deriv U_ext) (τ : ℂ) by
            rw [show deriv (deriv U_ext) (τ : ℂ) = iteratedDeriv 2 U_ext (τ : ℂ) by
              rw [iteratedDeriv_succ, iteratedDeriv_one]]
            linear_combination -(hUext_ode (τ : ℂ) hτ_Ω).2 / 2]
        exact hana_τ.deriv.differentiableAt.hasDerivAt.comp_ofReal
      exact ⟨hana_τ.differentiableAt.hasDerivAt.comp_ofReal.prodMk hd2_c,
        (hr_ball (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _) hτ_ball))).2⟩
    have heq := ODE_solution_unique_of_mem_Ioo (fun _ _ ↦ hs_lip)
      (⟨by linarith, by linarith⟩ : z ∈ Ioo (z - ρ) (z + ρ)) hsol1 hsol2
      (Prod.ext hzA.2.2.1 hzA.2.2.2)
    have ht_Ioo : t ∈ Ioo (z - ρ) (z + ρ) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨congrArg Prod.fst (heq ht_Ioo), congrArg Prod.snd (heq ht_Ioo)⟩
  have hA_closed : ∀ z ∈ I, z ∈ closure A_set → z ∈ A_set := by
    intro z hzI hz_cl
    obtain ⟨hUc, hdU_cont⟩ := continuousAt_ofReal_deriv hIopen hUdiff hzI
    have hz_Ω : (z : ℂ) ∈ Ω := by
      by_contra hz_notΩ
      simp only [Ω, Set.mem_ofPred_eq, not_or, not_ne_iff] at hz_notΩ
      obtain ⟨hz_notlat, hz_w0⟩ := hz_notΩ
      have h1 : IsOpen {ζ : ℂ | ζ - z₀ ∉ L.lattice} :=
        L.isClosed_lattice.isOpen_compl.preimage (continuous_id.sub continuous_const)
      obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp h1 (z : ℂ) hz_notlat
      obtain ⟨t, ht_mem, ht_lim⟩ := exists_seq_tendsto_of_closure hz_cl r₀ hr₀
      have hprod_lim : Tendsto
          (fun n ↦ ((U (t n) : ℂ) - U₀ℂ) * (4 * (℘[L] ((t n : ℂ) - z₀) - w₀))) atTop
          (𝓝 (((U z : ℂ) - U₀ℂ) * (4 * (℘[L] ((z : ℂ) - z₀) - w₀)))) := by
        have h℘_lim : Tendsto (fun ξ : ℝ ↦ ℘[L] ((ξ : ℂ) - z₀)) (𝓝 z)
            (𝓝 (℘[L] ((z : ℂ) - z₀))) :=
          (L.analyticOnNhd_weierstrassP ((z : ℂ) - z₀) hz_notlat).continuousAt.tendsto.comp
            (Complex.continuous_ofReal.continuousAt.sub continuousAt_const)
        exact ((hUc.tendsto.comp ht_lim).sub tendsto_const_nhds).mul
          (((h℘_lim.comp ht_lim).sub tendsto_const_nhds).const_mul 4)
      have hprod_const : ∀ n,
          ((U (t n) : ℂ) - U₀ℂ) * (4 * (℘[L] ((t n : ℂ) - z₀) - w₀)) = A := by
        intro n
        have htn_notlat : (t n : ℂ) - z₀ ∉ L.lattice :=
          hr₀_sub (real_mem_ball_of_dist_lt (ht_mem n).2)
        have htn_℘ : ℘[L] ((t n : ℂ) - z₀) ≠ w₀ := (ht_mem n).1.2.1.resolve_left htn_notlat
        have htn_eq : (U (t n) : ℂ) = U_map (t n : ℂ) := by
          have heq := (ht_mem n).1.2.2.1
          simpa only [U_ext, htn_notlat, ↓reduceIte, U_map] using heq
        rw [htn_eq]
        simp only [U_map, rootWeierstrassMap_def, A, w₀]
        have hden_n : 4 * (℘[L] ((t n : ℂ) - z₀) - Rℂ.derivative.derivative.eval U₀ℂ / 24) ≠ 0 :=
          mul_ne_zero (by norm_num) (sub_ne_zero.mpr htn_℘)
        rw [add_sub_cancel_left, div_mul_cancel₀ _ hden_n]
      simp only [hprod_const, tendsto_const_nhds_iff, hz_w0, sub_self, mul_zero] at hprod_lim
      exact hsimpleℂ hprod_lim
    obtain ⟨rΩ, hrΩ, _, hUext_ana, _⟩ := hΩ_ana (z : ℂ) hz_Ω
    obtain ⟨t, ht_mem, ht_lim⟩ := exists_seq_tendsto_of_closure hz_cl 1 one_pos
    obtain ⟨hUext_cont, hdUext_cont⟩ := continuousAt_comp_ofReal hrΩ hUext_ana
    have hU_eq : (U z : ℂ) = U_ext (z : ℂ) :=
      tendsto_nhds_unique (hUc.tendsto.comp ht_lim)
        ((hUext_cont.tendsto.comp ht_lim).congr (fun n ↦ (ht_mem n).1.2.2.1.symm))
    have hdU_eq : ((deriv U z : ℝ) : ℂ) = deriv U_ext (z : ℂ) :=
      tendsto_nhds_unique (hdU_cont.tendsto.comp ht_lim)
        ((hdUext_cont.tendsto.comp ht_lim).congr (fun n ↦ (ht_mem n).1.2.2.2.symm))
    exact ⟨hzI, hz_Ω, hU_eq, hdU_eq⟩
  have hI_sub_A : I ⊆ A_set := by
    intro z hzI
    by_contra hzA
    obtain ⟨w, -, hwA, hw_not⟩ := hIconn A_set (closure A_set)ᶜ hA_open
      isClosed_closure.isOpen_compl
      (fun x hx ↦ by_cases (fun h ↦ Or.inl (hA_closed x hx h)) Or.inr)
      ⟨z₁, hz₁I, hz₁A⟩ ⟨z, hzI, fun hzcl ↦ hzA (hA_closed z hzI hzcl)⟩
    exact hw_not (subset_closure hwA)
  have hlat_iff : ∀ z ∈ I, (z : ℂ) - z₀ ∈ L.lattice → U z = U₀ := by
    intro z hzI hmem
    have heq := (hI_sub_A hzI).2.2.1
    simp only [U_ext, hmem, ↓reduceIte] at heq
    exact Complex.ofReal_injective heq
  have hmap_eq : ∀ z ∈ I, (z : ℂ) - z₀ ∉ L.lattice → (U z : ℂ) = U_map (z : ℂ) := by
    intro z hzI hnot
    have heq := (hI_sub_A hzI).2.2.1
    simpa only [U_ext, hnot, ↓reduceIte, U_map] using heq
  refine ⟨L, z₀, hg₂.trans hg₂_eq, hg₃.trans hg₃_eq, fun z hzI hUz ↦ ?_, fun z hzI ↦ ?_⟩
  · have hlat : (z : ℂ) - z₀ ∉ L.lattice := mt (hlat_iff z hzI) hUz
    exact ⟨hlat, hw₀_cast ▸ (hI_sub_A hzI).2.1.resolve_left hlat, hmap_eq z hzI hlat⟩
  · refine ⟨fun hUz ↦ ?_, hlat_iff z hzI⟩
    by_contra hlat
    have heq := hmap_eq z hzI hlat
    simp only [U_map, rootWeierstrassMap_def, hUz, U₀ℂ, left_eq_add, div_eq_zero_iff] at heq
    rcases heq with hA0 | hden0
    · exact hsimpleℂ hA0
    · exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr ((hI_sub_A hzI).2.1.resolve_left hlat))
        hden0

/-- **Local real Weierstrass representation**: if `R : Polynomial ℝ` has degree `≤ 4`, `U₀` is a
simple root of `R`, `Δ(g₂, g₃) ≠ 0`, and `U` is a `C^2` solution of `(U')^2 = R(U)` on an open
interval `I` with `deriv U z₁ ≠ 0` at `z₁ ∈ I`, then on an open subinterval `J ⊆ I` containing
`z₁`, `U` agrees with `rootWeierstrassMap (R.map (algebraMap ℝ ℂ)) (U₀ : ℂ) L z₀`. -/
theorem exists_local_weierstrass_rep_of_quartic_ode
    {R : Polynomial ℝ} (hdeg : R.natDegree ≤ 4)
    {U₀ : ℝ} (hroot : R.eval U₀ = 0) (hsimple : R.derivative.eval U₀ ≠ 0)
    (hΔ : weierstrassDiscriminant (quarticWeierstrassG2 R U₀) (quarticWeierstrassG3 R U₀) ≠ 0)
    {I : Set ℝ} (hIopen : IsOpen I)
    {U : ℝ → ℝ} (hUdiff : ContDiffOn ℝ 2 U I)
    (hUode : ∀ z ∈ I, deriv U z ^ 2 = R.eval (U z))
    {z₁ : ℝ} (hz₁I : z₁ ∈ I) (hdU₁ : deriv U z₁ ≠ 0) :
    let Rℂ := R.map (algebraMap ℝ ℂ)
    let U₀ℂ := (U₀ : ℂ)
    ∃ (J : Set ℝ) (L : PeriodPair) (z₀ : ℂ),
      IsOpen J ∧ IsPreconnected J ∧ z₁ ∈ J ∧ J ⊆ I ∧
      L.g₂ = ((quarticWeierstrassG2 R U₀ : ℝ) : ℂ) ∧
      L.g₃ = ((quarticWeierstrassG3 R U₀ : ℝ) : ℂ) ∧
      (∀ z ∈ J, U z ≠ U₀ →
        (z : ℂ) - z₀ ∉ L.lattice ∧
        ℘[L] ((z : ℂ) - z₀) ≠ ((R.derivative.derivative.eval U₀ / 24 : ℝ) : ℂ) ∧
        ((U z : ℝ) : ℂ) = rootWeierstrassMap Rℂ U₀ℂ L z₀ (z : ℂ)) ∧
      (∀ z ∈ J, U z = U₀ ↔ (z : ℂ) - z₀ ∈ L.lattice) := by
  obtain ⟨r₀, hr₀, hr₀I⟩ := Metric.isOpen_iff.mp hIopen z₁ hz₁I
  have hd1 := contDiffOn_deriv_ball (hUdiff.mono hr₀I)
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp
    (hd1.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_ne)
    z₁ ⟨Metric.mem_ball_self hr₀, hdU₁⟩
  set J := Metric.ball z₁ r
  have hJI : J ⊆ I := fun z hz ↦ hr₀I (hr_sub hz).1
  have hJnonconst : ¬ ∀ x ∈ J, ∀ y ∈ J, U x = U y := fun hconst ↦ by
    have hev : U =ᶠ[𝓝 z₁] fun _ ↦ U z₁ :=
      Metric.eventually_nhds_iff.mpr ⟨r, hr, fun z hz ↦ hconst z hz z₁ (Metric.mem_ball_self hr)⟩
    rw [hev.deriv_eq, deriv_const] at hdU₁
    exact hdU₁ rfl
  have hJode : ∀ z ∈ J, deriv U z ^ 2 = R.eval (U z) ∧
      2 * iteratedDeriv 2 U z = R.derivative.eval (U z) := by
    intro z hzJ
    have hzI := hJI hzJ
    refine ⟨hUode z hzI, ?_⟩
    have hda := (hUdiff.differentiableOn (by norm_num)).differentiableAt (hIopen.mem_nhds hzI)
    have hdda := (hd1.differentiableOn (by norm_num)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hr_sub hzJ).1)
    have hL : HasDerivAt (fun ξ ↦ deriv U ξ ^ 2) (2 * deriv U z * iteratedDeriv 2 U z) z := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      convert hdda.hasDerivAt.pow 2 using 1; ring
    have hR := (R.hasDerivAt (U z)).comp z hda.hasDerivAt
    have hev : (fun ξ ↦ R.eval (U ξ)) =ᶠ[𝓝 z] fun ξ ↦ deriv U ξ ^ 2 :=
      eventually_of_mem (hIopen.mem_nhds hzI) fun ξ hξ ↦ (hUode ξ hξ).symm
    have huniq := (hR.congr_of_eventuallyEq hev.symm).unique hL
    have hmul : deriv U z * (2 * iteratedDeriv 2 U z - R.derivative.eval (U z)) = 0 := by
      linear_combination -huniq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (hr_sub hzJ).2)
  obtain ⟨L, z₀, hg₂, hg₃, hrep, hlat⟩ := exists_weierstrass_rep_of_quartic_first_integral
    hdeg hroot hsimple hΔ Metric.isOpen_ball (convex_ball z₁ r).isPreconnected
    (hUdiff.mono hJI) hJnonconst hJode
  exact ⟨J, L, z₀, Metric.isOpen_ball, (convex_ball z₁ r).isPreconnected,
    Metric.mem_ball_self hr, hJI, hg₂, hg₃, hrep, hlat⟩

end RealWeierstrassRepresentation

end Papers.arxiv_2609_12006
