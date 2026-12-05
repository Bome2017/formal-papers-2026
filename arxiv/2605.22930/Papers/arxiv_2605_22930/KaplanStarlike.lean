module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalini Rana, Naveen Kumar Jain, "Sharp
   Bohr-Type inequalities for certain classes of close-to-convex functions", arXiv:2605.22930,
   https://arxiv.org/abs/2605.22930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22930.Basic

import PaperLib.Analysis.UnivalentFunctions.Starlike
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Starlike Radial Preimage Path Lifting

Constructs the continuous radial preimage path `γ(t) = G₁⁻¹(t G₁(z))` on `[0, 1]` for any
normalized starlike function `G₁ ∈ Complex.IsStarlikeOfOrder 0` and nonzero `z ∈ Metric.ball 0 1`
(`exists_starlike_radial_lift`), proving `γ 0 = 0`, `γ 1 = z`, `G₁ (γ t) = (t : ℂ) * G₁ z`,
`‖γ t‖ ≤ ‖z‖`, and differentiability `HasDerivAt γ (G₁ z / deriv G₁ (γ t)) t` on `(0, 1)`.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval Real

namespace Papers.arxiv_2605_22930

section StarlikeRadialLift

private lemma hasDerivAt_norm_sq_of_hasDerivAt {u : ℝ → ℂ} {u' : ℂ} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s : ℝ ↦ ‖u s‖ ^ 2) (2 * ((starRingEnd ℂ) (u t) * u').re) t := by
  have hsq_eq : (fun s : ℝ ↦ ‖u s‖ ^ 2) = fun s : ℝ ↦ (u s).re ^ 2 + (u s).im ^ 2 := by
    ext s
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hsq_eq]
  have hre : HasDerivAt (fun s : ℝ ↦ (u s).re) u'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him : HasDerivAt (fun s : ℝ ↦ (u s).im) u'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu
  have h1 := (hre.pow 2).add (him.pow 2)
  refine h1.congr_deriv ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma lift_unique_on_Icc_sub {G₁ : ℂ → ℂ}
    (hG₁_diff : DifferentiableOn ℂ G₁ (Metric.ball 0 1))
    (hG₁'_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv G₁ w ≠ 0)
    {a b : ℝ} (hab : a ≤ b) {w_end : ℂ} {γ₁ γ₂ : ℝ → ℂ}
    (hγ₁_cont : ContinuousOn γ₁ (Set.Icc a b))
    (hγ₂_cont : ContinuousOn γ₂ (Set.Icc a b))
    (hγ₁_ball : ∀ u ∈ Set.Icc a b, γ₁ u ∈ Metric.ball (0 : ℂ) 1)
    (hb_eq : γ₁ b = γ₂ b)
    (hGγ₁ : ∀ u ∈ Set.Icc a b, G₁ (γ₁ u) = (u : ℂ) * w_end)
    (hGγ₂ : ∀ u ∈ Set.Icc a b, G₁ (γ₂ u) = (u : ℂ) * w_end) :
    ∀ u ∈ Set.Icc a b, γ₁ u = γ₂ u := by
  let I := ↥(Set.Icc a b)
  let g₁ : I → ℂ := fun t ↦ γ₁ t.1
  let g₂ : I → ℂ := fun t ↦ γ₂ t.1
  have hg₁_cont : Continuous g₁ := continuousOn_iff_continuous_domRestrict.mp hγ₁_cont
  have hg₂_cont : Continuous g₂ := continuousOn_iff_continuous_domRestrict.mp hγ₂_cont
  let E : Set I := {t | g₁ t = g₂ t}
  have hE_closed : IsClosed E := isClosed_eq hg₁_cont hg₂_cont
  have hE_open : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hx_mem : g₁ t ∈ Metric.ball (0 : ℂ) 1 := hγ₁_ball t.1 t.2
    have hstrict :=
      (hG₁_diff.analyticAt (isOpen_ball.mem_nhds hx_mem)).hasStrictDerivAt.hasStrictFDerivAt_equiv
        (hG₁'_ne (g₁ t) hx_mem)
    let e := hstrict.toOpenPartialHomeomorph G₁
    have hx_src : g₁ t ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
    have hx_src2 : g₂ t ∈ e.source := ht ▸ hx_src
    have hnhds1 : g₁ ⁻¹' e.source ∈ 𝓝 t :=
      hg₁_cont.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx_src)
    have hnhds2 : g₂ ⁻¹' e.source ∈ 𝓝 t :=
      hg₂_cont.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx_src2)
    filter_upwards [hnhds1, hnhds2] with u hu1 hu2
    change g₁ u = g₂ u
    have hfeq : e (g₁ u) = e (g₂ u) := by
      change G₁ (γ₁ u.1) = G₁ (γ₂ u.1)
      rw [hGγ₁ u.1 u.2, hGγ₂ u.1 u.2]
    exact e.injOn hu1 hu2 hfeq
  have : PreconnectedSpace I := Subtype.preconnectedSpace (convex_Icc a b).isPreconnected
  have hE_univ : E = Set.univ :=
    (isClopen_iff.mp ⟨hE_closed, hE_open⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨⟨b, right_mem_Icc.mpr hab⟩, hb_eq⟩)
  intro u hu
  have hmem : (⟨u, hu⟩ : I) ∈ E := by rw [hE_univ]; exact trivial
  exact hmem

private lemma starlike_lift_deriv_and_norm_le {G₁ : ℂ → ℂ}
    (hG₁_star : Complex.IsStarlikeOfOrder 0 G₁)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz_ne : z ≠ 0)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {γ : ℝ → ℂ}
    (hγ_cont : ContinuousOn γ (Set.Icc a 1))
    (hγ_ball : ∀ u ∈ Set.Icc a 1, γ u ∈ Metric.ball (0 : ℂ) 1)
    (hγ1 : γ 1 = z)
    (hGγ : ∀ u ∈ Set.Icc a 1, G₁ (γ u) = (u : ℂ) * G₁ z) :
    (∀ u ∈ Set.Ioo a 1, HasDerivAt γ (G₁ z / deriv G₁ (γ u)) u) ∧
      ∀ u ∈ Set.Icc a 1, ‖γ u‖ ≤ ‖z‖ := by
  have hG₁_norm : Complex.IsNormalizedAnalytic G₁ :=
    (Complex.isStarlikeOfOrder_zero_iff.mp hG₁_star).1
  have hG₁_diff : DifferentiableOn ℂ G₁ (Metric.ball 0 1) := hG₁_norm.differentiableOn
  have hG₁_inj : Set.InjOn G₁ (Metric.ball 0 1) := (hG₁_star.isSchlicht le_rfl).injOn
  have hG₁'_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv G₁ w ≠ 0 :=
    fun _ hw ↦ hG₁_star.deriv_ne_zero le_rfl hw
  have hGz_ne : G₁ z ≠ 0 := fun h0 ↦
    hz_ne (hG₁_inj hz (mem_ball_self one_pos) (h0.trans hG₁_norm.map_zero.symm))
  have hγ_deriv : ∀ u ∈ Set.Ioo a 1, HasDerivAt γ (G₁ z / deriv G₁ (γ u)) u := by
    intro u hu
    have hu_icc : u ∈ Set.Icc a 1 := ⟨hu.1.le, hu.2.le⟩
    have hx_mem : γ u ∈ Metric.ball (0 : ℂ) 1 := hγ_ball u hu_icc
    have hstrict :=
      (hG₁_diff.analyticAt (isOpen_ball.mem_nhds hx_mem)).hasStrictDerivAt.hasStrictFDerivAt_equiv
        (hG₁'_ne (γ u) hx_mem)
    let e := hstrict.toOpenPartialHomeomorph G₁
    have hx_src : γ u ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
    have hfx_tgt : G₁ (γ u) ∈ e.target := e.map_source hx_src
    have he_u : e.symm ((u : ℂ) * G₁ z) = γ u := by
      rw [← hGγ u hu_icc]
      exact e.left_inv hx_src
    have hinv_cont : ContinuousAt e.symm ((u : ℂ) * G₁ z) := by
      rw [← hGγ u hu_icc]
      exact e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hfx_tgt)
    have hf_at : HasDerivAt G₁ (deriv G₁ (γ u)) (e.symm ((u : ℂ) * G₁ z)) := by
      rw [he_u]
      exact (hG₁_diff.differentiableAt (isOpen_ball.mem_nhds hx_mem)).hasDerivAt
    have hev_f : ∀ᶠ y in 𝓝 ((u : ℂ) * G₁ z), G₁ (e.symm y) = y := by
      rw [← hGγ u hu_icc]
      filter_upwards [e.open_target.mem_nhds hfx_tgt] with y hy
      exact e.right_inv hy
    have hinv_at : HasDerivAt e.symm (deriv G₁ (γ u))⁻¹ ((u : ℂ) * G₁ z) :=
      HasDerivAt.of_local_left_inverse hinv_cont hf_at (hG₁'_ne (γ u) hx_mem) hev_f
    have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * G₁ z) (G₁ z) u := by
      simpa using (hasDerivAt_id u).ofReal_comp.mul_const (G₁ z)
    have hcomp : HasDerivAt (fun t : ℝ ↦ e.symm ((t : ℂ) * G₁ z)) (G₁ z / deriv G₁ (γ u)) u := by
      refine (hinv_at.comp u hline).congr_deriv ?_
      rw [div_eq_mul_inv, mul_comm]
    have hev_γ : (fun t : ℝ ↦ e.symm ((t : ℂ) * G₁ z)) =ᶠ[𝓝 u] γ := by
      have hnhds_icc : Set.Icc a 1 ∈ 𝓝 u :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hu) Set.Ioo_subset_Icc_self
      have hnhds_src : γ ⁻¹' e.source ∈ 𝓝 u :=
        (hγ_cont.continuousAt hnhds_icc).preimage_mem_nhds (e.open_source.mem_nhds hx_src)
      filter_upwards [hnhds_icc, hnhds_src] with t ht_icc ht_src
      have hleft := e.left_inv ht_src
      change e.symm (G₁ (γ t)) = γ t at hleft
      rwa [hGγ t ht_icc] at hleft
    exact hcomp.congr_of_eventuallyEq hev_γ.symm
  refine ⟨hγ_deriv, fun u hu ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ ‖γ t‖ ^ 2
  have hφ_cont : ContinuousOn φ (Set.Icc a 1) := hγ_cont.norm.pow 2
  have hφ_deriv_pos : ∀ t ∈ Set.Ioo a 1, 0 < deriv φ t := by
    intro t ht
    have ht_icc : t ∈ Set.Icc a 1 := ⟨ht.1.le, ht.2.le⟩
    have ht_pos : 0 < t := ha0.trans ht.1
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hγt_ball : γ t ∈ Metric.ball (0 : ℂ) 1 := hγ_ball t ht_icc
    have hγt_ne : γ t ≠ 0 := fun h0 ↦ by
      have h1 := hGγ t ht_icc
      rw [h0, hG₁_norm.map_zero] at h1
      exact mul_ne_zero ht_ne hGz_ne h1.symm
    have hhd := hasDerivAt_norm_sq_of_hasDerivAt (hγ_deriv t ht)
    rw [hhd.deriv]
    have hstar_pos : 0 < (γ t * deriv G₁ (γ t) / G₁ (γ t)).re := by
      have hgt := (Complex.isStarlikeOfOrder_zero_iff.mp hG₁_star).2.2 (γ t) hγt_ball
      rwa [(hG₁_star.isSchlicht le_rfl).logDerivNormalized_eq_mul_deriv_div hγt_ball hγt_ne] at hgt
    have hinv_pos : 0 < (G₁ (γ t) / (γ t * deriv G₁ (γ t))).re := by
      have h1 : G₁ (γ t) / (γ t * deriv G₁ (γ t)) = (γ t * deriv G₁ (γ t) / G₁ (γ t))⁻¹ := by
        rw [inv_div]
      rw [h1, Complex.inv_re]
      refine div_pos hstar_pos (Complex.normSq_pos.mpr fun h0 ↦ ?_)
      rw [h0, Complex.zero_re] at hstar_pos
      exact lt_irrefl 0 hstar_pos
    have hprod_eq : (starRingEnd ℂ) (γ t) * (G₁ z / deriv G₁ (γ t)) =
        ((‖γ t‖ ^ 2 / t : ℝ) : ℂ) * (G₁ (γ t) / (γ t * deriv G₁ (γ t))) := by
      have hG_eq : G₁ z = G₁ (γ t) / (t : ℂ) := by
        rw [hGγ t ht_icc, mul_div_cancel_left₀ _ ht_ne]
      have hconj_mul : (starRingEnd ℂ) (γ t) * γ t = ((‖γ t‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hG_eq, Complex.ofReal_div]
      calc (starRingEnd ℂ) (γ t) * (G₁ (γ t) / (t : ℂ) / deriv G₁ (γ t))
          = ((starRingEnd ℂ) (γ t) * γ t / (t : ℂ)) * (G₁ (γ t) / (γ t * deriv G₁ (γ t))) := by
              field_simp [ht_ne, hγt_ne, hG₁'_ne (γ t) hγt_ball]
        _ = ((‖γ t‖ ^ 2 : ℝ) : ℂ) / (t : ℂ) * (G₁ (γ t) / (γ t * deriv G₁ (γ t))) := by
              rw [hconj_mul]
    rw [hprod_eq, Complex.re_ofReal_mul]
    exact mul_pos zero_lt_two (mul_pos (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hγt_ne)) ht_pos)
      hinv_pos)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a 1) hφ_cont
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (hasDerivAt_norm_sq_of_hasDerivAt
        (hγ_deriv t ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht; exact (hφ_deriv_pos t ht).le)
  have hsq_le : ‖γ u‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    have hle := hmono hu ⟨ha1, le_rfl⟩ hu.2
    dsimp [φ] at hle
    rwa [hγ1] at hle
  nlinarith [norm_nonneg (γ u), norm_nonneg z]

/-- **Starlike radial preimage path:** for `G₁ ∈ Complex.IsStarlikeOfOrder 0` and nonzero
`z ∈ Metric.ball (0 : ℂ) 1`, constructs the continuous radial preimage `γ : ℝ → ℂ` on `[0, 1]`
satisfying `γ 0 = 0`, `γ 1 = z`, `G₁ (γ t) = (t : ℂ) * G₁ z`, `‖γ t‖ ≤ ‖z‖`, and
`HasDerivAt γ (G₁ z / deriv G₁ (γ t)) t` on `(0, 1)`. -/
theorem exists_starlike_radial_lift {G₁ : ℂ → ℂ} (hG₁_star : Complex.IsStarlikeOfOrder 0 G₁)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz_ne : z ≠ 0) :
    ∃ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = 0 ∧ γ 1 = z ∧
      (∀ t ∈ Set.Icc 0 1, G₁ (γ t) = (t : ℂ) * G₁ z) ∧
      (∀ t ∈ Set.Icc 0 1, ‖γ t‖ ≤ ‖z‖) ∧
      (∀ t ∈ Set.Ioo 0 1, HasDerivAt γ (G₁ z / deriv G₁ (γ t)) t) := by
  classical
  have hG₁_norm : Complex.IsNormalizedAnalytic G₁ :=
    (Complex.isStarlikeOfOrder_zero_iff.mp hG₁_star).1
  have hG₁_diff : DifferentiableOn ℂ G₁ (Metric.ball 0 1) := hG₁_norm.differentiableOn
  have hG₁_inj : Set.InjOn G₁ (Metric.ball 0 1) := (hG₁_star.isSchlicht le_rfl).injOn
  have hG₁'_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv G₁ w ≠ 0 :=
    fun _ hw ↦ hG₁_star.deriv_ne_zero le_rfl hw
  let r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz_ne
  have hr_lt1 : r < 1 := mem_ball_zero_iff.mp hz
  let K : Set ℂ := Metric.closedBall (0 : ℂ) r
  have hK_sub : K ⊆ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hr_lt1
  let w_end : ℂ := G₁ z
  have hw_end_ne : w_end ≠ 0 := fun h0 ↦
    hz_ne (hG₁_inj hz (mem_ball_self one_pos) (h0.trans hG₁_norm.map_zero.symm))
  have hw_end_pos : 0 < ‖w_end‖ := norm_pos_iff.mpr hw_end_ne
  let S : Set ℝ := {a ∈ Set.Ioc (0 : ℝ) 1 | ∃ γ : ℝ → ℂ,
    ContinuousOn γ (Set.Icc a 1) ∧ γ 1 = z ∧
      (∀ u ∈ Set.Icc a 1, γ u ∈ K) ∧ ∀ u ∈ Set.Icc a 1, G₁ (γ u) = (u : ℂ) * w_end}
  have hS1 : (1 : ℝ) ∈ S := by
    refine ⟨⟨zero_lt_one, le_rfl⟩, fun _ ↦ z, continuousOn_const, rfl,
      fun _ _ ↦ by rw [mem_closedBall_zero_iff], fun u hu ↦ ?_⟩
    have hu1 : u = 1 := le_antisymm hu.2 hu.1
    subst hu1; simp [w_end]
  have hSbdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1.le⟩
  let a₀ : ℝ := sInf S
  have ha₀_mem_Icc : a₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csInf ⟨1, hS1⟩ fun _ hs ↦ hs.1.1.le, csInf_le hSbdd hS1⟩
  let Γ : ℝ → ℂ := fun u ↦
    if u = 0 then 0
    else if h : ∃ a ∈ S, a ≤ u then (Classical.choose h.choose_spec.1.2) u else 0
  have hΓ_spec : ∀ u ∈ Set.Ioc a₀ 1,
      Γ u ∈ K ∧ G₁ (Γ u) = (u : ℂ) * w_end := by
    intro u hu
    obtain ⟨a, haS, hau⟩ := exists_lt_of_csInf_lt ⟨1, hS1⟩ hu.1
    have hu0 : u ≠ 0 := (ha₀_mem_Icc.1.trans_lt hu.1).ne'
    have hex : ∃ a' ∈ S, a' ≤ u := ⟨a, haS, hau.le⟩
    dsimp [Γ]
    simp only [hu0, ↓reduceIte, hex, ↓reduceDIte]
    set a' := hex.choose
    have ha'S : a' ∈ S := hex.choose_spec.1
    have ha'u : a' ≤ u := hex.choose_spec.2
    set γ := Classical.choose ha'S.2
    have hγ := Classical.choose_spec ha'S.2
    have hu_icc : u ∈ Set.Icc a' 1 := ⟨ha'u, hu.2⟩
    exact ⟨hγ.2.2.1 u hu_icc, hγ.2.2.2 u hu_icc⟩
  have hΓ_cont_ioc : ContinuousOn Γ (Set.Ioc a₀ 1) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    intro t
    obtain ⟨a, haS, hat⟩ := exists_lt_of_csInf_lt ⟨1, hS1⟩ t.2.1
    set γ := Classical.choose haS.2
    have hγ := Classical.choose_spec haS.2
    have hopen : IsOpen {x : ↥(Set.Ioc a₀ 1) | a < x.1} :=
      isOpen_lt continuous_const continuous_subtype_val
    have hev : (fun x : ↥(Set.Ioc a₀ 1) ↦ Γ x.1) =ᶠ[𝓝 t]
        fun x : ↥(Set.Ioc a₀ 1) ↦ γ x.1 := by
      filter_upwards [hopen.mem_nhds hat] with x hx
      have hax : a ≤ x.1 := le_of_lt hx
      have hx0 : x.1 ≠ 0 := (ha₀_mem_Icc.1.trans_lt x.2.1).ne'
      have hex : ∃ a' ∈ S, a' ≤ x.1 := ⟨a, haS, hax⟩
      dsimp [Γ]
      simp only [hx0, ↓reduceIte, hex, ↓reduceDIte]
      set a' := hex.choose
      have ha'S : a' ∈ S := hex.choose_spec.1
      have ha'x : a' ≤ x.1 := hex.choose_spec.2
      set γ' := Classical.choose ha'S.2
      have hγ' := Classical.choose_spec ha'S.2
      let m_a := max a a'
      have hmab : m_a ≤ 1 := max_le haS.1.2 ha'S.1.2
      have hx_ma : x.1 ∈ Set.Icc m_a 1 := ⟨max_le hax ha'x, x.2.2⟩
      exact lift_unique_on_Icc_sub hG₁_diff hG₁'_ne hmab
        (hγ'.1.mono (Set.Icc_subset_Icc_left (le_max_right _ _)))
        (hγ.1.mono (Set.Icc_subset_Icc_left (le_max_left _ _)))
        (fun u hu ↦ hK_sub (hγ'.2.2.1 u ⟨(le_max_right _ _).trans hu.1, hu.2⟩))
        (hγ'.2.1.trans hγ.2.1.symm)
        (fun u hu ↦ hγ'.2.2.2 u ⟨(le_max_right _ _).trans hu.1, hu.2⟩)
        (fun u hu ↦ hγ.2.2.2 u ⟨(le_max_left _ _).trans hu.1, hu.2⟩)
        x.1 hx_ma
    have hγ_sub_cont : ContinuousAt (fun x : ↥(Set.Ioc a₀ 1) ↦ γ x.1) t := by
      have hc : ContinuousOn (fun x : ↥(Set.Ioc a₀ 1) ↦ γ x.1)
          {x : ↥(Set.Ioc a₀ 1) | a < x.1} :=
        hγ.1.comp continuous_subtype_val.continuousOn
          (fun x (hx : a < x.1) ↦ ⟨hx.le, x.2.2⟩)
      exact hc.continuousAt (hopen.mem_nhds hat)
    exact hγ_sub_cont.congr_of_eventuallyEq hev
  have hΓ1 : Γ 1 = z := by
    have hex : ∃ a' ∈ S, a' ≤ (1 : ℝ) := ⟨1, hS1, le_rfl⟩
    dsimp [Γ]
    simp only [one_ne_zero, ↓reduceIte, hex, ↓reduceDIte]
    exact (Classical.choose_spec hex.choose_spec.1.2).2.1
  have ha₀_eq0 : a₀ = 0 := by
    by_contra hne0
    have ha₀_pos : 0 < a₀ := lt_of_le_of_ne ha₀_mem_Icc.1 (Ne.symm hne0)
    by_cases ha₀_eq1 : a₀ = 1
    · have hstrict :=
        (hG₁_diff.analyticAt (isOpen_ball.mem_nhds hz)).hasStrictDerivAt.hasStrictFDerivAt_equiv
          (hG₁'_ne z hz)
      let e := hstrict.toOpenPartialHomeomorph G₁
      have hz_src : z ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
      have hw_tgt : w_end ∈ e.target := e.map_source hz_src
      have hV_open : IsOpen (e '' e.source) :=
        e.isOpen_image_of_subset_source e.open_source Subset.rfl
      have hw_V : w_end ∈ e '' e.source := ⟨z, hz_src, rfl⟩
      have hsymm_cont : ContinuousAt e.symm w_end :=
        e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hw_tgt)
      have hw_symm : e.symm w_end = z := e.left_inv hz_src
      have hnhds_ball : e.symm ⁻¹' Metric.ball (0 : ℂ) 1 ∈ 𝓝 w_end :=
        hsymm_cont.preimage_mem_nhds (by rw [hw_symm]; exact isOpen_ball.mem_nhds hz)
      have hboth : (e '' e.source) ∩ (e.symm ⁻¹' Metric.ball (0 : ℂ) 1) ∈ 𝓝 w_end :=
        Filter.inter_mem (hV_open.mem_nhds hw_V) hnhds_ball
      obtain ⟨δ₀, hδ₀_pos, hδ₀_both⟩ := Metric.mem_nhds_iff.mp hboth
      let a₁ : ℝ := max (1 / 2) (1 - δ₀ / (2 * ‖w_end‖))
      have ha₁_pos : 0 < a₁ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have ha₁_lt1 : a₁ < 1 :=
        max_lt (by norm_num) (by linarith [div_pos hδ₀_pos (by positivity : 0 < 2 * ‖w_end‖)])
      have hseg_both : ∀ u ∈ Set.Icc a₁ 1,
          (u : ℂ) * w_end ∈ (e '' e.source) ∩ (e.symm ⁻¹' Metric.ball (0 : ℂ) 1) := by
        intro u hu
        apply hδ₀_both
        rw [Metric.mem_ball, Complex.dist_eq]
        have hsub : (u : ℂ) * w_end - w_end = ((u - 1 : ℝ) : ℂ) * w_end := by
          push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonpos (sub_nonpos.mpr hu.2),
          neg_sub]
        have hle : 1 - u ≤ δ₀ / (2 * ‖w_end‖) := by
          linarith [hu.1, le_max_right (1 / 2 : ℝ) (1 - δ₀ / (2 * ‖w_end‖))]
        calc (1 - u) * ‖w_end‖ ≤ (δ₀ / (2 * ‖w_end‖)) * ‖w_end‖ :=
              mul_le_mul_of_nonneg_right hle hw_end_pos.le
          _ = δ₀ / 2 := by field_simp [hw_end_pos.ne']
          _ < δ₀ := half_lt_self hδ₀_pos
      have hseg_tgt : ∀ u ∈ Set.Icc a₁ 1, (u : ℂ) * w_end ∈ e.target := by
        intro u hu
        obtain ⟨x, hx, hfx⟩ := (hseg_both u hu).1
        rw [← hfx]; exact e.map_source hx
      let γ₁ : ℝ → ℂ := fun u ↦ e.symm ((u : ℂ) * w_end)
      have hγ₁_cont : ContinuousOn γ₁ (Set.Icc a₁ 1) :=
        e.continuousOn_symm.comp
          (Complex.continuous_ofReal.mul continuous_const).continuousOn hseg_tgt
      have hγ₁1 : γ₁ 1 = z := by
        dsimp [γ₁]; simp only [one_mul]; exact e.left_inv hz_src
      have hGγ₁ : ∀ u ∈ Set.Icc a₁ 1, G₁ (γ₁ u) = (u : ℂ) * w_end :=
        fun u hu ↦ e.right_inv (hseg_tgt u hu)
      have hγ₁_ball : ∀ u ∈ Set.Icc a₁ 1, γ₁ u ∈ Metric.ball (0 : ℂ) 1 :=
        fun u hu ↦ (hseg_both u hu).2
      have hnorm_le := (starlike_lift_deriv_and_norm_le hG₁_star hz hz_ne ha₁_pos ha₁_lt1.le
        hγ₁_cont hγ₁_ball hγ₁1 hGγ₁).2
      have ha₁_mem : a₁ ∈ S :=
        ⟨⟨ha₁_pos, ha₁_lt1.le⟩, γ₁, hγ₁_cont, hγ₁1,
          fun u hu ↦ mem_closedBall_zero_iff.mpr (hnorm_le u hu), hGγ₁⟩
      have hle1 : a₀ ≤ a₁ := csInf_le hSbdd ha₁_mem
      linarith
    · have ha₀_lt1 : a₀ < 1 := lt_of_le_of_ne ha₀_mem_Icc.2 ha₀_eq1
      let u_seq : ℕ → ℝ := fun n ↦ a₀ + (1 - a₀) / ((n + 2 : ℕ) : ℝ)
      have hu_ioc : ∀ n : ℕ, u_seq n ∈ Set.Ioc a₀ 1 := fun n ↦ by
        have hn_pos : (0 : ℝ) < (n + 2 : ℕ) := by positivity
        have h1 : 0 < (1 - a₀) / ((n + 2 : ℕ) : ℝ) := div_pos (sub_pos.mpr ha₀_lt1) hn_pos
        have h2 : (1 - a₀) / ((n + 2 : ℕ) : ℝ) < 1 - a₀ := by
          rw [div_lt_iff₀ hn_pos]
          nlinarith [show (1 : ℝ) < (n + 2 : ℕ) by exact_mod_cast (by omega : 1 < n + 2),
            sub_pos.mpr ha₀_lt1]
        exact ⟨by dsimp [u_seq]; linarith, by dsimp [u_seq]; linarith⟩
      have hu_lim : Tendsto u_seq atTop (𝓝 a₀) := by
        have h1 : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
        have h2 : Tendsto (fun n : ℕ ↦ a₀ + (1 - a₀) / ((n + 2 : ℕ) : ℝ))
            atTop (𝓝 (a₀ + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h1)
        simpa [u_seq] using h2
      obtain ⟨w₀, hw₀K, φ, hφ_mono, hφ_lim⟩ :=
        (isCompact_closedBall (0 : ℂ) r).tendsto_subseq fun n ↦ (hΓ_spec (u_seq n) (hu_ioc n)).1
      have hGw₀ : G₁ w₀ = (a₀ : ℂ) * w_end := by
        have hf_cont : ContinuousAt G₁ w₀ :=
          (hG₁_diff.differentiableAt (isOpen_ball.mem_nhds (hK_sub hw₀K))).continuousAt
        have hlim1 : Tendsto (fun k : ℕ ↦ G₁ (Γ (u_seq (φ k)))) atTop (𝓝 (G₁ w₀)) :=
          hf_cont.tendsto.comp hφ_lim
        have hlim2 : Tendsto (fun k : ℕ ↦ ((u_seq (φ k) : ℝ) : ℂ) * w_end)
            atTop (𝓝 ((a₀ : ℂ) * w_end)) :=
          ((Complex.continuous_ofReal.tendsto a₀).comp
            (hu_lim.comp hφ_mono.tendsto_atTop)).mul_const _
        have heq_fn : ∀ k : ℕ, G₁ (Γ (u_seq (φ k))) = ((u_seq (φ k) : ℝ) : ℂ) * w_end :=
          fun k ↦ (hΓ_spec (u_seq (φ k)) (hu_ioc (φ k))).2
        simp_rw [heq_fn] at hlim1
        exact tendsto_nhds_unique hlim1 hlim2
      have hw₀_ball : w₀ ∈ Metric.ball (0 : ℂ) 1 := hK_sub hw₀K
      have hstrict :=
        (hG₁_diff.analyticAt (isOpen_ball.mem_nhds hw₀_ball)).hasStrictDerivAt
          |>.hasStrictFDerivAt_equiv (hG₁'_ne w₀ hw₀_ball)
      let e := hstrict.toOpenPartialHomeomorph G₁
      have hw₀_src : w₀ ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
      have hw₀_tgt : (a₀ : ℂ) * w_end ∈ e.target := hGw₀ ▸ e.map_source hw₀_src
      have hV_open : IsOpen (e '' e.source) :=
        e.isOpen_image_of_subset_source e.open_source Subset.rfl
      have hGw₀_V : (a₀ : ℂ) * w_end ∈ e '' e.source := ⟨w₀, hw₀_src, hGw₀⟩
      have hsymm_cont : ContinuousAt e.symm ((a₀ : ℂ) * w_end) :=
        e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hw₀_tgt)
      have hw₀_symm : e.symm ((a₀ : ℂ) * w_end) = w₀ := by
        rw [← hGw₀]; exact e.left_inv hw₀_src
      have hnhds_ball : e.symm ⁻¹' Metric.ball (0 : ℂ) 1 ∈ 𝓝 ((a₀ : ℂ) * w_end) :=
        hsymm_cont.preimage_mem_nhds (by rw [hw₀_symm]; exact isOpen_ball.mem_nhds hw₀_ball)
      obtain ⟨δ, hδ_pos, hδ_both⟩ :=
        Metric.mem_nhds_iff.mp (Filter.inter_mem (hV_open.mem_nhds hGw₀_V) hnhds_ball)
      have hev_k : ∀ᶠ k : ℕ in atTop,
          Γ (u_seq (φ k)) ∈ e.source ∧ |u_seq (φ k) - a₀| < δ / (2 * ‖w_end‖) := by
        have h1 : ∀ᶠ k : ℕ in atTop, Γ (u_seq (φ k)) ∈ e.source :=
          hφ_lim.eventually (e.open_source.mem_nhds hw₀_src)
        have h2 : ∀ᶠ k : ℕ in atTop, |u_seq (φ k) - a₀| < δ / (2 * ‖w_end‖) := by
          have ht := (hu_lim.comp hφ_mono.tendsto_atTop).eventually
            (Metric.ball_mem_nhds a₀ (div_pos hδ_pos (by positivity : 0 < 2 * ‖w_end‖)))
          filter_upwards [ht] with k hk
          simpa [Real.dist_eq] using hk
        exact h1.and h2
      obtain ⟨k, hk_src, hk_close⟩ := hev_k.exists
      set u₀ : ℝ := u_seq (φ k)
      have hu₀_gt : a₀ < u₀ := (hu_ioc (φ k)).1
      have hu₀_le1 : u₀ ≤ 1 := (hu_ioc (φ k)).2
      let a₁ : ℝ := max (a₀ / 2) (a₀ - δ / (2 * ‖w_end‖))
      have ha₁_pos : 0 < a₁ := lt_of_lt_of_le (half_pos ha₀_pos) (le_max_left _ _)
      have ha₁_lt : a₁ < a₀ :=
        max_lt (half_lt_self ha₀_pos)
          (by linarith [div_pos hδ_pos (by positivity : 0 < 2 * ‖w_end‖)])
      have hseg_both : ∀ u ∈ Set.Icc a₁ u₀,
          (u : ℂ) * w_end ∈ (e '' e.source) ∩ (e.symm ⁻¹' Metric.ball (0 : ℂ) 1) := by
        intro u hu
        apply hδ_both
        rw [Metric.mem_ball, Complex.dist_eq, ← sub_mul, norm_mul, ← Complex.ofReal_sub,
          Complex.norm_real]
        have habs_le : |u - a₀| ≤ δ / (2 * ‖w_end‖) := by
          rw [abs_le]
          constructor
          · linarith [hu.1, le_max_right (a₀ / 2) (a₀ - δ / (2 * ‖w_end‖))]
          · linarith [hu.2, (abs_lt.mp hk_close).2]
        calc |u - a₀| * ‖w_end‖ ≤ (δ / (2 * ‖w_end‖)) * ‖w_end‖ :=
              mul_le_mul_of_nonneg_right habs_le hw_end_pos.le
          _ = δ / 2 := by field_simp [hw_end_pos.ne']
          _ < δ := half_lt_self hδ_pos
      have hseg_tgt : ∀ u ∈ Set.Icc a₁ u₀, (u : ℂ) * w_end ∈ e.target := by
        intro u hu
        obtain ⟨x, hx, hfx⟩ := (hseg_both u hu).1
        rw [← hfx]; exact e.map_source hx
      have hmatch : e.symm ((u₀ : ℂ) * w_end) = Γ u₀ := by
        rw [← (hΓ_spec u₀ (hu_ioc (φ k))).2]
        exact e.left_inv hk_src
      let γ_ext : ℝ → ℂ := fun u ↦ if u ≤ u₀ then e.symm ((u : ℂ) * w_end) else Γ u
      have hγ_ext_cont : ContinuousOn γ_ext (Set.Icc a₁ 1) := by
        have h1 : ContinuousOn (fun u : ℝ ↦ e.symm ((u : ℂ) * w_end)) (Set.Icc a₁ u₀) :=
          e.continuousOn_symm.comp
            (Complex.continuous_ofReal.mul continuous_const).continuousOn hseg_tgt
        have h2 : ContinuousOn Γ (Set.Icc u₀ 1) :=
          hΓ_cont_ioc.mono (Set.Icc_subset_Ioc_left hu₀_gt)
        have h1' : ContinuousOn γ_ext (Set.Icc a₁ u₀) :=
          h1.congr fun u hu ↦ by simp [γ_ext, hu.2]
        have h2' : ContinuousOn γ_ext (Set.Icc u₀ 1) :=
          h2.congr fun u hu ↦ by
            dsimp [γ_ext]
            split_ifs with hle
            · have hu_eq : u = u₀ := le_antisymm hle hu.1
              subst hu_eq
              exact hmatch
            · rfl
        have hunion : Set.Icc a₁ u₀ ∪ Set.Icc u₀ 1 = Set.Icc a₁ 1 :=
          Set.Icc_union_Icc_eq_Icc (ha₁_lt.le.trans hu₀_gt.le) hu₀_le1
        rw [← hunion]
        exact h1'.union_of_isClosed h2' isClosed_Icc isClosed_Icc
      have hγ_ext_ball : ∀ u ∈ Set.Icc a₁ 1, γ_ext u ∈ Metric.ball (0 : ℂ) 1 := by
        intro u hu
        dsimp [γ_ext]
        split_ifs with hle
        · exact (hseg_both u ⟨hu.1, hle⟩).2
        · push Not at hle
          exact hK_sub (hΓ_spec u ⟨hu₀_gt.trans hle, hu.2⟩).1
      have hγ_ext1 : γ_ext 1 = z := by
        dsimp [γ_ext]
        split_ifs with hle
        · have hu1 : u₀ = 1 := le_antisymm hu₀_le1 hle
          have h1 : (1 : ℂ) * w_end = (u₀ : ℂ) * w_end := by rw [hu1, Complex.ofReal_one]
          rw [h1, hmatch, hu1, hΓ1]
        · exact hΓ1
      have hGγ_ext : ∀ u ∈ Set.Icc a₁ 1, G₁ (γ_ext u) = (u : ℂ) * w_end := by
        intro u hu
        dsimp [γ_ext]
        split_ifs with hle
        · exact e.right_inv (hseg_tgt u ⟨hu.1, hle⟩)
        · push Not at hle
          exact (hΓ_spec u ⟨hu₀_gt.trans hle, hu.2⟩).2
      have hnorm_le := (starlike_lift_deriv_and_norm_le hG₁_star hz hz_ne ha₁_pos
        (ha₁_lt.le.trans ha₀_lt1.le) hγ_ext_cont hγ_ext_ball hγ_ext1 hGγ_ext).2
      have ha₁_mem : a₁ ∈ S :=
        ⟨⟨ha₁_pos, ha₁_lt.le.trans ha₀_lt1.le⟩, γ_ext, hγ_ext_cont, hγ_ext1,
          fun u hu ↦ mem_closedBall_zero_iff.mpr (hnorm_le u hu), hGγ_ext⟩
      exact not_lt_of_ge (csInf_le hSbdd ha₁_mem) ha₁_lt
  have hΓ_ioc0 : ContinuousOn Γ (Set.Ioc 0 1) := ha₀_eq0 ▸ hΓ_cont_ioc
  have hΓ0 : Γ 0 = 0 := by simp [Γ]
  have hGΓ01 : ∀ t ∈ Set.Icc (0 : ℝ) 1, G₁ (Γ t) = (t : ℂ) * w_end := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp [hΓ0, hG₁_norm.map_zero]
    · exact (hΓ_spec t ⟨ha₀_eq0 ▸ ht_pos, ht.2⟩).2
  have hΓ_K01 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Γ t ∈ K := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [hΓ0]; exact mem_closedBall_self hr_pos.le
    · exact (hΓ_spec t ⟨ha₀_eq0 ▸ ht_pos, ht.2⟩).1
  have hΓ_tendsto0 : Tendsto Γ (𝓝[>] 0) (𝓝 0) := by
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hstrict :=
      (hG₁_diff.analyticAt (isOpen_ball.mem_nhds h0_mem)).hasStrictDerivAt.hasStrictFDerivAt_equiv
        (hG₁'_ne 0 h0_mem)
    let e := hstrict.toOpenPartialHomeomorph G₁
    have h0_src : (0 : ℂ) ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
    have h0_tgt : (0 : ℂ) ∈ e.target := hG₁_norm.map_zero ▸ e.map_source h0_src
    have hV_open : IsOpen (e '' e.source) :=
      e.isOpen_image_of_subset_source e.open_source Subset.rfl
    have h0_V : (0 : ℂ) ∈ e '' e.source := ⟨0, h0_src, hG₁_norm.map_zero⟩
    have hsymm_cont : ContinuousAt e.symm 0 :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds h0_tgt)
    have h0_symm : e.symm (0 : ℂ) = 0 := by
      have h := e.left_inv h0_src
      change e.symm (G₁ 0) = 0 at h
      rwa [hG₁_norm.map_zero] at h
    have hnhds_ball : e.symm ⁻¹' Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) :=
      hsymm_cont.preimage_mem_nhds (by rw [h0_symm]; exact isOpen_ball.mem_nhds h0_mem)
    obtain ⟨δ, hδ_pos, hδ_both⟩ :=
      Metric.mem_nhds_iff.mp (Filter.inter_mem (hV_open.mem_nhds h0_V) hnhds_ball)
    let δ' : ℝ := min 1 (δ / (2 * ‖w_end‖))
    have hδ'_pos : 0 < δ' := lt_min zero_lt_one (div_pos hδ_pos (by positivity))
    have hev_eq : Γ =ᶠ[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ e.symm ((t : ℂ) * w_end) := by
      filter_upwards [Ioo_mem_nhdsGT hδ'_pos] with t ht
      have ht_mem : (t : ℂ) * w_end ∈ Metric.ball (0 : ℂ) δ := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1.le]
        have ht_le : t ≤ δ / (2 * ‖w_end‖) := ht.2.le.trans (min_le_right _ _)
        calc t * ‖w_end‖ ≤ (δ / (2 * ‖w_end‖)) * ‖w_end‖ :=
              mul_le_mul_of_nonneg_right ht_le hw_end_pos.le
          _ = δ / 2 := by field_simp [hw_end_pos.ne']
          _ < δ := half_lt_self hδ_pos
      have hboth_t := hδ_both ht_mem
      obtain ⟨x, hx_src, hfx⟩ := hboth_t.1
      have hx_ball : x ∈ Metric.ball (0 : ℂ) 1 := by
        have h1 : e.symm ((t : ℂ) * w_end) ∈ Metric.ball (0 : ℂ) 1 := hboth_t.2
        rwa [← hfx, e.left_inv hx_src] at h1
      have hΓt_ball : Γ t ∈ Metric.ball (0 : ℂ) 1 :=
        hK_sub (hΓ_K01 t ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩)
      have hG_eq : G₁ (Γ t) = G₁ x := by
        rw [hGΓ01 t ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩]
        exact hfx.symm
      rw [hG₁_inj hΓt_ball hx_ball hG_eq, ← hfx, e.left_inv hx_src]
    have hcont0 : ContinuousAt (fun t : ℝ ↦ e.symm ((t : ℂ) * w_end)) 0 := by
      have h0_tgt' : ((0 : ℝ) : ℂ) * w_end ∈ e.target := by
        rw [Complex.ofReal_zero, zero_mul]
        exact h0_tgt
      have hmul_cont : ContinuousAt (fun t : ℝ ↦ (t : ℂ) * w_end) 0 :=
        (Complex.continuous_ofReal.mul continuous_const).continuousAt
      exact (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds h0_tgt')).comp
        (f := fun t : ℝ ↦ (t : ℂ) * w_end) hmul_cont
    have hval0 : e.symm (((0 : ℝ) : ℂ) * w_end) = 0 := by
      rw [Complex.ofReal_zero, zero_mul]
      exact h0_symm
    rw [← hval0]
    exact (hcont0.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_eq.symm
  have hΓ_cont01 : ContinuousOn Γ (Set.Icc 0 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [ContinuousWithinAt, hΓ0]
      have hle : 𝓝[Set.Icc (0 : ℝ) 1] 0 ≤ 𝓝[>] (0 : ℝ) ⊔ pure 0 := by
        have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioi 0 ∪ {0} := fun x hx ↦
          hx.1.eq_or_lt.elim (fun h ↦ Or.inr h.symm) Or.inl
        calc 𝓝[Set.Icc (0 : ℝ) 1] 0 ≤ 𝓝[Set.Ioi 0 ∪ {0}] 0 := nhdsWithin_mono 0 hsub
          _ = 𝓝[>] (0 : ℝ) ⊔ pure 0 := by rw [nhdsWithin_union, nhdsWithin_singleton]
      have hpure : Tendsto Γ (pure 0) (𝓝 0) := by
        rw [← hΓ0]; exact tendsto_pure_nhds Γ 0
      exact (tendsto_sup.mpr ⟨hΓ_tendsto0, hpure⟩).mono_left hle
    · have hnhds : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[Set.Icc (0 : ℝ) 1] t :=
        mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, ht_pos, fun _ hx ↦ ⟨hx.1, hx.2.2⟩⟩
      exact (hΓ_ioc0 t ⟨ht_pos, ht.2⟩).mono_of_mem_nhdsWithin hnhds
  refine ⟨Γ, hΓ_cont01, hΓ0, hΓ1, hGΓ01,
    fun t ht ↦ mem_closedBall_zero_iff.mp (hΓ_K01 t ht), fun t ht ↦ ?_⟩
  let a' : ℝ := t / 2
  have ha'0 : 0 < a' := half_pos ht.1
  have ha'1 : a' ≤ 1 := by dsimp [a']; linarith [ht.2]
  exact (starlike_lift_deriv_and_norm_le hG₁_star hz hz_ne ha'0 ha'1
    (hΓ_cont01.mono (Set.Icc_subset_Icc_left ha'0.le))
    (fun u hu ↦ hK_sub (hΓ_K01 u ⟨ha'0.le.trans hu.1, hu.2⟩))
    hΓ1 (fun u hu ↦ hGΓ01 u ⟨ha'0.le.trans hu.1, hu.2⟩)).1 t ⟨half_lt_self ht.1, ht.2⟩

end StarlikeRadialLift

end Papers.arxiv_2605_22930
