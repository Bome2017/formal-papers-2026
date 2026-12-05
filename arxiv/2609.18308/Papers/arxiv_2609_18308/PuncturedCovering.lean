module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicun Zhen, Shouxian Zhu, Shipeng Mao, "An
   efficient and rigorous criterion for the admissible time step of deforming grids in
   generalized Lagrangian and ALE methods", arXiv:2609.18308, https://arxiv.org/abs/2609.18308.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18308.InterfaceGluing
import PaperLib.Topology.Covering.Degree
import PaperLib.Topology.Covering.ProperHomeomorph
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Punctured-Domain Covering Engine and Elementwise Local Injectivity

This module develops the topological punctured-covering and generic degree-1 injectivity machinery
used in Cases 2 and 3 (`\label{thm: criterion}`, Section 2, lines 197–235 of
`cas-sc-sample.tex`):

1. Extraction of ambient open embeddings at interior points from `IsLocalHomeomorphOn` on `Ω`
   (`exists_ball_openEmbedding_of_isLocalHomeomorphOn_interior`);
2. Uniform elementwise local injectivity and fiber isolation on closed balls around any `x ∈ Ω`
   (`exists_ball_elem_injOn`);
3. Connectedness of connected open sets in `Euc d` after removing a point (`d ≥ 2`) or a
   coordinate axis line (`d = 3`) (`isConnected_open_sdiff_singleton`,
   `isConnected_open_sdiff_coordLine`);
4. **Punctured covering degree-1 injectivity**: if a continuous map `G` on `Metric.closedBall 0 δ`
   is locally a homeomorphism off a closed thin locus `S`, injective on `closedBall 0 δ ∩ S` with
   `G(closedBall 0 δ \ S)` disjoint from `G(closedBall 0 δ ∩ S)`, and every connected open
   neighborhood `V` of `0` has a singleton-fiber point in `V \ S`, then `G` restricts to an
   open embedding on a neighborhood of `0` (`injOn_of_punctured_isLocalHomeomorph`).

## Main declarations

- `Papers.arxiv_2609_18308.exists_ball_openEmbedding_of_isLocalHomeomorphOn_interior`
- `Papers.arxiv_2609_18308.exists_ball_elem_injOn`
- `Papers.arxiv_2609_18308.isConnected_open_sdiff_of_ball`
- `Papers.arxiv_2609_18308.isConnected_open_sdiff_singleton`
- `Papers.arxiv_2609_18308.isConnected_open_sdiff_coordLine`
- `Papers.arxiv_2609_18308.injOn_of_punctured_isLocalHomeomorph`

## Source correspondence

Corresponds to the covering-map and generic-fiber-cardinality steps of Section 2, Proof of
Theorem 1, Cases 2 and 3 (`\label{thm: criterion}`, lines 228 and 234) of
`cas-sc-sample.tex` (`arXiv:2609.18308`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18308

open Set Topology Metric Filter MeasureTheory

/-- If `hmaps.restrict f Ω Ω` is locally a homeomorphism at an interior point `z ∈ interior Ω` and
`f` is continuous on `Ω`, then `f` restricts to an ambient open embedding on some open ball
`Metric.ball z r ⊆ interior Ω`. -/
theorem exists_ball_openEmbedding_of_isLocalHomeomorphOn_interior {d : ℕ} {Ω : Set (Euc d)}
    {f : Euc d → Euc d} (hmaps : Set.MapsTo f Ω Ω) (hf_cont : ContinuousOn f Ω)
    {z : Euc d} (hz_int : z ∈ interior Ω)
    (hloc : IsLocalHomeomorphOn (hmaps.restrict f Ω Ω) {⟨z, interior_subset hz_int⟩}) :
    ∃ r > 0, Metric.ball z r ⊆ interior Ω ∧ IsOpenEmbedding ((Metric.ball z r).domRestrict f) := by
  let g := hmaps.restrict f Ω Ω
  obtain ⟨e, hz_src, he_eq⟩ := hloc ⟨z, interior_subset hz_int⟩ (Set.mem_singleton _)
  obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp e.open_source
  have hzO : z ∈ O := by
    change (⟨z, interior_subset hz_int⟩ : Ω) ∈ Subtype.val ⁻¹' O
    rwa [hO_eq]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (hO_open.inter isOpen_interior) z ⟨hzO, hz_int⟩
  have hB_int : Metric.ball z r ⊆ interior Ω := hr_sub.trans inter_subset_right
  have hB_cont : ContinuousOn f (Metric.ball z r) := hf_cont.mono (hB_int.trans interior_subset)
  have hB_inj : Set.InjOn f (Metric.ball z r) := by
    intro a ha b hb hab
    have ha_src : (⟨a, interior_subset (hB_int ha)⟩ : Ω) ∈ e.source := hO_eq ▸ (hr_sub ha).1
    have hb_src : (⟨b, interior_subset (hB_int hb)⟩ : Ω) ∈ e.source := hO_eq ▸ (hr_sub hb).1
    have hg_eq : g ⟨a, interior_subset (hB_int ha)⟩ = g ⟨b, interior_subset (hB_int hb)⟩ :=
      Subtype.ext hab
    exact congrArg Subtype.val
      (e.injOn ha_src hb_src ((congrFun he_eq _).symm.trans (hg_eq.trans (congrFun he_eq _))))
  refine ⟨r, hr_pos, hB_int, ?_⟩
  exact Metric.isOpen_ball.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
    (E := Euc d) (F := Euc d) hB_cont hB_inj rfl

/-- Around every point `x ∈ Ω`, there is a radius `r > 0` such that `Metric.closedBall x r` avoids
all grid elements not containing `x`, each element map `ϕElem i s₀` with `x ∈ K.elem i` is
injective on `Metric.closedBall x r`, and `x` is the unique preimage of `ϕ s₀ x` in
`Metric.closedBall x r ∩ Ω`. -/
theorem exists_ball_elem_injOn {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    {K : GridDecomposition d Ω ι} {s₀ : ℝ} {ϕ : ℝ → Euc d → Euc d}
    {ϕElem : ι → ℝ → Euc d → Euc d} (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    {x : Euc d} (hxΩ : x ∈ Ω) :
    ∃ r > 0,
      (∀ i : ι, x ∉ K.elem i → Disjoint (Metric.closedBall x r) (K.elem i)) ∧
      (∀ i : ι, x ∈ K.elem i →
        Set.InjOn (ϕElem i s₀) (Metric.closedBall x r) ∧
        Set.EqOn (ϕ s₀) (ϕElem i s₀) (Metric.closedBall x r ∩ K.elem i)) ∧
      (∀ z ∈ Metric.closedBall x r ∩ Ω, ϕ s₀ z = ϕ s₀ x → z = x) := by
  classical
  have hs₀ : s₀ ∈ Set.Icc 0 s₀ := Set.right_mem_Icc.mpr hϕ.s₀_pos.le
  have hrad : ∀ i : ι, ∃ r_i > 0,
      (x ∉ K.elem i → Disjoint (Metric.closedBall x r_i) (K.elem i)) ∧
      (x ∈ K.elem i → Set.InjOn (ϕElem i s₀) (Metric.closedBall x r_i)) := by
    intro i
    by_cases hxi : x ∈ K.elem i
    · obtain ⟨W_i, hW_i_open, hKiW, hCont_i⟩ := hϕ.elem_open_nbhd i
      have hdet_pos : 0 < (fderiv ℝ (ϕElem i s₀) x).det := hϕ.det_fderiv_pos i x hxi
      let L : Euc d ≃L[ℝ] Euc d :=
        (fderiv ℝ (ϕElem i s₀) x).toContinuousLinearEquivOfDetNeZero hdet_pos.ne'
      have hstrict : HasStrictFDerivAt (ϕElem i s₀) (L : Euc d →L[ℝ] Euc d) x := by
        rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
        exact (hCont_i.contDiffAt (hW_i_open.mem_nhds (hKiW hxi))).hasStrictFDerivAt_fderiv
          one_ne_zero
      let e_i := hstrict.toOpenPartialHomeomorph (ϕElem i s₀)
      obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
        Metric.isOpen_iff.mp e_i.open_source x hstrict.mem_toOpenPartialHomeomorph_source
      refine ⟨r₀ / 2, half_pos hr₀_pos, fun hn ↦ (hn hxi).elim, fun _ ↦ ?_⟩
      exact e_i.injOn.mono ((Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub)
    · have hopen_compl : IsOpen (K.elem i)ᶜ := (K.isCompact_elem i).isClosed.isOpen_compl
      obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hopen_compl x hxi
      refine ⟨r₀ / 2, half_pos hr₀_pos, fun _ ↦ ?_, fun hmem ↦ (hxi hmem).elim⟩
      rw [Set.disjoint_left]
      intro z hz hzi
      exact (hr₀_sub (Metric.closedBall_subset_ball (half_lt_self hr₀_pos) hz)) hzi
  choose r_of hr_pos hdisj hinj using hrad
  let _ := Fintype.ofFinite ι
  let S : Finset ι := Finset.univ
  have hS_ne : S.Nonempty := by
    have hxU : x ∈ ⋃ i, K.elem i := by rw [K.iUnion_elem]; exact hxΩ
    obtain ⟨i₀, _⟩ := Set.mem_iUnion.mp hxU
    exact ⟨i₀, Finset.mem_univ i₀⟩
  let r : ℝ := S.inf' hS_ne r_of
  have hr_pos_all : 0 < r := (Finset.lt_inf'_iff hS_ne).mpr fun i _ ↦ hr_pos i
  have hr_le : ∀ i : ι, r ≤ r_of i := fun i ↦ Finset.inf'_le r_of (Finset.mem_univ i)
  refine ⟨r, hr_pos_all, ?_, ?_, ?_⟩
  · intro i hxi
    exact (hdisj i hxi).mono_left (Metric.closedBall_subset_closedBall (hr_le i))
  · intro i hxi
    exact ⟨(hinj i hxi).mono (Metric.closedBall_subset_closedBall (hr_le i)),
      fun z hz ↦ hϕ.agrees_on_elem i s₀ hs₀ z hz.2⟩
  · intro z ⟨hz_cb, hzΩ⟩ hfz
    have hzU : z ∈ ⋃ i, K.elem i := by rw [K.iUnion_elem]; exact hzΩ
    obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hzU
    have hxi : x ∈ K.elem i := by
      by_contra hxi
      exact Set.disjoint_left.mp
        ((hdisj i hxi).mono_left (Metric.closedBall_subset_closedBall (hr_le i))) hz_cb hzi
    have heq_elem : ϕElem i s₀ z = ϕElem i s₀ x := by
      rw [← hϕ.agrees_on_elem i s₀ hs₀ z hzi, ← hϕ.agrees_on_elem i s₀ hs₀ x hxi, hfz]
    exact (hinj i hxi).mono (Metric.closedBall_subset_closedBall (hr_le i))
      hz_cb (Metric.mem_closedBall_self hr_pos_all.le) heq_elem

/-- If `V ⊆ Euc d` is open and connected and every open ball contained in `V` remains path-connected
and nonempty after removing `S`, then `V \ S` is connected. -/
theorem isConnected_open_sdiff_of_ball {d : ℕ} {V S : Set (Euc d)}
    (hV_open : IsOpen V) (hV_conn : IsConnected V)
    (hball : ∀ a r, 0 < r → Metric.ball a r ⊆ V →
      (Metric.ball a r \ S).Nonempty ∧ IsPathConnected (Metric.ball a r \ S)) :
    IsConnected (V \ S) := by
  obtain ⟨x₀_amb, hx₀_amb⟩ := hV_conn.nonempty
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hV_open x₀_amb hx₀_amb
  obtain ⟨⟨x₀, hx₀_ball, hx₀_nS⟩, _⟩ := hball x₀_amb r₀ hr₀_pos hr₀_sub
  have hx₀ : x₀ ∈ V \ S := ⟨hr₀_sub hx₀_ball, hx₀_nS⟩
  let U : Set (Euc d) :=
    {v ∈ V | ∃ r > 0, Metric.ball v r ⊆ V ∧ ∀ y ∈ Metric.ball v r \ S, JoinedIn (V \ S) x₀ y}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro v ⟨hvV, r, hr_pos, hr_sub, hjoin⟩
    refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)) ?_
    intro w hw
    have hr'_pos : 0 < r - dist w v := sub_pos.mpr hw
    have hr'_sub : Metric.ball w (r - dist w v) ⊆ Metric.ball v r :=
      Metric.ball_subset_ball' (by linarith [add_sub_cancel (dist w v) r])
    exact ⟨hr_sub hw, r - dist w v, hr'_pos, hr'_sub.trans hr_sub,
      fun y hy ↦ hjoin y ⟨hr'_sub hy.1, hy.2⟩⟩
  let W : Set (Euc d) := V \ U
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro v ⟨hvV, hv_nU⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open v hvV
    obtain ⟨⟨y₀, hy₀_ball, hy₀_nS⟩, hpc⟩ := hball v r hr_pos hr_sub
    have hy₀_njoin : ¬ JoinedIn (V \ S) x₀ y₀ := by
      intro hjoin₀
      apply hv_nU
      refine ⟨hvV, r, hr_pos, hr_sub, fun y hy ↦ ?_⟩
      exact hjoin₀.trans ((hpc.joinedIn y₀ ⟨hy₀_ball, hy₀_nS⟩ y hy).mono
        fun _ hz ↦ ⟨hr_sub hz.1, hz.2⟩)
    refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)) ?_
    intro w hw
    refine ⟨hr_sub hw, fun ⟨_, rw, hrw_pos, _, hw_join⟩ ↦ ?_⟩
    obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.isOpen_iff.mp
      (Metric.isOpen_ball.inter Metric.isOpen_ball) w ⟨hw, Metric.mem_ball_self hrw_pos⟩
    obtain ⟨⟨y₁, hy₁_ball, hy₁_nS⟩, _⟩ :=
      hball w r' hr'_pos (hr'_sub.trans (inter_subset_left.trans hr_sub))
    have hy₁_vr : y₁ ∈ Metric.ball v r \ S := ⟨(hr'_sub hy₁_ball).1, hy₁_nS⟩
    have hy₁_wr : y₁ ∈ Metric.ball w rw \ S := ⟨(hr'_sub hy₁_ball).2, hy₁_nS⟩
    have hjoin₁ := hw_join y₁ hy₁_wr
    have hjoin₁₀ : JoinedIn (V \ S) y₁ y₀ :=
      (hpc.joinedIn y₁ hy₁_vr y₀ ⟨hy₀_ball, hy₀_nS⟩).mono
        (fun _ hz ↦ ⟨hr_sub hz.1, hz.2⟩)
    exact hy₀_njoin (hjoin₁.trans hjoin₁₀)
  have hx₀_U : x₀ ∈ U := by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open x₀ hx₀.1
    obtain ⟨_, hpc⟩ := hball x₀ r hr_pos hr_sub
    refine ⟨hx₀.1, r, hr_pos, hr_sub, fun y hy ↦ ?_⟩
    exact (hpc.joinedIn x₀ ⟨Metric.mem_ball_self hr_pos, hx₀.2⟩ y hy).mono
      fun _ hz ↦ ⟨hr_sub hz.1, hz.2⟩
  have hV_sub_U : V ⊆ U := by
    have hcov : V ⊆ U ∪ W := fun v hv ↦ by
      by_cases hvU : v ∈ U
      · exact Or.inl hvU
      · exact Or.inr ⟨hv, hvU⟩
    have hdisj : V ∩ (U ∩ W) = ∅ := by
      ext v
      simp [W]
    rcases isPreconnected_iff_subset_of_disjoint.mp hV_conn.isPreconnected U W
        hU_open hW_open hcov hdisj with hVU | hVW
    · exact hVU
    · exfalso
      exact (hVW hx₀.1).2 hx₀_U
  refine ⟨⟨x₀, hx₀⟩, ?_⟩
  exact IsPathConnected.isConnected
    ⟨x₀, hx₀, fun {y} hy ↦ (hV_sub_U hy.1).2.choose_spec.2.2 y
      ⟨Metric.mem_ball_self (hV_sub_U hy.1).2.choose_spec.1, hy.2⟩⟩ |>.isPreconnected

private lemma exists_orth_ne_zero {m : ℕ} (u : Euc (m + 2)) :
    ∃ e : Euc (m + 2), e ≠ 0 ∧ @inner ℝ _ _ u e = 0 := by
  by_cases h01 : u 0 = 0 ∧ u 1 = 0
  · refine ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
    · intro h0
      have := congrArg (fun z : Euc (m + 2) ↦ z 0) h0
      simp [EuclideanSpace.single] at this
    · rw [EuclideanSpace.inner_single_right]
      simp [h01.1]
  · refine ⟨(-(u 1)) • EuclideanSpace.single 0 1 + (u 0) • EuclideanSpace.single 1 1, ?_, ?_⟩
    · intro h0
      have h_at0 : -(u 1) = 0 := by
        simpa [EuclideanSpace.single] using congrArg (fun z : Euc (m + 2) ↦ z 0) h0
      have h_at1 : u 0 = 0 := by
        simpa [EuclideanSpace.single] using congrArg (fun z : Euc (m + 2) ↦ z 1) h0
      exact h01 ⟨h_at1, neg_eq_zero.mp h_at0⟩
    · rw [inner_add_right, inner_smul_right, inner_smul_right,
        EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
      simp only [starRingEnd_apply, star_trivial]
      ring

private lemma isPathConnected_ball_sdiff_singleton {m : ℕ} (a c : Euc (m + 2)) {r : ℝ}
    (hr : 0 < r) :
    (Metric.ball a r \ {c}).Nonempty ∧ IsPathConnected (Metric.ball a r \ {c}) := by
  have hne : (Metric.ball a r \ {c}).Nonempty := by
    by_cases hac : a = c
    · subst hac
      refine ⟨a + (r / 2) • EuclideanSpace.single 0 1, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (half_pos hr).le, PiLp.norm_single, norm_one, mul_one]
        exact half_lt_self hr
      · intro h0
        have := congrArg (fun z : Euc (m + 2) ↦ z 0) (add_eq_left.mp h0)
        simp [EuclideanSpace.single] at this
        linarith
    · exact ⟨a, Metric.mem_ball_self hr, hac⟩
  obtain ⟨v₀, hv₀⟩ := hne
  refine ⟨⟨v₀, hv₀⟩, v₀, hv₀, fun {v} hv ↦ ?_⟩
  rcases eq_or_ne v₀ v with rfl | _
  · exact JoinedIn.refl hv₀
  by_cases hc_seg : c ∈ segment ℝ v₀ v
  · obtain ⟨t₀, s₀, ht₀, hs₀, hts₀, hcomb⟩ := hc_seg
    let u : Euc (m + 2) := v₀ - c
    obtain ⟨e, he_ne, he_orth⟩ := exists_orth_ne_zero u
    let mid : Euc (m + 2) := (1 / 2 : ℝ) • v₀ + (1 / 2 : ℝ) • v
    have hmid_ball : mid ∈ Metric.ball a r :=
      (convex_ball a r) hv₀.1 hv.1 (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball mid hmid_ball
    let ρ : ℝ := ρ₀ / (2 * (‖e‖ + 1))
    have hρ_pos : 0 < ρ := by positivity
    let z : Euc (m + 2) := mid + ρ • e
    have hz_ball : z ∈ Metric.ball a r := by
      refine hρ₀_sub ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hρ_pos.le]
      have hlt : ρ * ‖e‖ < ρ₀ := by
        dsimp [ρ]
        have hpos_den : 0 < 2 * (‖e‖ + 1) := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ hpos_den]
        nlinarith [norm_nonneg e]
      exact hlt
    have hv_diff_orth : @inner ℝ _ _ (v - c) e = 0 := by
      rcases eq_or_lt_of_le hs₀ with rfl | hs₀_pos
      · have : t₀ = 1 := by linarith
        subst this
        exfalso
        apply hv₀.2
        simpa using hcomb
      · have hrel : v - c = (-(t₀ / s₀)) • u := by
          have h1 : t₀ • (v₀ - c) + s₀ • (v - c) = 0 := by
            calc t₀ • (v₀ - c) + s₀ • (v - c)
                = (t₀ • v₀ + s₀ • v) - (t₀ + s₀) • c := by module
              _ = c - c := by rw [hcomb, hts₀, one_smul]
              _ = 0 := sub_self c
          have h2 : s₀ • (v - c) = (-t₀) • u :=
            (eq_neg_of_add_eq_zero_right h1).trans (neg_smul t₀ u).symm
          calc v - c = s₀⁻¹ • (s₀ • (v - c)) := by rw [inv_smul_smul₀ hs₀_pos.ne']
            _ = s₀⁻¹ • ((-t₀) • u) := by rw [h2]
            _ = (-(t₀ / s₀)) • u := by
              rw [smul_smul, mul_neg, mul_comm s₀⁻¹, ← div_eq_mul_inv]
        rw [hrel, inner_smul_left, he_orth, mul_zero]
    have hseg_avoid : ∀ w ∈ ({v₀, v} : Set (Euc (m + 2))), w ∈ Metric.ball a r \ {c} →
        @inner ℝ _ _ (w - c) e = 0 → segment ℝ w z ⊆ Metric.ball a r \ {c} := by
      intro w _ hw hwo p hp
      refine ⟨(convex_ball a r).segment_subset hw.1 hz_ball hp, ?_⟩
      obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hp
      intro hpc
      rcases eq_or_lt_of_le hβ with rfl | hβ_pos
      · have : α = 1 := by linarith
        subst this
        apply hw.2
        simpa using hpc
      · have hinner_pos : 0 < @inner ℝ _ _ ((α • w + β • z) - c) e := by
          have hsub : (α • w + β • z) - c =
              α • (w - c) + (β * (1 / 2 : ℝ)) • (v₀ - c) + (β * (1 / 2 : ℝ)) • (v - c) +
                (β * ρ) • e := by
            have hc_split : c = α • c + β • ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • c) := by
              have h1 : (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • c = c := by module
              rw [h1, ← add_smul, hαβ, one_smul]
            dsimp [z, mid]
            conv_lhs => rw [hc_split]
            module
          rw [hsub, inner_add_left, inner_add_left, inner_add_left,
            inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
            hwo, he_orth, hv_diff_orth]
          simp only [mul_zero, add_zero, zero_add]
          exact mul_pos (mul_pos hβ_pos hρ_pos) (real_inner_self_pos.mpr he_ne)
        rw [hpc, sub_self, inner_zero_left] at hinner_pos
        exact lt_irrefl 0 hinner_pos
    have j1 : JoinedIn (Metric.ball a r \ {c}) v₀ z :=
      JoinedIn.of_segment_subset (hseg_avoid v₀ (Or.inl rfl) hv₀ he_orth)
    have j2 : JoinedIn (Metric.ball a r \ {c}) v z :=
      JoinedIn.of_segment_subset (hseg_avoid v (Or.inr rfl) hv hv_diff_orth)
    exact j1.trans j2.symm
  · refine JoinedIn.of_segment_subset ?_
    intro w hw
    refine ⟨(convex_ball a r).segment_subset hv₀.1 hv.1 hw, fun hwc ↦ hc_seg (hwc ▸ hw)⟩

/-- Removing a single point from a connected open set in `Euc (m + 2)` preserves connectedness. -/
theorem isConnected_open_sdiff_singleton {m : ℕ} {V : Set (Euc (m + 2))} (c : Euc (m + 2))
    (hV_open : IsOpen V) (hV_conn : IsConnected V) :
    IsConnected (V \ {c}) :=
  isConnected_open_sdiff_of_ball hV_open hV_conn fun a _ hr _ ↦
    isPathConnected_ball_sdiff_singleton a c hr

private lemma isPathConnected_ball_sdiff_coordLine {i j : Fin 3} (hij : i ≠ j)
    (a : Euc 3) {r : ℝ} (hr : 0 < r) :
    let L : Set (Euc 3) := {u : Euc 3 | u i = 0 ∧ u j = 0}
    (Metric.ball a r \ L).Nonempty ∧ IsPathConnected (Metric.ball a r \ L) := by
  intro L
  have hne : (Metric.ball a r \ L).Nonempty := by
    by_cases haL : a ∈ L
    · refine ⟨a + (r / 2) • EuclideanSpace.single i 1, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (half_pos hr).le, PiLp.norm_single, norm_one, mul_one]
        exact half_lt_self hr
      · rintro ⟨hi0, _⟩
        simp [haL.1, EuclideanSpace.single] at hi0
        linarith
    · exact ⟨a, Metric.mem_ball_self hr, haL⟩
  obtain ⟨v₀, hv₀⟩ := hne
  refine ⟨⟨v₀, hv₀⟩, v₀, hv₀, fun {v} hv ↦ ?_⟩
  rcases eq_or_ne v₀ v with rfl | _
  · exact JoinedIn.refl hv₀
  by_cases hL_seg : ∃ p ∈ segment ℝ v₀ v, p ∈ L
  · obtain ⟨p, ⟨t₀, s₀, ht₀, hs₀, hts₀, hcomb⟩, hpL⟩ := hL_seg
    let e : Euc 3 :=
      (-(v₀ j)) • EuclideanSpace.single i 1 + (v₀ i) • EuclideanSpace.single j 1
    have he_ne_sq : 0 < (e i) ^ 2 + (e j) ^ 2 := by
      have hei : e i = -(v₀ j) := by simp [e, hij, EuclideanSpace.single]
      have hej : e j = v₀ i := by simp [e, hij.symm, EuclideanSpace.single]
      rw [hei, hej]
      by_contra hle
      have h0 : v₀ j = 0 ∧ v₀ i = 0 := by
        constructor <;> nlinarith [sq_nonneg (v₀ j), sq_nonneg (v₀ i)]
      exact hv₀.2 ⟨h0.2, h0.1⟩
    let dot2 : Euc 3 → ℝ := fun u ↦ u i * e i + u j * e j
    have hdot_v₀ : dot2 v₀ = 0 := by
      dsimp [dot2, e]
      simp [hij, hij.symm]
      ring
    have hdot_v : dot2 v = 0 := by
      rcases eq_or_lt_of_le hs₀ with rfl | hs₀_pos
      · have : t₀ = 1 := by linarith
        subst this
        have hpv : p = v₀ := by simpa using hcomb.symm
        exact (hv₀.2 (hpv ▸ hpL)).elim
      · have hp_i : t₀ * v₀ i + s₀ * v i = 0 := by
          have := congrArg (fun w : Euc 3 ↦ w i) hcomb
          simpa [hpL.1] using this
        have hp_j : t₀ * v₀ j + s₀ * v j = 0 := by
          have := congrArg (fun w : Euc 3 ↦ w j) hcomb
          simpa [hpL.2] using this
        have hvi : v i = -(t₀ / s₀) * v₀ i := by
          field_simp [hs₀_pos.ne']
          linarith
        have hvj : v j = -(t₀ / s₀) * v₀ j := by
          field_simp [hs₀_pos.ne']
          linarith
        dsimp [dot2]
        rw [hvi, hvj]
        calc (-(t₀ / s₀) * v₀ i) * e i + (-(t₀ / s₀) * v₀ j) * e j
            = -(t₀ / s₀) * dot2 v₀ := by dsimp [dot2]; ring
          _ = 0 := by rw [hdot_v₀, mul_zero]
    let mid : Euc 3 := (1 / 2 : ℝ) • v₀ + (1 / 2 : ℝ) • v
    have hmid_ball : mid ∈ Metric.ball a r :=
      (convex_ball a r) hv₀.1 hv.1 (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball mid hmid_ball
    let ρ : ℝ := ρ₀ / (2 * (‖e‖ + 1))
    have hρ_pos : 0 < ρ := by positivity
    let z : Euc 3 := mid + ρ • e
    have hz_ball : z ∈ Metric.ball a r := by
      refine hρ₀_sub ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hρ_pos.le]
      have hlt : ρ * ‖e‖ < ρ₀ := by
        dsimp [ρ]
        have hpos_den : 0 < 2 * (‖e‖ + 1) := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ hpos_den]
        nlinarith [norm_nonneg e]
      exact hlt
    have hseg_avoid : ∀ w ∈ ({v₀, v} : Set (Euc 3)), w ∈ Metric.ball a r \ L →
        dot2 w = 0 → segment ℝ w z ⊆ Metric.ball a r \ L := by
      intro w _ hw hw_dot p' hp'
      refine ⟨(convex_ball a r).segment_subset hw.1 hz_ball hp', ?_⟩
      obtain ⟨α, β, _, hβ, _, rfl⟩ := hp'
      intro hpL'
      rcases eq_or_lt_of_le hβ with rfl | hβ_pos
      · have : α = 1 := by linarith
        subst this
        apply hw.2
        simpa using hpL'
      · have hdot_zero : dot2 (α • w + β • z) = 0 := by
          have hi0 : (α • w + β • z) i = 0 := hpL'.1
          have hj0 : (α • w + β • z) j = 0 := hpL'.2
          change (α • w + β • z) i * e i + (α • w + β • z) j * e j = 0
          rw [hi0, hj0]
          ring
        have hdot_pos : 0 < dot2 (α • w + β • z) := by
          have h1 : dot2 (α • w + β • z) =
              α * dot2 w + β * (1 / 2 : ℝ) * dot2 v₀ + β * (1 / 2 : ℝ) * dot2 v +
                β * ρ * (e i ^ 2 + e j ^ 2) := by
            dsimp [dot2, z, mid]
            ring
          rw [h1, hw_dot, hdot_v₀, hdot_v]
          simp only [mul_zero, add_zero, zero_add]
          exact mul_pos (mul_pos hβ_pos hρ_pos) he_ne_sq
        linarith
    have j1 : JoinedIn (Metric.ball a r \ L) v₀ z :=
      JoinedIn.of_segment_subset (hseg_avoid v₀ (Or.inl rfl) hv₀ hdot_v₀)
    have j2 : JoinedIn (Metric.ball a r \ L) v z :=
      JoinedIn.of_segment_subset (hseg_avoid v (Or.inr rfl) hv hdot_v)
    exact j1.trans j2.symm
  · refine JoinedIn.of_segment_subset ?_
    intro w hw
    exact ⟨(convex_ball a r).segment_subset hv₀.1 hv.1 hw, fun hwL ↦ hL_seg ⟨w, hw, hwL⟩⟩

/-- Removing a coordinate axis `{u : Euc 3 | u i = 0 ∧ u j = 0}` (`i ≠ j`) from a connected
open subset `V ⊆ Euc 3` preserves connectedness. -/
theorem isConnected_open_sdiff_coordLine {i j : Fin 3} (hij : i ≠ j) {V : Set (Euc 3)}
    (hV_open : IsOpen V) (hV_conn : IsConnected V) :
    IsConnected (V \ {u : Euc 3 | u i = 0 ∧ u j = 0}) :=
  isConnected_open_sdiff_of_ball hV_open hV_conn fun a _ hr _ ↦
    isPathConnected_ball_sdiff_coordLine hij a hr

private lemma puncturedMap_isLocalHomeomorph {m : ℕ}
    {δ : ℝ} {S V C : Set (Euc (m + 1))} (hV_open : IsOpen V)
    (hV_sub_ball : V ⊆ Metric.ball 0 δ)
    {G : Euc (m + 1) → Euc (m + 1)} (hG_cont : ContinuousOn G (Metric.closedBall 0 δ))
    (hG_loc : ∀ u ∈ Metric.ball 0 δ \ S, ∃ r > 0,
      Metric.ball u r ⊆ Metric.ball 0 δ \ S ∧ IsOpenEmbedding ((Metric.ball u r).domRestrict G))
    (hmaps : Set.MapsTo G (V \ S) C) :
    IsLocalHomeomorph (hmaps.restrict G (V \ S) C) := by
  let g := hmaps.restrict G (V \ S) C
  have hg_cont : Continuous g :=
    (((hG_cont.mono (hV_sub_ball.trans Metric.ball_subset_closedBall)).mono
      sdiff_subset).comp_continuous continuous_subtype_val (fun x ↦ x.2)).subtype_mk _
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  rintro ⟨u, huV, huS⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub, hemb₁⟩ := hG_loc u ⟨hV_sub_ball huV, huS⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
    (hV_open.inter (Metric.isOpen_ball : IsOpen (Metric.ball u r₁))) u
    ⟨huV, Metric.mem_ball_self hr₁_pos⟩
  let B : Set (Euc (m + 1)) := Metric.ball u r
  have hB_VS : B ⊆ V \ S := fun w hw ↦ ⟨(hr_sub hw).1, (hr₁_sub (hr_sub hw).2).2⟩
  have hB_r1 : B ⊆ Metric.ball u r₁ := hr_sub.trans inter_subset_right
  have hemb_B : IsOpenEmbedding (B.domRestrict G) := by
    let j : B → Metric.ball u r₁ := fun w ↦ ⟨w.1, hB_r1 w.2⟩
    have hj_emb : IsOpenEmbedding j := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_subtype_val.subtype_mk _)
        (fun a b hab ↦ Subtype.ext (congrArg (fun x : Metric.ball u r₁ ↦ x.1) hab))
        fun U hU ↦ ?_
      have hU_euc : IsOpen (Subtype.val '' U : Set (Euc (m + 1))) :=
        Metric.isOpen_ball.isOpenMap_subtype_val U hU
      have hpre_eq :
          (Subtype.val ⁻¹' (Subtype.val '' U : Set (Euc (m + 1))) : Set (Metric.ball u r₁)) =
            j '' U := by
        ext ⟨w, hw⟩
        constructor
        · rintro ⟨a, haU, ha_eq⟩
          exact ⟨a, haU, Subtype.ext ha_eq⟩
        · rintro ⟨a, haU, hja⟩
          exact ⟨a, haU, congrArg Subtype.val hja⟩
      rw [← hpre_eq]
      exact hU_euc.preimage continuous_subtype_val
    have hcomp : B.domRestrict G = (Metric.ball u r₁).domRestrict G ∘ j := rfl
    rw [hcomp]
    exact hemb₁.comp hj_emb
  let S_dom : Set ↥(V \ S) := Subtype.val ⁻¹' B
  have hS_open : IsOpen S_dom := Metric.isOpen_ball.preimage continuous_subtype_val
  let φ : S_dom ≃ₜ B :=
    { toFun := fun q ↦ ⟨q.1.1, q.2⟩
      invFun := fun w ↦ ⟨⟨w.1, hB_VS w.2⟩, w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  refine ⟨S_dom, hS_open.mem_nhds (Metric.mem_ball_self (x := u) hr_pos), ?_⟩
  have hemb_comp : IsOpenEmbedding (B.domRestrict G ∘ φ) := hemb_B.comp φ.isOpenEmbedding
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact hg_cont.comp continuous_subtype_val
  · intro a b hab
    exact hemb_comp.injective (congrArg Subtype.val hab)
  · intro U hU
    have hU_euc : IsOpen ((B.domRestrict G ∘ φ) '' U) := hemb_comp.isOpenMap U hU
    have hpre_eq : (Subtype.val ⁻¹' ((B.domRestrict G ∘ φ) '' U) : Set C) =
        S_dom.domRestrict g '' U := by
      ext ⟨y, hyC⟩
      constructor
      · rintro ⟨a, haU, ha_eq⟩
        exact ⟨a, haU, Subtype.ext ha_eq⟩
      · rintro ⟨a, haU, hga⟩
        exact ⟨a, haU, congrArg Subtype.val hga⟩
    rw [← hpre_eq]
    exact hU_euc.preimage continuous_subtype_val

private lemma puncturedMap_isProperMap {m : ℕ}
    {δ ρ : ℝ} {S W V B_tgt C : Set (Euc (m + 1))}
    {G : Euc (m + 1) → Euc (m + 1)} (hG_cont : ContinuousOn G (Metric.closedBall 0 δ))
    (hW_eq : W = Metric.ball 0 δ ∩ G ⁻¹' Metric.ball (G 0) ρ)
    (h0_W : (0 : Euc (m + 1)) ∈ W)
    (hV_eq : V = connectedComponentIn W 0)
    (hB_tgt_eq : B_tgt = Metric.ball (G 0) ρ \ (G '' (Metric.closedBall 0 δ ∩ S)))
    (hC_sub : C ⊆ B_tgt)
    (hmin : ∀ u ∈ Metric.sphere (0 : Euc (m + 1)) δ, ρ ≤ ‖G u - G 0‖)
    (hmaps : Set.MapsTo G (V \ S) C) :
    IsProperMap (hmaps.restrict G (V \ S) C) := by
  let g := hmaps.restrict G (V \ S) C
  have hV_sub_W : V ⊆ W := hV_eq ▸ connectedComponentIn_subset W 0
  have hV_sub_ball : V ⊆ Metric.ball (0 : Euc (m + 1)) δ :=
    hV_sub_W.trans (hW_eq ▸ inter_subset_left)
  have hg_cont : Continuous g :=
    (((hG_cont.mono (hV_sub_ball.trans Metric.ball_subset_closedBall)).mono
      sdiff_subset).comp_continuous continuous_subtype_val (fun x ↦ x.2)).subtype_mk _
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hg_cont, fun K_sub hK_comp ↦ ?_⟩
  let K_euc : Set (Euc (m + 1)) := Subtype.val '' K_sub
  have hK_euc_closed : IsClosed K_euc := (hK_comp.image continuous_subtype_val).isClosed
  let P_euc : Set (Euc (m + 1)) := (V \ S) ∩ G ⁻¹' K_euc
  have hP_sub_cb : P_euc ⊆ Metric.closedBall (0 : Euc (m + 1)) δ :=
    (inter_subset_left.trans sdiff_subset).trans
      (hV_sub_ball.trans Metric.ball_subset_closedBall)
  have hP_closed : IsClosed P_euc := by
    rw [← closure_subset_iff_isClosed]
    intro z hz_cl
    have hz_cb : z ∈ Metric.closedBall (0 : Euc (m + 1)) δ :=
      (isClosed_closedBall.closure_subset_iff.mpr hP_sub_cb) hz_cl
    have hGz_K : G z ∈ K_euc := by
      have hcont_sub : ContinuousOn G (closure P_euc) :=
        hG_cont.mono (isClosed_closedBall.closure_subset_iff.mpr hP_sub_cb)
      have himg_sub : G '' P_euc ⊆ K_euc := image_subset_iff.mpr fun _ hw ↦ hw.2
      exact (hK_euc_closed.closure_subset_iff.mpr himg_sub)
        (hcont_sub.image_closure ⟨z, hz_cl, rfl⟩)
    rcases hGz_K with ⟨y_sub, hyK, hy_eq⟩
    have hy_B : y_sub.1 ∈ B_tgt := hC_sub y_sub.2
    rw [hB_tgt_eq] at hy_B
    have hGz_B : G z ∈ Metric.ball (G 0) ρ \ (G '' (Metric.closedBall 0 δ ∩ S)) :=
      hy_eq ▸ hy_B
    have hz_ball : z ∈ Metric.ball (0 : Euc (m + 1)) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_closedBall, dist_zero_right] at hz_cb
      refine lt_of_le_of_ne hz_cb fun heq ↦ ?_
      have hzsph : z ∈ Metric.sphere (0 : Euc (m + 1)) δ := by
        rw [Metric.mem_sphere, dist_zero_right]
        exact heq
      have hle := hmin z hzsph
      have hlt : ‖G z - G 0‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hGz_B.1
      linarith
    have hz_W : z ∈ W := by rw [hW_eq]; exact ⟨hz_ball, hGz_B.1⟩
    have hz_nS : z ∉ S := fun hzS ↦ hGz_B.2 ⟨z, ⟨Metric.ball_subset_closedBall hz_ball, hzS⟩, rfl⟩
    have hz_V : z ∈ V := by
      rw [hV_eq]
      have hV_cl_in_W :
          (Subtype.val ⁻¹' connectedComponentIn W 0 : Set W) = connectedComponent ⟨0, h0_W⟩ := by
        ext ⟨w, hw⟩
        change w ∈ connectedComponentIn W 0 ↔ (⟨w, hw⟩ : W) ∈ connectedComponent ⟨0, h0_W⟩
        rw [connectedComponentIn_eq_image h0_W]
        constructor
        · rintro ⟨⟨a, ha⟩, ha_mem, hwa⟩
          have heq : (⟨a, ha⟩ : W) = ⟨w, hw⟩ := Subtype.ext hwa
          exact heq ▸ ha_mem
        · intro hw_mem
          exact ⟨⟨w, hw⟩, hw_mem, rfl⟩
      have hV_closed_W : IsClosed (Subtype.val ⁻¹' connectedComponentIn W 0 : Set W) := by
        rw [hV_cl_in_W]
        exact isClosed_connectedComponent
      have hcl_W :
          (⟨z, hz_W⟩ : W) ∈ closure (Subtype.val ⁻¹' connectedComponentIn W 0 : Set W) := by
        rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
        have himg_sub : Subtype.val '' (Subtype.val ⁻¹' connectedComponentIn W 0 : Set W) =
            connectedComponentIn W 0 := by
          ext w
          simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
            exists_eq_right]
          exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨connectedComponentIn_subset W 0 hw, hw⟩⟩
        rw [himg_sub, ← hV_eq]
        exact closure_mono (inter_subset_left.trans sdiff_subset) hz_cl
      exact hV_closed_W.closure_subset hcl_W
    exact ⟨⟨hz_V, hz_nS⟩, ⟨y_sub, hyK, hy_eq⟩⟩
  have hP_comp : IsCompact P_euc :=
    (isCompact_closedBall 0 δ).of_isClosed_subset hP_closed hP_sub_cb
  have hpre_eq : Subtype.val '' (g ⁻¹' K_sub) = P_euc := by
    ext z
    constructor
    · rintro ⟨⟨w, hw⟩, hw_mem, rfl⟩
      exact ⟨hw, g ⟨w, hw⟩, hw_mem, rfl⟩
    · rintro ⟨hzVS, ⟨y, hyK, hy_eq⟩⟩
      refine ⟨⟨z, hzVS⟩, ?_, rfl⟩
      have hgy : g ⟨z, hzVS⟩ = y := Subtype.ext hy_eq.symm
      rw [Set.mem_preimage, hgy]
      exact hyK
  rw [Topology.IsInducing.subtypeVal.isCompact_iff, hpre_eq]
  exact hP_comp

private lemma puncturedMap_injOn {m : ℕ} {V S C : Set (Euc (m + 1))}
    {G : Euc (m + 1) → Euc (m + 1)} (hmaps : Set.MapsTo G (V \ S) C)
    (hg_loc : IsLocalHomeomorph (hmaps.restrict G (V \ S) C))
    (hg_prop : IsProperMap (hmaps.restrict G (V \ S) C))
    (hC_conn : IsConnected C) {u₀ : Euc (m + 1)} (hu₀_VS : u₀ ∈ V \ S)
    (hu₀_uniq : ∀ u ∈ V \ S, G u = G u₀ → u = u₀) :
    Set.InjOn G (V \ S) := by
  let g := hmaps.restrict G (V \ S) C
  have hg_cov : IsCoveringMap g := hg_loc.isCoveringMap_of_isProperMap hg_prop
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC_conn.isPreconnected
  let y₀ : C := g ⟨u₀, hu₀_VS⟩
  have hdeg_one : hg_cov.degree y₀ = 1 := by
    rw [hg_cov.degree_apply]
    have hfib_eq : g ⁻¹' {y₀} = {⟨u₀, hu₀_VS⟩} := by
      ext ⟨u, hu⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
      exact ⟨fun hgu ↦ hu₀_uniq u hu hgu, fun huu₀ ↦ by subst huu₀; rfl⟩
    rw [hfib_eq]
    exact Nat.card_unique
  have hg_homeo : IsHomeomorph g :=
    (hg_cov.isHomeomorph_iff_degree_eq_one_of_preconnected y₀).mpr hdeg_one
  intro a ha b hb hab
  exact congrArg Subtype.val (hg_homeo.injective (Subtype.ext hab : g ⟨a, ha⟩ = g ⟨b, hb⟩))

/-- **Punctured proper-covering degree-1 injectivity engine**: if `G` is continuous on
`Metric.closedBall 0 δ` (`δ > 0`), locally an open embedding on `Metric.ball 0 δ \ S`, injective
on `Metric.closedBall 0 δ ∩ S` with `G(closedBall 0 δ \ S)` disjoint from `G(closedBall 0 δ ∩ S)`,
and every connected open neighborhood `V ⊆ Metric.ball 0 δ` of `0` remains connected after
removing `S` and contains a point `u₀ ∈ V \ S` with unique `G`-preimage in `V \ S`, then `G`
is injective on a small open ball `Metric.ball 0 δ'`. -/
theorem injOn_of_punctured_isLocalHomeomorph {m : ℕ}
    {δ : ℝ} (hδ : 0 < δ) {S : Set (Euc (m + 1))}
    (h0_S : (0 : Euc (m + 1)) ∈ S)
    {G : Euc (m + 1) → Euc (m + 1)} (hG_cont : ContinuousOn G (Metric.closedBall 0 δ))
    (hG_loc : ∀ u ∈ Metric.ball 0 δ \ S, ∃ r > 0,
      Metric.ball u r ⊆ Metric.ball 0 δ \ S ∧ IsOpenEmbedding ((Metric.ball u r).domRestrict G))
    (hG_inj_S : Set.InjOn G (Metric.closedBall 0 δ ∩ S))
    (hG_disj : ∀ q ∈ Metric.closedBall 0 δ \ S, ∀ p ∈ Metric.closedBall 0 δ ∩ S, G q ≠ G p)
    (hconn : ∀ V : Set (Euc (m + 1)), IsOpen V → IsConnected V → (0 : Euc (m + 1)) ∈ V →
      V ⊆ Metric.ball 0 δ → IsConnected (V \ S))
    (huniq : ∀ V : Set (Euc (m + 1)), IsOpen V → IsConnected V → (0 : Euc (m + 1)) ∈ V →
      V ⊆ Metric.ball 0 δ → ∃ u₀ ∈ V \ S, ∀ u ∈ V \ S, G u = G u₀ → u = u₀) :
    ∃ δ' > 0, δ' ≤ δ ∧ Set.InjOn G (Metric.ball 0 δ') := by
  obtain ⟨ρ, hρ_pos, hmin⟩ : ∃ ρ > 0, ∀ u ∈ Metric.sphere (0 : Euc (m + 1)) δ, ρ ≤ ‖G u - G 0‖ := by
    have hsne : (Metric.sphere (0 : Euc (m + 1)) δ).Nonempty := by
      refine ⟨EuclideanSpace.single 0 δ, ?_⟩
      simp [Real.norm_of_nonneg hδ.le]
    have hdist_cont : ContinuousOn (fun u ↦ ‖G u - G 0‖) (Metric.sphere 0 δ) :=
      ((hG_cont.mono Metric.sphere_subset_closedBall).sub continuousOn_const).norm
    obtain ⟨u_min, hu_min_sph, hu_min⟩ :=
      (isCompact_sphere (0 : Euc (m + 1)) δ).exists_isMinOn hsne hdist_cont
    have h0_Scb : (0 : Euc (m + 1)) ∈ Metric.closedBall 0 δ ∩ S :=
      ⟨Metric.mem_closedBall_self hδ.le, h0_S⟩
    refine ⟨‖G u_min - G 0‖, ?_, fun u hu ↦ hu_min hu⟩
    refine norm_pos_iff.mpr fun hsub ↦ ?_
    have h0 : G u_min = G 0 := sub_eq_zero.mp hsub
    have hu_cb : u_min ∈ Metric.closedBall (0 : Euc (m + 1)) δ :=
      Metric.sphere_subset_closedBall hu_min_sph
    by_cases hu_S : u_min ∈ S
    · have heq := hG_inj_S ⟨hu_cb, hu_S⟩ h0_Scb h0
      rw [heq, Metric.mem_sphere, dist_self] at hu_min_sph
      exact hδ.ne hu_min_sph
    · exact hG_disj u_min ⟨hu_cb, hu_S⟩ 0 h0_Scb h0
  obtain ⟨W, hW_eq⟩ : ∃ W : Set (Euc (m + 1)),
      W = Metric.ball 0 δ ∩ G ⁻¹' Metric.ball (G 0) ρ := ⟨_, rfl⟩
  have hW_open : IsOpen W := by
    rw [hW_eq]
    exact (hG_cont.mono Metric.ball_subset_closedBall).isOpen_inter_preimage
      Metric.isOpen_ball Metric.isOpen_ball
  have h0_W : (0 : Euc (m + 1)) ∈ W := by
    rw [hW_eq]
    exact ⟨Metric.mem_ball_self (x := (0 : Euc (m + 1))) hδ,
      Metric.mem_ball_self (x := G 0) hρ_pos⟩
  obtain ⟨V, hV_eq⟩ : ∃ V : Set (Euc (m + 1)), V = connectedComponentIn W 0 := ⟨_, rfl⟩
  have hV_open : IsOpen V := by rw [hV_eq]; exact hW_open.connectedComponentIn
  have h0_V : (0 : Euc (m + 1)) ∈ V := by rw [hV_eq]; exact mem_connectedComponentIn h0_W
  have hV_sub_W : V ⊆ W := by rw [hV_eq]; exact connectedComponentIn_subset W 0
  have hV_sub_ball : V ⊆ Metric.ball (0 : Euc (m + 1)) δ :=
    hV_sub_W.trans (hW_eq ▸ inter_subset_left)
  have hV_conn : IsConnected V := by
    rw [hV_eq]
    exact ⟨⟨0, hV_eq ▸ h0_V⟩, isPreconnected_connectedComponentIn⟩
  have hVS_conn : IsConnected (V \ S) := hconn V hV_open hV_conn h0_V hV_sub_ball
  obtain ⟨B_tgt, hB_tgt_eq⟩ : ∃ B_tgt : Set (Euc (m + 1)),
      B_tgt = Metric.ball (G 0) ρ \ (G '' (Metric.closedBall 0 δ ∩ S)) := ⟨_, rfl⟩
  have hG_VS_sub : G '' (V \ S) ⊆ B_tgt := by
    rw [hB_tgt_eq]
    rintro _ ⟨u, ⟨huV, huS⟩, rfl⟩
    exact ⟨(hW_eq ▸ hV_sub_W huV).2, fun ⟨p, hp, hGp⟩ ↦
      hG_disj u ⟨Metric.ball_subset_closedBall (hV_sub_ball huV), huS⟩ p hp hGp.symm⟩
  have hG_VS_conn : IsConnected (G '' (V \ S)) :=
    hVS_conn.image G
      ((hG_cont.mono (hV_sub_ball.trans Metric.ball_subset_closedBall)).mono sdiff_subset)
  obtain ⟨u₀, hu₀_VS, hu₀_uniq⟩ := huniq V hV_open hV_conn h0_V hV_sub_ball
  obtain ⟨C, hC_eq⟩ : ∃ C : Set (Euc (m + 1)), C = connectedComponentIn B_tgt (G u₀) := ⟨_, rfl⟩
  have hC_conn : IsConnected C := by
    rw [hC_eq]
    exact ⟨⟨G u₀, mem_connectedComponentIn (hG_VS_sub ⟨u₀, hu₀_VS, rfl⟩)⟩,
      isPreconnected_connectedComponentIn⟩
  have hG_VS_C : G '' (V \ S) ⊆ C := by
    rw [hC_eq]
    exact hG_VS_conn.isPreconnected.subset_connectedComponentIn
      (⟨u₀, hu₀_VS, rfl⟩ : G u₀ ∈ G '' (V \ S)) hG_VS_sub
  have hmaps : Set.MapsTo G (V \ S) C := fun u hu ↦ hG_VS_C ⟨u, hu, rfl⟩
  have hg_loc := puncturedMap_isLocalHomeomorph hV_open hV_sub_ball hG_cont hG_loc hmaps
  have hC_sub : C ⊆ B_tgt := by rw [hC_eq]; exact connectedComponentIn_subset B_tgt (G u₀)
  have hg_prop := puncturedMap_isProperMap hG_cont hW_eq h0_W hV_eq hB_tgt_eq hC_sub hmin hmaps
  have hG_VS_inj := puncturedMap_injOn hmaps hg_loc hg_prop hC_conn hu₀_VS hu₀_uniq
  have hG_V_inj : Set.InjOn G V := by
    intro a ha b hb hab
    by_cases haS : a ∈ S
    · by_cases hbS : b ∈ S
      · exact hG_inj_S ⟨Metric.ball_subset_closedBall (hV_sub_ball ha), haS⟩
          ⟨Metric.ball_subset_closedBall (hV_sub_ball hb), hbS⟩ hab
      · exact (hG_disj b ⟨Metric.ball_subset_closedBall (hV_sub_ball hb), hbS⟩ a
          ⟨Metric.ball_subset_closedBall (hV_sub_ball ha), haS⟩ hab.symm).elim
    · by_cases hbS : b ∈ S
      · exact (hG_disj a ⟨Metric.ball_subset_closedBall (hV_sub_ball ha), haS⟩ b
          ⟨Metric.ball_subset_closedBall (hV_sub_ball hb), hbS⟩ hab).elim
      · exact hG_VS_inj ⟨ha, haS⟩ ⟨hb, hbS⟩ hab
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hV_open 0 h0_V
  let δ' : ℝ := min r₁ δ
  refine ⟨δ', lt_min hr₁_pos hδ, min_le_right _ _, ?_⟩
  exact hG_V_inj.mono ((Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub)

end Papers.arxiv_2609_18308
