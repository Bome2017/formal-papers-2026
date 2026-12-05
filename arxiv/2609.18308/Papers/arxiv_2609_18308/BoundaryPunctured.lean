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

public import Papers.arxiv_2609_18308.PuncturedTransfer
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Punctured Boundary Half-Space Local-Homeomorphism Transfer

This module lifts a punctured half-space boundary-chart local homeomorphism hypothesis off a closed
thin boundary locus `S ⊆ {u | u 0 = 0}` to a full local homeomorphism of `ϕ s₀` at `x ∈ frontier Ω`
via odd reflection and the punctured covering engine (`injOn_of_punctured_isLocalHomeomorph`),
supporting boundary edges and boundary vertices in Cases 2 and 3.

## Main declarations

- `Papers.arxiv_2609_18308.isLocalHomeomorphOn_boundary_of_punctured`

## Source correspondence

Corresponds to the boundary-edge and boundary-vertex local-homeomorphism transfer arguments in
Section 2, Proof of Theorem 1, Cases 2 and 3 (`\label{thm: criterion}`, lines 201 and 234) of
`cas-sc-sample.tex` (`arXiv:2609.18308`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18308

open Set Topology Metric Filter

private lemma reflectCoordZero_add (m : ℕ) (a b : Euc (m + 1)) :
    reflectCoordZero m (a + b) = reflectCoordZero m a + reflectCoordZero m b := by
  ext j
  refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp
  ring

private lemma reflectCoordZero_sub (m : ℕ) (a b : Euc (m + 1)) :
    reflectCoordZero m (a - b) = reflectCoordZero m a - reflectCoordZero m b := by
  ext j
  refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp
  ring

private lemma oddReflectMap_coord0_neg {m : ℕ} {g : Euc (m + 1) → Euc (m + 1)}
    {δ : ℝ} (hg_nonneg : ∀ w ∈ Metric.ball 0 δ, 0 ≤ w 0 → 0 ≤ g w 0)
    (hg_bdry : ∀ w ∈ Metric.ball 0 δ, 0 ≤ w 0 → (w 0 = 0 ↔ g w 0 = 0))
    {u : Euc (m + 1)} (hu_ball : u ∈ Metric.ball 0 δ) (hu_neg : u 0 < 0) :
    oddReflectMap m g u 0 < 0 := by
  rw [oddReflectMap_of_neg hu_neg, reflectCoordZero_apply_zero]
  have hru_pos : 0 < reflectCoordZero m u 0 := by rw [reflectCoordZero_apply_zero]; linarith
  have hru_ball : reflectCoordZero m u ∈ Metric.ball (0 : Euc (m + 1)) δ := by
    simpa [Metric.mem_ball, dist_zero_right, norm_reflectCoordZero] using hu_ball
  have hge := hg_nonneg (reflectCoordZero m u) hru_ball hru_pos.le
  have hne : g (reflectCoordZero m u) 0 ≠ 0 := fun h0 ↦
    hru_pos.ne' ((hg_bdry (reflectCoordZero m u) hru_ball hru_pos.le).mpr h0)
  linarith [lt_of_le_of_ne hge hne.symm]

private lemma oddReflectMap_coord0_pos {m : ℕ} {g : Euc (m + 1) → Euc (m + 1)}
    {δ : ℝ} (hg_nonneg : ∀ w ∈ Metric.ball 0 δ, 0 ≤ w 0 → 0 ≤ g w 0)
    (hg_bdry : ∀ w ∈ Metric.ball 0 δ, 0 ≤ w 0 → (w 0 = 0 ↔ g w 0 = 0))
    {u : Euc (m + 1)} (hu_ball : u ∈ Metric.ball 0 δ) (hu_pos : 0 < u 0) :
    0 < oddReflectMap m g u 0 := by
  rw [oddReflectMap_of_nonneg hu_pos.le]
  have hge := hg_nonneg u hu_ball hu_pos.le
  have hne : g u 0 ≠ 0 := fun h0 ↦ hu_pos.ne' ((hg_bdry u hu_ball hu_pos.le).mpr h0)
  exact lt_of_le_of_ne hge hne.symm

private lemma eq_zero_of_oddReflectMap_coord0_eq_zero {m : ℕ} {g : Euc (m + 1) → Euc (m + 1)}
    {δ : ℝ} (hg_nonneg : ∀ w ∈ Metric.ball 0 δ, 0 ≤ w 0 → 0 ≤ g w 0)
    (hg_bdry : ∀ w ∈ Metric.ball 0 δ, 0 ≤ w 0 → (w 0 = 0 ↔ g w 0 = 0))
    {u : Euc (m + 1)} (hu_ball : u ∈ Metric.ball 0 δ)
    (hGu : oddReflectMap m g u 0 = 0) : u 0 = 0 := by
  rcases lt_trichotomy (u 0) 0 with hneg | hz | hpos
  · exact absurd hGu (oddReflectMap_coord0_neg hg_nonneg hg_bdry hu_ball hneg).ne
  · exact hz
  · exact absurd hGu (oddReflectMap_coord0_pos hg_nonneg hg_bdry hu_ball hpos).ne'

private lemma pos_of_oddReflectMap_coord0_pos {m : ℕ} {g : Euc (m + 1) → Euc (m + 1)}
    {δ : ℝ} (hg_nonneg : ∀ w ∈ Metric.ball 0 δ, 0 ≤ w 0 → 0 ≤ g w 0)
    (hg_bdry : ∀ w ∈ Metric.ball 0 δ, 0 ≤ w 0 → (w 0 = 0 ↔ g w 0 = 0))
    {u : Euc (m + 1)} (hu_ball : u ∈ Metric.ball 0 δ)
    (hGu : 0 < oddReflectMap m g u 0) : 0 < u 0 := by
  by_contra hle
  rcases eq_or_lt_of_le (not_lt.mp hle) with hz | hneg
  · have hGz : oddReflectMap m g u 0 = 0 := by
      rw [oddReflectMap_of_nonneg hz.ge]
      exact (hg_bdry u hu_ball hz.ge).mp hz
    exact hGu.ne' hGz
  · have hG_neg := oddReflectMap_coord0_neg hg_nonneg hg_bdry hu_ball hneg
    linarith

private lemma oddReflectMap_isOpenEmbedding_at_bdry {m : ℕ} {g : Euc (m + 1) → Euc (m + 1)}
    {δ : ℝ} {S : Set (Euc (m + 1))} (hS_closed : IsClosed S)
    (hg_cont : ContinuousOn g {w ∈ Metric.ball 0 δ | 0 ≤ w 0})
    (hg_nonneg : ∀ w ∈ Metric.ball 0 δ, 0 ≤ w 0 → 0 ≤ g w 0)
    (hg_bdry : ∀ w ∈ Metric.ball 0 δ, 0 ≤ w 0 → (w 0 = 0 ↔ g w 0 = 0))
    {u : Euc (m + 1)} (hu : u ∈ Metric.ball 0 δ \ S) (hu0 : u 0 = 0)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (hg_inj : Set.InjOn g {w ∈ Metric.ball u r₀ | 0 ≤ w 0}) :
    ∃ r > 0, Metric.ball u r ⊆ Metric.ball 0 δ \ S ∧
      IsOpenEmbedding ((Metric.ball u r).domRestrict (oddReflectMap m g)) := by
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp
    (Metric.isOpen_ball.sdiff hS_closed) u hu
  let r : ℝ := min r₀ r₁
  have hr_pos : 0 < r := lt_min hr₀_pos hr₁_pos
  have hr_sub : Metric.ball u r ⊆ Metric.ball 0 δ \ S :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hr₁_sub
  let h : Euc (m + 1) → Euc (m + 1) := fun v ↦ g (u + v) - g u
  have hadd_0 : ∀ v : Euc (m + 1), (u + v) 0 = v 0 := fun v ↦ by
    change u.ofLp 0 + v.ofLp 0 = v.ofLp 0
    rw [hu0, zero_add]
  have hgu0 : g u 0 = 0 := (hg_bdry u hu.1 hu0.ge).mp hu0
  have hh_0 : ∀ v : Euc (m + 1), h v 0 = g (u + v) 0 := fun v ↦ by
    change (g (u + v)).ofLp 0 - (g u).ofLp 0 = (g (u + v)).ofLp 0
    rw [hgu0, sub_zero]
  have hball_u : ∀ v ∈ Metric.ball (0 : Euc (m + 1)) r, u + v ∈ Metric.ball u r := fun v hv ↦ by
    simpa [Metric.mem_ball, dist_eq_norm] using hv
  have hball_big : ∀ v ∈ Metric.ball (0 : Euc (m + 1)) r, u + v ∈ Metric.ball 0 δ :=
    fun v hv ↦ (hr_sub (hball_u v hv)).1
  have hh_cont : ContinuousOn h {v ∈ Metric.ball 0 r | 0 ≤ v 0} := by
    have h_trans : ContinuousOn (fun v ↦ g (u + v)) {v ∈ Metric.ball 0 r | 0 ≤ v 0} :=
      hg_cont.comp (continuous_const.add continuous_id).continuousOn
        fun v hv ↦ ⟨hball_big v hv.1, (hadd_0 v).symm ▸ hv.2⟩
    exact h_trans.sub continuousOn_const
  have hh_nonneg : ∀ v ∈ Metric.ball (0 : Euc (m + 1)) r, 0 ≤ v 0 → 0 ≤ h v 0 := fun v hv hv0 ↦ by
    rw [hh_0 v]
    exact hg_nonneg (u + v) (hball_big v hv) ((hadd_0 v).symm ▸ hv0)
  have hh_bdry : ∀ v ∈ Metric.ball (0 : Euc (m + 1)) r, 0 ≤ v 0 → (v 0 = 0 ↔ h v 0 = 0) := by
    intro v hv hv0
    rw [hh_0 v, ← hadd_0 v]
    exact hg_bdry (u + v) (hball_big v hv) ((hadd_0 v).symm ▸ hv0)
  have hh_inj : Set.InjOn h {v ∈ Metric.ball 0 r | 0 ≤ v 0} := by
    intro v₁ hv₁ v₂ hv₂ heq
    have h1 : u + v₁ ∈ {w ∈ Metric.ball u r₀ | 0 ≤ w 0} :=
      ⟨Metric.ball_subset_ball (min_le_left _ _) (hball_u v₁ hv₁.1), (hadd_0 v₁).symm ▸ hv₁.2⟩
    have h2 : u + v₂ ∈ {w ∈ Metric.ball u r₀ | 0 ≤ w 0} :=
      ⟨Metric.ball_subset_ball (min_le_left _ _) (hball_u v₂ hv₂.1), (hadd_0 v₂).symm ▸ hv₂.2⟩
    exact add_left_cancel (hg_inj h1 h2 (sub_left_inj.mp heq))
  have hh_emb :
      IsOpenEmbedding ((Metric.ball (0 : Euc (m + 1)) r).domRestrict (oddReflectMap m h)) :=
    halfBall_oddReflection_isOpenEmbedding hh_cont hh_nonneg hh_bdry hh_inj
  have hodd_rel : ∀ v : Euc (m + 1),
      oddReflectMap m g (u + v) = g u + oddReflectMap m h v := by
    intro v
    rcases le_or_gt 0 (v 0) with hv_ge | hv_neg
    · rw [oddReflectMap_of_nonneg hv_ge, oddReflectMap_of_nonneg ((hadd_0 v).symm ▸ hv_ge)]
      dsimp [h]
      abel
    · have huv_neg : (u + v) 0 < 0 := (hadd_0 v).symm ▸ hv_neg
      rw [oddReflectMap_of_neg huv_neg, oddReflectMap_of_neg hv_neg]
      have hru : reflectCoordZero m (u + v) = u + reflectCoordZero m v := by
        rw [reflectCoordZero_add, reflectCoordZero_eq_self_of_zero hu0]
      have hrgu : reflectCoordZero m (g u) = g u := reflectCoordZero_eq_self_of_zero hgu0
      dsimp [h]
      rw [hru, reflectCoordZero_sub, hrgu]
      abel
  let ψ : Metric.ball u r ≃ₜ Metric.ball (0 : Euc (m + 1)) r :=
    { toFun := fun w ↦ ⟨w.1 - u, by
        have hw : dist w.1 u < r := w.2
        simpa [Metric.mem_ball, dist_eq_norm] using hw⟩
      invFun := fun v ↦ ⟨u + v.1, hball_u v.1 v.2⟩
      left_inv := fun w ↦ Subtype.ext (add_sub_cancel u w.1)
      right_inv := fun v ↦ Subtype.ext (add_sub_cancel_left u v.1)
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.sub continuous_const)
        fun w ↦ by
          have hw : dist w.1 u < r := w.2
          simpa [Metric.mem_ball, dist_eq_norm] using hw
      continuous_invFun := Continuous.subtype_mk (continuous_const.add continuous_subtype_val)
        fun v ↦ hball_u v.1 v.2 }
  have hcomp : (Metric.ball u r).domRestrict (oddReflectMap m g) =
      (Homeomorph.addLeft (g u)) ∘
        ((Metric.ball (0 : Euc (m + 1)) r).domRestrict (oddReflectMap m h)) ∘ ψ := by
    ext ⟨w, hw⟩ j
    change (oddReflectMap m g w) j = (g u + oddReflectMap m h (w - u)) j
    rw [← hodd_rel (w - u), add_sub_cancel]
  refine ⟨r, hr_pos, hr_sub, ?_⟩
  rw [hcomp]
  exact (Homeomorph.addLeft (g u)).isOpenEmbedding.comp (hh_emb.comp ψ.isOpenEmbedding)

private lemma boundary_punctured_localOpenEmb {m : ℕ} {Ω : Set (Euc (m + 1))}
    (hΩ : IsCompactDomain Ω) {f : Euc (m + 1) → Euc (m + 1)}
    (hmaps : Set.MapsTo f Ω Ω) (hf_cont : ContinuousOn f Ω)
    {ε_x : ℝ} {Φ_x : Euc (m + 1) → Euc (m + 1)}
    (hΦ_x_inj : Set.InjOn Φ_x (Metric.ball 0 ε_x))
    (hΦ_x_cont : ContinuousOn Φ_x (Metric.ball 0 ε_x))
    (hΦ_x_Ω : ∀ u ∈ Metric.ball 0 ε_x, 0 ≤ u 0 ↔ Φ_x u ∈ Ω)
    (hΦ_x_fr : ∀ u ∈ Metric.ball 0 ε_x, u 0 = 0 ↔ Φ_x u ∈ frontier Ω)
    {ε_y : ℝ} {U_y : Set (Euc (m + 1))} {Φ_y : Euc (m + 1) → Euc (m + 1)}
    (hU_y : IsOpen U_y)
    {inv_y : Euc (m + 1) → Euc (m + 1)} (hinv_y_cont : ContinuousOn inv_y U_y)
    (hinv_y_right : ∀ w ∈ U_y, inv_y w ∈ Metric.ball 0 ε_y ∧ Φ_y (inv_y w) = w)
    {δ : ℝ} (hδ_ε : δ ≤ ε_x)
    (hmaps_Uy : ∀ u ∈ Metric.ball 0 δ, 0 ≤ u 0 → f (Φ_x u) ∈ U_y)
    {S : Set (Euc (m + 1))} (hS_closed : IsClosed S) (hS_0 : ∀ u ∈ S, u 0 = 0)
    (hloc_half : ∀ u (hu : u ∈ Metric.ball 0 ε_x \ S) (hu0 : 0 ≤ u 0),
      IsLocalHomeomorphOn (hmaps.restrict f Ω Ω) {⟨Φ_x u, (hΦ_x_Ω u hu.1).mp hu0⟩})
    {g : Euc (m + 1) → Euc (m + 1)}
    (hg_eq : ∀ u : Euc (m + 1), g u = if 0 ≤ u 0 then inv_y (f (Φ_x u)) else 0)
    (hg_cont : ContinuousOn g {w ∈ Metric.ball 0 δ | 0 ≤ w 0})
    (hg_nonneg : ∀ w ∈ Metric.ball 0 δ, 0 ≤ w 0 → 0 ≤ g w 0)
    (hg_bdry : ∀ w ∈ Metric.ball 0 δ, 0 ≤ w 0 → (w 0 = 0 ↔ g w 0 = 0)) :
    ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ \ S, ∃ r > 0,
      Metric.ball u r ⊆ Metric.ball 0 δ \ S ∧
      IsOpenEmbedding ((Metric.ball u r).domRestrict (oddReflectMap m g)) := by
  let G := oddReflectMap m g
  have hpos : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ \ S, 0 < u 0 → ∃ r > 0,
      Metric.ball u r ⊆ Metric.ball 0 δ \ S ∧
      IsOpenEmbedding ((Metric.ball u r).domRestrict G) := by
    intro u ⟨hu_δ, hu_nS⟩ hu_pos
    have hu_ε : u ∈ Metric.ball 0 ε_x := Metric.ball_subset_ball hδ_ε hu_δ
    have hΦu_int : Φ_x u ∈ interior Ω := by
      have hΩ_m : Φ_x u ∈ Ω := (hΦ_x_Ω u hu_ε).mp hu_pos.le
      by_contra hnint
      have hfr : Φ_x u ∈ frontier Ω := hΩ.frontier_eq_diff_interior ▸ ⟨hΩ_m, hnint⟩
      exact hu_pos.ne' ((hΦ_x_fr u hu_ε).mpr hfr)
    obtain ⟨r₀, hr₀_pos, _, hemb_f⟩ :=
      exists_ball_openEmbedding_of_isLocalHomeomorphOn_interior hmaps hf_cont hΦu_int
        (hloc_half u ⟨hu_ε, hu_nS⟩ hu_pos.le)
    have hΦ_at_u : ContinuousAt Φ_x u :=
      hΦ_x_cont.continuousAt (Metric.isOpen_ball.mem_nhds hu_ε)
    have hopen_pos : IsOpen ((Metric.ball (0 : Euc (m + 1)) δ \ S) ∩ {w : Euc (m + 1) | 0 < w 0}) :=
      (Metric.isOpen_ball.sdiff hS_closed).inter
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) 0))
    have hnhds_u : ((Metric.ball (0 : Euc (m + 1)) δ \ S) ∩ {w : Euc (m + 1) | 0 < w 0}) ∩
        Φ_x ⁻¹' Metric.ball (Φ_x u) r₀ ∈ 𝓝 u :=
      Filter.inter_mem (hopen_pos.mem_nhds ⟨⟨hu_δ, hu_nS⟩, hu_pos⟩)
        (hΦ_at_u.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos)))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds_u
    refine ⟨r, hr_pos, fun w hw ↦ (hr_sub hw).1.1, ?_⟩
    have hinv_y_inj : Set.InjOn inv_y U_y := fun w₁ hw₁ w₂ hw₂ heq ↦ by
      rw [← (hinv_y_right w₁ hw₁).2, ← (hinv_y_right w₂ hw₂).2, heq]
    have hemb_invy : IsOpenEmbedding (U_y.domRestrict inv_y) :=
      hU_y.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
        (E := Euc (m + 1)) (F := Euc (m + 1)) hinv_y_cont hinv_y_inj rfl
    have hemb_Φr : IsOpenEmbedding ((Metric.ball u r).domRestrict Φ_x) := by
      have hsub_ε : Metric.ball u r ⊆ Metric.ball 0 ε_x :=
        fun w hw ↦ Metric.ball_subset_ball hδ_ε (hr_sub hw).1.1.1
      exact Metric.isOpen_ball.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
        (E := Euc (m + 1)) (F := Euc (m + 1))
        (hΦ_x_cont.mono hsub_ε) (hΦ_x_inj.mono hsub_ε) rfl
    let j_Φ : Metric.ball u r → Metric.ball (Φ_x u) r₀ := fun w ↦ ⟨Φ_x w.1, (hr_sub w.2).2⟩
    have hj_emb : IsOpenEmbedding j_Φ := isOpenEmbedding_subtype_codomain j_Φ hemb_Φr
    let F_sub : Metric.ball u r → U_y := fun w ↦
      ⟨(Metric.ball (Φ_x u) r₀).domRestrict f (j_Φ w),
        hmaps_Uy w.1 (hr_sub w.2).1.1.1 (hr_sub w.2).1.2.le⟩
    have hF_emb : IsOpenEmbedding F_sub :=
      isOpenEmbedding_subtype_codomain F_sub (hemb_f.comp hj_emb)
    have hcomp : (Metric.ball u r).domRestrict G = U_y.domRestrict inv_y ∘ F_sub := by
      ext ⟨w, hw⟩ j
      have hw0 : 0 ≤ w 0 := (hr_sub hw).1.2.le
      change G w j = inv_y (f (Φ_x w)) j
      dsimp [G]
      rw [oddReflectMap_of_nonneg hw0, hg_eq w, ite_eq_left hw0]
    rw [hcomp]
    exact hemb_invy.comp hF_emb
  intro u hu
  rcases lt_trichotomy (u 0) 0 with hu_neg | hu0 | hu_pos
  · let u' : Euc (m + 1) := reflectCoordZero m u
    have hu'_0 : 0 < u' 0 := by
      rw [show u' 0 = -u 0 from reflectCoordZero_apply_zero m u]
      linarith
    have hu'_mem : u' ∈ Metric.ball (0 : Euc (m + 1)) δ \ S := by
      refine ⟨?_, fun hu'S ↦ hu'_0.ne' (hS_0 u' hu'S)⟩
      dsimp [u']
      simpa [Metric.mem_ball, dist_zero_right, norm_reflectCoordZero] using hu.1
    obtain ⟨r₁, hr₁_pos, hr₁_sub, hemb₁⟩ := hpos u' hu'_mem hu'_0
    let r : ℝ := min r₁ (-u 0)
    have hr_pos : 0 < r := lt_min hr₁_pos (neg_pos.mpr hu_neg)
    have hr_w_neg : ∀ w ∈ Metric.ball u r, w 0 < 0 := fun w hw ↦ by
      have hle : |w 0 - u 0| ≤ ‖w - u‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - u) 0
      have hlt : ‖w - u‖ < -u 0 := (Metric.mem_ball.mp hw).trans_le (min_le_right _ _)
      linarith [(abs_lt.mp (hle.trans_lt hlt)).2]
    have hr_ref_mem : ∀ w ∈ Metric.ball u r, reflectCoordZero m w ∈ Metric.ball u' r₁ := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm, ← reflectCoordZero_sub, norm_reflectCoordZero,
        ← dist_eq_norm]
      exact lt_of_lt_of_le hw (min_le_left _ _)
    have hr_sub : Metric.ball u r ⊆ Metric.ball 0 δ \ S := fun w hw ↦ by
      refine ⟨?_, fun hwS ↦ (hr_w_neg w hw).ne (hS_0 w hwS)⟩
      have hmem := (hr₁_sub (hr_ref_mem w hw)).1
      simpa [Metric.mem_ball, dist_zero_right, norm_reflectCoordZero] using hmem
    let reflHomeo : Euc (m + 1) ≃ₜ Euc (m + 1) :=
      { toFun := reflectCoordZero m
        invFun := reflectCoordZero m
        left_inv := reflectCoordZero_involutive m
        right_inv := reflectCoordZero_involutive m
        continuous_toFun := continuous_reflectCoordZero m
        continuous_invFun := continuous_reflectCoordZero m }
    let refl_ball : Metric.ball u r → Metric.ball u' r₁ :=
      fun w ↦ ⟨reflectCoordZero m w.1, hr_ref_mem w.1 w.2⟩
    have hrefl_emb : IsOpenEmbedding refl_ball := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        ((continuous_reflectCoordZero m).comp continuous_subtype_val |>.subtype_mk _)
        (fun a b hab ↦ Subtype.ext
          ((reflHomeo.injective (congrArg Subtype.val hab))))
        fun U hU ↦ ?_
      have hU_euc : IsOpen (Subtype.val '' U : Set (Euc (m + 1))) :=
        Metric.isOpen_ball.isOpenMap_subtype_val U hU
      have hU_ref : IsOpen (reflHomeo '' (Subtype.val '' U : Set (Euc (m + 1)))) :=
        reflHomeo.isOpenMap _ hU_euc
      have hpre_eq :
          (Subtype.val ⁻¹' (reflHomeo '' (Subtype.val '' U : Set (Euc (m + 1)))) :
            Set (Metric.ball u' r₁)) = refl_ball '' U := by
        ext ⟨y, hy⟩
        constructor
        · rintro ⟨_, ⟨a, haU, rfl⟩, ha_eq⟩
          exact ⟨a, haU, Subtype.ext ha_eq⟩
        · rintro ⟨a, haU, ha_eq⟩
          exact ⟨a.1, ⟨a, haU, rfl⟩, congrArg Subtype.val ha_eq⟩
      rw [← hpre_eq]
      exact hU_ref.preimage continuous_subtype_val
    have hcomp : (Metric.ball u r).domRestrict G =
        reflHomeo ∘ ((Metric.ball u' r₁).domRestrict G) ∘ refl_ball := by
      ext ⟨w, hw⟩ j
      change G w j = reflectCoordZero m (G (reflectCoordZero m w)) j
      dsimp [G]
      rw [oddReflectMap_of_neg (hr_w_neg w hw)]
      have hpos_ref : 0 ≤ reflectCoordZero m w 0 := by
        rw [reflectCoordZero_apply_zero]
        exact (neg_pos.mpr (hr_w_neg w hw)).le
      rw [oddReflectMap_of_nonneg hpos_ref]
    refine ⟨r, hr_pos, hr_sub, ?_⟩
    rw [hcomp]
    exact reflHomeo.isOpenEmbedding.comp (hemb₁.comp hrefl_emb)
  · have hu_ε : u ∈ Metric.ball 0 ε_x := Metric.ball_subset_ball hδ_ε hu.1
    obtain ⟨e, he_src, he_eq⟩ := hloc_half u ⟨hu_ε, hu.2⟩ hu0.ge ⟨Φ_x u, (hΦ_x_Ω u hu_ε).mp hu0.ge⟩
      (Set.mem_singleton _)
    obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp e.open_source
    have hΦu_O : Φ_x u ∈ O := by
      change (⟨Φ_x u, (hΦ_x_Ω u hu_ε).mp hu0.ge⟩ : Ω) ∈ Subtype.val ⁻¹' O
      rwa [hO_eq]
    have hΦ_at_u : ContinuousAt Φ_x u :=
      hΦ_x_cont.continuousAt (Metric.isOpen_ball.mem_nhds hu_ε)
    have hnhds_u : Metric.ball (0 : Euc (m + 1)) δ ∩ Φ_x ⁻¹' O ∈ 𝓝 u :=
      Filter.inter_mem (Metric.isOpen_ball.mem_nhds hu.1)
        (hΦ_at_u.preimage_mem_nhds (hO_open.mem_nhds hΦu_O))
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds_u
    have hg_inj : Set.InjOn g {w ∈ Metric.ball u r₀ | 0 ≤ w 0} := by
      intro w₁ hw₁ w₂ hw₂ heq
      have hw₁_δ : w₁ ∈ Metric.ball 0 δ := (hr₀_sub hw₁.1).1
      have hw₂_δ : w₂ ∈ Metric.ball 0 δ := (hr₀_sub hw₂.1).1
      have hw₁_ε : w₁ ∈ Metric.ball 0 ε_x := Metric.ball_subset_ball hδ_ε hw₁_δ
      have hw₂_ε : w₂ ∈ Metric.ball 0 ε_x := Metric.ball_subset_ball hδ_ε hw₂_δ
      rw [hg_eq w₁, hg_eq w₂, ite_eq_left hw₁.2, ite_eq_left hw₂.2] at heq
      have hf_eq : f (Φ_x w₁) = f (Φ_x w₂) := by
        rw [← (hinv_y_right _ (hmaps_Uy w₁ hw₁_δ hw₁.2)).2,
          ← (hinv_y_right _ (hmaps_Uy w₂ hw₂_δ hw₂.2)).2, heq]
      have hw₁_src : (⟨Φ_x w₁, (hΦ_x_Ω w₁ hw₁_ε).mp hw₁.2⟩ : Ω) ∈ e.source :=
        hO_eq ▸ (hr₀_sub hw₁.1).2
      have hw₂_src : (⟨Φ_x w₂, (hΦ_x_Ω w₂ hw₂_ε).mp hw₂.2⟩ : Ω) ∈ e.source :=
        hO_eq ▸ (hr₀_sub hw₂.1).2
      have hres_eq : hmaps.restrict f Ω Ω ⟨Φ_x w₁, (hΦ_x_Ω w₁ hw₁_ε).mp hw₁.2⟩ =
          hmaps.restrict f Ω Ω ⟨Φ_x w₂, (hΦ_x_Ω w₂ hw₂_ε).mp hw₂.2⟩ := Subtype.ext hf_eq
      have hΦ_eq : Φ_x w₁ = Φ_x w₂ := congrArg Subtype.val
        (e.injOn hw₁_src hw₂_src ((congrFun he_eq _).symm.trans (hres_eq.trans (congrFun he_eq _))))
      exact hΦ_x_inj hw₁_ε hw₂_ε hΦ_eq
    exact oddReflectMap_isOpenEmbedding_at_bdry hS_closed hg_cont hg_nonneg hg_bdry
      hu hu0 hr₀_pos hg_inj
  · exact hpos u hu hu_pos

/-- Lift a punctured half-space boundary-chart local homeomorphism assumption off a closed thin
subset `S ⊆ {u | u 0 = 0}` to `IsLocalHomeomorphOn` at `⟨x, hxΩ⟩`. -/
theorem isLocalHomeomorphOn_boundary_of_punctured {m : ℕ} {Ω : Set (Euc (m + 1))}
    (hΩ : IsCompactDomain Ω) {ι : Type*} [Finite ι] {K : GridDecomposition (m + 1) Ω ι}
    (hReg : IsRegularGrid K) {s₀ : ℝ} {ϕ : ℝ → Euc (m + 1) → Euc (m + 1)}
    {ϕElem : ι → ℝ → Euc (m + 1) → Euc (m + 1)} (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    {x : Euc (m + 1)} (hxΩ : x ∈ Ω)
    {ε_x : ℝ} {U_x : Set (Euc (m + 1))} {Φ_x : Euc (m + 1) → Euc (m + 1)}
    (hε_x : 0 < ε_x) (hU_x : IsOpen U_x)
    (hΦ_x_bij : Set.BijOn Φ_x (Metric.ball 0 ε_x) U_x)
    (hΦ_x_cont : ContinuousOn Φ_x (Metric.ball 0 ε_x)) (hΦ_x0 : Φ_x 0 = x)
    (hΦ_x_Ω : ∀ u ∈ Metric.ball 0 ε_x, 0 ≤ u 0 ↔ Φ_x u ∈ Ω)
    (hΦ_x_fr : ∀ u ∈ Metric.ball 0 ε_x, u 0 = 0 ↔ Φ_x u ∈ frontier Ω)
    {S : Set (Euc (m + 1))} (hS_closed : IsClosed S) (h0_S : (0 : Euc (m + 1)) ∈ S)
    (hS_0 : ∀ u ∈ S, u 0 = 0)
    (hΦ_S_elem : ∃ i, x ∈ K.elem i ∧ ∀ u ∈ Metric.ball 0 ε_x ∩ S, Φ_x u ∈ K.elem i)
    (hloc_half : ∀ u (hu : u ∈ Metric.ball 0 ε_x \ S) (hu0 : 0 ≤ u 0),
      IsLocalHomeomorphOn (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω)
        {⟨Φ_x u, (hΦ_x_Ω u hu.1).mp hu0⟩})
    (hconn : ∀ V : Set (Euc (m + 1)), IsOpen V → IsConnected V → IsConnected (V \ S)) :
    IsLocalHomeomorphOn (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω) {⟨x, hxΩ⟩} := by
  have hx_fr : x ∈ frontier Ω := hΦ_x0 ▸ (hΦ_x_fr 0 (Metric.mem_ball_self hε_x)).mp rfl
  have hfx_fr : ϕ s₀ x ∈ frontier Ω := hϕ.mapsTo_frontier_s₀ hx_fr
  obtain ⟨ε_y, U_y, Φ_y, hε_y, hU_y, hfyU_y, hΦ_y_bij, hΦ_y_cont, hΦ_y0, hΦ_y_Ω, hΦ_y_fr⟩ :=
    hReg.exists_boundary_chart hfx_fr
  obtain ⟨inv_y, hinv_y_cont, _, hinv_y_right⟩ :=
    chart_inv_of_bijOn_continuousOn Metric.isOpen_ball hΦ_y_bij hΦ_y_cont
  obtain ⟨r_elem, hr_elem_pos, _, h_elem_inj, _⟩ := exists_ball_elem_injOn hϕ hxΩ
  have hΦ_at0 : ContinuousAt Φ_x 0 :=
    hΦ_x_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_x))
  obtain ⟨δ_r, hδ_r_pos, hδ_r_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hΦ_at0.preimage_mem_nhds
      (by rw [hΦ_x0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_elem_pos)))
  obtain ⟨r_Uy, hr_Uy_pos, hr_Uy_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hϕ.continuousOn_s₀ x hxΩ) (hU_y.mem_nhds hfyU_y))
  obtain ⟨δ_u, hδ_u_pos, hδ_u_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hΦ_at0.preimage_mem_nhds
      (by rw [hΦ_x0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_Uy_pos)))
  let δ_big : ℝ := min ε_x (min δ_r δ_u)
  have hδ_big_pos : 0 < δ_big := lt_min hε_x (lt_min hδ_r_pos hδ_u_pos)
  let δ : ℝ := δ_big / 2
  have hδ_pos : 0 < δ := half_pos hδ_big_pos
  have hδ_lt_big : δ < δ_big := half_lt_self hδ_big_pos
  have hcb_sub_ball : Metric.closedBall (0 : Euc (m + 1)) δ ⊆ Metric.ball 0 δ_big :=
    Metric.closedBall_subset_ball hδ_lt_big
  have hbig_sub_ε : Metric.ball (0 : Euc (m + 1)) δ_big ⊆ Metric.ball 0 ε_x :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hbig_sub_elem : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ_big,
      Φ_x u ∈ Metric.closedBall x r_elem := fun u hu ↦
    Metric.ball_subset_closedBall
      (hδ_r_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hu))
  have hbig_maps_Uy : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ_big, 0 ≤ u 0 →
      ϕ s₀ (Φ_x u) ∈ U_y := fun u hu hu0 ↦
    hr_Uy_sub ⟨hδ_u_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hu),
      (hΦ_x_Ω u (hbig_sub_ε hu)).mp hu0⟩
  let g : Euc (m + 1) → Euc (m + 1) := fun u ↦ if 0 ≤ u 0 then inv_y (ϕ s₀ (Φ_x u)) else 0
  have hg_cont : ContinuousOn g {u ∈ Metric.ball 0 δ_big | 0 ≤ u 0} := by
    have h_comp : ContinuousOn (fun u ↦ inv_y (ϕ s₀ (Φ_x u)))
        {u ∈ Metric.ball 0 δ_big | 0 ≤ u 0} :=
      hinv_y_cont.comp (hϕ.continuousOn_s₀.comp (hΦ_x_cont.mono (fun _ hu ↦ hbig_sub_ε hu.1))
        fun u hu ↦ (hΦ_x_Ω u (hbig_sub_ε hu.1)).mp hu.2)
        fun u hu ↦ hbig_maps_Uy u hu.1 hu.2
    exact h_comp.congr fun _ hu ↦ by dsimp only [g]; rw [ite_eq_left hu.2]
  have hg_mem_ball : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ_big, 0 ≤ u 0 →
      g u ∈ Metric.ball (0 : Euc (m + 1)) ε_y ∧ Φ_y (g u) = ϕ s₀ (Φ_x u) := fun u hu hu0 ↦ by
    dsimp only [g]
    rw [ite_eq_left hu0]
    exact hinv_y_right _ (hbig_maps_Uy u hu hu0)
  have hg_nonneg : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ_big, 0 ≤ u 0 → 0 ≤ g u 0 :=
    fun u hu hu0 ↦ (hΦ_y_Ω _ (hg_mem_ball u hu hu0).1).mpr
      ((hg_mem_ball u hu hu0).2 ▸ hϕ.mapsTo_domain_s₀ ((hΦ_x_Ω u (hbig_sub_ε hu)).mp hu0))
  have hmaps_nfr : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ_big, 0 < u 0 →
      ϕ s₀ (Φ_x u) ∉ frontier Ω := by
    intro u hu hu_pos
    have hu_ε : u ∈ Metric.ball 0 ε_x := hbig_sub_ε hu
    have hu_nS : u ∉ S := fun huS ↦ hu_pos.ne' (hS_0 u huS)
    have hΦu_int : Φ_x u ∈ interior Ω := by
      have hΩ_m : Φ_x u ∈ Ω := (hΦ_x_Ω u hu_ε).mp hu_pos.le
      by_contra hnint
      exact hu_pos.ne' ((hΦ_x_fr u hu_ε).mpr (hΩ.frontier_eq_diff_interior ▸ ⟨hΩ_m, hnint⟩))
    obtain ⟨r₀, hr₀_pos, hr₀_int, hemb⟩ :=
      exists_ball_openEmbedding_of_isLocalHomeomorphOn_interior hϕ.mapsTo_domain_s₀
        hϕ.continuousOn_s₀ hΦu_int (hloc_half u ⟨hu_ε, hu_nS⟩ hu_pos.le)
    have himg_open : IsOpen (ϕ s₀ '' Metric.ball (Φ_x u) r₀) := by
      rw [← Set.range_domRestrict (ϕ s₀) (Metric.ball (Φ_x u) r₀)]
      exact hemb.isOpen_range
    have himg_sub : ϕ s₀ '' Metric.ball (Φ_x u) r₀ ⊆ Ω := by
      rintro _ ⟨w, hw, rfl⟩
      exact hϕ.mapsTo_domain_s₀ (interior_subset (hr₀_int hw))
    have hmem_int := interior_maximal himg_sub himg_open ⟨Φ_x u, Metric.mem_ball_self hr₀_pos, rfl⟩
    exact fun hfr ↦ hfr.2 hmem_int
  have hg_bdry : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ_big, 0 ≤ u 0 →
      (u 0 = 0 ↔ g u 0 = 0) := by
    intro u hu hu0
    obtain ⟨hmem_y, hΦ_eq⟩ := hg_mem_ball u hu hu0
    have hu_ε : u ∈ Metric.ball 0 ε_x := hbig_sub_ε hu
    constructor
    · intro hu_z
      exact (hΦ_y_fr _ hmem_y).mpr (hΦ_eq ▸ hϕ.mapsTo_frontier_s₀ ((hΦ_x_fr u hu_ε).mp hu_z))
    · intro hgu_z
      by_contra hu_ne
      exact hmaps_nfr u hu (lt_of_le_of_ne hu0 (Ne.symm hu_ne))
        (hΦ_eq ▸ (hΦ_y_fr _ hmem_y).mp hgu_z)
  let G : Euc (m + 1) → Euc (m + 1) := oddReflectMap m g
  have hG_cont_big : ContinuousOn G (Metric.ball 0 δ_big) := by
    refine continuousOn_oddReflectMap_of_continuousOn ?_ hg_cont
      fun u hu hu0 ↦ (hg_bdry u hu hu0.ge).mp hu0
    intro u hu
    simpa [Metric.mem_ball, dist_zero_right, norm_reflectCoordZero] using hu
  have hG_cont : ContinuousOn G (Metric.closedBall 0 δ) := hG_cont_big.mono hcb_sub_ball
  have hG_loc := boundary_punctured_localOpenEmb hΩ hϕ.mapsTo_domain_s₀ hϕ.continuousOn_s₀
    hΦ_x_bij.injOn hΦ_x_cont hΦ_x_Ω hΦ_x_fr hU_y hinv_y_cont hinv_y_right
    (min_le_left _ _) (fun u hu hu0 ↦ hbig_maps_Uy u hu hu0) hS_closed hS_0 hloc_half
    (fun _ ↦ rfl) hg_cont hg_nonneg hg_bdry
  have hG_loc_δ : ∀ u ∈ Metric.ball (0 : Euc (m + 1)) δ \ S, ∃ r > 0,
      Metric.ball u r ⊆ Metric.ball 0 δ \ S ∧
      IsOpenEmbedding ((Metric.ball u r).domRestrict G) := by
    intro u ⟨hu_δ, hu_nS⟩
    obtain ⟨r₁, hr₁_pos, hr₁_sub, hemb₁⟩ :=
      hG_loc u ⟨hcb_sub_ball (Metric.ball_subset_closedBall hu_δ), hu_nS⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
      ((Metric.isOpen_ball : IsOpen (Metric.ball (0 : Euc (m + 1)) δ)).inter
        (Metric.isOpen_ball : IsOpen (Metric.ball u r₁))) u ⟨hu_δ, Metric.mem_ball_self hr₁_pos⟩
    refine ⟨r, hr_pos, fun w hw ↦ ⟨(hr_sub hw).1, (hr₁_sub (hr_sub hw).2).2⟩, ?_⟩
    exact isOpenEmbedding_domRestrict_mono Metric.isOpen_ball
      (hr_sub.trans inter_subset_right) hemb₁
  obtain ⟨i_S, hxi_S, hS_elem⟩ := hΦ_S_elem
  have hG_inj_S : Set.InjOn G (Metric.closedBall 0 δ ∩ S) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp₁_big : p₁ ∈ Metric.ball 0 δ_big := hcb_sub_ball hp₁.1
    have hp₂_big : p₂ ∈ Metric.ball 0 δ_big := hcb_sub_ball hp₂.1
    have hp₁0 : p₁ 0 = 0 := hS_0 p₁ hp₁.2
    have hp₂0 : p₂ 0 = 0 := hS_0 p₂ hp₂.2
    have hG1 : G p₁ = g p₁ := oddReflectMap_of_nonneg hp₁0.ge
    have hG2 : G p₂ = g p₂ := oddReflectMap_of_nonneg hp₂0.ge
    rw [hG1, hG2] at heq
    have hΦy_eq : ϕ s₀ (Φ_x p₁) = ϕ s₀ (Φ_x p₂) := by
      rw [← (hg_mem_ball p₁ hp₁_big hp₁0.ge).2, ← (hg_mem_ball p₂ hp₂_big hp₂0.ge).2, heq]
    have hp₁ε : p₁ ∈ Metric.ball 0 ε_x := hbig_sub_ε hp₁_big
    have hp₂ε : p₂ ∈ Metric.ball 0 ε_x := hbig_sub_ε hp₂_big
    obtain ⟨hinj_i, heq_i⟩ := h_elem_inj i_S hxi_S
    have hϕ_eq : ϕElem i_S s₀ (Φ_x p₁) = ϕElem i_S s₀ (Φ_x p₂) := by
      rw [← heq_i ⟨hbig_sub_elem p₁ hp₁_big, hS_elem p₁ ⟨hp₁ε, hp₁.2⟩⟩,
        ← heq_i ⟨hbig_sub_elem p₂ hp₂_big, hS_elem p₂ ⟨hp₂ε, hp₂.2⟩⟩]
      exact hΦy_eq
    exact hΦ_x_bij.injOn hp₁ε hp₂ε
      (hinj_i (hbig_sub_elem p₁ hp₁_big) (hbig_sub_elem p₂ hp₂_big) hϕ_eq)
  have hG_disj : ∀ q ∈ Metric.closedBall 0 δ \ S,
      ∀ p ∈ Metric.closedBall 0 δ ∩ S, G q ≠ G p := by
    intro q hq p hp heq
    have hq_big : q ∈ Metric.ball 0 δ_big := hcb_sub_ball hq.1
    have hp_big : p ∈ Metric.ball 0 δ_big := hcb_sub_ball hp.1
    have hp0 : p 0 = 0 := hS_0 p hp.2
    have hGp_0 : G p 0 = 0 := by
      dsimp [G]
      rw [oddReflectMap_of_nonneg hp0.ge]
      exact (hg_bdry p hp_big hp0.ge).mp hp0
    have hGq_0 : G q 0 = 0 := by rw [heq, hGp_0]
    have hq0 : q 0 = 0 :=
      eq_zero_of_oddReflectMap_coord0_eq_zero hg_nonneg hg_bdry hq_big hGq_0
    have hqε : q ∈ Metric.ball 0 ε_x := hbig_sub_ε hq_big
    have hpε : p ∈ Metric.ball 0 ε_x := hbig_sub_ε hp_big
    have hqp : q ≠ p := fun h ↦ hq.2 (h ▸ hp.2)
    have hΦ_ne : Φ_x q ≠ Φ_x p := fun h ↦ hqp (hΦ_x_bij.injOn hqε hpε h)
    have hG_q_mem : G q ∈ Metric.ball (0 : Euc (m + 1)) ε_y := by
      dsimp [G]
      rw [oddReflectMap_of_nonneg hq0.ge]
      exact (hg_mem_ball q hq_big hq0.ge).1
    have hΦy_eq : ϕ s₀ (Φ_x q) = ϕ s₀ (Φ_x p) := by
      have h1 := (hg_mem_ball q hq_big hq0.ge).2
      have h2 := (hg_mem_ball p hp_big hp0.ge).2
      dsimp [G] at heq
      rw [oddReflectMap_of_nonneg hq0.ge, oddReflectMap_of_nonneg hp0.ge] at heq
      rw [← h1, ← h2, heq]
    let r_sep : ℝ := dist (Φ_x q) (Φ_x p) / 2
    have hr_sep_pos : 0 < r_sep := half_pos (dist_pos.mpr hΦ_ne)
    obtain ⟨r₁, hr₁_pos, hr₁_sub, hemb₁⟩ := hG_loc q ⟨hq_big, hq.2⟩
    have hΦ_at_q : ContinuousAt Φ_x q := hΦ_x_cont.continuousAt (Metric.isOpen_ball.mem_nhds hqε)
    have hG_at_q : ContinuousAt G q := hG_cont_big.continuousAt (Metric.isOpen_ball.mem_nhds hq_big)
    have hnhds_q : Metric.ball q r₁ ∩
        (G ⁻¹' Metric.ball 0 ε_y ∩ Φ_x ⁻¹' Metric.ball (Φ_x q) r_sep) ∈ 𝓝 q :=
      Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos))
        (Filter.inter_mem
          (hG_at_q.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hG_q_mem))
          (hΦ_at_q.preimage_mem_nhds
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_sep_pos))))
    obtain ⟨r_q, hr_q_pos, hr_q_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds_q
    have hemb_Gq : IsOpenEmbedding ((Metric.ball q r_q).domRestrict G) :=
      isOpenEmbedding_domRestrict_mono Metric.isOpen_ball (fun _ hw ↦ (hr_q_sub hw).1) hemb₁
    let G_img : Set (Euc (m + 1)) := G '' Metric.ball q r_q
    have hG_img_open : IsOpen G_img := by
      dsimp [G_img]
      rw [← Set.range_domRestrict G (Metric.ball q r_q)]
      exact hemb_Gq.isOpen_range
    have hG_img_sub : G_img ⊆ Metric.ball 0 ε_y := by
      rintro _ ⟨u, hu, rfl⟩
      exact (hr_q_sub hu).2.1
    let B_img : Set (Euc (m + 1)) := Φ_y '' G_img
    have hB_open : IsOpen B_img :=
      hG_img_open.image_of_continuousOn_of_injOn (E := Euc (m + 1)) (F := Euc (m + 1))
        (hΦ_y_cont.mono hG_img_sub) (hΦ_y_bij.injOn.mono hG_img_sub) rfl
    have hpB : ϕ s₀ (Φ_x p) ∈ B_img := by
      refine ⟨G q, ⟨q, Metric.mem_ball_self hr_q_pos, rfl⟩, ?_⟩
      dsimp [G]
      rw [oddReflectMap_of_nonneg hq0.ge]
      exact (hg_mem_ball q hq_big hq0.ge).2.trans hΦy_eq
    refine false_of_disjoint_nbhd_fiber_eq hΩ hReg.hasNullSkeleton hϕ
      ((hΦ_x_Ω p hpε).mp hp0.ge) Metric.isOpen_ball (Metric.mem_ball_self hr_sep_pos)
      hB_open hpB ?_
    · rintro w ⟨hw_int, v, ⟨u, hu, rfl⟩, rfl⟩
      have hu_big : u ∈ Metric.ball 0 δ_big := (hr₁_sub (hr_q_sub hu).1).1
      have hGu_ball : G u ∈ Metric.ball 0 ε_y := (hr_q_sub hu).2.1
      have hGu_pos : 0 < G u 0 := by
        have hwΩ : Φ_y (G u) ∈ Ω := interior_subset hw_int
        have hw_ge : 0 ≤ G u 0 := (hΦ_y_Ω (G u) hGu_ball).mpr hwΩ
        have hw_nfr : Φ_y (G u) ∉ frontier Ω := fun hfr ↦ hfr.2 hw_int
        have hw_ne : G u 0 ≠ 0 := fun h0 ↦ hw_nfr ((hΦ_y_fr (G u) hGu_ball).mp h0)
        exact lt_of_le_of_ne hw_ge hw_ne.symm
      have hu_pos : 0 < u 0 := pos_of_oddReflectMap_coord0_pos hg_nonneg hg_bdry hu_big hGu_pos
      have hGu_val : Φ_y (G u) = ϕ s₀ (Φ_x u) := by
        dsimp [G]
        rw [oddReflectMap_of_nonneg hu_pos.le]
        exact (hg_mem_ball u hu_big hu_pos.le).2
      refine ⟨Φ_x u, (hΦ_x_Ω u (hbig_sub_ε hu_big)).mp hu_pos.le, fun hmem ↦ ?_, hGu_val.symm⟩
      have htri : dist (Φ_x q) (Φ_x p) ≤ dist (Φ_x q) (Φ_x u) + dist (Φ_x u) (Φ_x p) :=
        dist_triangle (Φ_x q) (Φ_x u) (Φ_x p)
      have h1 : dist (Φ_x u) (Φ_x q) < r_sep := (hr_q_sub hu).2.2
      have h2 : dist (Φ_x u) (Φ_x p) < r_sep := hmem
      rw [dist_comm] at h1
      linarith [show 2 * r_sep = dist (Φ_x q) (Φ_x p) by dsimp [r_sep]; ring]
  have huniq : ∀ V : Set (Euc (m + 1)), IsOpen V → IsConnected V → (0 : Euc (m + 1)) ∈ V →
      V ⊆ Metric.ball 0 δ → ∃ u₀ ∈ V \ S, ∀ u ∈ V \ S, G u = G u₀ → u = u₀ := by
    intro V hV_open _ h0_V hV_sub
    let V_pos : Set (Euc (m + 1)) := (V \ S) ∩ {u : Euc (m + 1) | 0 < u 0}
    have hVpos_open : IsOpen V_pos :=
      (hV_open.sdiff hS_closed).inter
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) 0))
    obtain ⟨r_V, hr_V_pos, hr_V_sub⟩ := Metric.isOpen_iff.mp hV_open 0 h0_V
    let u₁ : Euc (m + 1) := (r_V / 2) • EuclideanSpace.single 0 1
    have hu₁_0 : 0 < u₁ 0 := by
      simp [u₁, EuclideanSpace.single, half_pos hr_V_pos]
    have hu₁_mem : u₁ ∈ V_pos := by
      refine ⟨⟨hr_V_sub ?_, fun huS ↦ hu₁_0.ne' (hS_0 u₁ huS)⟩, hu₁_0⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hr_V_pos).le,
        PiLp.norm_single, norm_one, mul_one]
      exact half_lt_self hr_V_pos
    have hVpos_sub_ε : V_pos ⊆ Metric.ball 0 ε_x :=
      inter_subset_left.trans (sdiff_subset.trans
        (hV_sub.trans (Metric.ball_subset_closedBall.trans (hcb_sub_ball.trans hbig_sub_ε))))
    have hΦ_Vpos_open : IsOpen (Φ_x '' V_pos) :=
      hVpos_open.image_of_continuousOn_of_injOn (E := Euc (m + 1)) (F := Euc (m + 1))
        (hΦ_x_cont.mono hVpos_sub_ε) (hΦ_x_bij.injOn.mono hVpos_sub_ε) rfl
    have hΦ_Vpos_ne : (Φ_x '' V_pos).Nonempty := ⟨Φ_x u₁, u₁, hu₁_mem, rfl⟩
    have hΦ_Vpos_Ω : Φ_x '' V_pos ⊆ Ω := by
      rintro _ ⟨u, hu, rfl⟩
      exact (hΦ_x_Ω u (hVpos_sub_ε hu)).mp hu.2.le
    obtain ⟨_, ⟨u₀, hu₀_pos, rfl⟩, hfib⟩ :=
      exists_unique_fiber_in_open hΩ hReg.hasNullSkeleton hϕ hΦ_Vpos_open hΦ_Vpos_ne hΦ_Vpos_Ω
    refine ⟨u₀, hu₀_pos.1, fun u hu hGu ↦ ?_⟩
    have hu_big : u ∈ Metric.ball 0 δ_big :=
      hcb_sub_ball (Metric.ball_subset_closedBall (hV_sub hu.1))
    have hu₀_big : u₀ ∈ Metric.ball 0 δ_big :=
      hcb_sub_ball (Metric.ball_subset_closedBall (hV_sub hu₀_pos.1.1))
    have hGu₀_pos : 0 < G u₀ 0 :=
      oddReflectMap_coord0_pos hg_nonneg hg_bdry hu₀_big hu₀_pos.2
    have hGu_pos : 0 < G u 0 := by rw [hGu]; exact hGu₀_pos
    have hu_pos : 0 < u 0 := pos_of_oddReflectMap_coord0_pos hg_nonneg hg_bdry hu_big hGu_pos
    have hΦy_eq : ϕ s₀ (Φ_x u) = ϕ s₀ (Φ_x u₀) := by
      have h1 := (hg_mem_ball u hu_big hu_pos.le).2
      have h2 := (hg_mem_ball u₀ hu₀_big hu₀_pos.2.le).2
      dsimp [G] at hGu
      rw [oddReflectMap_of_nonneg hu_pos.le, oddReflectMap_of_nonneg hu₀_pos.2.le] at hGu
      rw [← h1, ← h2, hGu]
    obtain ⟨x₁, hx₁⟩ := Nat.card_eq_one_iff_exists.mp hfib
    have h_u0 : (⟨Φ_x u₀, hΦ_Vpos_Ω ⟨u₀, hu₀_pos, rfl⟩, rfl⟩ :
        {z ∈ Ω | ϕ s₀ z = ϕ s₀ (Φ_x u₀)}) = x₁ := hx₁ _
    have h_u : (⟨Φ_x u, (hΦ_x_Ω u (hbig_sub_ε hu_big)).mp hu_pos.le, hΦy_eq⟩ :
        {z ∈ Ω | ϕ s₀ z = ϕ s₀ (Φ_x u₀)}) = x₁ := hx₁ _
    exact hΦ_x_bij.injOn (hbig_sub_ε hu_big) (hbig_sub_ε hu₀_big)
      (congrArg Subtype.val (h_u.trans h_u0.symm))
  obtain ⟨δ', hδ'_pos, hδ'_le, hG_inj⟩ := injOn_of_punctured_isLocalHomeomorph hδ_pos
    h0_S hG_cont hG_loc_δ hG_inj_S hG_disj
    (fun V hVo hVc _ _ ↦ hconn V hVo hVc) huniq
  have hδ'_big : δ' ≤ δ_big := hδ'_le.trans hδ_lt_big.le
  have hδ'_ε : δ' ≤ ε_x := hδ'_big.trans (min_le_left _ _)
  have hinj_half : Set.InjOn (ϕ s₀) (Φ_x '' {u ∈ Metric.ball 0 δ' | 0 ≤ u 0}) := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ heq
    have hg_eq : g u₁ = g u₂ := by
      dsimp [g]
      rw [ite_eq_left hu₁.2, ite_eq_left hu₂.2, heq]
    have hG_eq : G u₁ = G u₂ := by
      dsimp [G]
      rw [oddReflectMap_of_nonneg hu₁.2, oddReflectMap_of_nonneg hu₂.2, hg_eq]
    rw [hG_inj hu₁.1 hu₂.1 hG_eq]
  exact isLocalHomeomorphOn_singleton_of_halfBall_injOn hϕ.mapsTo_domain_s₀
    hϕ.continuousOn_s₀ hϕ.mapsTo_frontier_s₀ hxΩ
    hε_x hU_x hΦ_x_bij hΦ_x_cont hΦ_x0 hΦ_x_Ω hΦ_x_fr
    hε_y hU_y hΦ_y_bij hΦ_y_cont hΦ_y0 hΦ_y_Ω hΦ_y_fr
    hδ'_pos hδ'_ε (fun u hu hu0 ↦ hbig_maps_Uy u (Metric.ball_subset_ball hδ'_big hu) hu0)
    (fun u hu hu0 ↦ hmaps_nfr u (Metric.ball_subset_ball hδ'_big hu) hu0) hinj_half

end Papers.arxiv_2609_18308
