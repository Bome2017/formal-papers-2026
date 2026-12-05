module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Cao, Xiaoqian Gong, Alexander Keimer,
   "Analysis of the long-term behavior of the "Bando--follow-the-leader'' car-following model",
   arXiv:2603.00300, https://arxiv.org/abs/2603.00300. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00300.Model
public import Papers.arxiv_2603_00300.WellPosedness
public import Papers.arxiv_2603_00300.PhasePlane

/-!
# Forward Invariance of $\overline{A} \cup \overline{D}$ in the Phase Plane

This module formalizes Lemma 4.5 (`lem:AD`) of `arXiv:2603.00300v1` for the two-vehicle
Bando--FtL system with constant leader velocity $v^*$: forward invariance of
$\overline{A} \cup \overline{D}$ and finite-time entry from regions $C$, $F$, $\partial B$, and
$\partial E$.

## Main declarations

* `twoVehicle_closureA_invariant` / `twoVehicle_closureD_invariant`: forward invariance of
  $\overline{A}$ and $\overline{D}$ under Assumption 4.2.
* `twoVehicle_regionC_enters_closureD` / `twoVehicle_regionF_enters_closureA`: finite-time
  entry from regions $C$ and $F$.
* `twoVehicle_enters_and_stays_in_closure_AD`: global entry into and forward invariance of
  $\overline{A} \cup \overline{D}$ (Lemma 4.5, sharp closure statement).

## Source correspondence

* `ex_article.tex`, `lem:AD` (Lemma 4.5, Eqs. 4.16–4.20, Section 4.1).

## Formalization notes

* In `lem:AD` (Eq. 4.16), under the weak inequality $\beta \ge \max_{[h_{\min}, h_{\max}]}
  V'(h) h^2$ of Assumption 4.2, the boundary segment $\{v = V < v^*\}$ can be forward
  invariant (`boundaryA_invariance_counterexample` in `Counterexamples.lean`);
  `twoVehicle_enters_and_stays_in_closure_AD` establishes the sharp invariant set
  $\overline{A} \cup \overline{D}$.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2603_00300

/-! ### Scalar Grönwall helper -/

private lemma scalar_gronwall_exp {f f' : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s)
    (hle : ∀ s ∈ Icc a b, f' s ≤ K * f s) :
    f b ≤ f a * Real.exp (K * (b - a)) := by
  let g : ℝ → ℝ := fun s ↦ f s * Real.exp (-K * (s - a))
  have hg_deriv : ∀ s ∈ Icc a b,
      HasDerivAt g ((f' s - K * f s) * Real.exp (-K * (s - a))) s := by
    intro s hs
    have h1 : HasDerivAt (fun u ↦ -K * (u - a)) (-K) s := by
      simpa using ((hasDerivAt_id s).sub_const a).const_mul (-K)
    have h2 : HasDerivAt (fun u ↦ Real.exp (-K * (u - a)))
        (Real.exp (-K * (s - a)) * -K) s := by
      convert (Real.hasDerivAt_exp (-K * (s - a))).comp s h1 using 1
      ext u; rfl
    convert (hf s hs).mul h2 using 1
    ring
  have hg_anti : AntitoneOn g (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs_mem := interior_subset hs
    rw [(hg_deriv s hs_mem).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle s hs_mem)) (Real.exp_nonneg _)
  have hgb : g b ≤ g a := hg_anti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp [g] at hgb
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hgb
  have hmul := mul_le_mul_of_nonneg_right hgb (Real.exp_nonneg (K * (b - a)))
  calc f b = f b * (Real.exp (-K * (b - a)) * Real.exp (K * (b - a))) := by
        rw [← Real.exp_add]
        have : -K * (b - a) + K * (b - a) = 0 := by ring
        rw [this, Real.exp_zero, mul_one]
    _ = f b * Real.exp (-K * (b - a)) * Real.exp (K * (b - a)) := by ring
    _ ≤ f a * Real.exp (K * (b - a)) := hmul


/-! ### Invariance of $\overline{A} \cup \overline{D}$ and finite-time entry (Lemma 4.5) -/

private lemma hasDerivAt_OV_headway
    {α β l : ℝ} {V : OptimalVelocityFn} {vLead : ℝ → ℝ} {xLead₀ x₀ v₀ : ℝ}
    {xLead x v : ℝ → ℝ} (hsol : IsTwoVehicleSol α β l V vLead xLead₀ x₀ v₀ xLead x v)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ V (headway l xLead x s))
      (V.derivFun (headway l xLead x t) * (vLead t - v t)) t :=
  (V.hasDerivAt_of_nonneg (hsol.headway_pos ht).le).comp t (hsol.hasDerivAt_headway ht)

private lemma twoVehicle_equilibrium_invariant
    {α β l vStar dMin xLead₀ x₀ v₀ : ℝ} {V : OptimalVelocityFn} {xLead x v : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hdMin : 0 < dMin)
    (hvStar : vStar ∈ Ioo (V 0) V.vMax)
    (hh_ge : ∀ t : ℝ, 0 ≤ t → dMin ≤ headway l xLead x t)
    (hsol : IsTwoVehicleSol α β l V (fun _ ↦ vStar) xLead₀ x₀ v₀ xLead x v)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hv_eq : v t₀ = vStar) (hV_eq : V (headway l xLead x t₀) = vStar) :
    ∀ t : ℝ, t₀ ≤ t → v t = vStar ∧ V (headway l xLead x t) = vStar := by
  set hStar := V.invVel vStar
  have hhStar_pos : 0 < hStar := V.invVel_pos hvStar
  have hh_t0 : headway l xLead x t₀ = hStar := by
    have hpos0 : 0 < headway l xLead x t₀ := lt_of_lt_of_le hdMin (hh_ge t₀ ht₀)
    have hV_lt : V (headway l xLead x t₀) < V.vMax := by rw [hV_eq]; exact hvStar.2
    calc headway l xLead x t₀ = V.invVel (V (headway l xLead x t₀)) :=
          (V.invVel_apply hpos0.le hV_lt).symm
      _ = hStar := by rw [hV_eq]
  let E : ℝ → ℝ := fun s ↦ (v s - vStar) ^ 2 + (headway l xLead x s - hStar) ^ 2
  have hE_deriv : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt E (2 * (v s - vStar) * bandoAcc α β V (xLead s - x s - l) (v s) vStar +
        2 * (headway l xLead x s - hStar) * (vStar - v s)) s := by
    intro s hs
    have h1 := ((hsol.hasDerivAt_v hs).sub_const vStar).pow 2
    have h2 := ((hsol.hasDerivAt_headway hs).sub_const hStar).pow 2
    convert h1.add h2 using 1
    ring
  set K : ℝ := 2 * α * V.lipBound + 2 * β / dMin ^ 2 + 2
  have hK_pos : 0 < K := by positivity [V.lipBound_pos]
  have hE_le : ∀ t : ℝ, t₀ ≤ t → E t ≤ 0 := by
    intro t ht
    have hgr := scalar_gronwall_exp (K := K) ht
      (fun s hs ↦ hE_deriv s (le_trans ht₀ hs.1))
      fun s hs ↦ by
        have hs0 : 0 ≤ s := le_trans ht₀ hs.1
        simp only [bandoAcc_apply]
        have hht_ge : dMin ≤ xLead s - x s - l := by simpa [headway_apply] using hh_ge s hs0
        have hht_pos : 0 < xLead s - x s - l := lt_of_lt_of_le hdMin hht_ge
        have hV_lip :
            |V (xLead s - x s - l) - vStar| ≤ V.lipBound * |(xLead s - x s - l) - hStar| := by
          have hdist := V.lipschitzOnWith.dist_le_mul (xLead s - x s - l) hht_pos.le hStar
            hhStar_pos.le
          rw [V.apply_invVel ⟨hvStar.1.le, hvStar.2⟩, Real.dist_eq, Real.dist_eq] at hdist
          exact hdist
        have hsq_ge : dMin ^ 2 ≤ (xLead s - x s - l) ^ 2 := by nlinarith
        have hdiv_le : β / (xLead s - x s - l) ^ 2 ≤ β / dMin ^ 2 :=
          div_le_div_of_nonneg_left hβ.le (sq_pos_of_pos hdMin) hsq_ge
        have h1 : 2 * (v s - vStar) * (α * (V (xLead s - x s - l) - v s)) ≤
            2 * α * V.lipBound * |v s - vStar| * |(xLead s - x s - l) - hStar| := by
          have hsub : (v s - vStar) * (V (xLead s - x s - l) - v s) ≤
              (v s - vStar) * (V (xLead s - x s - l) - vStar) := by
            have hid : (v s - vStar) * (V (xLead s - x s - l) - v s) =
                (v s - vStar) * (V (xLead s - x s - l) - vStar) - (v s - vStar) ^ 2 := by ring
            nlinarith [sq_nonneg (v s - vStar)]
          have hprod1 : (v s - vStar) * (V (xLead s - x s - l) - vStar) ≤
              |v s - vStar| * (V.lipBound * |(xLead s - x s - l) - hStar|) := by
            calc (v s - vStar) * (V (xLead s - x s - l) - vStar)
                ≤ |(v s - vStar) * (V (xLead s - x s - l) - vStar)| := le_abs_self _
              _ = |v s - vStar| * |V (xLead s - x s - l) - vStar| := abs_mul _ _
              _ ≤ |v s - vStar| * (V.lipBound * |(xLead s - x s - l) - hStar|) :=
                  mul_le_mul_of_nonneg_left hV_lip (abs_nonneg _)
          nlinarith [hα]
        have h2 : 2 * (v s - vStar) * (β * ((vStar - v s) / (xLead s - x s - l) ^ 2)) ≤ 0 := by
          have : 0 ≤ β / (xLead s - x s - l) ^ 2 := div_nonneg hβ.le (sq_nonneg _)
          have hrew : 2 * (v s - vStar) * (β * ((vStar - v s) / (xLead s - x s - l) ^ 2)) =
              -2 * (β / (xLead s - x s - l) ^ 2) * (v s - vStar) ^ 2 := by ring
          nlinarith [sq_nonneg (v s - vStar)]
        have h3 : 2 * |v s - vStar| * |(xLead s - x s - l) - hStar| ≤
            (v s - vStar) ^ 2 + ((xLead s - x s - l) - hStar) ^ 2 := by
          nlinarith [sq_nonneg (|v s - vStar| - |(xLead s - x s - l) - hStar|),
            sq_abs (v s - vStar), sq_abs ((xLead s - x s - l) - hStar)]
        have h13 : 2 * α * V.lipBound * |v s - vStar| * |(xLead s - x s - l) - hStar| ≤
            (α * V.lipBound) * ((v s - vStar) ^ 2 + ((xLead s - x s - l) - hStar) ^ 2) := by
          have : 2 * α * V.lipBound * |v s - vStar| * |(xLead s - x s - l) - hStar| =
              (α * V.lipBound) * (2 * |v s - vStar| * |(xLead s - x s - l) - hStar|) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left h3 (mul_nonneg hα.le V.lipBound_pos.le)
        have h4 : 2 * (headway l xLead x s - hStar) * (vStar - v s) ≤
            (v s - vStar) ^ 2 + (headway l xLead x s - hStar) ^ 2 := by
          nlinarith [sq_nonneg ((headway l xLead x s - hStar) + (v s - vStar))]
        have hextra : 0 ≤ (α * V.lipBound + 2 * β / dMin ^ 2) *
            ((v s - vStar) ^ 2 + ((xLead s - x s - l) - hStar) ^ 2) :=
          mul_nonneg (by positivity [V.lipBound_pos]) (by positivity)
        have hKE : (2 * α * V.lipBound + 2 * β / dMin ^ 2 + 2) *
            ((v s - vStar) ^ 2 + ((xLead s - x s - l) - hStar) ^ 2) =
            (α * V.lipBound) * ((v s - vStar) ^ 2 + ((xLead s - x s - l) - hStar) ^ 2) +
            2 * ((v s - vStar) ^ 2 + ((xLead s - x s - l) - hStar) ^ 2) +
            (α * V.lipBound + 2 * β / dMin ^ 2) *
              ((v s - vStar) ^ 2 + ((xLead s - x s - l) - hStar) ^ 2) := by ring
        have hsq_v_nn : 0 ≤ (v s - vStar) ^ 2 := sq_nonneg _
        have hsq_h_nn : 0 ≤ ((xLead s - x s - l) - hStar) ^ 2 := sq_nonneg _
        dsimp [E, K, headway_apply] at h4 ⊢
        linarith
    have hE0 : E t₀ = 0 := by
      dsimp only [E]
      rw [hv_eq, hh_t0, sub_self, sub_self]
      ring
    rw [hE0, zero_mul] at hgr
    exact hgr
  intro t ht
  have hEt := hE_le t ht
  dsimp [E, headway_apply] at hEt
  have hv_sq : (v t - vStar) ^ 2 ≤ 0 := by
    have : 0 ≤ (xLead t - x t - l - hStar) ^ 2 := sq_nonneg _
    linarith
  have hh_sq : (xLead t - x t - l - hStar) ^ 2 ≤ 0 := by
    have : 0 ≤ (v t - vStar) ^ 2 := sq_nonneg _
    linarith
  have hv_t : v t = vStar := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hv_sq (sq_nonneg _)))
  have hh_t : headway l xLead x t = hStar := by
    dsimp only [headway_apply]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hh_sq (sq_nonneg _)))
  exact ⟨hv_t, by rw [hh_t, V.apply_invVel ⟨hvStar.1.le, hvStar.2⟩]⟩

private lemma barrier_sandwich_invariant
    (vStar : ℝ) {α β dMin : ℝ} {y w h dV : ℝ → ℝ}
    (hα : 0 < α) (hdMin : 0 < dMin)
    (hy_deriv : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt y (α * (w s - y s) + β * ((vStar - y s) / h s ^ 2)) s)
    (hw_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt w (dV s * (vStar - y s)) s)
    (hh_ge : ∀ s : ℝ, 0 ≤ s → dMin ≤ h s)
    (hdV_le : ∀ s : ℝ, 0 ≤ s → dV s * h s ^ 2 ≤ β)
    (heq_inv : ∀ {t₁ : ℝ}, 0 ≤ t₁ → y t₁ = vStar → w t₁ = vStar →
      ∀ t : ℝ, t₁ ≤ t → y t = vStar ∧ w t = vStar)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hP0 : w t₀ ≤ y t₀ ∧ y t₀ ≤ vStar) :
    ∀ t : ℝ, t₀ ≤ t → w t ≤ y t ∧ y t ≤ vStar := by
  intro τ hτ
  by_contra hnot
  have hw_cont : ContinuousOn w (Ici 0) :=
    fun s hs ↦ (hw_deriv s hs).continuousAt.continuousWithinAt
  have hy_cont : ContinuousOn y (Ici 0) :=
    fun s hs ↦ (hy_deriv s hs).continuousAt.continuousWithinAt
  let P : ℝ → Prop := fun u ↦ w u ≤ y u ∧ y u ≤ vStar
  have hP_closed : IsClosed {u ∈ Icc t₀ τ | P u} := by
    have heq : {u ∈ Icc t₀ τ | P u} =
        (Icc t₀ τ ∩ (fun u ↦ w u - y u) ⁻¹' Iic 0) ∩ (Icc t₀ τ ∩ y ⁻¹' Iic vStar) := by
      ext u
      simp only [P, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic, sub_nonpos]
      refine ⟨fun ⟨hu, h1, h2⟩ ↦ ⟨⟨hu, h1⟩, ⟨hu, h2⟩⟩, fun ⟨⟨hu, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hu, h1, h2⟩⟩
    rw [heq]
    have hsub : Icc t₀ τ ⊆ Ici 0 := (Icc_subset_Icc_left ht₀).trans Icc_subset_Ici_self
    exact ((hw_cont.mono hsub).sub (hy_cont.mono hsub)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic |>.inter
      ((hy_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  let S := {s ∈ Icc t₀ τ | ∀ u ∈ Icc t₀ s, P u}
  have hS_ne : S.Nonempty := ⟨t₀, ⟨le_rfl, hτ⟩, fun u hu ↦ by
    have : u = t₀ := le_antisymm hu.2 hu.1
    rwa [this]⟩
  have hS_bdd : BddAbove S := ⟨τ, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S := by
    have hS_eq : S = {s ∈ Icc t₀ τ | P s} ∩
        ⋂ u ∈ Icc t₀ τ, (Icc t₀ u ∪ {s ∈ Icc t₀ τ | P u}) := by
      ext s
      simp only [S, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_Icc]
      refine ⟨fun ⟨hs, hall⟩ ↦ ⟨⟨hs, hall s ⟨hs.1, le_rfl⟩⟩, fun u hu ↦ ?_⟩,
        fun ⟨⟨hs, hPs⟩, hinter⟩ ↦ ⟨hs, fun u hu ↦ ?_⟩⟩
      · rcases le_or_gt s u with hsu | hus
        · exact Or.inl ⟨hs.1, hsu⟩
        · exact Or.inr ⟨⟨hs.1, hs.2⟩, hall u ⟨hu.1, hus.le⟩⟩
      · rcases eq_or_lt_of_le hu.2 with rfl | hus
        · exact hPs
        · rcases hinter u ⟨hu.1, le_trans hu.2 hs.2⟩ with hle | ⟨_, hPu⟩
          · linarith [hle.2]
          · exact hPu
    rw [hS_eq]
    refine hP_closed.inter (isClosed_biInter fun u _ ↦ isClosed_Icc.union ?_)
    by_cases hPu : P u
    · have : {s ∈ Icc t₀ τ | P u} = Icc t₀ τ := by ext s; simp [hPu]
      rw [this]
      exact isClosed_Icc
    · have : {s ∈ Icc t₀ τ | P u} = ∅ := by ext s; simp [hPu]
      rw [this]
      exact isClosed_empty
  let t₁ := sSup S
  have ht₁_mem : t₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₁_lt : t₁ < τ := lt_of_le_of_ne ht₁_mem.1.2 fun h_eq ↦
    hnot (ht₁_mem.2 τ ⟨hτ, h_eq.ge⟩)
  have ht₁0 : 0 ≤ t₁ := le_trans ht₀ ht₁_mem.1.1
  have hPt₁ : P t₁ := ht₁_mem.2 t₁ ⟨ht₁_mem.1.1, le_rfl⟩
  have h_exit_witness : ∀ δ : ℝ, 0 < δ → t₁ + δ ≤ τ →
      ∃ u ∈ Ioc t₁ (t₁ + δ), ¬ P u := by
    intro δ hδ hδτ
    have hnot_in : t₁ + δ ∉ S := fun hmem ↦ by
      have := le_csSup hS_bdd hmem
      linarith
    have hmem_icc : t₁ + δ ∈ Icc t₀ τ := ⟨by linarith [ht₁_mem.1.1], hδτ⟩
    have hex : ∃ u ∈ Icc t₀ (t₁ + δ), ¬ P u := by
      by_contra hall
      push Not at hall
      exact hnot_in ⟨hmem_icc, hall⟩
    obtain ⟨u, hu, hnotPu⟩ := hex
    have hut₁ : t₁ < u := by
      by_contra hle
      push Not at hle
      exact hnotPu (ht₁_mem.2 u ⟨hu.1, hle⟩)
    exact ⟨u, ⟨hut₁, hu.2⟩, hnotPu⟩
  have h_barrier_on : ∀ b : ℝ, t₁ ≤ b → b ≤ τ →
      (∀ s ∈ Icc t₁ b, y s ≤ vStar) → ∀ s ∈ Icc t₁ b, w s ≤ y s := by
    intro b hb1 hbτ hy_le s hs
    refine sub_nonpos.mp (barrier_le_of_derivWithin_nonpos
      (f := fun u ↦ w u - y u)
      (f' := fun u ↦ dV u * (vStar - y u) -
        (α * (w u - y u) + β * ((vStar - y u) / h u ^ 2)))
      (((hw_cont.mono ((Icc_subset_Icc_left ht₁0).trans Icc_subset_Ici_self)).sub
        (hy_cont.mono ((Icc_subset_Icc_left ht₁0).trans Icc_subset_Ici_self))))
      (sub_nonpos.mpr hPt₁.1) ?_ s hs)
    intro u hu hgt
    have hu0 : 0 ≤ u := le_trans ht₁0 hu.1.le
    refine ⟨((hw_deriv u hu0).sub (hy_deriv u hu0)).hasDerivWithinAt, ?_⟩
    have hyu : y u ≤ vStar := hy_le u ⟨hu.1.le, hu.2⟩
    have hhu_pos : 0 < h u := lt_of_lt_of_le hdMin (hh_ge u hu0)
    have hdiv_le : dV u ≤ β / h u ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hhu_pos)).mpr (hdV_le u hu0)
    have h1 : (dV u - β / h u ^ 2) * (vStar - y u) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdiv_le) (sub_nonneg.mpr hyu)
    have h2 : 0 ≤ α * (w u - y u) := by nlinarith
    have h_id : dV u * (vStar - y u) -
        (α * (w u - y u) + β * ((vStar - y u) / h u ^ 2)) =
        (dV u - β / h u ^ 2) * (vStar - y u) - α * (w u - y u) := by ring
    linarith
  rcases lt_or_eq_of_le hPt₁.2 with hy_lt | hy_eq
  · have hev : ∀ᶠ s in 𝓝 t₁, y s < vStar :=
      ((hy_deriv t₁ ht₁0).continuousAt).eventually (Iio_mem_nhds hy_lt)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ₀, hδ₀, hball⟩ := hev
    set δ := min (δ₀ / 2) (τ - t₁)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (sub_pos.mpr ht₁_lt)
    have hδτ : t₁ + δ ≤ τ := by linarith [min_le_right (δ₀ / 2) (τ - t₁)]
    have hy_le_on : ∀ s ∈ Icc t₁ (t₁ + δ), y s ≤ vStar := by
      intro s hs
      have hdist : dist s t₁ < δ₀ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2, min_le_left (δ₀ / 2) (τ - t₁)]
      exact (hball hdist).le
    have hw_le_on := h_barrier_on (t₁ + δ) (by linarith) hδτ hy_le_on
    obtain ⟨u, hu, hnotPu⟩ := h_exit_witness δ hδ_pos hδτ
    exact hnotPu ⟨hw_le_on u ⟨hu.1.le, hu.2⟩, hy_le_on u ⟨hu.1.le, hu.2⟩⟩
  · rcases lt_or_eq_of_le (hy_eq ▸ hPt₁.1) with hw_lt | hw_eq
    · have hderiv_neg : deriv y t₁ < 0 := by
        rw [(hy_deriv t₁ ht₁0).deriv, hy_eq, sub_self, zero_div, mul_zero, add_zero]
        nlinarith
      have hlim : Tendsto (fun δ : ℝ ↦ δ⁻¹ * (y (t₁ + δ) - y t₁)) (𝓝[≠] 0) (𝓝 (deriv y t₁)) := by
        simpa [smul_eq_mul] using ((hy_deriv t₁ ht₁0).deriv ▸ (hy_deriv t₁ ht₁0)).tendsto_slope_zero
      have hev := hlim.eventually (Iio_mem_nhds hderiv_neg)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ₀, hδ₀, hball⟩ := hev
      set δ := min (δ₀ / 2) (τ - t₁)
      have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (sub_pos.mpr ht₁_lt)
      have hδτ : t₁ + δ ≤ τ := by linarith [min_le_right (δ₀ / 2) (τ - t₁)]
      have hy_le_on : ∀ s ∈ Icc t₁ (t₁ + δ), y s ≤ vStar := by
        intro s hs
        rcases eq_or_lt_of_le hs.1 with rfl | hgt
        · exact hy_eq.le
        · set d := s - t₁
          have hd_pos : 0 < d := sub_pos.mpr hgt
          have hdist : dist d 0 < δ₀ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hd_pos]
            linarith [hs.2, min_le_left (δ₀ / 2) (τ - t₁)]
          have hsl := hball hdist hd_pos.ne'
          have hsum : t₁ + d = s := by dsimp [d]; ring
          rw [hsum, hy_eq] at hsl
          have hneg : y s - vStar < 0 := by
            have hmul := mul_lt_mul_of_pos_left hsl hd_pos
            rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at hmul
          linarith
      have hw_le_on := h_barrier_on (t₁ + δ) (by linarith) hδτ hy_le_on
      obtain ⟨u, hu, hnotPu⟩ := h_exit_witness δ hδ_pos hδτ
      exact hnotPu ⟨hw_le_on u ⟨hu.1.le, hu.2⟩, hy_le_on u ⟨hu.1.le, hu.2⟩⟩
    · have hτ_eq := heq_inv ht₁0 hy_eq hw_eq τ ht₁_mem.1.2
      exact hnot ⟨by linarith [hτ_eq.1, hτ_eq.2], by linarith [hτ_eq.1]⟩

/-- Forward invariance of $\overline{A}$ under Assumption 4.2 (Lemma 4.5, Step 1). -/
theorem twoVehicle_closureA_invariant
    {α β l vStar dMin dMax xLead₀ x₀ v₀ : ℝ} {V : OptimalVelocityFn} {xLead x v : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hdMin : 0 < dMin)
    (hvStar : vStar ∈ Ioo (V 0) V.vMax)
    (hh_ge : ∀ t : ℝ, 0 ≤ t → dMin ≤ headway l xLead x t)
    (hh_le : ∀ t : ℝ, 0 ≤ t → headway l xLead x t ≤ dMax)
    (hbeta : SatisfiesBetaAssump V β dMin dMax)
    (hsol : IsTwoVehicleSol α β l V (fun _ ↦ vStar) xLead₀ x₀ v₀ xLead x v)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hA0 : InClosureA vStar (v t₀) (V (headway l xLead x t₀))) :
    ∀ t : ℝ, t₀ ≤ t → InClosureA vStar (v t) (V (headway l xLead x t)) := by
  have hinv := barrier_sandwich_invariant vStar hα hdMin
    (y := v) (w := fun s ↦ V (headway l xLead x s)) (h := headway l xLead x)
    (dV := fun s ↦ V.derivFun (headway l xLead x s))
    (fun s hs ↦ by
      convert hsol.hasDerivAt_v hs using 1
      simp only [bandoAcc_apply, headway_apply])
    (fun s hs ↦ hasDerivAt_OV_headway hsol hs)
    hh_ge
    (fun s hs ↦ hbeta _ ⟨hh_ge s hs, hh_le s hs⟩)
    (fun {t₁} ht₁ hy hw t ht ↦ twoVehicle_equilibrium_invariant hα hβ hdMin hvStar hh_ge hsol
      ht₁ hy hw t ht)
    ht₀ ⟨hA0.2.2.1, hA0.2.2.2⟩
  intro t ht
  have ht0 : 0 ≤ t := le_trans ht₀ ht
  exact ⟨hsol.vel_nonneg ht0, V.nonneg (hsol.headway_pos ht0).le, (hinv t ht).1, (hinv t ht).2⟩

/-- Forward invariance of $\overline{D}$ under Assumption 4.2 (Lemma 4.5, Step 4). -/
theorem twoVehicle_closureD_invariant
    {α β l vStar dMin dMax xLead₀ x₀ v₀ : ℝ} {V : OptimalVelocityFn} {xLead x v : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hdMin : 0 < dMin)
    (hvStar : vStar ∈ Ioo (V 0) V.vMax)
    (hh_ge : ∀ t : ℝ, 0 ≤ t → dMin ≤ headway l xLead x t)
    (hh_le : ∀ t : ℝ, 0 ≤ t → headway l xLead x t ≤ dMax)
    (hbeta : SatisfiesBetaAssump V β dMin dMax)
    (hsol : IsTwoVehicleSol α β l V (fun _ ↦ vStar) xLead₀ x₀ v₀ xLead x v)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hD0 : InClosureD vStar (v t₀) (V (headway l xLead x t₀))) :
    ∀ t : ℝ, t₀ ≤ t → InClosureD vStar (v t) (V (headway l xLead x t)) := by
  have hinv := barrier_sandwich_invariant vStar hα hdMin
    (y := fun s ↦ 2 * vStar - v s) (w := fun s ↦ 2 * vStar - V (headway l xLead x s))
    (h := headway l xLead x) (dV := fun s ↦ V.derivFun (headway l xLead x s))
    (fun s hs ↦ by
      convert (hsol.hasDerivAt_v hs).const_sub (2 * vStar) using 1
      simp only [bandoAcc_apply, headway_apply]
      ring)
    (fun s hs ↦ by
      convert (hasDerivAt_OV_headway hsol hs).const_sub (2 * vStar) using 1
      ring)
    hh_ge
    (fun s hs ↦ hbeta _ ⟨hh_ge s hs, hh_le s hs⟩)
    (fun {t₁} ht₁ hy hw t ht ↦ by
      have heq := twoVehicle_equilibrium_invariant hα hβ hdMin hvStar hh_ge hsol ht₁
        (by linarith) (by linarith) t ht
      exact ⟨by linarith [heq.1], by linarith [heq.2]⟩)
    ht₀ ⟨by linarith [hD0.2.2.2], by linarith [hD0.2.2.1]⟩
  intro t ht
  have ht0 : 0 ≤ t := le_trans ht₀ ht
  exact ⟨hsol.vel_nonneg ht0, V.nonneg (hsol.headway_pos ht0).le,
    by linarith [(hinv t ht).2], by linarith [(hinv t ht).1]⟩

private lemma finite_time_cross_vStar
    (vStar : ℝ) {α β : ℝ} {y w h : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hy_deriv : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt y (α * (w s - y s) + β * ((vStar - y s) / h s ^ 2)) s)
    (hw_mono_if_le : ∀ b : ℝ, ∀ {t₀ : ℝ}, 0 ≤ t₀ → t₀ ≤ b →
      (∀ s ∈ Icc t₀ b, y s ≤ vStar) → ∀ s ∈ Icc t₀ b, w t₀ ≤ w s)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hy0 : y t₀ < vStar) (hw0 : vStar < w t₀) :
    ∃ t₁ : ℝ, t₀ < t₁ ∧ vStar ≤ y t₁ ∧ y t₁ ≤ w t₁ := by
  have hy_cont : ContinuousOn y (Ici 0) :=
    fun s hs ↦ (hy_deriv s hs).continuousAt.continuousWithinAt
  have hex_ge : ∃ τ : ℝ, t₀ < τ ∧ vStar ≤ y τ := by
    by_contra hall
    push Not at hall
    have hy_le_all : ∀ s : ℝ, t₀ ≤ s → y s ≤ vStar := by
      intro s hs
      rcases eq_or_lt_of_le hs with rfl | hgt
      · exact hy0.le
      · exact (hall s hgt).le
    set c₀ : ℝ := α * (w t₀ - vStar)
    have hc₀_pos : 0 < c₀ := mul_pos hα (sub_pos.mpr hw0)
    have hderiv_ge : ∀ s : ℝ, t₀ ≤ s → c₀ ≤ deriv y s := by
      intro s hs
      have hs0 : 0 ≤ s := le_trans ht₀ hs
      rw [(hy_deriv s hs0).deriv]
      have hws := hw_mono_if_le s ht₀ hs (fun u hu ↦ hy_le_all u hu.1) s ⟨hs, le_rfl⟩
      have hys := hy_le_all s hs
      have hdiv_nn : 0 ≤ β * ((vStar - y s) / h s ^ 2) :=
        mul_nonneg hβ.le (div_nonneg (sub_nonneg.mpr hys) (sq_nonneg _))
      dsimp [c₀] at hws ⊢
      nlinarith
    set T : ℝ := t₀ + (vStar - y t₀) / c₀ + 1
    have hT_gt : t₀ < T := by
      have : 0 < (vStar - y t₀) / c₀ := div_pos (sub_pos.mpr hy0) hc₀_pos
      dsimp [T]
      linarith
    have hmv : y T - y t₀ ≥ c₀ * (T - t₀) := by
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y (deriv y) hT_gt
        (hy_cont.mono ((Icc_subset_Icc_left ht₀).trans Icc_subset_Ici_self))
        fun s hs ↦ by
          have hd := hy_deriv s (le_trans ht₀ hs.1.le)
          exact hd.deriv ▸ hd
      have hdiff : y T - y t₀ = deriv y ξ * (T - t₀) :=
        (div_eq_iff (sub_ne_zero.mpr hT_gt.ne')).mp hslope.symm
      have := hderiv_ge ξ hξ.1.le
      nlinarith [sub_pos.mpr hT_gt]
    have hyT_gt : vStar < y T := by
      have hcalc : c₀ * (T - t₀) = (vStar - y t₀) + c₀ := by
        dsimp [T]
        field_simp
        ring
      linarith
    linarith [hall T hT_gt]
  obtain ⟨τ, hτ_gt, hyτ⟩ := hex_ge
  let S := {s ∈ Icc t₀ τ | vStar ≤ y s}
  have hS_ne : S.Nonempty := ⟨τ, ⟨hτ_gt.le, le_rfl⟩, hyτ⟩
  have hS_bdd : BddBelow S := ⟨t₀, fun _ hs ↦ hs.1.1⟩
  have hS_closed : IsClosed S :=
    (hy_cont.mono ((Icc_subset_Icc_left ht₀).trans
      Icc_subset_Ici_self)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let t₁ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₁_gt : t₀ < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by
    rw [← h0] at ht₁_mem
    linarith [ht₁_mem.2]
  have hy_le_on : ∀ s ∈ Icc t₀ t₁, y s ≤ vStar := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · by_contra hgt
      push Not at hgt
      have hev : ∀ᶠ u in 𝓝 t₁, vStar < y u :=
        ((hy_deriv t₁ (le_trans ht₀ ht₁_mem.1.1)).continuousAt).eventually (Ioi_mem_nhds hgt)
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      set u := max t₀ (t₁ - δ / 2)
      have hu_lt : u < t₁ := max_lt ht₁_gt (by linarith)
      have hu_ge : t₀ ≤ u := le_max_left _ _
      have hu_dist : dist u t₁ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt), neg_sub]
        have : t₁ - δ / 2 ≤ u := le_max_right _ _
        linarith
      have hyu := hball hu_dist
      have : t₁ ≤ u := csInf_le hS_bdd ⟨⟨hu_ge, le_trans hu_lt.le ht₁_mem.1.2⟩, hyu.le⟩
      linarith
    · by_contra hgt
      push Not at hgt
      have : t₁ ≤ s := csInf_le hS_bdd ⟨⟨hs.1, le_trans hlt.le ht₁_mem.1.2⟩, hgt.le⟩
      linarith
  have hy_eq : y t₁ = vStar := le_antisymm (hy_le_on t₁ ⟨ht₁_gt.le, le_rfl⟩) ht₁_mem.2
  have hw_ge := hw_mono_if_le t₁ ht₀ ht₁_gt.le hy_le_on t₁ ⟨ht₁_gt.le, le_rfl⟩
  exact ⟨t₁, ht₁_gt, hy_eq.ge, by linarith [hw0]⟩

/-- Finite-time entry from region $C$ into $\overline{D}$ (Lemma 4.5, Step 3). -/
theorem twoVehicle_regionC_enters_closureD
    {α β l vStar xLead₀ x₀ v₀ : ℝ} {V : OptimalVelocityFn} {xLead x v : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hsol : IsTwoVehicleSol α β l V (fun _ ↦ vStar) xLead₀ x₀ v₀ xLead x v)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hC0 : InRegionC vStar (v t₀) (V (headway l xLead x t₀))) :
    ∃ t₁ : ℝ, t₀ < t₁ ∧ InClosureD vStar (v t₁) (V (headway l xLead x t₁)) := by
  have hcross := finite_time_cross_vStar vStar hα hβ
    (y := v) (w := fun s ↦ V (headway l xLead x s)) (h := headway l xLead x)
    (fun s hs ↦ by
      convert hsol.hasDerivAt_v hs using 1
      simp only [bandoAcc_apply, headway_apply])
    (fun b {t₂} ht₂ hb hv_le s hs ↦ by
      have hh_mono : MonotoneOn (headway l xLead x) (Icc t₂ b) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc t₂ b)
          (fun u hu ↦ (hsol.hasDerivAt_headway (le_trans ht₂ hu.1)).continuousAt.continuousWithinAt)
          (fun u hu ↦ (hsol.hasDerivAt_headway (le_trans ht₂ (interior_subset hu).1))
            |>.differentiableAt.differentiableWithinAt)
          fun u hu ↦ ?_
        have hu_mem := interior_subset hu
        rw [(hsol.hasDerivAt_headway (le_trans ht₂ hu_mem.1)).deriv]
        linarith [hv_le u hu_mem]
      exact V.monotoneOn (hsol.headway_pos ht₂).le
        (hsol.headway_pos (le_trans ht₂ hs.1)).le (hh_mono ⟨le_rfl, hb⟩ hs hs.1))
    ht₀ hC0.2.2.1 hC0.2.2.2
  obtain ⟨t₁, ht₁, hy_ge, hy_le⟩ := hcross
  exact ⟨t₁, ht₁, hsol.vel_nonneg (le_trans ht₀ ht₁.le),
    V.nonneg (hsol.headway_pos (le_trans ht₀ ht₁.le)).le, hy_ge, hy_le⟩

/-- Finite-time entry from region $F$ into $\overline{A}$ (Lemma 4.5, Step 6). -/
theorem twoVehicle_regionF_enters_closureA
    {α β l vStar xLead₀ x₀ v₀ : ℝ} {V : OptimalVelocityFn} {xLead x v : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hsol : IsTwoVehicleSol α β l V (fun _ ↦ vStar) xLead₀ x₀ v₀ xLead x v)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hF0 : InRegionF vStar (v t₀) (V (headway l xLead x t₀))) :
    ∃ t₁ : ℝ, t₀ < t₁ ∧ InClosureA vStar (v t₁) (V (headway l xLead x t₁)) := by
  have hcross := finite_time_cross_vStar vStar hα hβ
    (y := fun s ↦ 2 * vStar - v s) (w := fun s ↦ 2 * vStar - V (headway l xLead x s))
    (h := headway l xLead x)
    (fun s hs ↦ by
      convert (hsol.hasDerivAt_v hs).const_sub (2 * vStar) using 1
      simp only [bandoAcc_apply, headway_apply]
      ring)
    (fun b {t₂} ht₂ hb hy_le s hs ↦ by
      have hh_anti : AntitoneOn (headway l xLead x) (Icc t₂ b) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t₂ b)
          (fun u hu ↦ (hsol.hasDerivAt_headway (le_trans ht₂ hu.1)).continuousAt.continuousWithinAt)
          (fun u hu ↦ (hsol.hasDerivAt_headway (le_trans ht₂ (interior_subset hu).1))
            |>.differentiableAt.differentiableWithinAt)
          fun u hu ↦ ?_
        have hu_mem := interior_subset hu
        rw [(hsol.hasDerivAt_headway (le_trans ht₂ hu_mem.1)).deriv]
        have := hy_le u hu_mem
        linarith
      have hV_le := V.monotoneOn (hsol.headway_pos (le_trans ht₂ hs.1)).le
        (hsol.headway_pos ht₂).le (hh_anti ⟨le_rfl, hb⟩ hs hs.1)
      dsimp only [headway_apply]
      linarith)
    ht₀ (by linarith [hF0.2.2.2]) (by linarith [hF0.2.2.1])
  obtain ⟨t₁, ht₁, hy_ge, hy_le⟩ := hcross
  exact ⟨t₁, ht₁, hsol.vel_nonneg (le_trans ht₀ ht₁.le),
    V.nonneg (hsol.headway_pos (le_trans ht₀ ht₁.le)).le, by linarith, by linarith⟩

private lemma right_exit_pos_deriv {f g : ℝ → ℝ} {t₀ : ℝ}
    (hf : HasDerivAt f (deriv f t₀) t₀) (hg : ContinuousAt g t₀)
    (hf0 : f t₀ = 0) (hf_pos : 0 < deriv f t₀) (hg0 : g t₀ < 0) :
    ∃ t₂ : ℝ, t₀ < t₂ ∧ 0 < f t₂ ∧ g t₂ < 0 := by
  have hlim : Tendsto (fun δ : ℝ ↦ δ⁻¹ * (f (t₀ + δ) - f t₀)) (𝓝[≠] 0) (𝓝 (deriv f t₀)) := by
    simpa [smul_eq_mul] using hf.tendsto_slope_zero
  have hev1 := hlim.eventually (Ioi_mem_nhds hf_pos)
  have hev2 : ∀ᶠ s in 𝓝 t₀, g s < 0 := hg.eventually (Iio_mem_nhds hg0)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev1
  rw [Metric.eventually_nhds_iff] at hev2
  obtain ⟨δ₁, hδ₁, hball1⟩ := hev1
  obtain ⟨δ₂, hδ₂, hball2⟩ := hev2
  set δ := min (δ₁ / 2) (δ₂ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁) (half_pos hδ₂)
  set t₂ := t₀ + δ
  have ht₂_gt : t₀ < t₂ := by linarith
  have hf_gt : 0 < f t₂ := by
    have hdist : dist δ 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      linarith [min_le_left (δ₁ / 2) (δ₂ / 2)]
    have hsl := hball1 hdist hδ_pos.ne'
    have hsum : t₀ + δ = t₂ := rfl
    rw [hsum, hf0, sub_zero] at hsl
    have hmul := mul_lt_mul_of_pos_left hsl hδ_pos
    rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ hδ_pos.ne', one_mul] at hmul
  have hg_lt : g t₂ < 0 := by
    have hdist : dist t₂ t₀ < δ₂ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₂_gt)]
      linarith [min_le_right (δ₁ / 2) (δ₂ / 2)]
    exact hball2 hdist
  exact ⟨t₂, ht₂_gt, hf_gt, hg_lt⟩

/-- Global entry into and forward invariance of $\overline{A} \cup \overline{D}$ (Lemma 4.5,
all cases combined: if the trajectory does not remain strictly in $B$ or strictly in $E$ for
all $t \ge 0$, then there exists $\tilde{t} \ge 0$ such that $(v(t), V(h(t))) \in \overline{A}
\cup \overline{D}$ for all $t \ge \tilde{t}$). -/
theorem twoVehicle_enters_and_stays_in_closure_AD
    {α β l vStar dMin dMax xLead₀ x₀ v₀ : ℝ} {V : OptimalVelocityFn} {xLead x v : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hdMin : 0 < dMin)
    (hvStar : vStar ∈ Ioo (V 0) V.vMax)
    (hh_ge : ∀ t : ℝ, 0 ≤ t → dMin ≤ headway l xLead x t)
    (hh_le : ∀ t : ℝ, 0 ≤ t → headway l xLead x t ≤ dMax)
    (hbeta : SatisfiesBetaAssump V β dMin dMax)
    (hsol : IsTwoVehicleSol α β l V (fun _ ↦ vStar) xLead₀ x₀ v₀ xLead x v)
    (hnotB : ¬ ∀ t : ℝ, 0 ≤ t → InRegionB vStar (v t) (V (headway l xLead x t)))
    (hnotE : ¬ ∀ t : ℝ, 0 ≤ t → InRegionE vStar (v t) (V (headway l xLead x t))) :
    ∃ tTilde : ℝ, 0 ≤ tTilde ∧
      ∀ t : ℝ, tTilde ≤ t →
        InClosureA vStar (v t) (V (headway l xLead x t)) ∨
        InClosureD vStar (v t) (V (headway l xLead x t)) := by
  have hV_cont : ContinuousOn (fun s ↦ V (headway l xLead x s)) (Ici 0) :=
    fun s hs ↦ (hasDerivAt_OV_headway hsol hs).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v (Ici 0) :=
    fun s hs ↦ (hsol.hasDerivAt_v hs).continuousAt.continuousWithinAt
  have hv_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ v t := fun _ ht ↦ hsol.vel_nonneg ht
  have hV_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ V (headway l xLead x t) :=
    fun _ ht ↦ V.nonneg (hsol.headway_pos ht).le
  have h_from_CFAD : ∀ tHat : ℝ, 0 ≤ tHat →
      (InClosureA vStar (v tHat) (V (headway l xLead x tHat)) ∨
       InClosureD vStar (v tHat) (V (headway l xLead x tHat)) ∨
       InRegionC vStar (v tHat) (V (headway l xLead x tHat)) ∨
       InRegionF vStar (v tHat) (V (headway l xLead x tHat))) →
      ∃ tTilde : ℝ, 0 ≤ tTilde ∧
        ∀ t : ℝ, tTilde ≤ t →
          InClosureA vStar (v t) (V (headway l xLead x t)) ∨
          InClosureD vStar (v t) (V (headway l xLead x t)) := by
    intro tHat htHat hcase
    rcases hcase with hA | hD | hC | hF
    · exact ⟨tHat, htHat, fun t ht ↦
        Or.inl (twoVehicle_closureA_invariant hα hβ hdMin hvStar hh_ge hh_le hbeta hsol
          htHat hA t ht)⟩
    · exact ⟨tHat, htHat, fun t ht ↦
        Or.inr (twoVehicle_closureD_invariant hα hβ hdMin hvStar hh_ge hh_le hbeta hsol
          htHat hD t ht)⟩
    · obtain ⟨t₁, ht₁, hD1⟩ := twoVehicle_regionC_enters_closureD hα hβ hsol htHat hC
      exact ⟨t₁, le_trans htHat ht₁.le, fun t ht ↦
        Or.inr (twoVehicle_closureD_invariant hα hβ hdMin hvStar hh_ge hh_le hbeta hsol
          (le_trans htHat ht₁.le) hD1 t ht)⟩
    · obtain ⟨t₁, ht₁, hA1⟩ := twoVehicle_regionF_enters_closureA hα hβ hsol htHat hF
      exact ⟨t₁, le_trans htHat ht₁.le, fun t ht ↦
        Or.inl (twoVehicle_closureA_invariant hα hβ hdMin hvStar hh_ge hh_le hbeta hsol
          (le_trans htHat ht₁.le) hA1 t ht)⟩
  have h_from_bdB : ∀ tHat : ℝ, 0 ≤ tHat →
      InBoundaryB vStar (v tHat) (V (headway l xLead x tHat)) →
      ∃ tTilde : ℝ, 0 ≤ tTilde ∧
        ∀ t : ℝ, tTilde ≤ t →
          InClosureA vStar (v t) (V (headway l xLead x t)) ∨
          InClosureD vStar (v t) (V (headway l xLead x t)) := by
    intro tHat htHat hbdB
    rcases hbdB.2.2 with ⟨hV_eq, hv_le⟩ | ⟨hv_eq, hV_lt⟩
    · rcases eq_or_lt_of_le hv_le with rfl | hv_lt
      · exact h_from_CFAD tHat htHat (Or.inl ⟨hbdB.1, hbdB.2.1, hV_eq.le, le_rfl⟩)
      · have hdV : HasDerivAt (fun s ↦ V (headway l xLead x s) - vStar)
            (V.derivFun (headway l xLead x tHat) * (vStar - v tHat)) tHat :=
          (hasDerivAt_OV_headway hsol htHat).sub_const vStar
        have hdV_pos : 0 < deriv (fun s ↦ V (headway l xLead x s) - vStar) tHat := by
          rw [hdV.deriv]
          have hpos : 0 < headway l xLead x tHat := lt_of_lt_of_le hdMin (hh_ge tHat htHat)
          exact mul_pos (V.deriv_pos hpos.le) (sub_pos.mpr hv_lt)
        obtain ⟨t₂, ht₂_gt, hV_gt, hv_lt2⟩ := right_exit_pos_deriv
          (f := fun s ↦ V (headway l xLead x s) - vStar)
          (g := fun s ↦ v s - vStar)
          (hdV.deriv ▸ hdV) ((hsol.hasDerivAt_v htHat).sub_const vStar).continuousAt
          (sub_eq_zero.mpr hV_eq) hdV_pos (sub_neg.mpr hv_lt)
        have ht₂0 : 0 ≤ t₂ := le_trans htHat ht₂_gt.le
        exact h_from_CFAD t₂ ht₂0 (Or.inr (Or.inr (Or.inl
          ⟨hv_nn t₂ ht₂0, hV_nn t₂ ht₂0, sub_neg.mp hv_lt2, sub_pos.mp hV_gt⟩)))
    · exact h_from_CFAD tHat htHat
        (Or.inl ⟨hbdB.1, hbdB.2.1, hv_eq.symm.le, hv_eq.symm ▸ hV_lt.le⟩)
  have h_from_bdE : ∀ tHat : ℝ, 0 ≤ tHat →
      InBoundaryE vStar (v tHat) (V (headway l xLead x tHat)) →
      ∃ tTilde : ℝ, 0 ≤ tTilde ∧
        ∀ t : ℝ, tTilde ≤ t →
          InClosureA vStar (v t) (V (headway l xLead x t)) ∨
          InClosureD vStar (v t) (V (headway l xLead x t)) := by
    intro tHat htHat hbdE
    rcases hbdE.2.2 with ⟨hV_eq, hv_ge⟩ | ⟨hv_eq, hV_gt⟩
    · rcases eq_or_lt_of_le hv_ge with rfl | hv_gt
      · exact h_from_CFAD tHat htHat (Or.inr (Or.inl ⟨hbdE.1, hbdE.2.1, le_rfl, hV_eq.symm.le⟩))
      · have hdV : HasDerivAt (fun s ↦ vStar - V (headway l xLead x s))
            (-(V.derivFun (headway l xLead x tHat) * (vStar - v tHat))) tHat :=
          (hasDerivAt_OV_headway hsol htHat).const_sub vStar
        have hdV_pos : 0 < deriv (fun s ↦ vStar - V (headway l xLead x s)) tHat := by
          rw [hdV.deriv]
          have hpos : 0 < headway l xLead x tHat := lt_of_lt_of_le hdMin (hh_ge tHat htHat)
          have := mul_neg_of_pos_of_neg (V.deriv_pos hpos.le) (sub_neg.mpr hv_gt)
          linarith
        obtain ⟨t₂, ht₂_gt, hV_lt, hv_gt2⟩ := right_exit_pos_deriv
          (f := fun s ↦ vStar - V (headway l xLead x s))
          (g := fun s ↦ vStar - v s)
          (hdV.deriv ▸ hdV) ((hsol.hasDerivAt_v htHat).const_sub vStar).continuousAt
          (sub_eq_zero.mpr hV_eq.symm) hdV_pos (sub_neg.mpr hv_gt)
        have ht₂0 : 0 ≤ t₂ := le_trans htHat ht₂_gt.le
        exact h_from_CFAD t₂ ht₂0 (Or.inr (Or.inr (Or.inr
          ⟨hv_nn t₂ ht₂0, hV_nn t₂ ht₂0, sub_pos.mp hV_lt, sub_neg.mp hv_gt2⟩)))
    · exact h_from_CFAD tHat htHat
        (Or.inr (Or.inl ⟨hbdE.1, hbdE.2.1, hv_eq.symm ▸ hV_gt.le, hv_eq.le⟩))
  rcases phasePlane_partition vStar (v 0) (V (headway l xLead x 0))
      (hv_nn 0 le_rfl) (hV_nn 0 le_rfl) with
    hB0 | hE0 | hbdB0 | hbdE0 | hA0 | hD0 | hC0 | hF0
  · obtain ⟨tHat, htHat, hbdB⟩ :=
      (phaseRegion_dichotomy_BE hv_nn hV_nn hv_cont hV_cont).1 hB0 |>.resolve_left hnotB
    exact h_from_bdB tHat htHat.le hbdB
  · obtain ⟨tHat, htHat, hbdE⟩ :=
      (phaseRegion_dichotomy_BE hv_nn hV_nn hv_cont hV_cont).2 hE0 |>.resolve_left hnotE
    exact h_from_bdE tHat htHat.le hbdE
  · exact h_from_bdB 0 le_rfl hbdB0
  · exact h_from_bdE 0 le_rfl hbdE0
  · exact h_from_CFAD 0 le_rfl (Or.inl hA0)
  · exact h_from_CFAD 0 le_rfl (Or.inr (Or.inl hD0))
  · exact h_from_CFAD 0 le_rfl (Or.inr (Or.inr (Or.inl hC0)))
  · exact h_from_CFAD 0 le_rfl (Or.inr (Or.inr (Or.inr hF0)))

end Papers.arxiv_2603_00300
