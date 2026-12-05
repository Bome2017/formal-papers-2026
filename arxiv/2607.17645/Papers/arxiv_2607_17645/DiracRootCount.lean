module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Bîrdac, Alexandru Fikl, Eva
   Kaslik, Raluca Mureșan, "Macroscopic Multistability and Bifurcations in Theta-Neuron
   Networks with Distributed Delays", arXiv:2607.17645, https://arxiv.org/abs/2607.17645.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2607_17645.GeneralCharacteristic
public import Papers.arxiv_2607_17645.KernelExamples

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Nat
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Complex.ImplicitFunction

/-!
# Right-Half-Plane Root-Multiplicity Engine for the Second-Order Dirac Characteristic Equation

This module develops a Rouché-theorem-based right-half-plane root-multiplicity engine for the
second-order discrete-delay characteristic equation `s² + a - b exp (-τ s) = 0` (`b < a`, `b ≠ 0`),
all proved under standard Lean axioms:

* `diracTwoRhpMult a b τ`: total analytic multiplicity of zeros in `{s : ℂ | 0 < s.re}`.
* Spectral equivalences linking `diracTwoRhpMult = 0` to `IsSpectrallyAsympStable` and
  `0 < diracTwoRhpMult` to `IsSpectrallyUnstable`.
* Local Rouché constancy on delay intervals free of purely imaginary roots and exact `±2` jump
  formulas across simple transverse imaginary crossings.
* Small-delay boundary limits (`0` for `b > 0`, `2` for `b < 0`) and the global exact counting
  formula `diracTwoRhpMult_count_formula` across all `τ > 0`.

## Main declarations

* `Papers.arxiv_2607_17645.diracTwoRhpMult`,
  `Papers.arxiv_2607_17645.diracTwoRhpMult_pos_iff_isSpectrallyUnstable`,
  `Papers.arxiv_2607_17645.diracTwoRhpMult_eq_zero_iff_isSpectrallyAsympStable`,
  `Papers.arxiv_2607_17645.diracTwoRhpMult_eventually_eq_of_no_imag`,
  `Papers.arxiv_2607_17645.diracTwoRhpMult_const_on_Ioo`,
  `Papers.arxiv_2607_17645.diracTwoRhpMult_jump_of_pos_transverse`,
  `Papers.arxiv_2607_17645.diracTwoRhpMult_jump_of_neg_transverse`,
  `Papers.arxiv_2607_17645.diracTwoRhpMult_zero_right_of_b_pos`,
  `Papers.arxiv_2607_17645.diracTwoRhpMult_zero_right_of_b_neg`,
  `Papers.arxiv_2607_17645.diracTwo_imag_eq_zero_iff_any`,
  `Papers.arxiv_2607_17645.diracTwoSeqFinset`,
  `Papers.arxiv_2607_17645.diracTwoRhpMult_count_formula`.

## Source correspondence

* `article_theta.tex` (`arXiv:2607.17645`):
  root-counting machinery supporting Section 5.5.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Complex

namespace Papers.arxiv_2607_17645


private noncomputable abbrev diracTwo (a b τ : ℝ) (w : ℂ) : ℂ :=
  charDelta 2 a b (laplaceStieltjes diracRefMeasure) w τ

/-- Total multiplicity of characteristic roots in the open right half-plane `Re s > 0` for the
`p = 2` Dirac characteristic equation `s² + a - b exp (-τ s) = 0`. -/
noncomputable def diracTwoRhpMult (a b τ : ℝ) : ℕ :=
  ∑ᶠ s ∈ {z : ℂ | 0 < z.re},
    analyticOrderNatAt (fun w ↦ charDelta 2 a b (laplaceStieltjes diracRefMeasure) w τ) s

lemma diracTwoRhpMult_def (a b : ℝ) :
    diracTwoRhpMult a b = fun τ : ℝ ↦ ∑ᶠ s ∈ {z : ℂ | 0 < z.re},
      analyticOrderNatAt (fun w ↦ charDelta 2 a b (laplaceStieltjes diracRefMeasure) w τ) s := by
  rfl

@[simp] lemma diracTwoRhpMult_apply (a b τ : ℝ) :
    diracTwoRhpMult a b τ = ∑ᶠ s ∈ {z : ℂ | 0 < z.re},
      analyticOrderNatAt (fun w ↦ charDelta 2 a b (laplaceStieltjes diracRefMeasure) w τ) s := by
  rfl

private lemma diracTwo_eq (a b τ : ℝ) :
    diracTwo a b τ = fun w ↦ charDelta 2 a b (fun ξ ↦ Complex.exp (-ξ)) w τ :=
  funext fun w ↦ charDelta_laplaceStieltjes_diracRef 2 a b w τ

private lemma diracTwo_conj (a b τ : ℝ) (z : ℂ) :
    diracTwo a b τ (starRingEnd ℂ z) = starRingEnd ℂ (diracTwo a b τ z) :=
  charDelta_conj 2 a b diracRefMeasure z τ

private lemma analyticOnNhd_diracTwo (a b τ : ℝ) : AnalyticOnNhd ℂ (diracTwo a b τ) Set.univ := by
  rw [diracTwo_eq]
  exact DifferentiableOn.analyticOnNhd
    (fun w _ ↦ (hasDerivAt_charDelta_dirac 2 a b τ w).differentiableAt.differentiableWithinAt)
    isOpen_univ

private lemma continuous_diracTwo_uncurry (a b : ℝ) :
    Continuous (fun q : ℝ × ℂ ↦ diracTwo a b q.1 q.2) := by
  have heq : (fun q : ℝ × ℂ ↦ diracTwo a b q.1 q.2) =
      fun q : ℝ × ℂ ↦ q.2 ^ 2 + (a : ℂ) - (b : ℂ) * Complex.exp (-((q.1 : ℂ) * q.2)) :=
    funext fun q ↦ by rw [diracTwo, charDelta_laplaceStieltjes_diracRef, charDelta_apply]
  rw [heq]; fun_prop

private lemma norm_lt_radius_of_diracTwo_eq_zero {a b τ : ℝ} {s : ℂ} (hτ : 0 ≤ τ)
    (hs : 0 ≤ s.re) (h0 : diracTwo a b τ s = 0) : ‖s‖ < max 1 (|a| + |b|) + 1 := by
  linarith [norm_le_of_charDelta_eq_zero (isAdmissibleDelayKernel_dirac zero_lt_one)
    (by omega : 1 ≤ 2) hτ hs h0]

private lemma diracTwo_ne_zero_at_radius (a b : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    diracTwo a b τ ((max 1 (|a| + |b|) + 1 : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
  have hR : 0 < max 1 (|a| + |b|) + 1 := by positivity
  have hlt := norm_lt_radius_of_diracTwo_eq_zero hτ (by simp [hR.le]) h0
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at hlt; exact lt_irrefl _ hlt

private lemma analyticOrderNatAt_diracTwo_pos_iff {a b τ : ℝ} (hτ : 0 ≤ τ) (z : ℂ) :
    0 < analyticOrderNatAt (diracTwo a b τ) z ↔ diracTwo a b τ z = 0 := by
  set R : ℝ := max 1 (|a| + |b|) + 1; have hana := analyticOnNhd_diracTwo a b τ
  have hord0 : analyticOrderAt (diracTwo a b τ) (R : ℂ) = 0 :=
    (hana (R : ℂ) (mem_univ _)).analyticOrderAt_eq_zero.mpr (diracTwo_ne_zero_at_radius a b hτ)
  have htop := hana.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (mem_univ (R : ℂ)) (mem_univ z) (by rw [hord0]; exact ENat.zero_ne_top)
  rw [Nat.pos_iff_ne_zero, ne_eq, analyticOrderNatAt, ENat.toNat_eq_zero, or_iff_left htop,
    (hana z (mem_univ z)).analyticOrderAt_eq_zero, not_not]

private lemma analyticOrderNatAt_diracTwo_eq_one {a b τ : ℝ} {z : ℂ}
    (h0 : diracTwo a b τ z = 0) (hd : deriv (diracTwo a b τ) z ≠ 0) :
    analyticOrderNatAt (diracTwo a b τ) z = 1 := by
  rw [analyticOrderNatAt,
    (analyticOnNhd_diracTwo a b τ z (mem_univ z)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      h0 hd]; rfl

private lemma finite_zeros_diracTwo_closedBall (a b : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (R : ℝ) :
    {z ∈ closedBall (0 : ℂ) R | diracTwo a b τ z = 0}.Finite :=
  (analyticOnNhd_diracTwo a b τ).finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ
    (mem_univ _) (diracTwo_ne_zero_at_radius a b hτ) (isCompact_closedBall 0 R) (subset_univ _)

private lemma diracTwoRhpMult_eq_sum_finset (a b : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ F : Finset ℂ, (∀ z, z ∈ F ↔ 0 < z.re ∧ diracTwo a b τ z = 0) ∧
      diracTwoRhpMult a b τ = ∑ z ∈ F, analyticOrderNatAt (diracTwo a b τ) z := by
  classical
  have hfin : {z : ℂ | 0 < z.re ∧ diracTwo a b τ z = 0}.Finite :=
    (finite_zeros_diracTwo_closedBall a b hτ (max 1 (|a| + |b|) + 1)).subset fun _ hz ↦
      ⟨by rw [mem_closedBall, dist_zero_right]
          exact (norm_lt_radius_of_diracTwo_eq_zero hτ hz.1.le hz.2).le, hz.2⟩
  refine ⟨hfin.toFinset, fun _ ↦ by simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq], ?_⟩
  rw [diracTwoRhpMult_apply]
  exact finsum_mem_eq_sum_of_subset _ (fun z hz ↦ (hfin.mem_toFinset (a := z)).mpr
    ⟨hz.1, apply_eq_zero_of_analyticOrderNatAt_ne_zero (f := diracTwo a b τ)
      (Function.mem_support.mp hz.2)⟩)
    (fun z hz ↦ (hfin.mem_toFinset.mp (Finset.mem_coe.mp hz)).1)

/-- Positive right-half-plane root multiplicity characterizes spectral instability of the `p = 2`
Dirac characteristic equation for every `τ ≥ 0`. -/
theorem diracTwoRhpMult_pos_iff_isSpectrallyUnstable {a b τ : ℝ} (hτ : 0 ≤ τ) :
    0 < diracTwoRhpMult a b τ ↔
      IsSpectrallyUnstable (fun s ↦ charDelta 2 a b (laplaceStieltjes diracRefMeasure) s τ) := by
  obtain ⟨F, hF, hsum⟩ := diracTwoRhpMult_eq_sum_finset a b hτ
  rw [hsum, Finset.sum_pos_iff, isSpectrallyUnstable_iff]
  exact ⟨fun ⟨z, hzF, _⟩ ↦ ⟨z, ((hF z).mp hzF).2, ((hF z).mp hzF).1⟩,
    fun ⟨z, hz0, hzre⟩ ↦
      ⟨z, (hF z).mpr ⟨hzre, hz0⟩, (analyticOrderNatAt_diracTwo_pos_iff hτ z).mpr hz0⟩⟩

/-- In the absence of purely imaginary roots, vanishing right-half-plane root multiplicity
characterizes spectral asymptotic stability of the `p = 2` Dirac characteristic equation. -/
theorem diracTwoRhpMult_eq_zero_iff_isSpectrallyAsympStable {a b τ : ℝ} (hτ : 0 ≤ τ)
    (himag : ∀ ω : ℝ,
      charDelta 2 a b (laplaceStieltjes diracRefMeasure) (Complex.I * (ω : ℂ)) τ ≠ 0) :
    diracTwoRhpMult a b τ = 0 ↔
      IsSpectrallyAsympStable
        (fun s ↦ charDelta 2 a b (laplaceStieltjes diracRefMeasure) s τ) := by
  rw [← not_ne_iff, ← Nat.pos_iff_ne_zero, diracTwoRhpMult_pos_iff_isSpectrallyUnstable hτ,
    isSpectrallyUnstable_iff, isSpectrallyAsympStable_iff]
  refine ⟨fun hnot s hs ↦ ?_, fun hstab ⟨s, hs, hpos⟩ ↦ by linarith [hstab s hs]⟩
  have hle : s.re ≤ 0 := by by_contra hpos; push Not at hpos; exact hnot ⟨s, hs, hpos⟩
  exact lt_of_le_of_ne hle fun hre0 ↦
    himag s.im ((show s = Complex.I * (s.im : ℂ) by apply Complex.ext <;> simp [hre0]) ▸ hs)

/-! ### Disjoint-balls Rouché local decomposition, constancy, and crossing jumps -/

private lemma exists_pos_lt_forall {α : Type*} (s : Finset α) (g : α → ℝ)
    (hg : ∀ x ∈ s, 0 < g x) : ∃ r > 0, ∀ x ∈ s, r < g x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a t _ ih =>
    obtain ⟨r, hr, hrt⟩ := ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)
    have hga : 0 < g a := hg a (Finset.mem_insert_self a t)
    exact ⟨min r (g a / 2), lt_min hr (half_pos hga), fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun h ↦ by
        subst h; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hga))
        (fun hx' ↦ lt_of_le_of_lt (min_le_left _ _) (hrt x hx'))⟩

private lemma diracTwoRhpMult_local_split (a b : ℝ) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) :
    ∃ S_im : Finset ℂ, (∀ z, z ∈ S_im ↔ z.re = 0 ∧ diracTwo a b τ₀ z = 0) ∧
      ∃ r > 0, ∃ δ > 0,
        (∀ z ∈ S_im, ∀ τ : ℝ, |τ - τ₀| < δ →
          (∑ᶠ w ∈ ball z r, analyticOrderNatAt (diracTwo a b τ) w) =
            analyticOrderNatAt (diracTwo a b τ₀) z) ∧
        (∀ τ : ℝ, 0 ≤ τ → |τ - τ₀| < δ →
          diracTwoRhpMult a b τ = diracTwoRhpMult a b τ₀ +
            ∑ z ∈ S_im, ∑ᶠ w ∈ ball z r ∩ {u : ℂ | 0 < u.re},
              analyticOrderNatAt (diracTwo a b τ) w) := by
  classical
  set R : ℝ := max 1 (|a| + |b|) + 1
  set S_all : Finset ℂ := (finite_zeros_diracTwo_closedBall a b hτ₀ (R + 1)).toFinset
  have hmemAll : ∀ z, z ∈ S_all ↔ z ∈ closedBall (0 : ℂ) (R + 1) ∧ diracTwo a b τ₀ z = 0 :=
    fun _ ↦ by simp only [S_all, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  set S : Finset ℂ := S_all.filter (0 ≤ ·.re)
  set S_pos : Finset ℂ := S.filter (0 < ·.re); set S_im : Finset ℂ := S.filter (·.re = 0)
  have hmemS : ∀ z, z ∈ S ↔ 0 ≤ z.re ∧ diracTwo a b τ₀ z = 0 := fun z ↦ by
    simp only [S, Finset.mem_filter, hmemAll]
    exact ⟨fun ⟨⟨_, h0⟩, hr⟩ ↦ ⟨hr, h0⟩, fun ⟨hr, h0⟩ ↦ ⟨⟨by
      rw [mem_closedBall, dist_zero_right]
      linarith [norm_lt_radius_of_diracTwo_eq_zero hτ₀ hr h0], h0⟩, hr⟩⟩
  have hmemS_pos : ∀ z, z ∈ S_pos ↔ 0 < z.re ∧ diracTwo a b τ₀ z = 0 := fun z ↦ by
    simp only [S_pos, Finset.mem_filter, hmemS]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.le, h.2⟩, h.1⟩⟩
  have hmemS_im : ∀ z, z ∈ S_im ↔ z.re = 0 ∧ diracTwo a b τ₀ z = 0 := fun z ↦ by
    simp only [S_im, Finset.mem_filter, hmemS]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.ge, h.2⟩, h.1⟩⟩
  have hS_disj : Disjoint S_pos S_im := Finset.disjoint_left.mpr fun z h1 h2 ↦ by
    linarith [((hmemS_pos z).mp h1).1, ((hmemS_im z).mp h2).1]
  have hS_union : S = S_pos ∪ S_im := by
    ext z; simp only [Finset.mem_union, hmemS, hmemS_pos, hmemS_im]
    exact ⟨fun ⟨hr, h0⟩ ↦ (lt_or_eq_of_le hr).elim (fun h ↦ Or.inl ⟨h, h0⟩)
      (fun h ↦ Or.inr ⟨h.symm, h0⟩),
      fun h ↦ h.elim (fun ⟨h1, h0⟩ ↦ ⟨h1.le, h0⟩) (fun ⟨h1, h0⟩ ↦ ⟨h1.ge, h0⟩)⟩
  obtain ⟨r₁, hr₁, hr₁_re⟩ := exists_pos_lt_forall S_pos (·.re) fun z hz ↦ ((hmemS_pos z).mp hz).1
  obtain ⟨r₂, hr₂, hr₂_dist⟩ := exists_pos_lt_forall ((S ×ˢ S_all).filter (fun p ↦ p.1 ≠ p.2))
    (fun p ↦ dist p.1 p.2 / 2) fun p hp ↦ half_pos (dist_pos.mpr (Finset.mem_filter.mp hp).2)
  set r : ℝ := min (1 / 2) (min r₁ r₂); have hr : 0 < r := lt_min (by norm_num) (lt_min hr₁ hr₂)
  have hr_dist : ∀ z ∈ S, ∀ w ∈ S_all, z ≠ w → 2 * r < dist z w := fun z hz w hw hne ↦ by
    have hrle : r ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
    linarith [lt_of_le_of_lt hrle
      (hr₂_dist (z, w) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, hw⟩, hne⟩))]
  have hball_rhp : ∀ z ∈ S_pos, ball z r ⊆ {u : ℂ | 0 < u.re} := fun z hz u hu ↦ by
    change 0 < u.re
    have hre := Complex.abs_re_le_norm (u - z); rw [Complex.sub_re, ← Complex.dist_eq] at hre
    have hrle : r ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
    linarith [(abs_lt.mp (lt_of_le_of_lt hre (mem_ball.mp hu))).1,
      lt_of_le_of_lt hrle (hr₁_re z hz)]
  have huniq_zero : ∀ z ∈ S, ∀ w ∈ closedBall z r, diracTwo a b τ₀ w = 0 → w = z :=
    fun z hz w hw hfw ↦ by
      by_contra hne
      have hz_n := norm_lt_radius_of_diracTwo_eq_zero hτ₀ ((hmemS z).mp hz).1 ((hmemS z).mp hz).2
      have h1 : ‖w - z‖ ≤ r := by rwa [mem_closedBall, Complex.dist_eq] at hw
      have hw_all : w ∈ S_all := (hmemAll w).mpr ⟨by
        rw [mem_closedBall, dist_zero_right]
        linarith [show ‖w‖ ≤ ‖w - z‖ + ‖z‖ by simpa [sub_add_cancel] using norm_add_le (w - z) z,
          show r ≤ 1 / 2 from min_le_left _ _], hfw⟩
      linarith [hr_dist z hz w hw_all (Ne.symm hne),
        show dist z w ≤ r by rw [dist_comm]; exact mem_closedBall.mp hw]
  set K : Set ℂ := ({w : ℂ | 0 ≤ w.re ∧ ‖w‖ ≤ R} \ ⋃ z ∈ S, ball z r) ∪ ⋃ z ∈ S, sphere z r
  have hK_comp : IsCompact K := (((isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
      ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le continuous_norm continuous_const))
      (fun _ hz ↦ by simpa [mem_closedBall, dist_zero_right] using hz.2)).diff
    (isOpen_biUnion fun _ _ ↦ isOpen_ball)).union
    (S.isCompact_biUnion fun z _ ↦ isCompact_sphere z r)
  have hK_ne : K.Nonempty := by
    have hRn : ‖(R : ℂ)‖ = R := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    refine ⟨(R : ℂ), Or.inl ⟨⟨by simp only [Complex.ofReal_re]; positivity, hRn.le⟩, ?_⟩⟩
    simp only [mem_iUnion, exists_prop, not_exists, not_and]; intro z hz hmem
    have hz_le := norm_le_of_charDelta_eq_zero (isAdmissibleDelayKernel_dirac zero_lt_one)
      (by omega : 1 ≤ 2) hτ₀ ((hmemS z).mp hz).1 ((hmemS z).mp hz).2
    linarith [norm_sub_norm_le (R : ℂ) z, show ‖(R : ℂ) - z‖ < r by rwa [← Complex.dist_eq],
      show r ≤ 1 / 2 from min_le_left _ _]
  have hf₀_ne_K : ∀ w ∈ K, diracTwo a b τ₀ w ≠ 0 := by
    rintro w (⟨⟨hwre, _⟩, hwnot⟩ | hwsp) hfw
    · exact hwnot (mem_biUnion ((hmemS w).mpr ⟨hwre, hfw⟩) (mem_ball_self hr))
    · obtain ⟨z, hzS, hwz⟩ := mem_iUnion₂.mp hwsp
      rw [huniq_zero z hzS w (sphere_subset_closedBall hwz) hfw, mem_sphere, dist_self] at hwz
      linarith
  obtain ⟨w_min, hw_min_K, hw_min⟩ := hK_comp.exists_isMinOn hK_ne
    ((continuous_diracTwo_uncurry a b).comp
      (continuous_const.prodMk continuous_id)).norm.continuousOn
  obtain ⟨δ₁, hδ₁, hdist_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hK_comp).uniformContinuousOn_of_continuous
      (continuous_diracTwo_uncurry a b).continuousOn (s := Icc (τ₀ - 1) (τ₀ + 1) ×ˢ K))
    ‖diracTwo a b τ₀ w_min‖ (norm_pos_iff.mpr (hf₀_ne_K w_min hw_min_K))
  set δ : ℝ := min 1 δ₁
  have hpert : ∀ τ : ℝ, |τ - τ₀| < δ → ∀ w ∈ K,
      ‖diracTwo a b τ₀ w - diracTwo a b τ w‖ < ‖diracTwo a b τ₀ w‖ := fun τ hτ w hw ↦ by
    have hτ1 : |τ - τ₀| < 1 := lt_of_lt_of_le hτ (min_le_left _ _)
    have hd := hdist_uc (τ₀, w) ⟨⟨by linarith, by linarith⟩, hw⟩
      (τ, w) ⟨⟨by linarith [(abs_lt.mp hτ1).1], by linarith [(abs_lt.mp hτ1).2]⟩, hw⟩
      (by rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_sub_comm]
          exact max_lt (lt_of_lt_of_le hτ (min_le_right _ _)) hδ₁)
    rw [Complex.dist_eq] at hd; exact lt_of_lt_of_le hd (hw_min hw)
  have hrouche_ball : ∀ z ∈ S, ∀ τ : ℝ, |τ - τ₀| < δ →
      (∑ᶠ w ∈ ball z r, analyticOrderNatAt (diracTwo a b τ) w) =
        analyticOrderNatAt (diracTwo a b τ₀) z := fun z hz τ hτ ↦ by
    rw [← TauCeti.rouche ((analyticOnNhd_diracTwo a b τ₀).mono (subset_univ _))
      ((analyticOnNhd_diracTwo a b τ).mono (subset_univ _))
      (fun w hw ↦ hpert τ hτ w (Or.inr (mem_biUnion hz hw))),
      finsum_mem_eq_sum_of_subset _ (t := {z}) (fun w hw ↦ by
        simp [huniq_zero z hz w (ball_subset_closedBall hw.1)
          (apply_eq_zero_of_analyticOrderNatAt_ne_zero (f := diracTwo a b τ₀)
            (Function.mem_support.mp hw.2))])
        (fun w hw ↦ by simp only [Finset.coe_singleton, mem_singleton_iff] at hw
                       subst hw; exact mem_ball_self hr), Finset.sum_singleton]
  have hrhp₀_sum :
      diracTwoRhpMult a b τ₀ = ∑ z ∈ S_pos, analyticOrderNatAt (diracTwo a b τ₀) z := by
    obtain ⟨F, hF, hsum⟩ := diracTwoRhpMult_eq_sum_finset a b hτ₀
    rwa [show F = S_pos by ext z; rw [hF, hmemS_pos]] at hsum
  refine ⟨S_im, hmemS_im, r, hr, δ, lt_min zero_lt_one hδ₁,
    fun z hz ↦ hrouche_ball z (Finset.mem_filter.mp hz).1, fun τ hτ_nonneg hτ_lt ↦ ?_⟩
  obtain ⟨T, hT, hT_sum⟩ := diracTwoRhpMult_eq_sum_finset a b hτ_nonneg
  have hT_eq : T = S.biUnion (fun z ↦ T.filter (· ∈ ball z r)) := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_filter]
    refine ⟨fun hw ↦ ?_, fun ⟨_, _, hw, _⟩ ↦ hw⟩
    obtain ⟨hw_re, hw0⟩ := (hT w).mp hw; by_contra hnot; push Not at hnot
    have hlt := hpert τ hτ_lt w (Or.inl ⟨⟨hw_re.le,
      (norm_lt_radius_of_diracTwo_eq_zero hτ_nonneg hw_re.le hw0).le⟩, by
      simp only [mem_iUnion, exists_prop, not_exists, not_and]
      exact fun z hz h ↦ hnot z hz hw h⟩)
    rw [hw0, sub_zero] at hlt; exact lt_irrefl _ hlt
  have hT_pw : (S : Set ℂ).PairwiseDisjoint (fun z ↦ T.filter (· ∈ ball z r)) :=
    fun z₁ hz₁ z₂ hz₂ hne ↦ Finset.disjoint_left.mpr fun w h1 h2 ↦ by
      linarith [hr_dist z₁ hz₁ z₂ (Finset.mem_filter.mp hz₂).1 hne,
        mem_ball.mp (Finset.mem_filter.mp h1).2, mem_ball.mp (Finset.mem_filter.mp h2).2,
        dist_triangle z₁ w z₂, dist_comm w z₁]
  have hfilt : ∀ z ∈ S, (∑ w ∈ T.filter (· ∈ ball z r), analyticOrderNatAt (diracTwo a b τ) w) =
      ∑ᶠ w ∈ ball z r ∩ {u : ℂ | 0 < u.re}, analyticOrderNatAt (diracTwo a b τ) w := fun z _ ↦ by
    symm
    exact finsum_mem_eq_sum_of_subset _ (fun w hw ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨(hT w).mpr ⟨hw.1.2, apply_eq_zero_of_analyticOrderNatAt_ne_zero (f := diracTwo a b τ)
        (Function.mem_support.mp hw.2)⟩, hw.1.1⟩)) fun w hw ↦
      let h := Finset.mem_filter.mp (Finset.mem_coe.mp hw); ⟨h.2, ((hT w).mp h.1).1⟩
  rw [hT_sum, hT_eq, Finset.sum_biUnion hT_pw, Finset.sum_congr rfl hfilt, hS_union,
    Finset.sum_union hS_disj, hrhp₀_sum]
  congr 1; refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [inter_eq_left.mpr (hball_rhp z hz)]; exact hrouche_ball z (Finset.mem_filter.mp hz).1 τ hτ_lt

/-- Local constancy of `diracTwoRhpMult` near any delay `τ₀ ≥ 0` having no purely imaginary
characteristic roots. -/
theorem diracTwoRhpMult_eventually_eq_of_no_imag {a b τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (himag : ∀ ω : ℝ,
      charDelta 2 a b (laplaceStieltjes diracRefMeasure) (Complex.I * (ω : ℂ)) τ₀ ≠ 0) :
    ∃ δ > 0, ∀ τ : ℝ, 0 ≤ τ → |τ - τ₀| < δ →
      diracTwoRhpMult a b τ = diracTwoRhpMult a b τ₀ := by
  obtain ⟨S_im, hS_im, _, _, δ, hδ, _, hsplit⟩ := diracTwoRhpMult_local_split a b hτ₀
  have hS_empty : S_im = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
    obtain ⟨hre, h0⟩ := (hS_im z).mp hz
    exact himag z.im ((show z = Complex.I * (z.im : ℂ) by apply Complex.ext <;> simp [hre]) ▸ h0)
  exact ⟨δ, hδ, fun τ hτ hlt ↦ by rw [hsplit τ hτ hlt, hS_empty, Finset.sum_empty, add_zero]⟩

/-- Interval constancy of `diracTwoRhpMult` on any open interval `(τ₁, τ₂) ⊆ (0, ∞)` free of
purely imaginary characteristic roots. -/
theorem diracTwoRhpMult_const_on_Ioo {a b τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁)
    (himag : ∀ τ ∈ Ioo τ₁ τ₂, ∀ ω : ℝ,
      charDelta 2 a b (laplaceStieltjes diracRefMeasure) (Complex.I * (ω : ℂ)) τ ≠ 0)
    {τ τ' : ℝ} (hτ : τ ∈ Ioo τ₁ τ₂) (hτ' : τ' ∈ Ioo τ₁ τ₂) :
    diracTwoRhpMult a b τ = diracTwoRhpMult a b τ' := by
  refine isPreconnected_Ioo.constant (fun t ht ↦ ?_) hτ hτ'
  have ht_pos : 0 < t := lt_of_le_of_lt hτ₁ ht.1
  obtain ⟨δ, hδ, heq⟩ := diracTwoRhpMult_eventually_eq_of_no_imag ht_pos.le (himag t ht)
  have hev : diracTwoRhpMult a b =ᶠ[𝓝 t] fun _ ↦ diracTwoRhpMult a b t := by
    filter_upwards [Metric.ball_mem_nhds t (lt_min hδ ht_pos)] with s hs
    have hs_lt : |s - t| < min δ t := by simpa [Real.dist_eq] using hs
    exact heq s (by linarith [(abs_lt.mp (lt_of_lt_of_le hs_lt (min_le_right _ _))).1])
      (lt_of_lt_of_le hs_lt (min_le_left _ _))
  exact (continuousAt_const.congr hev.symm).continuousWithinAt

private lemma finsum_ball_inter_rhp_of_sum_eq_one {a b τ : ℝ} {z s₀ : ℂ} {r : ℝ} (hτ : 0 ≤ τ)
    (hsum : (∑ᶠ w ∈ ball z r, analyticOrderNatAt (diracTwo a b τ) w) = 1)
    (hs₀_mem : s₀ ∈ ball z r) (hs₀_zero : diracTwo a b τ s₀ = 0) :
    (∑ᶠ w ∈ ball z r ∩ {u : ℂ | 0 < u.re}, analyticOrderNatAt (diracTwo a b τ) w) =
      if 0 < s₀.re then 1 else 0 := by
  classical
  have hfin : {w : ℂ | w ∈ ball z r ∧ diracTwo a b τ w = 0}.Finite :=
    ((analyticOnNhd_diracTwo a b τ).finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ
      (mem_univ _) (diracTwo_ne_zero_at_radius a b hτ) (isCompact_closedBall z r)
      (subset_univ _)).subset fun _ hw ↦ ⟨ball_subset_closedBall hw.1, hw.2⟩
  set U : Finset ℂ := hfin.toFinset
  have hmemU : ∀ w, w ∈ U ↔ w ∈ ball z r ∧ diracTwo a b τ w = 0 :=
    fun _ ↦ by simp only [U, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hU_sum : ∑ w ∈ U, analyticOrderNatAt (diracTwo a b τ) w = 1 := by
    rw [← hsum]; symm
    exact finsum_mem_eq_sum_of_subset _ (fun w hw ↦ (hfin.mem_toFinset (a := w)).mpr
      ⟨hw.1, apply_eq_zero_of_analyticOrderNatAt_ne_zero (f := diracTwo a b τ)
        (Function.mem_support.mp hw.2)⟩) (fun w hw ↦ ((hmemU w).mp (Finset.mem_coe.mp hw)).1)
  have hs₀U : s₀ ∈ U := (hmemU s₀).mpr ⟨hs₀_mem, hs₀_zero⟩
  have hU_eq : U = {s₀} := by
    ext w; simp only [Finset.mem_singleton]
    refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ hs₀U⟩; by_contra hne
    have hle := Finset.sum_le_sum_of_subset (f := analyticOrderNatAt (diracTwo a b τ))
      (show ({s₀, w} : Finset ℂ) ⊆ U from fun x hx ↦ (Finset.mem_insert.mp hx).elim
        (fun h ↦ h ▸ hs₀U) (fun h ↦ (Finset.mem_singleton.mp h) ▸ hw))
    rw [Finset.sum_pair (Ne.symm hne), hU_sum] at hle
    have := (analyticOrderNatAt_diracTwo_pos_iff hτ s₀).mpr hs₀_zero
    have := (analyticOrderNatAt_diracTwo_pos_iff hτ w).mpr ((hmemU w).mp hw).2; omega
  have huniq : ∀ w ∈ ball z r, diracTwo a b τ w = 0 → w = s₀ := fun w hwm hw0 ↦
    Finset.mem_singleton.mp (hU_eq ▸ (hmemU w).mpr ⟨hwm, hw0⟩)
  split_ifs with hre
  · rw [finsum_mem_eq_sum_of_subset _ (t := {s₀}) (fun w hw ↦ by
        simp [huniq w hw.1.1 (apply_eq_zero_of_analyticOrderNatAt_ne_zero (f := diracTwo a b τ)
          (Function.mem_support.mp hw.2))])
      (fun w hw ↦ by simp only [Finset.coe_singleton, mem_singleton_iff] at hw
                     subst hw; exact ⟨hs₀_mem, hre⟩), Finset.sum_singleton]
    rwa [hU_eq, Finset.sum_singleton] at hU_sum
  · exact TauCeti.finsum_mem_analyticOrderNatAt_eq_zero_of_forall_ne_zero
      fun w hw hw0 ↦ hre (huniq w hw.1 hw0 ▸ hw.2)

private lemma deriv_diracTwo_conj (a b τ : ℝ) (z : ℂ) :
    deriv (diracTwo a b τ) (starRingEnd ℂ z) = starRingEnd ℂ (deriv (diracTwo a b τ) z) := by
  rw [diracTwo_eq, (hasDerivAt_charDelta_dirac 2 a b τ (starRingEnd ℂ z)).deriv,
    (hasDerivAt_charDelta_dirac 2 a b τ z).deriv]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, map_add, map_mul, map_ofNat,
    Complex.conj_ofReal, ← Complex.exp_conj, map_neg]

private lemma finsum_conj_pair_eventually {a b τ_c ω_c r : ℝ} {s : ℝ → ℂ} (hr : 0 < r)
    (h0 : diracTwo a b τ_c (Complex.I * (ω_c : ℂ)) = 0)
    (hd : deriv (diracTwo a b τ_c) (Complex.I * (ω_c : ℂ)) ≠ 0)
    (hs0 : s τ_c = Complex.I * (ω_c : ℂ))
    (hs_ev : ∀ᶠ τ in 𝓝 τ_c, diracTwo a b τ (s τ) = 0) (hs_cont : ContinuousAt s τ_c)
    (hRp : ∀ᶠ τ in 𝓝 τ_c, (∑ᶠ w ∈ ball (Complex.I * (ω_c : ℂ)) r,
      analyticOrderNatAt (diracTwo a b τ) w) =
      analyticOrderNatAt (diracTwo a b τ_c) (Complex.I * (ω_c : ℂ)))
    (hRn : ∀ᶠ τ in 𝓝 τ_c, (∑ᶠ w ∈ ball (-(Complex.I * (ω_c : ℂ))) r,
      analyticOrderNatAt (diracTwo a b τ) w) =
      analyticOrderNatAt (diracTwo a b τ_c) (-(Complex.I * (ω_c : ℂ)))) :
    ∀ᶠ τ in 𝓝 τ_c, 0 ≤ τ →
      (∑ᶠ w ∈ ball (Complex.I * (ω_c : ℂ)) r ∩ {u : ℂ | 0 < u.re},
        analyticOrderNatAt (diracTwo a b τ) w) +
      (∑ᶠ w ∈ ball (-(Complex.I * (ω_c : ℂ))) r ∩ {u : ℂ | 0 < u.re},
        analyticOrderNatAt (diracTwo a b τ) w) = if 0 < (s τ).re then 2 else 0 := by
  have hstar : starRingEnd ℂ (Complex.I * (ω_c : ℂ)) = -(Complex.I * (ω_c : ℂ)) := by
    simp [mul_comm]
  have hord_p := analyticOrderNatAt_diracTwo_eq_one h0 hd
  have h0n : diracTwo a b τ_c (-(Complex.I * (ω_c : ℂ))) = 0 := by
    rw [← hstar, diracTwo_conj, h0, map_zero]
  have hdn : deriv (diracTwo a b τ_c) (-(Complex.I * (ω_c : ℂ))) ≠ 0 := by
    rw [← hstar, deriv_diracTwo_conj]; exact (map_ne_zero (starRingEnd ℂ)).mpr hd
  have hord_n := analyticOrderNatAt_diracTwo_eq_one h0n hdn
  filter_upwards [hs_ev, hs_cont.eventually (by rw [hs0]; exact Metric.ball_mem_nhds _ hr),
    hRp, hRn] with τ hτ0 hτb h1p h1n hτ_nonneg
  rw [hord_p] at h1p; rw [hord_n] at h1n
  have hconj : starRingEnd ℂ (s τ) ∈ ball (-(Complex.I * (ω_c : ℂ))) r := by
    rw [← hstar, mem_ball, Complex.dist_eq, ← map_sub, RCLike.norm_conj, ← Complex.dist_eq]
    exact mem_ball.mp hτb
  rw [finsum_ball_inter_rhp_of_sum_eq_one hτ_nonneg h1p hτb hτ0,
    finsum_ball_inter_rhp_of_sum_eq_one hτ_nonneg h1n hconj
      (by rw [diracTwo_conj, hτ0, map_zero]), Complex.conj_re]; split_ifs <;> rfl

private lemma re_pos_iff_eventually_of_pos {s : ℝ → ℂ} {v : ℂ} {τ_c : ℝ}
    (hs0 : (s τ_c).re = 0) (hs_deriv : HasDerivAt s v τ_c) (hv : 0 < v.re) :
    ∀ᶠ τ in 𝓝 τ_c, 0 < (s τ).re ↔ τ_c < τ := by
  have hre : HasDerivAt (fun τ ↦ (s τ).re) v.re τ_c :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ_c hs_deriv
  filter_upwards [eventually_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hre).eventually (Ioi_mem_nhds hv))] with τ hτ
  rcases lt_trichotomy τ τ_c with hlt | rfl | hgt
  · have h := hτ hlt.ne; rw [slope_def_field, hs0, sub_zero] at h
    have hn := mul_neg_of_pos_of_neg h (sub_neg.mpr hlt)
    rw [div_mul_cancel₀ _ (sub_neg.mpr hlt).ne] at hn
    exact iff_of_false (not_lt.mpr hn.le) (not_lt.mpr hlt.le)
  · exact iff_of_false (by rw [hs0]; exact lt_irrefl _) (lt_irrefl _)
  · have h := hτ hgt.ne'; rw [slope_def_field, hs0, sub_zero,
      div_pos_iff_of_pos_right (sub_pos.mpr hgt)] at h; exact iff_of_true h hgt

private lemma re_pos_iff_eventually_of_neg {s : ℝ → ℂ} {v : ℂ} {τ_c : ℝ}
    (hs0 : (s τ_c).re = 0) (hs_deriv : HasDerivAt s v τ_c) (hv : v.re < 0) :
    ∀ᶠ τ in 𝓝 τ_c, 0 < (s τ).re ↔ τ < τ_c := by
  have hre : HasDerivAt (fun τ ↦ (s τ).re) v.re τ_c :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ_c hs_deriv
  filter_upwards [eventually_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hre).eventually (Iio_mem_nhds hv))] with τ hτ
  rcases lt_trichotomy τ τ_c with hlt | rfl | hgt
  · have h := hτ hlt.ne; rw [slope_def_field, hs0, sub_zero] at h
    have hp := mul_pos_of_neg_of_neg h (sub_neg.mpr hlt)
    rw [div_mul_cancel₀ _ (sub_neg.mpr hlt).ne] at hp; exact iff_of_true hp hlt
  · exact iff_of_false (by rw [hs0]; exact lt_irrefl _) (lt_irrefl _)
  · have h := hτ hgt.ne'; rw [slope_def_field, hs0, sub_zero] at h
    have hn := mul_neg_of_neg_of_pos h (sub_pos.mpr hgt)
    rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hn
    exact iff_of_false (not_lt.mpr hn.le) (not_lt.mpr hgt.le)

private lemma mem_pair_im_iff {ω : ℝ} {z : ℂ} :
    z ∈ ({Complex.I * (ω : ℂ), -(Complex.I * (ω : ℂ))} : Finset ℂ) ↔
      z.re = 0 ∧ (z.im = ω ∨ z.im = -ω) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ h.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h]),
    fun ⟨hre, him⟩ ↦ him.elim
      (fun h ↦ Or.inl (Complex.ext (by simp [hre]) (by simp [h])))
      (fun h ↦ Or.inr (Complex.ext (by simp [hre]) (by simp [h])))⟩

private lemma diracTwoRhpMult_eventually_single_pair {a b τ_c ω_c : ℝ} {s : ℝ → ℂ} {v : ℂ}
    (hτ_c : 0 ≤ τ_c) (hω_c : 0 < ω_c)
    (himag : ∀ ω : ℝ, diracTwo a b τ_c (Complex.I * (ω : ℂ)) = 0 ↔ ω = ω_c ∨ ω = -ω_c)
    (hderiv : deriv (diracTwo a b τ_c) (Complex.I * (ω_c : ℂ)) ≠ 0)
    (hs0 : s τ_c = Complex.I * (ω_c : ℂ)) (hs_ev : ∀ᶠ τ in 𝓝 τ_c, diracTwo a b τ (s τ) = 0)
    (hs_deriv : HasDerivAt s v τ_c) :
    ∀ᶠ τ in 𝓝 τ_c, 0 ≤ τ →
      diracTwoRhpMult a b τ = diracTwoRhpMult a b τ_c + if 0 < (s τ).re then 2 else 0 := by
  obtain ⟨S_im, hS_im, r, hr, δ, hδ, hrouche, hsplit⟩ := diracTwoRhpMult_local_split a b hτ_c
  have hne_pm : Complex.I * (ω_c : ℂ) ≠ -(Complex.I * (ω_c : ℂ)) := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hS_eq : S_im = {Complex.I * (ω_c : ℂ), -(Complex.I * (ω_c : ℂ))} := by
    ext z; rw [hS_im, mem_pair_im_iff]
    exact and_congr_right fun hre ↦ by
      rw [show z = Complex.I * (z.im : ℂ) by apply Complex.ext <;> simp [hre], himag]; simp
  have hpair := finsum_conj_pair_eventually hr ((himag ω_c).mpr (Or.inl rfl)) hderiv hs0 hs_ev
    hs_deriv.continuousAt
    (Filter.mem_of_superset (Metric.ball_mem_nhds τ_c hδ) fun τ hτ ↦
      hrouche _ (by simp [hS_eq]) τ (by simpa [Real.dist_eq] using hτ))
    (Filter.mem_of_superset (Metric.ball_mem_nhds τ_c hδ) fun τ hτ ↦
      hrouche _ (by simp [hS_eq]) τ (by simpa [Real.dist_eq] using hτ))
  filter_upwards [hpair, Metric.ball_mem_nhds τ_c hδ] with τ hτp hτb hτ_nonneg
  rw [hsplit τ hτ_nonneg (by simpa [Real.dist_eq] using hτb), hS_eq, Finset.sum_pair hne_pm,
    hτp hτ_nonneg]

/-- Exact `+2` multiplicity jump across a simple conjugate crossing `τ_c > 0` with positive
transversality `Re s'(τ_c) > 0`. -/
theorem diracTwoRhpMult_jump_of_pos_transverse {a b τ_c ω_c : ℝ} {s : ℝ → ℂ} {v : ℂ}
    (hτ_c : 0 < τ_c) (hω_c : 0 < ω_c)
    (himag : ∀ ω : ℝ,
      charDelta 2 a b (laplaceStieltjes diracRefMeasure) (Complex.I * (ω : ℂ)) τ_c = 0 ↔
        ω = ω_c ∨ ω = -ω_c)
    (hderiv : deriv (fun w ↦ charDelta 2 a b (laplaceStieltjes diracRefMeasure) w τ_c)
      (Complex.I * (ω_c : ℂ)) ≠ 0)
    (hs0 : s τ_c = Complex.I * (ω_c : ℂ))
    (hs_ev : ∀ᶠ τ in 𝓝 τ_c, charDelta 2 a b (laplaceStieltjes diracRefMeasure) (s τ) τ = 0)
    (hs_deriv : HasDerivAt s v τ_c) (hv : 0 < v.re) :
    ∃ δ > 0,
      (∀ τ ∈ Ioo (τ_c - δ) τ_c, 0 < τ ∧ diracTwoRhpMult a b τ = diracTwoRhpMult a b τ_c) ∧
      (∀ τ ∈ Ioo τ_c (τ_c + δ),
        0 < τ ∧ diracTwoRhpMult a b τ = diracTwoRhpMult a b τ_c + 2) := by
  have hev := ((diracTwoRhpMult_eventually_single_pair hτ_c.le hω_c himag hderiv hs0 hs_ev
      hs_deriv).and (re_pos_iff_eventually_of_pos (by rw [hs0]; simp) hs_deriv hv)).and
    (Ioi_mem_nhds hτ_c)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · obtain ⟨⟨heq, hre⟩, hp⟩ := h (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hτ.2)]; linarith [hτ.1])
    exact ⟨hp, by simp only [heq hp.le, hre, not_lt.mpr hτ.2.le, ↓reduceIte, add_zero]⟩
  · obtain ⟨⟨heq, hre⟩, hp⟩ := h (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ.1)]; linarith [hτ.2])
    exact ⟨hp, by simp only [heq hp.le, hre, hτ.1, ↓reduceIte]⟩

/-- Exact `-2` multiplicity jump across a simple conjugate crossing `τ_c > 0` with negative
transversality `Re s'(τ_c) < 0`. -/
theorem diracTwoRhpMult_jump_of_neg_transverse {a b τ_c ω_c : ℝ} {s : ℝ → ℂ} {v : ℂ}
    (hτ_c : 0 < τ_c) (hω_c : 0 < ω_c)
    (himag : ∀ ω : ℝ,
      charDelta 2 a b (laplaceStieltjes diracRefMeasure) (Complex.I * (ω : ℂ)) τ_c = 0 ↔
        ω = ω_c ∨ ω = -ω_c)
    (hderiv : deriv (fun w ↦ charDelta 2 a b (laplaceStieltjes diracRefMeasure) w τ_c)
      (Complex.I * (ω_c : ℂ)) ≠ 0)
    (hs0 : s τ_c = Complex.I * (ω_c : ℂ))
    (hs_ev : ∀ᶠ τ in 𝓝 τ_c, charDelta 2 a b (laplaceStieltjes diracRefMeasure) (s τ) τ = 0)
    (hs_deriv : HasDerivAt s v τ_c) (hv : v.re < 0) :
    ∃ δ > 0,
      (∀ τ ∈ Ioo (τ_c - δ) τ_c,
        0 < τ ∧ diracTwoRhpMult a b τ = diracTwoRhpMult a b τ_c + 2) ∧
      (∀ τ ∈ Ioo τ_c (τ_c + δ), 0 < τ ∧ diracTwoRhpMult a b τ = diracTwoRhpMult a b τ_c) := by
  have hev := ((diracTwoRhpMult_eventually_single_pair hτ_c.le hω_c himag hderiv hs0 hs_ev
      hs_deriv).and (re_pos_iff_eventually_of_neg (by rw [hs0]; simp) hs_deriv hv)).and
    (Ioi_mem_nhds hτ_c)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · obtain ⟨⟨heq, hre⟩, hp⟩ := h (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hτ.2)]; linarith [hτ.1])
    exact ⟨hp, by simp only [heq hp.le, hre, hτ.2, ↓reduceIte]⟩
  · obtain ⟨⟨heq, hre⟩, hp⟩ := h (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ.1)]; linarith [hτ.2])
    exact ⟨hp, by simp only [heq hp.le, hre, not_lt.mpr hτ.1.le, ↓reduceIte, add_zero]⟩

/-! ### Exact initialization at `τ = 0⁺` -/

private lemma exists_branch_charDelta_two_dirac_zero {a b : ℝ} (hab : b < a) :
    ∃ s : ℝ → ℂ, s 0 = Complex.I * (Real.sqrt (a - b) : ℂ) ∧
      (∀ᶠ τ in 𝓝 (0 : ℝ), diracTwo a b τ (s τ) = 0) ∧
      HasDerivAt s (((-b / 2 : ℝ) : ℂ)) 0 := by
  set τ₀ : ℝ := 0; set z₀ : ℂ := Complex.I * (Real.sqrt (a - b) : ℂ)
  have hz₀_ne : z₀ ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hab)).ne')
  have hdz : 2 * z₀ ≠ 0 := mul_ne_zero two_ne_zero hz₀_ne
  let G : ℂ × ℂ → ℂ := fun q ↦ q.2 ^ 2 + (a : ℂ) - (b : ℂ) * Complex.exp (-q.1 * q.2)
  have hG_diff : ∀ q : ℂ × ℂ, DifferentiableAt ℂ G q := fun _ ↦
    ((differentiableAt_snd.pow 2).add (differentiableAt_const _)).sub
      ((differentiableAt_const _).mul (differentiableAt_fst.neg.mul differentiableAt_snd).cexp)
  have hG_zero : G ((τ₀ : ℂ), z₀) = 0 := by
    simpa [G, τ₀, charDelta_apply, neg_mul] using
      (charDelta_two_dirac_zero_eq_zero_iff hab z₀).mpr (Or.inl rfl)
  have hG_z : HasDerivAt (fun z : ℂ ↦ G ((τ₀ : ℂ), z)) (2 * z₀) z₀ := by
    convert hasDerivAt_charDelta_dirac 2 a b τ₀ z₀ using 1
    · ext z; simp [G, charDelta_apply]
    · simp [τ₀]
  have hG_w : HasDerivAt (fun w : ℂ ↦ G (w, z₀)) ((b : ℂ) * z₀) (τ₀ : ℂ) := by
    convert (hasDerivAt_const (τ₀ : ℂ) (z₀ ^ 2 + (a : ℂ))).sub
      ((by simpa using (hasDerivAt_id (τ₀ : ℂ)).neg.mul_const z₀ :
        HasDerivAt (fun w : ℂ ↦ -w * z₀) (-z₀) (τ₀ : ℂ)).cexp.const_mul (b : ℂ)) using 1
    simp [τ₀]
  let equivDz : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (2 * z₀))
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (2 * z₀)⁻¹)
    (fun x ↦ by
      change x * (2 * z₀) * (2 * z₀)⁻¹ = x; rw [mul_assoc, mul_inv_cancel₀ hdz, mul_one])
    (fun x ↦ by
      change x * (2 * z₀)⁻¹ * (2 * z₀) = x; rw [mul_assoc, inv_mul_cancel₀ hdz, mul_one])
  have hfd_inr : (equivDz : ℂ →L[ℂ] ℂ) =
      fderiv ℂ G ((τ₀ : ℂ), z₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ :=
    (((hG_diff ((τ₀ : ℂ), z₀)).hasFDerivAt.comp z₀
      (hasFDerivAt_prodMk_right (τ₀ : ℂ) z₀)).unique hG_z.hasFDerivAt).symm
  obtain ⟨ψ, hψ_ana, hψ0, hψ_eq, _⟩ :=
    TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt
      (Eventually.of_forall hG_diff) ⟨equivDz, hfd_inr⟩
  rw [hG_zero] at hψ_ana hψ0 hψ_eq
  let s : ℝ → ℂ := fun τ ↦ ψ ((τ : ℂ), 0)
  have hs0 : s τ₀ = z₀ := hψ0
  have hs_evG : ∀ᶠ τ : ℝ in 𝓝 τ₀, G ((τ : ℂ), s τ) = 0 :=
    ((Complex.continuous_ofReal.prodMk continuous_const).continuousAt.eventually hψ_eq).mono
      fun _ h ↦ h
  have hs_diff : DifferentiableAt ℝ s τ₀ :=
    ((hψ_ana.self_of_nhds).differentiableAt.restrictScalars ℝ).comp τ₀
      (Complex.ofRealCLM.differentiableAt.prodMk (differentiableAt_const (0 : ℂ)))
  have hpair : HasDerivAt (fun τ : ℝ ↦ ((τ : ℂ), s τ)) ((1 : ℂ), deriv s τ₀) τ₀ :=
    Complex.ofRealCLM.hasDerivAt.prodMk hs_diff.hasDerivAt
  have hzero_d : HasDerivAt (fun τ : ℝ ↦ G ((τ : ℂ), s τ)) 0 τ₀ :=
    (hasDerivAt_const τ₀ (0 : ℂ)).congr_of_eventuallyEq hs_evG
  have hsum0 : fderiv ℂ G ((τ₀ : ℂ), z₀) ((1 : ℂ), deriv s τ₀) = 0 :=
    ((show HasFDerivAt G ((fderiv ℂ G ((τ₀ : ℂ), z₀)).restrictScalars ℝ) ((τ₀ : ℂ), s τ₀) from
        hs0.symm ▸ (hG_diff ((τ₀ : ℂ), z₀)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt τ₀
      hpair).unique hzero_d
  have hinl : fderiv ℂ G ((τ₀ : ℂ), z₀) ((1 : ℂ), 0) = (b : ℂ) * z₀ :=
    (show HasDerivAt (fun w : ℂ ↦ G (w, z₀))
        ((fderiv ℂ G ((τ₀ : ℂ), z₀) ∘L ContinuousLinearMap.inl ℂ ℂ ℂ) 1) (τ₀ : ℂ) from
      ((hG_diff ((τ₀ : ℂ), z₀)).hasFDerivAt.comp (τ₀ : ℂ)
        (hasFDerivAt_prodMk_left (τ₀ : ℂ) z₀)).hasDerivAt).unique hG_w
  have hinr : fderiv ℂ G ((τ₀ : ℂ), z₀) (0, deriv s τ₀) = deriv s τ₀ * (2 * z₀) :=
    congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T (deriv s τ₀)) hfd_inr.symm
  rw [show ((1 : ℂ), deriv s τ₀) = ((1 : ℂ), 0) + (0, deriv s τ₀) by ext <;> simp, map_add,
    hinl, hinr] at hsum0
  have heq : deriv s τ₀ = (((-b / 2 : ℝ) : ℂ)) := by
    have h1 : deriv s τ₀ = -(((b : ℂ) * z₀) / (2 * z₀)) := by
      rw [← neg_div, eq_div_iff hdz]; linear_combination hsum0
    rw [h1]; push_cast; field_simp [hz₀_ne]
  exact ⟨s, hs0, hs_evG.mono fun τ hτ ↦ by
    rw [diracTwo, charDelta_laplaceStieltjes_diracRef, charDelta_apply]
    simpa [G, neg_mul] using hτ, heq ▸ hs_diff.hasDerivAt⟩

private lemma diracTwoRhpMult_zero_eventually {a b : ℝ} (hab : b < a) :
    ∃ s : ℝ → ℂ, s 0 = Complex.I * (Real.sqrt (a - b) : ℂ) ∧
      HasDerivAt s (((-b / 2 : ℝ) : ℂ)) 0 ∧
      ∀ᶠ τ in 𝓝 (0 : ℝ), 0 ≤ τ → diracTwoRhpMult a b τ = if 0 < (s τ).re then 2 else 0 := by
  obtain ⟨s, hs0, hs_ev, hs_deriv⟩ := exists_branch_charDelta_two_dirac_zero hab
  set ω₀ : ℝ := Real.sqrt (a - b); have hω₀ : 0 < ω₀ := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have himag : ∀ ω : ℝ, diracTwo a b 0 (Complex.I * (ω : ℂ)) = 0 ↔ ω = ω₀ ∨ ω = -ω₀ := fun ω ↦ by
    rw [diracTwo, charDelta_laplaceStieltjes_diracRef, charDelta_two_dirac_zero_eq_zero_iff hab]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (by simpa using congrArg Complex.im h1))
      (fun h1 ↦ Or.inr (by simpa using congrArg Complex.im h1)),
      fun h ↦ h.elim (fun h1 ↦ Or.inl (by rw [h1])) (fun h1 ↦ Or.inr (by rw [h1]; simp [ω₀]))⟩
  have hderiv : deriv (diracTwo a b 0) (Complex.I * (ω₀ : ℂ)) ≠ 0 := by
    rw [diracTwo_eq, (hasDerivAt_charDelta_dirac 2 a b 0 (Complex.I * (ω₀ : ℂ))).deriv]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Complex.ofReal_zero, mul_zero, zero_mul,
      add_zero]
    exact mul_ne_zero two_ne_zero
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω₀.ne'))
  have h0_mult : diracTwoRhpMult a b 0 = 0 := by
    rw [diracTwoRhpMult_apply]
    refine TauCeti.finsum_mem_analyticOrderNatAt_eq_zero_of_forall_ne_zero fun z hz h0 ↦ ?_
    rw [charDelta_laplaceStieltjes_diracRef, charDelta_two_dirac_zero_eq_zero_iff hab] at h0
    rcases h0 with rfl | rfl <;> simp at hz
  exact ⟨s, hs0, hs_deriv,
    (diracTwoRhpMult_eventually_single_pair le_rfl hω₀ himag hderiv hs0 hs_ev hs_deriv).mono
      fun τ hτ hτ0 ↦ by rw [hτ hτ0, h0_mult, zero_add]⟩

/-- Small-delay initialization for `0 < b < a`: `diracTwoRhpMult a b τ = 0` for all sufficiently
small `τ > 0`. -/
theorem diracTwoRhpMult_zero_right_of_b_pos {a b : ℝ} (hab : b < a) (hb : 0 < b) :
    ∃ δ > 0, ∀ τ ∈ Ioo 0 δ, diracTwoRhpMult a b τ = 0 := by
  obtain ⟨s, hs0, hs_deriv, hev⟩ := diracTwoRhpMult_zero_eventually hab
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp
    (hev.and (re_pos_iff_eventually_of_neg (by rw [hs0]; simp) hs_deriv (by simp; linarith)))
  exact ⟨δ, hδ, fun τ hτ ↦ by
    obtain ⟨heq, hre⟩ := h (by rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]; exact hτ.2)
    simp only [heq hτ.1.le, hre, not_lt.mpr hτ.1.le, ↓reduceIte]⟩

/-- Small-delay initialization for `b < 0` and `b < a`: `diracTwoRhpMult a b τ = 2` for all
sufficiently small `τ > 0`. -/
theorem diracTwoRhpMult_zero_right_of_b_neg {a b : ℝ} (hab : b < a) (hb : b < 0) :
    ∃ δ > 0, ∀ τ ∈ Ioo 0 δ, diracTwoRhpMult a b τ = 2 := by
  obtain ⟨s, hs0, hs_deriv, hev⟩ := diracTwoRhpMult_zero_eventually hab
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp
    (hev.and (re_pos_iff_eventually_of_pos (by rw [hs0]; simp) hs_deriv (by simp; linarith)))
  exact ⟨δ, hδ, fun τ hτ ↦ by
    obtain ⟨heq, hre⟩ := h (by rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]; exact hτ.2)
    simp only [heq hτ.1.le, hre, hτ.1, ↓reduceIte]⟩

/-! ### Global exact multiplicity count across critical delays -/

/-- Characterization of all purely imaginary roots `s = i ω` (`ω ∈ ℝ`) of the `p = 2` Dirac
characteristic equation when `b < a`, `b ≠ 0`, and `τ > 0`. -/
theorem diracTwo_imag_eq_zero_iff_any {a b ω τ : ℝ} (hab : b < a) (hb : b ≠ 0)
    (hτ : 0 < τ) :
    charDelta 2 a b (laplaceStieltjes diracRefMeasure) (Complex.I * (ω : ℂ)) τ = 0 ↔
      ∃ n : ℕ, 1 ≤ n ∧ 0 < a - (-1 : ℝ) ^ n * b ∧
        (ω = diracCritFreq2 a b n ∨ ω = -diracCritFreq2 a b n) ∧ τ = diracCritDelay2 a b n := by
  rw [charDelta_laplaceStieltjes_diracRef]
  rcases lt_trichotomy ω 0 with hneg | rfl | hpos
  · have hst : starRingEnd ℂ (Complex.I * (ω : ℂ)) = Complex.I * ((-ω : ℝ) : ℂ) := by
      simp [mul_comm]
    rw [← map_eq_zero (f := starRingEnd ℂ), ← charDelta_dirac_conj, hst,
      charDelta_two_dirac_imag_eq_zero_iff hb (neg_pos.mpr hneg) hτ]
    refine exists_congr fun n ↦ and_congr_right fun _ ↦ and_congr_right fun hp ↦ ?_
    have hf : 0 < diracCritFreq2 a b n := by
      rw [diracCritFreq2_apply]; exact Real.sqrt_pos.mpr hp
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Or.inr (by linarith), h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1.elim (fun _ ↦ by linarith) (fun _ ↦ by linarith), h2⟩⟩
  · refine ⟨fun h0 ↦ ?_, fun ⟨n, _, hp, h1, _⟩ ↦ ?_⟩
    · rw [Complex.ofReal_zero, mul_zero, ← charDelta_laplaceStieltjes_diracRef,
        charDelta_zero_eq_zero_iff (isAdmissibleDelayKernel_dirac zero_lt_one) (by omega)] at h0
      linarith
    · have hf : 0 < diracCritFreq2 a b n := by
        rw [diracCritFreq2_apply]; exact Real.sqrt_pos.mpr hp
      rcases h1 with h | h <;> linarith
  · rw [charDelta_two_dirac_imag_eq_zero_iff hb hpos hτ]
    refine exists_congr fun n ↦ and_congr_right fun _ ↦ and_congr_right fun hp ↦ ?_
    have hf : 0 < diracCritFreq2 a b n := by
      rw [diracCritFreq2_apply]; exact Real.sqrt_pos.mpr hp
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.elim id (fun _ ↦ by linarith), h2⟩⟩

private lemma neg_one_pow_odd (k : ℕ) : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
  rw [pow_succ, pow_mul]; norm_num

private lemma neg_one_pow_even (k : ℕ) : (-1 : ℝ) ^ (2 * k + 2) = 1 := by
  rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]; norm_num

private lemma diracCritDelay2_odd_apply (a b : ℝ) (k : ℕ) :
    diracCritDelay2 a b (2 * k + 1) = ((2 * k + 1 : ℕ) : ℝ) * Real.pi / Real.sqrt (a + b) := by
  rw [diracCritDelay2_apply, neg_one_pow_odd]; norm_num [sub_neg_eq_add]

private lemma diracCritDelay2_even_apply (a b : ℝ) (k : ℕ) :
    diracCritDelay2 a b (2 * k + 2) = ((2 * k + 2 : ℕ) : ℝ) * Real.pi / Real.sqrt (a - b) := by
  rw [diracCritDelay2_apply, neg_one_pow_even]; norm_num

private lemma diracCritFreq2_odd_apply (a b : ℝ) (k : ℕ) :
    diracCritFreq2 a b (2 * k + 1) = Real.sqrt (a + b) := by
  rw [diracCritFreq2_apply, neg_one_pow_odd]; norm_num [sub_neg_eq_add]

private lemma diracCritFreq2_even_apply (a b : ℝ) (k : ℕ) :
    diracCritFreq2 a b (2 * k + 2) = Real.sqrt (a - b) := by
  rw [diracCritFreq2_apply, neg_one_pow_even]; norm_num

private lemma seqDelay_strictMono {c : ℝ} (hc : 0 < c) (shift : ℕ) :
    StrictMono (fun k : ℕ ↦ ((2 * k + shift : ℕ) : ℝ) * Real.pi / Real.sqrt c) :=
  fun _ _ hij ↦ by
    dsimp only; rw [div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr hc)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : 2 * _ + shift < 2 * _ + shift))
      Real.pi_pos

/-- Finite index set of critical-delay terms `(2 k + shift) π / √c` lying strictly below
(`strict = true`) or at most (`strict = false`) `τ`, empty when `c ≤ 0`. -/
noncomputable def diracTwoSeqFinset (c : ℝ) (shift : ℕ) (strict : Bool) (τ : ℝ) : Finset ℕ :=
  if 0 < c then
    (Finset.range (Nat.ceil (τ * Real.sqrt c / Real.pi) + 1)).filter
      (fun k ↦ if strict then ((2 * k + shift : ℕ) : ℝ) * Real.pi / Real.sqrt c < τ
        else ((2 * k + shift : ℕ) : ℝ) * Real.pi / Real.sqrt c ≤ τ)
  else ∅

lemma diracTwoSeqFinset_def (c : ℝ) (shift : ℕ) (strict : Bool) :
    diracTwoSeqFinset c shift strict = fun τ : ℝ ↦
      if 0 < c then
        (Finset.range (Nat.ceil (τ * Real.sqrt c / Real.pi) + 1)).filter
          (fun k ↦ if strict then ((2 * k + shift : ℕ) : ℝ) * Real.pi / Real.sqrt c < τ
            else ((2 * k + shift : ℕ) : ℝ) * Real.pi / Real.sqrt c ≤ τ)
      else ∅ := by
  rfl

/-- Membership criterion for `diracTwoSeqFinset`. -/
theorem mem_diracTwoSeqFinset_iff {c τ : ℝ} {shift : ℕ} {strict : Bool} (k : ℕ) :
    k ∈ diracTwoSeqFinset c shift strict τ ↔
      0 < c ∧ if strict then ((2 * k + shift : ℕ) : ℝ) * Real.pi / Real.sqrt c < τ
        else ((2 * k + shift : ℕ) : ℝ) * Real.pi / Real.sqrt c ≤ τ := by
  by_cases hc : 0 < c
  · simp only [diracTwoSeqFinset, hc, ↓reduceIte, Finset.mem_filter, Finset.mem_range, true_and,
      and_iff_right_iff_imp]
    intro h
    have hle : ((2 * k + shift : ℕ) : ℝ) * Real.pi / Real.sqrt c ≤ τ := by
      cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
      · exact h
      · exact h.le
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hc)] at hle
    have hk : (k : ℝ) ≤ τ * Real.sqrt c / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]; push_cast at hle; nlinarith [Real.pi_pos]
    exact_mod_cast (show (k : ℝ) < ((Nat.ceil (τ * Real.sqrt c / Real.pi) + 1 : ℕ) : ℝ) by
      push_cast; linarith [Nat.le_ceil (τ * Real.sqrt c / Real.pi)])
  · simp [diracTwoSeqFinset, hc]

/-- Cardinality threshold characterization for `diracTwoSeqFinset`. -/
theorem diracTwoSeqFinset_card_lt_iff {c τ : ℝ} {shift : ℕ} {strict : Bool} (hc : 0 < c) (k : ℕ) :
    k < (diracTwoSeqFinset c shift strict τ).card ↔
      if strict then ((2 * k + shift : ℕ) : ℝ) * Real.pi / Real.sqrt c < τ
      else ((2 * k + shift : ℕ) : ℝ) * Real.pi / Real.sqrt c ≤ τ := by
  have heq : diracTwoSeqFinset c shift strict τ =
      Finset.range (diracTwoSeqFinset c shift strict τ).card := by
    by_contra hne
    obtain ⟨j, hjr, hjnot⟩ := Finset.not_subset.mp fun h ↦
      hne (Finset.eq_of_subset_of_card_le h (by rw [Finset.card_range])).symm
    have hle := Finset.card_le_card (show diracTwoSeqFinset c shift strict τ ⊆ Finset.range j from
      fun m hm ↦ Finset.mem_range.mpr (by
        by_contra hge; push Not at hge
        have hmono := (seqDelay_strictMono hc shift).monotone hge
        have hm' := ((mem_diracTwoSeqFinset_iff m).mp hm).2
        refine hjnot ((mem_diracTwoSeqFinset_iff j).mpr ⟨hc, ?_⟩)
        cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm' ⊢
        · exact le_trans hmono hm'
        · exact lt_of_le_of_lt hmono hm'))
    rw [Finset.card_range] at hle; have := Finset.mem_range.mp hjr; omega
  rw [← Finset.mem_range, ← heq, mem_diracTwoSeqFinset_iff, and_iff_right hc]

private lemma finset_card_sub_of_eq_ne {A B : Finset ℕ} {k : ℕ} (h : ∀ j ≠ k, j ∈ A ↔ j ∈ B) :
    (A.card : ℤ) - (B.card : ℤ) = (if k ∈ A then 1 else 0) - (if k ∈ B then 1 else 0) := by
  have he : A.erase k = B.erase k := by
    ext j; simp only [Finset.mem_erase]; exact and_congr_right (h j)
  have hA := Finset.card_erase_add_one (s := A) (a := k)
  have hB := Finset.card_erase_add_one (s := B) (a := k)
  by_cases hkA : k ∈ A <;> by_cases hkB : k ∈ B
  · have := congrArg Finset.card he; have := hA hkA; have := hB hkB
    simp only [hkA, hkB, ↓reduceIte]; omega
  · have := congrArg Finset.card he; rw [Finset.erase_eq_of_notMem hkB] at this
    have := hA hkA; simp only [hkA, hkB, ↓reduceIte]; omega
  · have := congrArg Finset.card he; rw [Finset.erase_eq_of_notMem hkA] at this
    have := hB hkB; simp only [hkA, hkB, ↓reduceIte]; omega
  · rw [Finset.erase_eq_of_notMem hkA, Finset.erase_eq_of_notMem hkB] at he
    rw [he, sub_self, sub_self]

private lemma diracTwoSeqFinset_card_eventually (c : ℝ) (shift : ℕ) (strict : Bool) (τ_c : ℝ)
    [Decidable (0 < c ∧ ∃ k : ℕ, ((2 * k + shift : ℕ) : ℝ) * Real.pi / Real.sqrt c = τ_c)] :
    ∀ᶠ τ in 𝓝 τ_c,
      ((diracTwoSeqFinset c shift strict τ).card : ℤ) -
          ((diracTwoSeqFinset c shift strict τ_c).card : ℤ) =
        if 0 < c ∧ ∃ k : ℕ, ((2 * k + shift : ℕ) : ℝ) * Real.pi / Real.sqrt c = τ_c then
          (if strict then (if τ_c < τ then 1 else 0) else (if τ < τ_c then -1 else 0))
        else 0 := by
  classical
  by_cases hc : 0 < c
  · let d : ℕ → ℝ := fun j ↦ ((2 * j + shift : ℕ) : ℝ) * Real.pi / Real.sqrt c
    obtain ⟨δ₁, hδ₁, hgap⟩ := exists_pos_lt_forall
      ((diracTwoSeqFinset c shift false (τ_c + 1)).filter (fun j ↦ d j ≠ τ_c))
      (fun j ↦ |d j - τ_c|) (fun j hj ↦ abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hj).2))
    filter_upwards [Metric.ball_mem_nhds τ_c (lt_min zero_lt_one hδ₁)] with τ hτ
    have hτ_abs : |τ - τ_c| < min 1 δ₁ := by simpa [Real.dist_eq] using hτ
    have hτ1 : |τ - τ_c| < 1 := lt_of_lt_of_le hτ_abs (min_le_left _ _)
    have hτδ : |τ - τ_c| < δ₁ := lt_of_lt_of_le hτ_abs (min_le_right _ _)
    have hne_iff : ∀ j : ℕ, d j ≠ τ_c →
        (j ∈ diracTwoSeqFinset c shift strict τ ↔ j ∈ diracTwoSeqFinset c shift strict τ_c) := by
      intro j hne; simp only [mem_diracTwoSeqFinset_iff, hc, true_and]
      by_cases hle : d j ≤ τ_c + 1
      · have hg := hgap j (Finset.mem_filter.mpr ⟨(mem_diracTwoSeqFinset_iff j).mpr
          ⟨hc, by simp only [Bool.false_eq_true, ↓reduceIte]; exact hle⟩, hne⟩)
        have hlt1 := abs_lt.mp hτδ
        cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          rcases lt_or_gt_of_ne hne with hdj | hdj <;>
          [rw [abs_of_neg (sub_neg.mpr hdj)] at hg; rw [abs_of_pos (sub_pos.mpr hdj)] at hg;
           rw [abs_of_neg (sub_neg.mpr hdj)] at hg; rw [abs_of_pos (sub_pos.mpr hdj)] at hg] <;>
          exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
      · push Not at hle; have h1 := (abs_lt.mp hτ1).2
        cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
    by_cases hhit : 0 < c ∧ ∃ k : ℕ, ((2 * k + shift : ℕ) : ℝ) * Real.pi / Real.sqrt c = τ_c
    · obtain ⟨_, k, hk⟩ := hhit
      rw [finset_card_sub_of_eq_ne (k := k) fun j hj ↦
        hne_iff j fun he ↦ hj ((seqDelay_strictMono hc shift).injective (he.trans hk.symm))]
      simp only [show 0 < c ∧ ∃ k : ℕ, ((2 * k + shift : ℕ) : ℝ) * Real.pi / Real.sqrt c = τ_c from
        ⟨hc, k, hk⟩, ↓reduceIte, mem_diracTwoSeqFinset_iff, true_and, hk]
      cases strict
      · simp only [Bool.false_eq_true, ↓reduceIte, le_rfl]; split_ifs <;> linarith
      · simp only [↓reduceIte, lt_irrefl]; split_ifs <;> linarith
    · simp only [hhit, ↓reduceIte]
      rw [show diracTwoSeqFinset c shift strict τ = diracTwoSeqFinset c shift strict τ_c by
        ext j; exact hne_iff j fun hj ↦ hhit ⟨hc, j, hj⟩, sub_self]
  · exact Eventually.of_forall fun τ ↦ by
      have h1 : diracTwoSeqFinset c shift strict τ = ∅ := by simp [diracTwoSeqFinset, hc]
      have h2 : diracTwoSeqFinset c shift strict τ_c = ∅ := by simp [diracTwoSeqFinset, hc]
      rw [h1, h2, Finset.card_empty, sub_self]; simp [hc]

private lemma diracTwo_opt_pair_eventually {a b τ_c r ω : ℝ} {S_im : Finset ℂ} {P : Prop}
    [Decidable P] (isOdd : Bool) (hab : b < a) (hb : b ≠ 0) (hτ_c : 0 < τ_c) (hr : 0 < r)
    (hrouche : ∀ z ∈ S_im, ∀ᶠ τ in 𝓝 τ_c,
      (∑ᶠ w ∈ ball z r, analyticOrderNatAt (diracTwo a b τ) w) =
        analyticOrderNatAt (diracTwo a b τ_c) z)
    (hsub : P → Complex.I * (ω : ℂ) ∈ S_im ∧ -(Complex.I * (ω : ℂ)) ∈ S_im)
    (hwit : P → ∃ n : ℕ, 1 ≤ n ∧ (-1 : ℝ) ^ n = (if isOdd then -1 else 1) ∧
      0 < a - (-1 : ℝ) ^ n * b ∧ diracCritDelay2 a b n = τ_c ∧ diracCritFreq2 a b n = ω) :
    let Q : Finset ℂ := if P then {Complex.I * (ω : ℂ), -(Complex.I * (ω : ℂ))} else ∅
    ∀ᶠ τ in 𝓝 τ_c, 0 ≤ τ →
      ((∑ z ∈ Q, ∑ᶠ w ∈ ball z r ∩ {u : ℂ | 0 < u.re},
          analyticOrderNatAt (diracTwo a b τ) w : ℕ) : ℤ) =
        if P then
          if isOdd then
            (if 0 < b then (if τ_c < τ then 2 else 0) else (if τ < τ_c then 2 else 0))
          else (if 0 < b then (if τ < τ_c then 2 else 0) else (if τ_c < τ then 2 else 0))
        else 0 := by
  intro Q
  by_cases hP : P
  · obtain ⟨n, hn, hpow, hpos, hτn, hωn⟩ := hwit hP
    obtain ⟨s, v, hs0, hs_ev, hs_d, hv_re, _⟩ :=
      exists_branch_charDelta_two_dirac_transverse hb hn hpos
    rw [hτn, hωn] at hs0; rw [hτn] at hs_ev hs_d
    have hω_pos : 0 < ω := by rw [← hωn, diracCritFreq2_apply]; exact Real.sqrt_pos.mpr hpos
    have hne : Complex.I * (ω : ℂ) ≠ -(Complex.I * (ω : ℂ)) := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have hsum_ev := finsum_conj_pair_eventually hr
      ((diracTwo_imag_eq_zero_iff_any hab hb hτ_c).mpr ⟨n, hn, hpos, Or.inl hωn.symm, hτn.symm⟩)
      (by rw [diracTwo_eq, ← hτn, ← hωn]; exact deriv_charDelta_two_dirac_crit_ne_zero hpos)
      hs0 (hs_ev.mono fun t ht ↦ by rwa [diracTwo, charDelta_laplaceStieltjes_diracRef])
      hs_d.continuousAt (hrouche _ (hsub hP).1) (hrouche _ (hsub hP).2)
    have hden : 0 < (b * diracCritDelay2 a b n) ^ 2 + 4 * diracCritFreq2 a b n ^ 2 := by
      have : 0 < diracCritFreq2 a b n := hωn.symm ▸ hω_pos; positivity
    have hnum : 0 < 2 * diracCritFreq2 a b n ^ 2 := by
      have : 0 < diracCritFreq2 a b n := hωn.symm ▸ hω_pos; positivity
    have hre_ev : ∀ᶠ τ in 𝓝 τ_c, 0 < (s τ).re ↔
        (if isOdd then (if 0 < b then τ_c < τ else τ < τ_c)
          else (if 0 < b then τ < τ_c else τ_c < τ)) := by
      rw [hpow] at hv_re
      cases isOdd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv_re ⊢ <;>
        rcases lt_or_gt_of_ne hb with hbn | hbp
      · simp only [not_lt.mpr hbn.le, ↓reduceIte]
        exact re_pos_iff_eventually_of_pos (by rw [hs0]; simp) hs_d
          (by rw [hv_re]; exact div_pos (by nlinarith) hden)
      · simp only [hbp, ↓reduceIte]
        exact re_pos_iff_eventually_of_neg (by rw [hs0]; simp) hs_d
          (by rw [hv_re]; exact div_neg_of_neg_of_pos (by nlinarith) hden)
      · simp only [not_lt.mpr hbn.le, ↓reduceIte]
        exact re_pos_iff_eventually_of_neg (by rw [hs0]; simp) hs_d
          (by rw [hv_re]; exact div_neg_of_neg_of_pos (by nlinarith) hden)
      · simp only [hbp, ↓reduceIte]
        exact re_pos_iff_eventually_of_pos (by rw [hs0]; simp) hs_d
          (by rw [hv_re]; exact div_pos (by nlinarith) hden)
    filter_upwards [hsum_ev, hre_ev] with τ hτs hτr h0
    dsimp only [Q]; simp only [hP, ↓reduceIte, Finset.sum_pair hne, hτs h0, hτr]
    cases isOdd <;> split_ifs <;> rfl
  · exact Eventually.of_forall fun _ _ ↦ by simp [Q, hP]

/-- Exact global multiplicity formula for the open right-half-plane characteristic roots of
`s² + a - b exp (-τ s) = 0` for `b < a`, `b ≠ 0`, and `τ > 0`. -/
theorem diracTwoRhpMult_count_formula {a b τ : ℝ} (hab : b < a) (hb : b ≠ 0) (hτ : 0 < τ) :
    (diracTwoRhpMult a b τ : ℤ) =
      if 0 < b then
        2 * ((diracTwoSeqFinset (a + b) 1 true τ).card : ℤ) -
          2 * ((diracTwoSeqFinset (a - b) 2 false τ).card : ℤ)
      else
        2 - 2 * ((diracTwoSeqFinset (a + b) 1 false τ).card : ℤ) +
          2 * ((diracTwoSeqFinset (a - b) 2 true τ).card : ℤ) := by
  classical
  let inv : ℝ → ℤ := fun t ↦
    (diracTwoRhpMult a b t : ℤ) -
      if 0 < b then
        2 * ((diracTwoSeqFinset (a + b) 1 true t).card : ℤ) -
          2 * ((diracTwoSeqFinset (a - b) 2 false t).card : ℤ)
      else
        2 - 2 * ((diracTwoSeqFinset (a + b) 1 false t).card : ℤ) +
          2 * ((diracTwoSeqFinset (a - b) 2 true t).card : ℤ)
  have hcont : ContinuousOn inv (Ioi (0 : ℝ)) := by
    intro τ_c hτ_c
    have hτ_pos : 0 < τ_c := mem_Ioi.mp hτ_c
    obtain ⟨S_im, hS_im, r, hr, δ₀, hδ₀, hrouche, hsplit⟩ :=
      diracTwoRhpMult_local_split a b hτ_pos.le
    have hrouche_nhds : ∀ z ∈ S_im, ∀ᶠ t in 𝓝 τ_c,
        (∑ᶠ w ∈ ball z r, analyticOrderNatAt (diracTwo a b t) w) =
          analyticOrderNatAt (diracTwo a b τ_c) z :=
      fun z hz ↦ Filter.mem_of_superset (Metric.ball_mem_nhds τ_c hδ₀) fun t ht ↦
        hrouche z hz t (by simpa [Real.dist_eq] using ht)
    let hOdd : Prop :=
      0 < a + b ∧ ∃ k : ℕ, ((2 * k + 1 : ℕ) : ℝ) * Real.pi / Real.sqrt (a + b) = τ_c
    let hEven : Prop :=
      0 < a - b ∧ ∃ k : ℕ, ((2 * k + 2 : ℕ) : ℝ) * Real.pi / Real.sqrt (a - b) = τ_c
    set P_odd : Finset ℂ := if hOdd then
      {Complex.I * (Real.sqrt (a + b) : ℂ), -(Complex.I * (Real.sqrt (a + b) : ℂ))} else ∅
    set P_even : Finset ℂ := if hEven then
      {Complex.I * (Real.sqrt (a - b) : ℂ), -(Complex.I * (Real.sqrt (a - b) : ℂ))} else ∅
    have hS_eq : S_im = P_odd ∪ P_even := by
      ext z; simp only [hS_im, Finset.mem_union]
      refine ⟨fun ⟨hre, h0⟩ ↦ ?_, fun hz ↦ ?_⟩
      · have hzim : z = Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [hre]
        obtain ⟨n, hn, hp, hω, hτeq⟩ :=
          (diracTwo_imag_eq_zero_iff_any hab hb hτ_pos).mp (hzim ▸ h0)
        rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · right; have hj : ((2 * (j - 1) + 2 : ℕ) : ℝ) * Real.pi / Real.sqrt (a - b) = τ_c := by
            rw [← diracCritDelay2_even_apply, show 2 * (j - 1) + 2 = j + j by omega, ← hτeq]
          rw [show j + j = 2 * (j - 1) + 2 by omega, diracCritFreq2_even_apply] at hω
          dsimp only [P_even]
          simp only [show hEven from ⟨sub_pos.mpr hab, j - 1, hj⟩, ↓reduceIte, mem_pair_im_iff]
          exact ⟨hre, hω⟩
        · left; have hp' : 0 < a + b := by rw [neg_one_pow_odd] at hp; linarith
          have hj : ((2 * j + 1 : ℕ) : ℝ) * Real.pi / Real.sqrt (a + b) = τ_c := by
            rw [← diracCritDelay2_odd_apply, ← hτeq]
          rw [diracCritFreq2_odd_apply] at hω
          dsimp only [P_odd]; simp only [show hOdd from ⟨hp', j, hj⟩, ↓reduceIte,
            mem_pair_im_iff]; exact ⟨hre, hω⟩
      · rcases hz with h1 | h2
        · dsimp only [P_odd] at h1; split_ifs at h1 with ho
          · obtain ⟨⟨hp, k, hk⟩, hre, him⟩ := And.intro ho (mem_pair_im_iff.mp h1)
            refine ⟨hre, (show z = Complex.I * (z.im : ℂ) by apply Complex.ext <;> simp [hre]) ▸
              (diracTwo_imag_eq_zero_iff_any hab hb hτ_pos).mpr ⟨2 * k + 1, by omega,
                by rw [neg_one_pow_odd]; linarith, ?_,
                ((diracCritDelay2_odd_apply a b k).trans hk).symm⟩⟩
            rwa [diracCritFreq2_odd_apply]
          · exact absurd h1 (Finset.notMem_empty _)
        · dsimp only [P_even] at h2; split_ifs at h2 with he
          · obtain ⟨⟨_, k, hk⟩, hre, him⟩ := And.intro he (mem_pair_im_iff.mp h2)
            refine ⟨hre, (show z = Complex.I * (z.im : ℂ) by apply Complex.ext <;> simp [hre]) ▸
              (diracTwo_imag_eq_zero_iff_any hab hb hτ_pos).mpr ⟨2 * k + 2, by omega,
                by rw [neg_one_pow_even]; linarith, ?_,
                ((diracCritDelay2_even_apply a b k).trans hk).symm⟩⟩
            rwa [diracCritFreq2_even_apply]
          · exact absurd h2 (Finset.notMem_empty _)
    have hdisj : Disjoint P_odd P_even := Finset.disjoint_left.mpr fun z h1 h2 ↦ by
      dsimp only [P_odd, P_even] at h1 h2; split_ifs at h1 h2 with ho he
      · have hsq1 : z.im ^ 2 = a + b := (mem_pair_im_iff.mp h1).2.elim
          (fun h ↦ by rw [h, Real.sq_sqrt ho.1.le])
          (fun h ↦ by rw [h, neg_sq, Real.sq_sqrt ho.1.le])
        have hsq2 : z.im ^ 2 = a - b := (mem_pair_im_iff.mp h2).2.elim
          (fun h ↦ by rw [h, Real.sq_sqrt (sub_pos.mpr hab).le])
          (fun h ↦ by rw [h, neg_sq, Real.sq_sqrt (sub_pos.mpr hab).le])
        exact hb (by linarith)
      all_goals exact Finset.notMem_empty _ (by assumption)
    have ho_ev := diracTwo_opt_pair_eventually (P := hOdd) true
      (ω := Real.sqrt (a + b)) hab hb hτ_pos hr hrouche_nhds
      (fun ho ↦ by rw [hS_eq]; dsimp only [P_odd]; simp [ho])
      (fun ⟨hp, k, hk⟩ ↦ ⟨2 * k + 1, by omega, neg_one_pow_odd k,
        by rw [neg_one_pow_odd]; linarith, (diracCritDelay2_odd_apply a b k).trans hk,
        diracCritFreq2_odd_apply a b k⟩)
    have he_ev := diracTwo_opt_pair_eventually (P := hEven) false
      (ω := Real.sqrt (a - b)) hab hb hτ_pos hr hrouche_nhds
      (fun he ↦ by rw [hS_eq]; dsimp only [P_even]; simp [he])
      (fun ⟨_, k, hk⟩ ↦ ⟨2 * k + 2, by omega, neg_one_pow_even k,
        by rw [neg_one_pow_even]; linarith, (diracCritDelay2_even_apply a b k).trans hk,
        diracCritFreq2_even_apply a b k⟩)
    have hev : inv =ᶠ[𝓝 τ_c] fun _ ↦ inv τ_c := by
      filter_upwards [Metric.ball_mem_nhds τ_c hδ₀, Ioi_mem_nhds hτ_pos, ho_ev, he_ev,
        diracTwoSeqFinset_card_eventually (a + b) 1 true τ_c,
        diracTwoSeqFinset_card_eventually (a + b) 1 false τ_c,
        diracTwoSeqFinset_card_eventually (a - b) 2 true τ_c,
        diracTwoSeqFinset_card_eventually (a - b) 2 false τ_c]
        with t ht ht_pos ho he hOt hOf hEt hEf
      have hsp := hsplit t (mem_Ioi.mp ht_pos).le (by simpa [Real.dist_eq] using ht)
      rw [hS_eq, Finset.sum_union hdisj] at hsp
      have ho' := ho (mem_Ioi.mp ht_pos).le; have he' := he (mem_Ioi.mp ht_pos).le
      have hspZ : (diracTwoRhpMult a b t : ℤ) = (diracTwoRhpMult a b τ_c : ℤ) +
          ((∑ z ∈ P_odd, ∑ᶠ w ∈ ball z r ∩ {u : ℂ | 0 < u.re},
              analyticOrderNatAt (diracTwo a b t) w : ℕ) : ℤ) +
          ((∑ z ∈ P_even, ∑ᶠ w ∈ ball z r ∩ {u : ℂ | 0 < u.re},
              analyticOrderNatAt (diracTwo a b t) w : ℕ) : ℤ) := by
        exact_mod_cast (by linarith [hsp] : diracTwoRhpMult a b t = diracTwoRhpMult a b τ_c +
          (∑ z ∈ P_odd, ∑ᶠ w ∈ ball z r ∩ {u : ℂ | 0 < u.re},
            analyticOrderNatAt (diracTwo a b t) w) +
          (∑ z ∈ P_even, ∑ᶠ w ∈ ball z r ∩ {u : ℂ | 0 < u.re},
            analyticOrderNatAt (diracTwo a b t) w))
      rw [ho', he'] at hspZ
      dsimp only [inv, hOdd, hEven] at hspZ ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hspZ hOt hOf hEt hEf
      rcases lt_trichotomy t τ_c with hlt | rfl | hgt
      · have hnot : ¬ τ_c < t := not_lt.mpr hlt.le
        simp only [hlt, hnot, ↓reduceIte] at hspZ hOt hOf hEt hEf
        split_ifs at hspZ hOt hOf hEt hEf ⊢ <;> omega
      · rfl
      · have hnot : ¬ t < τ_c := not_lt.mpr hgt.le
        simp only [hgt, hnot, ↓reduceIte] at hspZ hOt hOf hEt hEf
        split_ifs at hspZ hOt hOf hEt hEf ⊢ <;> omega
    exact (continuousAt_const.congr hev.symm).continuousWithinAt
  obtain ⟨δ, hδ, h0r⟩ :
      ∃ δ > 0, ∀ t ∈ Ioo 0 δ, diracTwoRhpMult a b t = if 0 < b then 0 else 2 :=
    (lt_or_gt_of_ne hb).elim
      (fun hbn ↦ let ⟨δ, hδ, h⟩ := diracTwoRhpMult_zero_right_of_b_neg hab hbn
        ⟨δ, hδ, fun t ht ↦ by rw [h t ht]; simp only [not_lt.mpr hbn.le, ↓reduceIte]⟩)
      (fun hbp ↦ let ⟨δ, hδ, h⟩ := diracTwoRhpMult_zero_right_of_b_pos hab hbp
        ⟨δ, hδ, fun t ht ↦ by rw [h t ht]; simp only [hbp, ↓reduceIte]⟩)
  set τ₀ : ℝ := min (min (δ / 2) (Real.pi / (2 * Real.sqrt (a - b))))
    (if 0 < a + b then Real.pi / (2 * Real.sqrt (a + b)) else 1)
  have hτ₀_pos : 0 < τ₀ := by
    dsimp only [τ₀]; refine lt_min (lt_min (half_pos hδ)
      (div_pos Real.pi_pos (mul_pos two_pos (Real.sqrt_pos.mpr (sub_pos.mpr hab))))) ?_
    split_ifs with h
    · exact div_pos Real.pi_pos (mul_pos two_pos (Real.sqrt_pos.mpr h))
    · exact zero_lt_one
  have hseq_empty : ∀ {c : ℝ} {shift : ℕ} (_ : 1 ≤ shift)
      (_ : 0 < c → τ₀ ≤ Real.pi / (2 * Real.sqrt c)) (st : Bool),
      diracTwoSeqFinset c shift st τ₀ = ∅ :=
    fun {c shift} hsh hle st ↦ Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
      obtain ⟨hc, hlt⟩ := (mem_diracTwoSeqFinset_iff k).mp hk; have := hle hc
      have h1 : (1 : ℝ) ≤ ((2 * k + shift : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
      have h2 : Real.pi / (2 * Real.sqrt c) < ((2 * k + shift : ℕ) : ℝ) * Real.pi /
          Real.sqrt c := by
        rw [div_lt_div_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr hc)) (Real.sqrt_pos.mpr hc)]
        nlinarith [mul_pos Real.pi_pos (Real.sqrt_pos.mpr hc)]
      cases st <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlt <;> linarith
  have hO_empty := hseq_empty (c := a + b) (shift := 1) le_rfl fun hadd ↦ by
    simp [τ₀, hadd]
  have hE_empty := hseq_empty (c := a - b) (shift := 2) (by omega) fun _ ↦
    (min_le_left _ _).trans (min_le_right _ _)
  have hinv₀ : inv τ₀ = 0 := by
    have hm := h0r τ₀ ⟨hτ₀_pos, lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _))
      (half_lt_self hδ)⟩
    dsimp only [inv]; rw [hm, hO_empty, hO_empty, hE_empty, hE_empty]; split_ifs <;> simp
  have hconst := isPreconnected_Ioi.constant hcont (mem_Ioi.mpr hτ) (mem_Ioi.mpr hτ₀_pos)
  rw [hinv₀] at hconst; dsimp only [inv] at hconst; omega


end Papers.arxiv_2607_17645
