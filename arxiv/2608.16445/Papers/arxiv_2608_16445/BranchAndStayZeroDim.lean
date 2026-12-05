module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joanna Horbaczewska, Radosław Opoka,
   Łukasz Pawelec, "Dimension of the accumulation set of any hair for the exponential map",
   arXiv:2608.16445, https://arxiv.org/abs/2608.16445. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16445.EtaExpansion
public import PaperLib.Dynamics.IntervalMap.AffineCantorSet

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2608_16445.KoebeAndDynamics
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Unique Inverse Branches on Disk Pieces and Zero Dimension of Non-Exiting Middle Orbits

This module establishes the complex-analytic inverse-branch contraction and zero-dimensional
exceptional-set lemmas supporting the middle covering $\mathcal{M}_{\mathbf{c}}^1$ and the
multi-level Hausdorff-dimension upper bound for $\Lambda_{\mathbf{c}}$ in `arXiv:2608.16445`:

* **Disk pieces and unique-branch Koebe contraction** (`diskPiece`,
  `unique_branch_on_disk_piece`): splitting a disk $B(w_0, R)$ along the real axis into `none`
  ($\mathrm{Im} = 0$), `some true` ($\mathrm{Im} > 0$), and `some false` ($\mathrm{Im} < 0$)
  pieces ensures that whenever $B(w_0, 5R)$ avoids $\{\exp^{[r]}(0) : r < m\}$, any itinerary
  prefix $(a_0, \ldots, a_{m-1})$ admits a unique holomorphic inverse branch of $\exp^{[m]}$ on
  $B(w_0, 5R)$ respecting the strip conditions on each disk piece, contracting distances by at
  most $12 / \eta^m$ near an $\eta^m$-expanding seed point $z_0$.
* **Critical-value preimage invariance and Hausdorff dimension preimage monotonicity**
  (`critPreimageSet`, `dimH_critPreimageSet_eq_zero`, `dimH_preimage_exp_le`,
  `dimH_preimage_iterExp_le`): the grand preimage of $\{0\}$ has countably many points hence
  Hausdorff dimension $0$, and taking preimages under $\exp^{[r]}$ never increases $\dim_H$.
* **Middle-trapped non-exiting orbits** (`stayMidExpSet`, `dimH_stayMidExpSet_eq_zero`): points
  with unbounded orbits in $\Lambda_{\mathbf{c}} \cap H_M^{\mathrm{mid}}$ whose $\eta$-expanding
  iterates all stay inside $H_M^{\mathrm{mid}}$ have Hausdorff dimension $0$ (proved via a dyadic
  Whitney grid around $\{\exp^{[q]}(0)\}_{q \le N_M}$ together with a uniform grid elsewhere).
* **Good itinerary subset** (`goodItinerarySet`, `dimH_goodItinerarySet_eq`,
  `exists_exit_of_mem_goodItinerarySet_inter_midStrip`): removing bounded orbits,
  `critPreimageSet`, and all preimages of `stayMidExpSet` leaves $\dim_H$ unchanged, is
  forward-invariant under $\exp$ and $\sigma$, and guarantees an $\eta^m$-expanding exit out of
  $H_M^{\mathrm{mid}}$ for every point of $\Lambda_{\mathbf{c}}^{\mathrm{good}} \cap
  H_M^{\mathrm{mid}}$.

## Source correspondence

In `final.tex` (`arXiv:2608.16445`, Subsections 3.2--3.5):

* The disk-piece Koebe contraction (`unique_branch_on_disk_piece`) and the exceptional-set
  reduction (`stayMidExpSet`, `goodItinerarySet`) eliminate the boundary case in
  `\label{lem:eta^k}` (`lines 421--497`) where $\exp^{[\tau_M(z)+j]}(z)$ can remain in
  $H_M^{\mathrm{mid}}$; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_16445

open Complex Metric Set Filter Topology
open scoped ENNReal NNReal

/-! ### Disk Pieces and Unique-Branch Koebe Contraction -/

/-- A disk piece of `Metric.ball w₀ R` split along the real axis: `none` selects `{w.im = 0}`,
`some true` selects `{0 < w.im}`, and `some false` selects `{w.im < 0}`. -/
def diskPiece (w₀ : ℂ) (R : ℝ) (ε : Option Bool) : Set ℂ :=
  match ε with
  | none => {w ∈ Metric.ball w₀ R | w.im = 0}
  | some true => {w ∈ Metric.ball w₀ R | 0 < w.im}
  | some false => {w ∈ Metric.ball w₀ R | w.im < 0}

lemma diskPiece_def (w₀ : ℂ) (R : ℝ) (ε : Option Bool) :
    diskPiece w₀ R ε =
      match ε with
      | none => {w ∈ Metric.ball w₀ R | w.im = 0}
      | some true => {w ∈ Metric.ball w₀ R | 0 < w.im}
      | some false => {w ∈ Metric.ball w₀ R | w.im < 0} := by
  unfold diskPiece
  rfl

@[simp]
lemma mem_diskPiece_iff (w₀ : ℂ) (R : ℝ) (ε : Option Bool) (w : ℂ) :
    w ∈ diskPiece w₀ R ε ↔
      dist w w₀ < R ∧
        match ε with
        | none => w.im = 0
        | some true => 0 < w.im
        | some false => w.im < 0 := by
  unfold diskPiece
  cases ε with
  | none => simp [Metric.mem_ball]
  | some b => cases b <;> simp [Metric.mem_ball]

lemma diskPiece_subset_ball (w₀ : ℂ) (R : ℝ) (ε : Option Bool) :
    diskPiece w₀ R ε ⊆ Metric.ball w₀ R := fun _ hw ↦
  Metric.mem_ball.mpr ((mem_diskPiece_iff w₀ R ε _).mp hw).1

lemma iUnion_diskPiece_eq_ball (w₀ : ℂ) (R : ℝ) :
    (⋃ ε : Option Bool, diskPiece w₀ R ε) = Metric.ball w₀ R := by
  ext w
  simp only [Set.mem_iUnion, mem_diskPiece_iff, Metric.mem_ball]
  refine ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ?_⟩
  rcases lt_trichotomy w.im 0 with hneg | hzero | hpos
  · exact ⟨some false, h, hneg⟩
  · exact ⟨none, h, hzero⟩
  · exact ⟨some true, h, hpos⟩

lemma convex_diskPiece (w₀ : ℂ) (R : ℝ) (ε : Option Bool) :
    Convex ℝ (diskPiece w₀ R ε) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_diskPiece_iff] at hw₁ hw₂ ⊢
  refine ⟨Metric.mem_ball.mp (convex_ball w₀ R
    (Metric.mem_ball.mpr hw₁.1) (Metric.mem_ball.mpr hw₂.1) ha hb hab), ?_⟩
  rw [show (a • w₁ + b • w₂).im = a * w₁.im + b * w₂.im by simp [Complex.real_smul]]
  cases ε with
  | none => simp only at hw₁ hw₂ ⊢; rw [hw₁.2, hw₂.2]; ring
  | some b' =>
    cases b' <;> simp only at hw₁ hw₂ ⊢ <;>
    · rcases eq_or_lt_of_le ha with rfl | ha'
      · have : b = 1 := by linarith
        subst this; simpa using hw₂.2
      · nlinarith [hw₁.2, hw₂.2]

private lemma im_mem_Ioo_of_convex {D : Set ℂ} (hD : Convex ℝ D) {f : ℂ → ℂ}
    (hf : ContinuousOn f D) {w₀ : ℂ} (hw₀ : w₀ ∈ D) {L U : ℝ}
    (hL₀ : L < (f w₀).im) (hU₀ : (f w₀).im < U)
    (havoid : ∀ w ∈ D, (f w).im ≠ L ∧ (f w).im ≠ U) :
    ∀ w ∈ D, L < (f w).im ∧ (f w).im < U := by
  have hord := (hD.isPreconnected.image (fun w ↦ (f w).im)
    (Complex.continuous_im.comp_continuousOn hf)).ordConnected
  intro w hw
  have hwI : (f w).im ∈ (fun u ↦ (f u).im) '' D := ⟨w, hw, rfl⟩
  have hw₀I : (f w₀).im ∈ (fun u ↦ (f u).im) '' D := ⟨w₀, hw₀, rfl⟩
  refine ⟨?_, ?_⟩ <;> by_contra hle <;> push Not at hle
  · obtain ⟨u, hu, hu_eq⟩ := hord.out hwI hw₀I ⟨hle, hL₀.le⟩
    exact (havoid u hu).1 hu_eq
  · obtain ⟨u, hu, hu_eq⟩ := hord.out hw₀I hwI ⟨hU₀.le, hle⟩
    exact (havoid u hu).2 hu_eq

private lemma im_const_of_convex_of_mem_int_mul_pi {D : Set ℂ} (hD : Convex ℝ D) {f : ℂ → ℂ}
    (hf : ContinuousOn f D) {w₀ : ℂ} (hw₀ : w₀ ∈ D)
    (hmul : ∀ w ∈ D, ∃ k : ℤ, (f w).im = (k : ℝ) * Real.pi) :
    ∀ w ∈ D, (f w).im = (f w₀).im := by
  have hord := (hD.isPreconnected.image (fun w ↦ (f w).im)
    (Complex.continuous_im.comp_continuousOn hf)).ordConnected
  obtain ⟨k₀, hk₀⟩ := hmul w₀ hw₀
  intro w hw
  obtain ⟨k, hk⟩ := hmul w hw
  by_contra hne
  have hkne : k ≠ k₀ := fun h ↦ hne (by rw [hk, hk₀, h])
  have hbad : ∀ a b : ℤ, a < b →
      ((a : ℝ) * Real.pi) ∈ (fun u ↦ (f u).im) '' D →
      ((b : ℝ) * Real.pi) ∈ (fun u ↦ (f u).im) '' D → False := by
    intro a b hab haI hbI
    have hab1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ b)
    have hmid_lo : (a : ℝ) * Real.pi ≤ ((a : ℝ) + 1 / 2) * Real.pi := by nlinarith [Real.pi_pos]
    have hmid_hi : ((a : ℝ) + 1 / 2) * Real.pi ≤ (b : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
    obtain ⟨u, hu, hu_eq⟩ := hord.out haI hbI ⟨hmid_lo, hmid_hi⟩
    obtain ⟨m, hm⟩ := hmul u hu
    have hdiv : (a : ℝ) + 1 / 2 = (m : ℝ) :=
      mul_right_cancel₀ Real.pi_ne_zero (hu_eq.symm.trans hm)
    have hR : ((2 * m - 2 * a : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hZ : (2 * m - 2 * a : ℤ) = 1 := Int.cast_injective hR
    omega
  rcases lt_or_gt_of_ne hkne with hlt | hgt
  · exact hbad k k₀ hlt (hk ▸ ⟨w, hw, rfl⟩) (hk₀ ▸ ⟨w₀, hw₀, rfl⟩)
  · exact hbad k₀ k hgt (hk₀ ▸ ⟨w₀, hw₀, rfl⟩) (hk ▸ ⟨w, hw, rfl⟩)

private lemma exists_branch_chain {m : ℕ} {w₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hdisj : Disjoint (Metric.ball w₀ (5 * R)) {w : ℂ | ∃ r < m, w = iterExp r 0})
    {z₀ : ℂ} (hz₀_ball : iterExp m z₀ ∈ Metric.ball w₀ R) :
    ∃ g : ℕ → ℂ → ℂ,
      (∀ r ≤ m, DifferentiableOn ℂ (g r) (Metric.ball w₀ (5 * R))) ∧
      (∀ r ≤ m, ∀ w ∈ Metric.ball w₀ (5 * R), iterExp (m - r) (g r w) = w) ∧
      (∀ r ≤ m, g r (iterExp m z₀) = iterExp r z₀) ∧
      (∀ r < m, ∀ w ∈ Metric.ball w₀ (5 * R), Complex.exp (g r w) = g (r + 1) w) := by
  let B : Set ℂ := Metric.ball w₀ (5 * R)
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_sc : IsSimplyConnected B :=
    (convex_ball w₀ (5 * R)).isSimplyConnected (Metric.nonempty_ball.mpr (by positivity))
  have hu₀_B : iterExp m z₀ ∈ B := by
    rw [Metric.mem_ball] at hz₀_ball ⊢; linarith
  have hstep : ∀ d ≤ m, ∃ h : ℕ → ℂ → ℂ,
      (∀ j ≤ d, DifferentiableOn ℂ (h j) B) ∧
      (∀ j ≤ d, ∀ w ∈ B, iterExp j (h j w) = w) ∧
      (∀ j ≤ d, h j (iterExp m z₀) = iterExp (m - j) z₀) ∧
      (∀ j < d, ∀ w ∈ B, Complex.exp (h (j + 1) w) = h j w) := by
    intro d hd
    induction d with
    | zero =>
      refine ⟨fun _ ↦ id, fun j hj ↦ ?_, fun j hj w _ ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ by omega⟩
      · obtain rfl : j = 0 := by omega
        exact differentiableOn_id
      · obtain rfl : j = 0 := by omega
        rfl
      · obtain rfl : j = 0 := by omega
        simp
    | succ d ih =>
      obtain ⟨h, hdiff, hinv, hpt, hcomp⟩ := ih (by omega)
      have hnz : 0 ∉ h d '' B := by
        rintro ⟨w, hwB, hw0⟩
        exact Set.disjoint_left.mp hdisj hwB
          ⟨d, by omega, (hinv d le_rfl w hwB).symm.trans (by rw [hw0])⟩
      obtain ⟨L, hL_diff, hL_eq⟩ :=
        TauCeti.exists_differentiableOn_eqOn_exp_comp hB_sc hB_open (hdiff d le_rfl) hnz
      let f' : ℂ → ℂ := fun w ↦ L w + (iterExp (m - (d + 1)) z₀ - L (iterExp m z₀))
      have hexp_shift : Complex.exp (iterExp (m - (d + 1)) z₀ - L (iterExp m z₀)) = 1 := by
        have hLu₀ : Complex.exp (L (iterExp m z₀)) = iterExp (m - d) z₀ := by
          simpa [Function.comp_apply, hpt d le_rfl] using hL_eq hu₀_B
        rw [Complex.exp_sub, hLu₀, show m - d = m - (d + 1) + 1 by omega, iterExp_succ,
          div_self (Complex.exp_ne_zero _)]
      have hf'_comp : ∀ w ∈ B, Complex.exp (f' w) = h d w := fun w hwB ↦ by
        calc Complex.exp (f' w)
            = Complex.exp (L w) * Complex.exp _ := Complex.exp_add _ _
          _ = h d w := by simpa [hexp_shift] using hL_eq hwB
      let h' : ℕ → ℂ → ℂ := fun j w ↦ if j = d + 1 then f' w else h j w
      refine ⟨h', fun j hj ↦ ?_, fun j hj w hwB ↦ ?_, fun j hj ↦ ?_, fun j hj w hwB ↦ ?_⟩
      · by_cases hjd : j = d + 1
        · subst hjd
          simpa [h', f'] using hL_diff.add_const (iterExp (m - (d + 1)) z₀ - L (iterExp m z₀))
        · simp only [h', ite_eq_right_iff.mpr fun hc ↦ absurd hc hjd]; exact hdiff j (by omega)
      · by_cases hjd : j = d + 1
        · subst hjd; simp only [h', ↓reduceIte]
          rw [iterExp_succ', hf'_comp w hwB, hinv d le_rfl w hwB]
        · simp only [h', ite_eq_right_iff.mpr fun hc ↦ absurd hc hjd]
          exact hinv j (by omega) w hwB
      · by_cases hjd : j = d + 1
        · subst hjd; simp only [h', ↓reduceIte, f']; ring
        · simp only [h', ite_eq_right_iff.mpr fun hc ↦ absurd hc hjd]; exact hpt j (by omega)
      · have hj_ne : j ≠ d + 1 := by omega
        simp only [h', ite_eq_right_iff.mpr fun hc ↦ absurd hc hj_ne]
        by_cases hj1 : j + 1 = d + 1
        · obtain rfl : j = d := by omega
          simpa only [↓reduceIte] using hf'_comp w hwB
        · simp only [ite_eq_right_iff.mpr fun hc ↦ absurd hc hj1]; exact hcomp j (by omega) w hwB
  obtain ⟨h, hdiff, hinv, hpt, hcomp⟩ := hstep m le_rfl
  refine ⟨fun r ↦ h (m - r), fun r hr ↦ hdiff (m - r) (by omega),
    fun r hr w hwB ↦ by simpa [Nat.sub_sub_self hr] using hinv (m - r) (by omega) w hwB,
    fun r hr ↦ by simpa [Nat.sub_sub_self hr] using hpt (m - r) (by omega),
    fun r hr w hwB ↦ ?_⟩
  dsimp only
  rw [show m - r = (m - (r + 1)) + 1 by omega]
  exact hcomp (m - (r + 1)) (by omega) w hwB

private lemma strip_of_avoid_int_mul_pi {D : Set ℂ} (hD : Convex ℝ D) {f : ℂ → ℂ}
    (hf : ContinuousOn f D) {w₀ : ℂ} (hw₀ : w₀ ∈ D) {a : ℤ} {y₀ : ℂ} (hf₀ : f w₀ = y₀)
    (hy₀ : y₀ ∈ strip a) (havoid : ∀ u ∈ D, ∀ k : ℤ, (f u).im ≠ (k : ℝ) * Real.pi) :
    ∀ u ∈ D, f u ∈ strip a := by
  rw [mem_strip_iff] at hy₀
  have hL₀ : ((2 * a - 1 : ℤ) : ℝ) * Real.pi < (f w₀).im := hf₀ ▸ hy₀.1
  have hU₀ : (f w₀).im < ((2 * a + 1 : ℤ) : ℝ) * Real.pi :=
    lt_of_le_of_ne (hf₀ ▸ hy₀.2) (havoid w₀ hw₀ (2 * a + 1))
  intro u hu
  have hIoo := im_mem_Ioo_of_convex hD hf hw₀ hL₀ hU₀
    (fun v hv ↦ ⟨havoid v hv _, havoid v hv _⟩) u hu
  exact (mem_strip_iff a (f u)).mpr ⟨hIoo.1, hIoo.2.le⟩

private lemma branch_strip_of_diskPiece {w₀ : ℂ} {R : ℝ} (hR : 0 < R) {m : ℕ}
    (a : ℕ → ℤ) (ε : Option Bool) {z₀ : ℂ}
    (hz₀_strip : ∀ r < m, iterExp r z₀ ∈ strip (a r))
    (hz₀_piece : iterExp m z₀ ∈ diskPiece w₀ R ε)
    {g : ℕ → ℂ → ℂ}
    (hg_diff : ∀ r ≤ m, DifferentiableOn ℂ (g r) (Metric.ball w₀ (5 * R)))
    (hg_inv : ∀ r ≤ m, ∀ w ∈ Metric.ball w₀ (5 * R), iterExp (m - r) (g r w) = w)
    (hg_pt : ∀ r ≤ m, g r (iterExp m z₀) = iterExp r z₀)
    (hg_comp : ∀ r < m, ∀ w ∈ Metric.ball w₀ (5 * R), Complex.exp (g r w) = g (r + 1) w) :
    ∀ r < m, ∀ w ∈ diskPiece w₀ R ε, g r w ∈ strip (a r) := by
  let D : Set ℂ := diskPiece w₀ R ε
  have hD_conv : Convex ℝ D := convex_diskPiece w₀ R ε
  have hD_sub : D ⊆ Metric.ball w₀ (5 * R) := fun w hw ↦ by
    rw [Metric.mem_ball]
    linarith [Metric.mem_ball.mp (diskPiece_subset_ball w₀ R ε hw)]
  have hg_cont : ∀ r ≤ m, ContinuousOn (g r) D :=
    fun r hr ↦ (hg_diff r hr).continuousOn.mono hD_sub
  cases ε with
  | some b =>
    have hw_im_ne : ∀ w ∈ D, w.im ≠ 0 := fun w hw ↦ by
      rw [mem_diskPiece_iff] at hw
      cases b
      · exact ne_of_lt hw.2
      · exact ne_of_gt hw.2
    have hnot_mul : ∀ r < m, ∀ w ∈ D, ∀ k : ℤ, (g r w).im ≠ (k : ℝ) * Real.pi := by
      intro r hr w hw k hkm
      have hsucc_im : (g (r + 1) w).im = 0 := by
        rw [← hg_comp r hr w (hD_sub hw), Complex.exp_im, hkm, Real.sin_int_mul_pi, mul_zero]
      have hw_real := hg_inv (r + 1) (by omega) w (hD_sub hw)
      rw [show g (r + 1) w = ((g (r + 1) w).re : ℂ) from Complex.ext rfl hsucc_im,
        iterExp_ofReal] at hw_real
      exact hw_im_ne w hw (by simpa using (congrArg Complex.im hw_real).symm)
    exact fun r hr ↦ strip_of_avoid_int_mul_pi hD_conv (hg_cont r hr.le) hz₀_piece
      (hg_pt r hr.le) (hz₀_strip r hr) (hnot_mul r hr)
  | none =>
    have hstep_dich : ∀ d ≤ m,
        (∀ w ∈ D, (g (m - d) w).im = (iterExp (m - d) z₀).im) ∨
        (∀ w ∈ D, ∀ k : ℤ, (g (m - d) w).im ≠ (k : ℝ) * Real.pi) := by
      intro d hd
      induction d with
      | zero =>
        left; intro w hw
        have hgm : g (m - 0) w = w := by simpa using hg_inv m le_rfl w (hD_sub hw)
        have hm0 : (iterExp (m - 0) z₀).im = 0 := by
          simpa using ((mem_diskPiece_iff w₀ R none _).mp hz₀_piece).2
        rw [hgm, ((mem_diskPiece_iff w₀ R none w).mp hw).2, hm0]
      | succ d ih =>
        have hsucc_eq : m - d = (m - (d + 1)) + 1 := by omega
        rcases ih (by omega) with hconst | havoid
        · by_cases hzero : (iterExp (m - d) z₀).im = 0
          · left
            have hmul : ∀ w ∈ D, ∃ k : ℤ, (g (m - (d + 1)) w).im = (k : ℝ) * Real.pi := by
              intro w hw
              have hexp_im : (Complex.exp (g (m - (d + 1)) w)).im = 0 := by
                rw [hg_comp (m - (d + 1)) (by omega) w (hD_sub hw), ← hsucc_eq,
                  hconst w hw, hzero]
              rw [Complex.exp_im] at hexp_im
              exact (Real.sin_eq_zero_iff.mp
                ((mul_eq_zero.mp hexp_im).resolve_left (Real.exp_pos _).ne')).imp
                fun _ hk ↦ hk.symm
            intro w hw
            rw [im_const_of_convex_of_mem_int_mul_pi hD_conv (hg_cont (m - (d + 1)) (by omega))
              hz₀_piece hmul w hw, hg_pt (m - (d + 1)) (by omega)]
          · right; intro w hw k hkm
            have hexp_im : (Complex.exp (g (m - (d + 1)) w)).im = 0 := by
              rw [Complex.exp_im, hkm, Real.sin_int_mul_pi, mul_zero]
            rw [hg_comp (m - (d + 1)) (by omega) w (hD_sub hw), ← hsucc_eq,
              hconst w hw] at hexp_im
            exact hzero hexp_im
        · right; intro w hw k hkm
          have hexp_im : (Complex.exp (g (m - (d + 1)) w)).im = 0 := by
            rw [Complex.exp_im, hkm, Real.sin_int_mul_pi, mul_zero]
          rw [hg_comp (m - (d + 1)) (by omega) w (hD_sub hw), ← hsucc_eq] at hexp_im
          exact havoid w hw 0 (by simpa using hexp_im)
    intro r hr w hw
    have hd := hstep_dich (m - r) (by omega)
    rw [Nat.sub_sub_self hr.le] at hd
    rcases hd with hconst | havoid
    · have hz₀_str := hz₀_strip r hr
      rw [mem_strip_iff] at hz₀_str ⊢
      rwa [hconst w hw]
    · exact strip_of_avoid_int_mul_pi hD_conv (hg_cont r hr.le) hz₀_piece
        (hg_pt r hr.le) (hz₀_strip r hr) havoid w hw

/-- On a disk piece `diskPiece w₀ R ε` whose `5 * R`-neighborhood avoids the critical forward
orbit `{iterExp r 0 | r < m}`, any point `z₀` with `etaConst ^ m ≤ ‖deriv (iterExp m) z₀‖` fixes
a univalent branch of `(iterExp m)⁻¹` satisfying the strip itinerary `a` on `diskPiece w₀ R ε`
and contracting pairs `(z₁, z₂)` by at most `12 / etaConst ^ m`. -/
theorem unique_branch_on_disk_piece {m : ℕ} {w₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hdisj : Disjoint (Metric.ball w₀ (5 * R)) {w : ℂ | ∃ r < m, w = iterExp r 0})
    (a : ℕ → ℤ) (ε : Option Bool) {z₀ : ℂ}
    (hz₀_strip : ∀ r < m, iterExp r z₀ ∈ strip (a r))
    (hz₀_piece : iterExp m z₀ ∈ diskPiece w₀ R ε)
    (hz₀_deriv : etaConst ^ m ≤ ‖deriv (iterExp m) z₀‖)
    {z₁ z₂ : ℂ}
    (hz₁_strip : ∀ r < m, iterExp r z₁ ∈ strip (a r))
    (hz₁_piece : iterExp m z₁ ∈ diskPiece w₀ R ε)
    (hz₂_strip : ∀ r < m, iterExp r z₂ ∈ strip (a r))
    (hz₂_piece : iterExp m z₂ ∈ diskPiece w₀ R ε) :
    ‖z₁ - z₂‖ ≤ (12 / etaConst ^ m) * ‖iterExp m z₁ - iterExp m z₂‖ := by
  let u₀ : ℂ := iterExp m z₀
  let B : Set ℂ := Metric.ball w₀ (5 * R)
  obtain ⟨g, hg_diff, hg_inv, hg_pt, hg_comp⟩ :=
    exists_branch_chain hR hdisj (diskPiece_subset_ball w₀ R ε hz₀_piece)
  have hg_strip : ∀ r < m, ∀ w ∈ diskPiece w₀ R ε, g r w ∈ strip (a r) :=
    branch_strip_of_diskPiece hR a ε hz₀_strip hz₀_piece hg_diff hg_inv hg_pt hg_comp
  have hg_recover : ∀ z : ℂ, (∀ r < m, iterExp r z ∈ strip (a r)) →
      iterExp m z ∈ diskPiece w₀ R ε → g 0 (iterExp m z) = z := by
    intro z hz_strip hz_piece
    have hz_ball : iterExp m z ∈ B := by
      rw [Metric.mem_ball]
      linarith [Metric.mem_ball.mp (diskPiece_subset_ball w₀ R ε hz_piece)]
    have hdown : ∀ d ≤ m, g (m - d) (iterExp m z) = iterExp (m - d) z := by
      intro d hd
      induction d with
      | zero => simpa using hg_inv m le_rfl (iterExp m z) hz_ball
      | succ d ih =>
        have h1 : Complex.exp (g (m - (d + 1)) (iterExp m z)) =
            Complex.exp (iterExp (m - (d + 1)) z) := by
          rw [hg_comp (m - (d + 1)) (by omega) (iterExp m z) hz_ball,
            show m - (d + 1) + 1 = m - d by omega, ih (by omega), ← iterExp_succ,
            show m - (d + 1) + 1 = m - d by omega]
        exact (exp_bijOn_strip (a (m - (d + 1)))).injOn
          (hg_strip (m - (d + 1)) (by omega) (iterExp m z) hz_piece)
          (hz_strip (m - (d + 1)) (by omega)) h1
    simpa using hdown m le_rfl
  have hB4_sub : Metric.ball u₀ (4 * R) ⊆ B := fun w hw ↦ by
    rw [Metric.mem_ball] at hw ⊢
    have hu₀_ball : dist u₀ w₀ < R := Metric.mem_ball.mp (diskPiece_subset_ball w₀ R ε hz₀_piece)
    linarith [dist_triangle w u₀ w₀]
  have hB2_sub : Metric.ball u₀ (2 * R) ⊆ Metric.ball u₀ (4 * R) :=
    Metric.ball_subset_ball (by linarith)
  have hg0_inj4 : Set.InjOn (g 0) (Metric.ball u₀ (4 * R)) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    have h1 := hg_inv 0 (Nat.zero_le m) w₁ (hB4_sub hw₁)
    have h2 := hg_inv 0 (Nat.zero_le m) w₂ (hB4_sub hw₂)
    rw [Nat.sub_zero] at h1 h2; rw [← h1, ← h2, heq]
  have hderiv_u₀ : ‖deriv (g 0) u₀‖ ≤ 1 / etaConst ^ m := by
    have hmul := deriv_mul_deriv_eq_one_of_comp_eq_id Metric.isOpen_ball
      (differentiable_iterExp m) (hg_diff 0 (Nat.zero_le m))
      (fun w hw ↦ by simpa using hg_inv 0 (Nat.zero_le m) w hw)
      (hB4_sub (Metric.mem_ball_self (by positivity)))
    rw [show g 0 u₀ = z₀ by simpa [u₀] using hg_pt 0 (Nat.zero_le m)] at hmul
    have hnorm := congrArg norm hmul
    rw [norm_mul, norm_one] at hnorm
    rw [eq_inv_of_mul_eq_one_right hnorm, one_div]
    exact inv_anti₀ (pow_pos etaConst_pos m) hz₀_deriv
  have hbound2 : ∀ w ∈ Metric.ball u₀ (2 * R), ‖deriv (g 0) w‖ ≤ 12 / etaConst ^ m := by
    intro w hw
    have hk := koebe_distortion_ball (by positivity : 0 < 4 * R)
      ((hg_diff 0 (Nat.zero_le m)).mono hB4_sub) hg0_inj4 (hB2_sub hw)
    set θ : ℝ := ‖w - u₀‖ / (4 * R)
    have hθ_le : θ ≤ 1 / 2 := by
      dsimp [θ]
      rw [Metric.mem_ball, dist_eq_norm] at hw
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hden_pos : (0 : ℝ) < (1 - θ) ^ 3 := pow_pos (by linarith) 3
    have hden_ge : (1 / 8 : ℝ) ≤ (1 - θ) ^ 3 := by
      have h18 : (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
      rw [h18]
      exact pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have hfrac : (1 + θ) / (1 - θ) ^ 3 ≤ 12 := by rw [div_le_iff₀ hden_pos]; linarith
    calc ‖deriv (g 0) w‖ ≤ ((1 + θ) / (1 - θ) ^ 3) * ‖deriv (g 0) u₀‖ := hk.2
      _ ≤ 12 * ‖deriv (g 0) u₀‖ := mul_le_mul_of_nonneg_right hfrac (norm_nonneg _)
      _ ≤ 12 * (1 / etaConst ^ m) := mul_le_mul_of_nonneg_left hderiv_u₀ (by norm_num)
      _ = 12 / etaConst ^ m := by ring
  have hball2 : ∀ {z : ℂ}, iterExp m z ∈ diskPiece w₀ R ε →
      iterExp m z ∈ Metric.ball u₀ (2 * R) := fun {z} hz_p ↦ by
    rw [Metric.mem_ball]
    linarith [Metric.mem_ball.mp (diskPiece_subset_ball w₀ R ε hz_p),
      Metric.mem_ball.mp (diskPiece_subset_ball w₀ R ε hz₀_piece),
      dist_triangle_right (iterExp m z) u₀ w₀]
  have hmvt := (convex_ball u₀ (2 * R)).norm_image_sub_le_of_norm_deriv_le
    (fun w hw ↦ ((hg_diff 0 (Nat.zero_le m)) w (hB4_sub (hB2_sub hw))).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hB4_sub (hB2_sub hw))))
    hbound2 (hball2 hz₂_piece) (hball2 hz₁_piece)
  simpa [hg_recover z₁ hz₁_strip hz₁_piece, hg_recover z₂ hz₂_strip hz₂_piece] using hmvt

/-! ### Critical-Value Preimage Set and `dimH` Preimage Preservation -/

/-- The grand preimage `critPreimageSet` of `{0}` under `iterExp`: all `z ∈ ℂ` whose forward
orbit meets the forward orbit of `0`. -/
def critPreimageSet : Set ℂ :=
  {z : ℂ | ∃ m r : ℕ, iterExp m z = iterExp r 0}

lemma critPreimageSet_def :
    critPreimageSet = {z : ℂ | ∃ m r : ℕ, iterExp m z = iterExp r 0} := by
  unfold critPreimageSet
  rfl

@[simp]
lemma mem_critPreimageSet_iff (z : ℂ) :
    z ∈ critPreimageSet ↔ ∃ m r : ℕ, iterExp m z = iterExp r 0 := by
  unfold critPreimageSet
  rfl

private lemma countable_preimage_exp_singleton (w : ℂ) :
    (Complex.exp ⁻¹' {w}).Countable := by
  have hsub : Complex.exp ⁻¹' {w} ⊆ ⋃ k : ℤ, (strip k ∩ Complex.exp ⁻¹' {w}) := fun z hz ↦
    let ⟨k, hk⟩ := exists_mem_strip z
    Set.mem_iUnion.mpr ⟨k, hk, hz⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun k ↦ Set.Subsingleton.countable ?_)
  intro z₁ hz₁ z₂ hz₂
  exact (exp_bijOn_strip k).injOn hz₁.1 hz₂.1 (hz₁.2.trans hz₂.2.symm)

private lemma countable_preimage_iterExp_singleton :
    ∀ (m : ℕ) (w : ℂ), (iterExp m ⁻¹' {w}).Countable
  | 0, w => by
    rw [show iterExp 0 ⁻¹' {w} = {w} by ext z; simp]
    exact Set.countable_singleton w
  | m + 1, w => by
    rw [show iterExp (m + 1) ⁻¹' {w} = ⋃ u ∈ Complex.exp ⁻¹' {w}, iterExp m ⁻¹' {u} by
      ext z; simp [iterExp_succ]]
    exact Set.Countable.biUnion (countable_preimage_exp_singleton w) fun u _ ↦
      countable_preimage_iterExp_singleton m u

lemma critPreimageSet_countable : critPreimageSet.Countable := by
  rw [show critPreimageSet = ⋃ p : ℕ × ℕ, iterExp p.1 ⁻¹' {iterExp p.2 0} by
    ext z; simp [critPreimageSet_def]]
  exact Set.countable_iUnion fun p ↦ countable_preimage_iterExp_singleton p.1 (iterExp p.2 0)

lemma dimH_critPreimageSet_eq_zero : dimH critPreimageSet = 0 :=
  critPreimageSet_countable.dimH_zero

lemma not_mem_critPreimageSet_exp {z : ℂ} (hz : z ∉ critPreimageSet) :
    Complex.exp z ∉ critPreimageSet := by
  intro hexp
  rw [mem_critPreimageSet_iff] at hexp hz
  obtain ⟨m, r, hm⟩ := hexp
  exact hz ⟨m + 1, r, by rw [iterExp_succ']; exact hm⟩

theorem dimH_preimage_exp_le (S : Set ℂ) : dimH (Complex.exp ⁻¹' S) ≤ dimH S := by
  have hcov : Complex.exp ⁻¹' S =
      ⋃ x : ℤ × ℤ × Bool, halfStripRect x.1 x.2.1 x.2.2 ∩ Complex.exp ⁻¹' S := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hz ↦ ?_, fun ⟨_, _, hz⟩ ↦ hz⟩
    obtain ⟨k, p, hkp⟩ := exists_mem_stripRect z
    rw [stripRect_eq_union_halfStripRect] at hkp
    rcases hkp with htrue | hfalse
    · exact ⟨(k, p, true), htrue, hz⟩
    · exact ⟨(k, p, false), hfalse, hz⟩
  rw [hcov, dimH_iUnion]
  refine iSup_le fun x ↦ ?_
  classical
  let A : Set ℂ := halfStripRect x.1 x.2.1 x.2.2
  let T : Set ℂ := Complex.exp '' (A ∩ Complex.exp ⁻¹' S)
  let g : ℂ → ℂ := fun w ↦ if h : ∃ z ∈ A, Complex.exp z = w then h.choose else 0
  have hg_spec : ∀ {w : ℂ}, w ∈ Complex.exp '' A → g w ∈ A ∧ Complex.exp (g w) = w := by
    intro w hw; dsimp [g]; split_ifs with h
    · exact h.choose_spec
    · exact absurd hw h
  have hg_inv : ∀ {z : ℂ}, z ∈ A → g (Complex.exp z) = z := fun {z} hz ↦
    let hs := hg_spec ⟨z, hz, rfl⟩
    (exp_bijOn_strip x.2.1).injOn hs.1.1.1 hz.1.1 hs.2
  have hT_sub : T ⊆ S := by rintro _ ⟨z, hz, rfl⟩; exact hz.2
  have hA_sub : A ∩ Complex.exp ⁻¹' S ⊆ g '' T := fun z hz ↦
    ⟨Complex.exp z, ⟨z, hz, rfl⟩, hg_inv hz.1⟩
  let K : ℝ≥0 := ⟨Real.pi / 2 * Real.exp (-x.1), by positivity⟩
  have hlip : LipschitzOnWith K g T := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro w₁ hw₁ w₂ hw₂
    have hs₁ := hg_spec (Set.image_mono Set.inter_subset_left hw₁)
    have hs₂ := hg_spec (Set.image_mono Set.inter_subset_left hw₂)
    have hbound := norm_sub_le_of_mem_halfStripRect hs₁.1 hs₂.1
    rwa [hs₁.2, hs₂.2, ← Complex.dist_eq, ← Complex.dist_eq] at hbound
  exact (dimH_mono hA_sub).trans (hlip.dimH_image_le.trans (dimH_mono hT_sub))

theorem dimH_preimage_iterExp_le (r : ℕ) (S : Set ℂ) :
    dimH ((iterExp r) ⁻¹' S) ≤ dimH S := by
  induction r generalizing S with
  | zero => rw [show iterExp 0 ⁻¹' S = S by ext z; simp]
  | succ r ih =>
    rw [show iterExp (r + 1) ⁻¹' S = Complex.exp ⁻¹' (iterExp r ⁻¹' S) by
      ext z; simp only [Set.mem_preimage]; rw [iterExp_succ']]
    exact (dimH_preimage_exp_le _).trans (ih S)

/-! ### Zero Hausdorff Dimension of Non-Exiting Middle Orbits -/

/-- Points in `itinerarySet c ∩ midStrip M` whose forward orbits are unbounded, yet every
`etaConst`-expanding iterate `m ≥ 1` remains strictly inside `midStrip M`. -/
def stayMidExpSet (c : Itinerary) (M : ℝ) : Set ℂ :=
  {z ∈ itinerarySet c ∩ midStrip M |
    (¬ Bornology.IsBounded (Set.range fun n ↦ iterExp n z)) ∧
    (∀ m : ℕ, 1 ≤ m → etaConst ^ m ≤ ‖deriv (iterExp m) z‖ → |(iterExp m z).re| < M)}

lemma stayMidExpSet_def (c : Itinerary) (M : ℝ) :
    stayMidExpSet c M =
      {z ∈ itinerarySet c ∩ midStrip M |
        (¬ Bornology.IsBounded (Set.range fun n ↦ iterExp n z)) ∧
        (∀ m : ℕ, 1 ≤ m → etaConst ^ m ≤ ‖deriv (iterExp m) z‖ → |(iterExp m z).re| < M)} := by
  unfold stayMidExpSet
  rfl

@[simp]
lemma mem_stayMidExpSet_iff (c : Itinerary) (M : ℝ) (z : ℂ) :
    z ∈ stayMidExpSet c M ↔
      (∀ n : ℕ, iterExp n z ∈ strip (c n)) ∧ |z.re| < M ∧
      (¬ Bornology.IsBounded (Set.range fun n ↦ iterExp n z)) ∧
      (∀ m : ℕ, 1 ≤ m → etaConst ^ m ≤ ‖deriv (iterExp m) z‖ → |(iterExp m z).re| < M) := by
  unfold stayMidExpSet
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_itinerarySet_iff, mem_midStrip_iff]
  tauto

private lemma unbounded_shift_orbit {z : ℂ}
    (hubd : ¬ Bornology.IsBounded (Set.range fun k ↦ iterExp k z)) (n : ℕ) :
    ¬ Bornology.IsBounded (Set.range fun k ↦ iterExp k (iterExp n z)) := by
  intro hbd
  apply hubd
  refine (((Finset.finite_toSet _).isBounded :
      Bornology.IsBounded ((Finset.range n).image (fun k ↦ iterExp k z) : Set ℂ)).union
    hbd).subset ?_
  rintro _ ⟨k, rfl⟩
  by_cases hk : k < n
  · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩))
  · push Not at hk
    refine Or.inr ⟨k - n, ?_⟩
    change iterExp (k - n) (iterExp n z) = iterExp k z
    rw [← iterExp_add, Nat.sub_add_cancel hk]

private lemma exists_expanding_iter_ge_of_mem_stayMidExpSet {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) {c : Itinerary} {z : ℂ} (hz : z ∈ stayMidExpSet c M) :
    ∀ N : ℕ, ∃ n : ℕ, max 1 N ≤ n ∧ etaConst ^ n ≤ ‖deriv (iterExp n) z‖ ∧
      |(iterExp n z).re| < M := by
  have hexists : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ etaConst ^ n ≤ ‖deriv (iterExp n) z‖ ∧
      |(iterExp n z).re| < M := by
    rw [mem_stayMidExpSet_iff] at hz
    intro N
    induction N with
    | zero =>
      refine ⟨0, le_rfl, ?_, hz.2.1⟩
      rw [pow_zero, show iterExp 0 = (fun w : ℂ ↦ w) from rfl, deriv_id'']
      simp
    | succ N ih =>
      obtain ⟨n₀, hn₀_le, hn₀_deriv, hn₀_mid⟩ := ih
      let u : ℂ := iterExp n₀ z
      have hu_esc : ∃ k : ℕ, iterExp k u ∈ closedRightHalfPlane M :=
        exists_iterExp_mem_closedRightHalfPlane_of_unbounded
          (unbounded_shift_orbit hz.2.2.1 n₀) M
      have hu_lo : -Real.exp M ≤ u.re := by
        have hM_exp : M ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
        linarith [(abs_lt.mp hn₀_mid).1]
      obtain ⟨_, j, _, ht_deriv⟩ :=
        exists_norm_deriv_iterExp_ge_eta_pow hN_M hM hu_lo (abs_lt.mp hn₀_mid).2 hu_esc
      let t : ℕ := escapeTime M u + j
      have hn₁_deriv : etaConst ^ (n₀ + t) ≤ ‖deriv (iterExp (n₀ + t)) z‖ := by
        have hchain : deriv (iterExp (n₀ + t)) z =
            deriv (iterExp t) u * deriv (iterExp n₀) z := by
          rw [show iterExp (n₀ + t) = iterExp t ∘ iterExp n₀ by
            ext w; rw [Function.comp_apply, add_comm, iterExp_add]]
          exact ((differentiableAt_iterExp t u).hasDerivAt.comp z
            (differentiableAt_iterExp n₀ z).hasDerivAt).deriv
        rw [hchain, norm_mul, pow_add, mul_comm (etaConst ^ n₀)]
        exact mul_le_mul ht_deriv hn₀_deriv (pow_nonneg etaConst_pos.le n₀)
          ((pow_nonneg etaConst_pos.le t).trans ht_deriv)
      exact ⟨n₀ + t, by omega, hn₁_deriv, hz.2.2.2 (n₀ + t) (by omega) hn₁_deriv⟩
  exact fun N ↦ hexists (max 1 N)

private lemma abs_iterRealExp_zero_sub_ge_one {r q : ℕ} (hne : r ≠ q) :
    1 ≤ |iterRealExp r 0 - iterRealExp q 0| := by
  have hstep : ∀ a b : ℕ, a < b → iterRealExp a 0 + 1 ≤ iterRealExp b 0 := by
    intro a b hab
    have h1 : iterRealExp a 0 + 1 ≤ iterRealExp (a + 1) 0 := by
      rw [iterRealExp_succ]; linarith [Real.add_one_le_exp (iterRealExp a 0)]
    have h2 : iterRealExp (a + 1) 0 ≤ iterRealExp b 0 := by
      rcases eq_or_lt_of_le (by omega : a + 1 ≤ b) with heq | hlt
      · rw [heq]
      · exact (iterRealExp_zero_strictMono hlt).le
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [abs_of_neg (by linarith [hstep r q hlt])]; linarith [hstep r q hlt]
  · rw [abs_of_pos (by linarith [hstep q r hgt])]; linarith [hstep q r hgt]

private noncomputable def whitneyRadius (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (m + 4)

private noncomputable def whitneyCenter (q m : ℕ) (i j : Fin 33) : ℂ :=
  ⟨iterRealExp q 0 - (1 / 2 : ℝ) ^ m + (i.1 : ℝ) * whitneyRadius m,
    -(1 / 2 : ℝ) ^ m + (j.1 : ℝ) * whitneyRadius m⟩

private noncomputable def unifRadius : ℝ :=
  1 / 32

private noncomputable def unifCenter (M : ℝ) (c_n : ℤ) (i : ℕ) (j : Fin 203) : ℂ :=
  ⟨-M + (i : ℝ) / 32, ((2 * c_n - 1 : ℤ) : ℝ) * Real.pi + (j.1 : ℝ) / 32⟩

private def orbitDiskCell (c : Itinerary) (M : ℝ) (n : ℕ) (w₀ : ℂ) (R : ℝ)
    (ε : Option Bool) : Set ℂ :=
  {z ∈ stayMidExpSet c M \ critPreimageSet |
    etaConst ^ n ≤ ‖deriv (iterExp n) z‖ ∧ iterExp n z ∈ diskPiece w₀ R ε}

private lemma ediam_orbitDiskCell_le {c : Itinerary} {M : ℝ} {n : ℕ}
    {w₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hdisj : Disjoint (Metric.ball w₀ (5 * R)) {w : ℂ | ∃ r < n, w = iterExp r 0})
    (ε : Option Bool) :
    Metric.ediam (orbitDiskCell c M n w₀ R ε) ≤ ENNReal.ofReal ((24 * R) / etaConst ^ n) := by
  refine Metric.ediam_le_iff.mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_
  have heta_pos : 0 < etaConst ^ n := pow_pos etaConst_pos n
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (div_nonneg (by linarith) heta_pos.le),
    Complex.dist_eq]
  have hz₁_strip : ∀ r < n, iterExp r z₁ ∈ strip (c r) := fun r _ ↦
    (mem_stayMidExpSet_iff c M z₁).mp hz₁.1.1 |>.1 r
  have hz₂_strip : ∀ r < n, iterExp r z₂ ∈ strip (c r) := fun r _ ↦
    (mem_stayMidExpSet_iff c M z₂).mp hz₂.1.1 |>.1 r
  have hbranch := unique_branch_on_disk_piece hR hdisj c ε hz₁_strip hz₁.2.2 hz₁.2.1
    hz₁_strip hz₁.2.2 hz₂_strip hz₂.2.2
  have hdist_iter : ‖iterExp n z₁ - iterExp n z₂‖ ≤ 2 * R := by
    rw [← Complex.dist_eq]
    linarith [Metric.mem_ball.mp (diskPiece_subset_ball w₀ R ε hz₁.2.2),
      Metric.mem_ball.mp (diskPiece_subset_ball w₀ R ε hz₂.2.2),
      dist_triangle_right (iterExp n z₁) (iterExp n z₂) w₀]
  have hmul : (12 / etaConst ^ n) * ‖iterExp n z₁ - iterExp n z₂‖ ≤
      (12 / etaConst ^ n) * (2 * R) :=
    mul_le_mul_of_nonneg_left hdist_iter (div_nonneg (by norm_num) heta_pos.le)
  have hrew : (12 / etaConst ^ n) * (2 * R) = (24 * R) / etaConst ^ n := by ring
  linarith

private lemma abs_neg_half_pow_add_fin33 (m : ℕ) (j : Fin 33) :
    |-(1 / 2 : ℝ) ^ m + (j.1 : ℝ) * whitneyRadius m| ≤ (1 / 2 : ℝ) ^ m := by
  dsimp [whitneyRadius]
  have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
  have hj32 : (j.1 : ℝ) ≤ 32 := by exact_mod_cast (by omega : j.1 ≤ 32)
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
  have h32 : 32 * (1 / 2 : ℝ) ^ (m + 4) = 2 * (1 / 2 : ℝ) ^ m := by rw [pow_add]; ring
  rw [abs_le]
  constructor <;> nlinarith

private lemma whitney_disj_of_dist_ge {q m n : ℕ} (hm : 2 ≤ m) {i j : Fin 33}
    (hdist : 5 * whitneyRadius m ≤ dist (whitneyCenter q m i j) (iterRealExp q 0 : ℂ)) :
    Disjoint (Metric.ball (whitneyCenter q m i j) (5 * whitneyRadius m))
      {w : ℂ | ∃ r < n, w = iterExp r 0} := by
  rw [Set.disjoint_left]
  rintro u hu ⟨r, _, rfl⟩
  rw [← Complex.ofReal_zero, iterExp_ofReal, Metric.mem_ball] at hu
  by_cases hrq : r = q
  · subst hrq; rw [dist_comm] at hu; linarith
  · have hrad : whitneyRadius m ≤ 1 / 64 := by
      dsimp [whitneyRadius]
      have hpow : (1 / 2 : ℝ) ^ (m + 4) ≤ (1 / 2 : ℝ) ^ 6 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      norm_num at hpow ⊢; exact hpow
    have hw₀_re : |(whitneyCenter q m i j).re - iterRealExp q 0| ≤ (1 / 2 : ℝ) ^ m := by
      simpa [whitneyCenter, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        abs_neg_half_pow_add_fin33 m i
    have hw₀_im : |(whitneyCenter q m i j).im| ≤ (1 / 2 : ℝ) ^ m := abs_neg_half_pow_add_fin33 m j
    have hm_le : (1 / 2 : ℝ) ^ m ≤ 1 / 4 := by
      have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      norm_num at hpow ⊢; exact hpow
    have hnorm_w₀ : dist (whitneyCenter q m i j) (iterRealExp q 0 : ℂ) ≤ 1 / 2 := by
      rw [Complex.dist_eq]
      have htri :=
        Complex.norm_le_abs_re_add_abs_im (whitneyCenter q m i j - (iterRealExp q 0 : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
        sub_zero] at htri
      linarith
    have hsep : (1 : ℝ) ≤ dist (iterRealExp r 0 : ℂ) (iterRealExp q 0 : ℂ) := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact abs_iterRealExp_zero_sub_ge_one hrq
    linarith [dist_triangle (iterRealExp r 0 : ℂ) (whitneyCenter q m i j) (iterRealExp q 0 : ℂ)]

private lemma unif_disj_of_dist_ge {M : ℝ} {N_M : ℕ} (hM : M = iterRealExp N_M 0)
    (hM_pos : 0 < M) {c_n : ℤ} {n : ℕ}
    {i : Fin (Nat.ceil (64 * M) + 1)} {j : Fin 203}
    (hdist : ∀ q ≤ N_M, 5 * unifRadius ≤ dist (unifCenter M c_n i.1 j) (iterRealExp q 0 : ℂ)) :
    Disjoint (Metric.ball (unifCenter M c_n i.1 j) (5 * unifRadius))
      {w : ℂ | ∃ r < n, w = iterExp r 0} := by
  rw [Set.disjoint_left]
  rintro u hu ⟨r, _, rfl⟩
  rw [← Complex.ofReal_zero, iterExp_ofReal, Metric.mem_ball] at hu
  by_cases hr : r ≤ N_M
  · have h5 := hdist r hr; rw [dist_comm] at hu; linarith
  · push Not at hr
    have hr_ge : Real.exp M ≤ iterRealExp r 0 := by
      have h1 : iterRealExp (N_M + 1) 0 ≤ iterRealExp r 0 := by
        rcases eq_or_lt_of_le (by omega : N_M + 1 ≤ r) with heq | hlt
        · rw [heq]
        · exact (iterRealExp_zero_strictMono hlt).le
      rwa [iterRealExp_succ, ← hM] at h1
    have hM_exp : M + 1 ≤ Real.exp M := Real.add_one_le_exp M
    have hi_lt : (i.1 : ℝ) < 64 * M + 1 := by
      have hi1 : (i.1 : ℝ) ≤ (Nat.ceil (64 * M) : ℝ) := by
        exact_mod_cast (by omega : i.1 ≤ Nat.ceil (64 * M))
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 64 * M)]
    have hw₀_re : (unifCenter M c_n i.1 j).re < M + 1 / 32 := by
      dsimp [unifCenter]; linarith
    have hre_diff : (iterRealExp r 0 : ℂ).re - (unifCenter M c_n i.1 j).re < 5 / 32 := by
      have h1 : (iterRealExp r 0 : ℂ).re - (unifCenter M c_n i.1 j).re ≤
          ‖(iterRealExp r 0 : ℂ) - unifCenter M c_n i.1 j‖ := by
        simpa using Complex.re_le_norm ((iterRealExp r 0 : ℂ) - unifCenter M c_n i.1 j)
      rw [← Complex.dist_eq] at h1
      dsimp [unifRadius] at hu
      linarith
    simp only [Complex.ofReal_re] at hre_diff
    linarith

private lemma nearest_grid_bound (a L u : ℝ) (hua : a ≤ u) (huL : u ≤ a + L)
    {h : ℝ} (hh : 0 < h) {K : ℕ} (hK : L / h + 1 / 2 < (K : ℝ)) :
    ∃ i : Fin K, |u - (a + (i.1 : ℝ) * h)| ≤ h / 2 := by
  let t : ℝ := (u - a) / h
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hua) hh.le
  have htL : t ≤ L / h := div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr huL) hh.le
  let k : ℕ := Nat.floor (t + 1 / 2)
  have h1 : (k : ℝ) ≤ t + 1 / 2 := Nat.floor_le (by linarith)
  have h2 : t + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one (t + 1 / 2)
  refine ⟨⟨k, Nat.cast_lt.mp (h1.trans_lt (by linarith))⟩, ?_⟩
  have hdiff : |t - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have heq : u - (a + (k : ℝ) * h) = (t - (k : ℝ)) * h := by
    dsimp [t]; field_simp [hh.ne']; ring
  rw [heq, abs_mul, abs_of_pos hh]
  nlinarith

private lemma dist_lt_of_re_im_le {w c : ℂ} {R : ℝ} (hR : 0 < R)
    (hre : |w.re - c.re| ≤ R / 2) (him : |w.im - c.im| ≤ R / 2) : dist w c < R := by
  rw [Complex.dist_eq]
  refine lt_of_pow_lt_pow_left₀ 2 hR.le ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  have h1 : (w.re - c.re) ^ 2 ≤ (R / 2) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hre 2
  have h2 : (w.im - c.im) ^ 2 ≤ (R / 2) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) him 2
  simp only [Complex.sub_re, Complex.sub_im]
  nlinarith [sq_pos_of_pos hR]

private abbrev StageIndex (N : ℕ) (M : ℝ) (N_M : ℕ) : Type :=
  ({n : ℕ // max 1 N ≤ n} × Fin (N_M + 1) × {m : ℕ // 2 ≤ m} × Fin 33 × Fin 33 ×
    Option Bool) ⊕
  ({n : ℕ // max 1 N ≤ n} × Fin (Nat.ceil (64 * M) + 1) × Fin 203 × Option Bool)

private noncomputable def stageCover (c : Itinerary) (M : ℝ) (N_M : ℕ) (N : ℕ)
    (idx : StageIndex N M N_M) : Set ℂ :=
  match idx with
  | Sum.inl (n, q, m, i, j, ε) =>
    if 5 * whitneyRadius m.1 ≤ dist (whitneyCenter q.1 m.1 i j) (iterRealExp q.1 0 : ℂ) then
      orbitDiskCell c M n.1 (whitneyCenter q.1 m.1 i j) (whitneyRadius m.1) ε
    else ∅
  | Sum.inr (n, i, j, ε) =>
    if ∀ q ≤ N_M, 5 * unifRadius ≤ dist (unifCenter M (c n.1) i.1 j) (iterRealExp q 0 : ℂ) then
      orbitDiskCell c M n.1 (unifCenter M (c n.1) i.1 j) unifRadius ε
    else ∅

private lemma ediam_orbitDiskCell_le_stage {c : Itinerary} {M : ℝ} {n N : ℕ}
    (hNn : N ≤ n) {w₀ : ℂ} {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hdisj : Disjoint (Metric.ball w₀ (5 * R)) {w : ℂ | ∃ r < n, w = iterExp r 0})
    (ε : Option Bool) :
    Metric.ediam (orbitDiskCell c M n w₀ R ε) ≤ ENNReal.ofReal (24 / etaConst ^ N) := by
  refine (ediam_orbitDiskCell_le hR hdisj ε).trans (ENNReal.ofReal_le_ofReal ?_)
  have heta : etaConst ^ N ≤ etaConst ^ n := pow_le_pow_right₀ one_lt_etaConst.le hNn
  calc (24 * R) / etaConst ^ n ≤ 24 / etaConst ^ n :=
      div_le_div_of_nonneg_right (by linarith) (pow_pos etaConst_pos n).le
    _ ≤ 24 / etaConst ^ N := div_le_div_of_nonneg_left (by norm_num) (pow_pos etaConst_pos N) heta

private lemma ediam_stageCover_le {c : Itinerary} {M : ℝ} {N_M : ℕ} (_hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (N : ℕ) (idx : StageIndex N M N_M) :
    Metric.ediam (stageCover c M N_M N idx) ≤ ENNReal.ofReal (24 / etaConst ^ N) := by
  have hM_pos : 0 < M := by
    rw [hM]; exact (iterRealExp_zero_pos (N_M - 1)).trans_eq (by congr 1; omega)
  rcases idx with ⟨n, q, m, i, j, ε⟩ | ⟨n, i, j, ε⟩ <;>
    dsimp [stageCover] <;> split_ifs with hdist
  · exact ediam_orbitDiskCell_le_stage (R := whitneyRadius m.1)
      (le_trans (le_max_right 1 N) n.2)
      (by dsimp [whitneyRadius]; positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) (whitney_disj_of_dist_ge m.2 hdist) ε
  · simp
  · exact ediam_orbitDiskCell_le_stage (R := unifRadius)
      (le_trans (le_max_right 1 N) n.2)
      (by dsimp [unifRadius]; norm_num) (by dsimp [unifRadius]; norm_num)
      (unif_disj_of_dist_ge hM hM_pos hdist) ε
  · simp

private lemma stayMidExpSet_diff_subset_stageCover {c : Itinerary} {M : ℝ} {N_M : ℕ}
    (hN_M : 4 ≤ N_M) (hM : M = iterRealExp N_M 0) (N : ℕ) :
    stayMidExpSet c M \ critPreimageSet ⊆ ⋃ idx, stageCover c M N_M N idx := by
  intro z ⟨hz_stay, hz_ncrit⟩
  obtain ⟨n, hn_ge, hn_deriv, hn_mid⟩ :=
    exists_expanding_iter_ge_of_mem_stayMidExpSet hN_M hM hz_stay N
  let w : ℂ := iterExp n z
  have hw_strip : w ∈ strip (c n) := ((mem_stayMidExpSet_iff c M z).mp hz_stay).1 n
  let ε : Option Bool :=
    if w.im = 0 then none else if 0 < w.im then some true else some false
  have hε_sign :
      match ε with
      | none => w.im = 0
      | some true => 0 < w.im
      | some false => w.im < 0 := by
    dsimp [ε]; split_ifs with h0 hp
    · exact h0
    · exact hp
    · exact lt_of_le_of_ne (not_lt.mp hp) h0
  by_cases hnear : ∃ q ≤ N_M, dist w (iterRealExp q 0 : ℂ) < 1 / 4
  · obtain ⟨q, hq_le, hq_dist⟩ := hnear
    have hne_crit : w ≠ (iterRealExp q 0 : ℂ) := fun heq ↦ hz_ncrit
      ((mem_critPreimageSet_iff z).mpr ⟨n, q, heq.trans (iterExp_ofReal q 0).symm⟩)
    obtain ⟨m, hm_lo, hm_hi⟩ := Dynamics.exists_pow_le_and_lt_pow (r := 1 / 2)
      (by norm_num) (by norm_num) (dist_pos.mpr hne_crit) (hq_dist.trans (by norm_num))
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt
      push Not at hlt
      have hpow : (1 / 2 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ (m + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      norm_num at hpow; linarith
    have hre_bound : |w.re - iterRealExp q 0| ≤ (1 / 2 : ℝ) ^ m := by
      have h1 : |w.re - iterRealExp q 0| ≤ ‖w - (iterRealExp q 0 : ℂ)‖ := by
        simpa using Complex.abs_re_le_norm (w - (iterRealExp q 0 : ℂ))
      rw [← Complex.dist_eq] at h1; exact h1.trans hm_hi.le
    have him_bound : |w.im| ≤ (1 / 2 : ℝ) ^ m := by
      have h1 : |w.im| ≤ ‖w - (iterRealExp q 0 : ℂ)‖ := by
        simpa using Complex.abs_im_le_norm (w - (iterRealExp q 0 : ℂ))
      rw [← Complex.dist_eq] at h1; exact h1.trans hm_hi.le
    have hrad_pos : 0 < whitneyRadius m := by dsimp [whitneyRadius]; positivity
    have hK_33 : (2 * (1 / 2 : ℝ) ^ m) / whitneyRadius m + 1 / 2 < (33 : ℝ) := by
      dsimp [whitneyRadius]
      rw [show (1 / 2 : ℝ) ^ (m + 4) = (1 / 2 : ℝ) ^ m * (1 / 16 : ℝ) by rw [pow_add]; norm_num]
      have hp : (1 / 2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hp]; norm_num
    obtain ⟨i, hi⟩ := nearest_grid_bound (iterRealExp q 0 - (1 / 2 : ℝ) ^ m) (2 * (1 / 2 : ℝ) ^ m)
      w.re (by linarith [(abs_le.mp hre_bound).1]) (by linarith [(abs_le.mp hre_bound).2])
      hrad_pos hK_33
    obtain ⟨j, hj⟩ := nearest_grid_bound (-(1 / 2 : ℝ) ^ m) (2 * (1 / 2 : ℝ) ^ m)
      w.im (by linarith [(abs_le.mp him_bound).1]) (by linarith [(abs_le.mp him_bound).2])
      hrad_pos hK_33
    have hball_w : dist w (whitneyCenter q m i j) < whitneyRadius m :=
      dist_lt_of_re_im_le hrad_pos (by simpa [whitneyCenter, add_assoc] using hi)
        (by simpa [whitneyCenter] using hj)
    have hdist_5R : 5 * whitneyRadius m ≤ dist (whitneyCenter q m i j) (iterRealExp q 0 : ℂ) := by
      have h8R : 8 * whitneyRadius m ≤ dist w (iterRealExp q 0 : ℂ) := by
        have h8 : 8 * whitneyRadius m = (1 / 2 : ℝ) ^ (m + 1) := by
          dsimp [whitneyRadius]; rw [pow_add, pow_add]; norm_num; ring
        linarith
      linarith [dist_triangle w (whitneyCenter q m i j) (iterRealExp q 0 : ℂ),
        dist_comm w (whitneyCenter q m i j)]
    refine Set.mem_iUnion.mpr
      ⟨Sum.inl (⟨n, hn_ge⟩, ⟨q, Nat.lt_succ_of_le hq_le⟩, ⟨m, hm_ge2⟩, i, j, ε), ?_⟩
    dsimp [stageCover]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdist_5R h)]
    refine ⟨⟨hz_stay, hz_ncrit⟩, hn_deriv, ?_⟩
    rw [mem_diskPiece_iff]; exact ⟨hball_w, hε_sign⟩
  · push Not at hnear
    have hrad_pos : 0 < unifRadius := by dsimp [unifRadius]; norm_num
    have hK1 : (2 * M) / unifRadius + 1 / 2 < ((Nat.ceil (64 * M) + 1 : ℕ) : ℝ) := by
      dsimp [unifRadius]; push_cast; linarith [Nat.le_ceil (64 * M)]
    obtain ⟨i, hi⟩ := nearest_grid_bound (-M) (2 * M) w.re
      (by linarith [(abs_lt.mp hn_mid).1]) (by linarith [(abs_lt.mp hn_mid).2]) hrad_pos hK1
    have hK2 : (2 * Real.pi) / unifRadius + 1 / 2 < (203 : ℝ) := by
      dsimp [unifRadius]; linarith [Real.pi_lt_d2]
    rw [mem_strip_iff] at hw_strip
    have him_hi : w.im ≤ ((2 * c n - 1 : ℤ) : ℝ) * Real.pi + 2 * Real.pi := by
      have : ((2 * c n + 1 : ℤ) : ℝ) * Real.pi =
          ((2 * c n - 1 : ℤ) : ℝ) * Real.pi + 2 * Real.pi := by push_cast; ring
      linarith [hw_strip.2]
    obtain ⟨j, hj⟩ := nearest_grid_bound (((2 * c n - 1 : ℤ) : ℝ) * Real.pi) (2 * Real.pi) w.im
      hw_strip.1.le him_hi hrad_pos hK2
    have hball_w : dist w (unifCenter M (c n) i.1 j) < unifRadius :=
      dist_lt_of_re_im_le hrad_pos
        (by simpa [unifCenter, unifRadius, div_eq_mul_inv] using hi)
        (by simpa [unifCenter, unifRadius, div_eq_mul_inv] using hj)
    have hdist_5R : ∀ q ≤ N_M,
        5 * unifRadius ≤ dist (unifCenter M (c n) i.1 j) (iterRealExp q 0 : ℂ) := by
      intro q hq
      have hq4 := hnear q hq
      have htri := dist_triangle w (unifCenter M (c n) i.1 j) (iterRealExp q 0 : ℂ)
      rw [dist_comm w (unifCenter M (c n) i.1 j)] at htri hball_w
      dsimp [unifRadius] at hball_w ⊢
      linarith
    refine Set.mem_iUnion.mpr ⟨Sum.inr (⟨n, hn_ge⟩, i, j, ε), ?_⟩
    dsimp [stageCover]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdist_5R h)]
    refine ⟨⟨hz_stay, hz_ncrit⟩, hn_deriv, ?_⟩
    rw [mem_diskPiece_iff]; exact ⟨hball_w, hε_sign⟩

private lemma nat_pow_rpow_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (d : ℝ) :
    (x ^ k) ^ d = (x ^ d) ^ k := by
  rw [← Real.rpow_natCast x k, ← Real.rpow_mul hx, mul_comm (k : ℝ) d, Real.rpow_mul hx,
    Real.rpow_natCast]

private lemma inv_pow_rpow_eq {x : ℝ} (hx : 0 < x) (k : ℕ) (d : ℝ) :
    ((x ^ k)⁻¹) ^ d = (x ^ (-d)) ^ k := by
  rw [Real.inv_rpow (pow_pos hx k).le, nat_pow_rpow_eq hx.le k d, ← inv_pow,
    ← Real.rpow_neg hx.le]

private lemma orbitDiskCell_ediam_rpow_le {c : Itinerary} {M : ℝ} {n : ℕ}
    {w₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hdisj : Disjoint (Metric.ball w₀ (5 * R)) {w : ℂ | ∃ r < n, w = iterExp r 0})
    (ε : Option Bool) {d : ℝ} (hd0 : 0 < d) :
    Metric.ediam (orbitDiskCell c M n w₀ R ε) ^ d ≤
      ENNReal.ofReal ((24 * R) ^ d) * ENNReal.ofReal (etaConst ^ (-d)) ^ n := by
  have hrpow := ENNReal.rpow_le_rpow
    (ediam_orbitDiskCell_le (c := c) (M := M) hR hdisj ε) hd0.le
  rw [ENNReal.ofReal_rpow_of_nonneg
      (div_nonneg (by positivity) (pow_pos etaConst_pos n).le) hd0.le,
    div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr (pow_pos etaConst_pos n).le),
    inv_pow_rpow_eq etaConst_pos n d, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (Real.rpow_nonneg etaConst_pos.le (-d))] at hrpow
  exact hrpow

private lemma tsum_stageCover_le {c : Itinerary} {M : ℝ} {N_M : ℕ} (_hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) {d : ℝ} (hd0 : 0 < d) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ N : ℕ,
        (∑' idx : StageIndex N M N_M, Metric.ediam (stageCover c M N_M N idx) ^ d) ≤ B := by
  have hM_pos : 0 < M := by
    rw [hM]; exact (iterRealExp_zero_pos (N_M - 1)).trans_eq (by congr 1; omega)
  let r₁ : ℝ≥0∞ := ENNReal.ofReal (etaConst ^ (-d))
  let r₂ : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ d)
  have hr₁_lt : r₁ < 1 := ENNReal.ofReal_lt_one.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_etaConst (neg_lt_zero.mpr hd0))
  have hr₂_lt : r₂ < 1 := ENNReal.ofReal_lt_one.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) hd0)
  have hgeom₁_ne : (1 - r₁)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr₁_lt).ne'
  have hgeom₂_ne : (1 - r₂)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr₂_lt).ne'
  let C_w : ℝ≥0∞ :=
    ENNReal.ofReal ((24 : ℝ) ^ d) * ((N_M + 1) * 33 * 33 * 3 : ℕ) * (1 - r₂)⁻¹ * (1 - r₁)⁻¹
  let C_u : ℝ≥0∞ :=
    ENNReal.ofReal ((24 * unifRadius) ^ d) * ((Nat.ceil (64 * M) + 1) * 203 * 3 : ℕ) * (1 - r₁)⁻¹
  refine ⟨C_w + C_u, ENNReal.add_ne_top.mpr ⟨
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.natCast_ne_top _)) hgeom₂_ne) hgeom₁_ne,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))
      hgeom₁_ne⟩, fun N ↦ ?_⟩
  rw [CompleteLattice.summable.tsum_sum CompleteLattice.summable]
  refine add_le_add ?_ ?_
  · let f_w : ℕ → ℕ → ℝ≥0∞ := fun n m ↦ ENNReal.ofReal ((24 : ℝ) ^ d) * r₂ ^ m * r₁ ^ n
    have hcell_le : ∀ idx : {n : ℕ // max 1 N ≤ n} × Fin (N_M + 1) × {m : ℕ // 2 ≤ m} ×
        Fin 33 × Fin 33 × Option Bool,
        Metric.ediam (stageCover c M N_M N (Sum.inl idx)) ^ d ≤ f_w idx.1.1 idx.2.2.1.1 := by
      rintro ⟨n, q, m, i, j, ε⟩
      dsimp [stageCover]
      split_ifs with hdist
      · have hcell := orbitDiskCell_ediam_rpow_le (c := c) (M := M) (n := n.1)
          (by dsimp [whitneyRadius]; positivity) (whitney_disj_of_dist_ge m.2 hdist) ε hd0
        have hdecomp : (24 * whitneyRadius m.1) ^ d =
            (24 : ℝ) ^ d * ((1 / 2 : ℝ) ^ d) ^ (m.1 + 4) := by
          rw [Real.mul_rpow (by norm_num) (by dsimp [whitneyRadius]; positivity)]
          dsimp [whitneyRadius]; rw [nat_pow_rpow_eq (by norm_num) (m.1 + 4) d]
        rw [hdecomp, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity)] at hcell
        have hr₂_pow : r₂ ^ (m.1 + 4) ≤ r₂ ^ m.1 :=
          pow_le_pow_of_le_one zero_le hr₂_lt.le (by omega)
        refine hcell.trans ?_; dsimp [f_w]; gcongr
      · simp [ENNReal.zero_rpow_of_pos hd0]
    calc (∑' idx, Metric.ediam (stageCover c M N_M N (Sum.inl idx)) ^ d)
        ≤ ∑' idx, f_w idx.1.1 idx.2.2.1.1 := tsum_le_tsum hcell_le
      _ = ∑' (n : {n : ℕ // max 1 N ≤ n}),
            ((N_M + 1 : ℕ) : ℝ≥0∞) *
            (∑' (m : {m : ℕ // 2 ≤ m}), (3267 : ℝ≥0∞) * f_w n.1 m.1) := by
          simp only [tsum_prod', tsum_fintype, Finset.sum_const, Finset.card_univ,
            Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_bool,
            nsmul_eq_mul, Nat.cast_mul]
          refine tsum_congr fun n ↦ congrArg _ (tsum_congr fun m ↦ ?_)
          norm_num
      _ ≤ ∑' (n : ℕ), ((N_M + 1 : ℕ) : ℝ≥0∞) * (∑' (m : ℕ), (3267 : ℝ≥0∞) * f_w n m) :=
          (tsum_comp_le_tsum_of_injective Subtype.coe_injective
            (fun n ↦ ((N_M + 1 : ℕ) : ℝ≥0∞) *
              ∑' (m : {m : ℕ // 2 ≤ m}), (3267 : ℝ≥0∞) * f_w n m.1)).trans
            (tsum_le_tsum fun n ↦ mul_le_mul_of_nonneg_left
              (tsum_comp_le_tsum_of_injective Subtype.coe_injective
                (fun m ↦ (3267 : ℝ≥0∞) * f_w n m)) zero_le)
      _ = C_w := by
          simp only [f_w, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
          dsimp [C_w]; push_cast; ring
  · let f_u : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((24 * unifRadius) ^ d) * r₁ ^ n
    have hcell_le : ∀ idx : {n : ℕ // max 1 N ≤ n} × Fin (Nat.ceil (64 * M) + 1) × Fin 203 ×
        Option Bool,
        Metric.ediam (stageCover c M N_M N (Sum.inr idx)) ^ d ≤ f_u idx.1.1 := by
      rintro ⟨n, i, j, ε⟩
      dsimp [stageCover]
      split_ifs with hdist
      · exact orbitDiskCell_ediam_rpow_le (c := c) (M := M)
          (by dsimp [unifRadius]; norm_num) (unif_disj_of_dist_ge hM hM_pos hdist) ε hd0
      · simp [ENNReal.zero_rpow_of_pos hd0]
    calc (∑' idx, Metric.ediam (stageCover c M N_M N (Sum.inr idx)) ^ d)
        ≤ ∑' idx, f_u idx.1.1 := tsum_le_tsum hcell_le
      _ = ∑' (n : {n : ℕ // max 1 N ≤ n}),
            ((Nat.ceil (64 * M) + 1 : ℕ) : ℝ≥0∞) * ((609 : ℝ≥0∞) * f_u n.1) := by
          simp only [tsum_prod', tsum_fintype, Finset.sum_const, Finset.card_univ,
            Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_bool,
            nsmul_eq_mul, Nat.cast_mul]
          refine tsum_congr fun n ↦ ?_
          norm_num; ring
      _ ≤ ∑' (n : ℕ), ((Nat.ceil (64 * M) + 1 : ℕ) : ℝ≥0∞) * ((609 : ℝ≥0∞) * f_u n) :=
          tsum_comp_le_tsum_of_injective Subtype.coe_injective
            (fun n ↦ ((Nat.ceil (64 * M) + 1 : ℕ) : ℝ≥0∞) * ((609 : ℝ≥0∞) * f_u n))
      _ = C_u := by
          simp only [f_u, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
          dsimp [C_u]; push_cast; ring

/-- Points in `stayMidExpSet c M` have Hausdorff dimension `0` for `M = iterRealExp N_M 0`
(`4 ≤ N_M`). -/
theorem dimH_stayMidExpSet_eq_zero {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (c : Itinerary) :
    dimH (stayMidExpSet c M) = 0 := by
  have hsub : stayMidExpSet c M ⊆ (stayMidExpSet c M \ critPreimageSet) ∪ critPreimageSet :=
    fun z hz ↦ by by_cases h : z ∈ critPreimageSet <;> [exact Or.inr h; exact Or.inl ⟨hz, h⟩]
  have hzero_diff : dimH (stayMidExpSet c M \ critPreimageSet) = 0 := by
    have hle_all : ∀ d : ℝ, 0 < d → d < 1 →
        dimH (stayMidExpSet c M \ critPreimageSet) ≤ ENNReal.ofReal d := by
      intro d hd0 _
      obtain ⟨B, hB_ne, hsum⟩ := tsum_stageCover_le (c := c) hN_M hM hd0
      have hr : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (24 / etaConst ^ N)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun N : ℕ ↦ 24 * (etaConst⁻¹) ^ N) atTop (𝓝 (24 * 0)) :=
          tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
            (inv_nonneg.mpr etaConst_pos.le) (inv_lt_one_of_one_lt₀ one_lt_etaConst))
        rw [mul_zero] at h0
        rw [show (fun N : ℕ ↦ ENNReal.ofReal (24 / etaConst ^ N)) =
            (fun N : ℕ ↦ ENNReal.ofReal (24 * (etaConst⁻¹) ^ N)) by
          ext N; rw [div_eq_mul_inv, inv_pow]]
        have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
        rwa [ENNReal.ofReal_zero] at hcomp
      exact Dynamics.dimH_le_of_forall_ediam_le_tsum hd0.le hr (stageCover c M N_M) hB_ne
        (ediam_stageCover_le hN_M hM) (stayMidExpSet_diff_subset_stageCover hN_M hM) hsum
    by_contra hne
    by_cases htop : dimH (stayMidExpSet c M \ critPreimageSet) = ⊤
    · have hhalf := hle_all (1 / 2) (by norm_num) (by norm_num)
      rw [htop] at hhalf; exact absurd hhalf (by simp)
    · have htoReal_pos : 0 < (dimH (stayMidExpSet c M \ critPreimageSet)).toReal :=
        ENNReal.toReal_pos hne htop
      let d : ℝ := min (1 / 2) ((dimH (stayMidExpSet c M \ critPreimageSet)).toReal / 2)
      have hle := hle_all d (lt_min (by norm_num) (half_pos htoReal_pos))
        ((min_le_left _ _).trans_lt (by norm_num))
      have hlt : ENNReal.ofReal d < dimH (stayMidExpSet c M \ critPreimageSet) := by
        rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff htoReal_pos).mpr
          ((min_le_right _ _).trans_lt (half_lt_self htoReal_pos))
      exact not_le_of_gt hlt hle
  refine le_zero_iff.mp ?_
  calc dimH (stayMidExpSet c M)
      ≤ dimH ((stayMidExpSet c M \ critPreimageSet) ∪ critPreimageSet) := dimH_mono hsub
    _ = max (dimH (stayMidExpSet c M \ critPreimageSet)) (dimH critPreimageSet) := dimH_union _ _
    _ = 0 := by simp [hzero_diff, dimH_critPreimageSet_eq_zero]

/-! ### Good Itinerary Set -/

/-- The full-dimension good subset `goodItinerarySet c M` of `itinerarySet c`, obtained by
removing bounded orbits, `critPreimageSet`, and all forward preimages of `stayMidExpSet`. -/
noncomputable def goodItinerarySet (c : Itinerary) (M : ℝ) : Set ℂ :=
  itinerarySet c \
    (itineraryBoundedSet c ∪ critPreimageSet ∪
      (⋃ k : ℕ, (iterExp k) ⁻¹' stayMidExpSet (shiftItinerary^[k] c) M))

lemma goodItinerarySet_def (c : Itinerary) (M : ℝ) :
    goodItinerarySet c M =
      itinerarySet c \
        (itineraryBoundedSet c ∪ critPreimageSet ∪
          (⋃ k : ℕ, (iterExp k) ⁻¹' stayMidExpSet (shiftItinerary^[k] c) M)) := by
  unfold goodItinerarySet
  rfl

@[simp]
lemma mem_goodItinerarySet_iff (c : Itinerary) (M : ℝ) (z : ℂ) :
    z ∈ goodItinerarySet c M ↔
      (∀ n : ℕ, iterExp n z ∈ strip (c n)) ∧
      ¬ Bornology.IsBounded (Set.range fun n ↦ iterExp n z) ∧
      z ∉ critPreimageSet ∧
      ∀ k : ℕ, iterExp k z ∉ stayMidExpSet (shiftItinerary^[k] c) M := by
  unfold goodItinerarySet
  rw [Set.mem_sdiff]
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_preimage, mem_itinerarySet_iff,
    itineraryBoundedSet_def]
  refine ⟨fun ⟨hc, hnot⟩ ↦ ⟨hc, fun h ↦ hnot (Or.inl (Or.inl ⟨hc, h⟩)),
      fun h ↦ hnot (Or.inl (Or.inr h)), fun k h ↦ hnot (Or.inr ⟨k, h⟩)⟩,
    fun ⟨hc, hbd, hcrit, hstay⟩ ↦ ⟨hc, ?_⟩⟩
  rintro ((⟨_, hbd'⟩ | hcrit') | ⟨k, hstay'⟩)
  · exact hbd hbd'
  · exact hcrit hcrit'
  · exact hstay k hstay'

lemma goodItinerarySet_subset_itinerarySet (c : Itinerary) (M : ℝ) :
    goodItinerarySet c M ⊆ itinerarySet c := fun _ hz ↦ by
  rw [goodItinerarySet_def] at hz; exact hz.1

lemma exp_mem_goodItinerarySet_shift {c : Itinerary} {M : ℝ} {z : ℂ}
    (hz : z ∈ goodItinerarySet c M) :
    Complex.exp z ∈ goodItinerarySet (shiftItinerary c) M := by
  rw [mem_goodItinerarySet_iff] at hz ⊢
  refine ⟨fun n ↦ ?_, unbounded_shift_orbit hz.2.1 1,
    not_mem_critPreimageSet_exp hz.2.2.1, fun k ↦ ?_⟩
  · rw [shiftItinerary_apply, ← iterExp_succ']; exact hz.1 (n + 1)
  · rw [← iterExp_succ', ← Function.iterate_succ_apply shiftItinerary k c]; exact hz.2.2.2 (k + 1)

lemma iterExp_mem_goodItinerarySet_shift {c : Itinerary} {M : ℝ} {z : ℂ}
    (hz : z ∈ goodItinerarySet c M) (k : ℕ) :
    iterExp k z ∈ goodItinerarySet (shiftItinerary^[k] c) M := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    rw [iterExp_succ, Function.iterate_succ_apply']
    exact exp_mem_goodItinerarySet_shift ih

lemma not_mem_critPreimageSet_of_mem_goodItinerarySet {c : Itinerary} {M : ℝ} {z : ℂ}
    (hz : z ∈ goodItinerarySet c M) :
    ∀ m r : ℕ, iterExp m z ≠ iterExp r 0 := fun m r heq ↦
  ((mem_goodItinerarySet_iff c M z).mp hz).2.2.1 ((mem_critPreimageSet_iff z).mpr ⟨m, r, heq⟩)

/-- Removing the zero-dimensional exceptional orbits preserves the Hausdorff dimension of
`itinerarySet c`. -/
theorem dimH_goodItinerarySet_eq {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (c : Itinerary) :
    dimH (goodItinerarySet c M) = dimH (itinerarySet c) := by
  refine le_antisymm (dimH_mono (goodItinerarySet_subset_itinerarySet c M)) ?_
  let E : Set ℂ :=
    itineraryBoundedSet c ∪ critPreimageSet ∪
      (⋃ k : ℕ, (iterExp k) ⁻¹' stayMidExpSet (shiftItinerary^[k] c) M)
  have hsub : itinerarySet c ⊆ goodItinerarySet c M ∪ E := fun z hz ↦ by
    by_cases hE : z ∈ E
    · exact Or.inr hE
    · exact Or.inl (by rw [goodItinerarySet_def]; exact ⟨hz, hE⟩)
  have hE_zero : dimH E = 0 := by
    have hstay_zero :
        dimH (⋃ k : ℕ, (iterExp k) ⁻¹' stayMidExpSet (shiftItinerary^[k] c) M) = 0 := by
      rw [dimH_iUnion]
      exact le_antisymm (iSup_le fun k ↦
        (dimH_preimage_iterExp_le k _).trans (dimH_stayMidExpSet_eq_zero hN_M hM _).le) zero_le
    dsimp [E]
    rw [dimH_union, dimH_union, dimH_itineraryBoundedSet_eq_zero c, dimH_critPreimageSet_eq_zero,
      hstay_zero]
    simp
  calc dimH (itinerarySet c)
      ≤ dimH (goodItinerarySet c M ∪ E) := dimH_mono hsub
    _ = max (dimH (goodItinerarySet c M)) (dimH E) := dimH_union _ _
    _ = dimH (goodItinerarySet c M) := by simp [hE_zero]

/-- Every point of `goodItinerarySet c M ∩ midStrip M` exits `midStrip M` at some iterate `m ≥ 1`
satisfying `etaConst ^ m ≤ ‖deriv (iterExp m) z‖`. -/
theorem exists_exit_of_mem_goodItinerarySet_inter_midStrip {M : ℝ} {c : Itinerary} {z : ℂ}
    (hz : z ∈ goodItinerarySet c M ∩ midStrip M) :
    ∃ m : ℕ, 1 ≤ m ∧ etaConst ^ m ≤ ‖deriv (iterExp m) z‖ ∧ M ≤ |(iterExp m z).re| := by
  have hz_good := (mem_goodItinerarySet_iff c M z).mp hz.1
  have hnot : z ∉ stayMidExpSet c M := by simpa using hz_good.2.2.2 0
  rw [mem_stayMidExpSet_iff] at hnot
  by_contra hnone
  push Not at hnone
  exact hnot ⟨hz_good.1, (mem_midStrip_iff M z).mp hz.2, hz_good.2.1, hnone⟩

end Papers.arxiv_2608_16445

