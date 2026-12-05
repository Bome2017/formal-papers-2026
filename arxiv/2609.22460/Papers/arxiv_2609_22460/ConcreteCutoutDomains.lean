module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Crouzeix, Anne Greenbaum, "Update
   to: Spectral sets: Numerical range and beyond", arXiv:2609.22460,
   https://arxiv.org/abs/2609.22460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22460.CutoutRegions

import TauCeti.Analysis.Contour.Cycle.Circle
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy

/-!
# Concrete Multi-Disk and Eccentric Single-Disk Cutout Domains

This module instantiates `Complex.RectifiableBoundaryDomain` on concrete multi-disk and eccentric
single-disk circular cutout domains `Complex.diskMultiCutout` and `Complex.eccentricDiskCutout`,
eliminating any residual abstract boundary assumption for Sections 4.2 and 4.4 of Michel Crouzeix
and Anne Greenbaum, *Update to: Spectral sets: Numerical range and beyond* (`arXiv:2609.22460`).

## Main declarations

- `Papers.arxiv_2609_22460.Complex.diskMultiCutout` and
  `Papers.arxiv_2609_22460.Complex.closedDiskMultiCutout`: open disk $D(c, R_0)$ with $m$
  cutout disks removed, and its closure.
- `Papers.arxiv_2609_22460.Complex.closure_diskMultiCutout_eq` and
  `Papers.arxiv_2609_22460.Complex.frontier_diskMultiCutout_eq`: topological closure and
  frontier characterization under strict containment and pairwise disk separation.
- `Papers.arxiv_2609_22460.Complex.rectifiableBoundaryDomain_diskMultiCutout`: canonical
  `(m + 1)`-component `RectifiableBoundaryDomain` instance on `Complex.diskMultiCutout`.
- `Papers.arxiv_2609_22460.Complex.eccentricDiskCutout` and
  `Papers.arxiv_2609_22460.Complex.rectifiableBoundaryDomain_eccentricDiskCutout`:
  specialization to a single eccentric circular cutout ($m = 1$).
- `Papers.arxiv_2609_22460.ContinuousLinearMap.isKSpectralSet_closure_eccentricDiskCutout_four`:
  concrete Section 4.2 theorem showing $\overline{D(c, R_0) \cap \{|z - \xi| > R^{-1}\}}$ is a
  $4$-spectral set for $A$.
- `Papers.arxiv_2609_22460.ContinuousLinearMap.isKSpectralSet_closure_diskMultiCutout_sum`:
  concrete Section 4.4 theorem showing $\overline{D(c, R_0) \setminus \bigcup_j D(\xi_j, r_j)}$
  is a $\bigl(2 + \sum_{j=1}^m p_j\bigr)$-spectral set for $A$.

## Source correspondence

- `CR_GR_n5more.tex`, Section 4.2 (lines 314–345):
  `Complex.eccentricDiskCutout`, `Complex.rectifiableBoundaryDomain_eccentricDiskCutout`,
  `ContinuousLinearMap.isKSpectralSet_closure_eccentricDiskCutout_four`.
- `CR_GR_n5more.tex`, Section 4.4 (lines 355–381):
  `Complex.diskMultiCutout`, `Complex.closedDiskMultiCutout`,
  `Complex.closure_diskMultiCutout_eq`, `Complex.frontier_diskMultiCutout_eq`,
  `Complex.rectifiableBoundaryDomain_diskMultiCutout`,
  `ContinuousLinearMap.isKSpectralSet_closure_diskMultiCutout_sum`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Real Interval InnerProductSpace
open Complex

namespace Papers.arxiv_2609_22460

section ConcreteCutoutDomains

/-- Open disk $D(c, R_0)$ with $m$ closed cutout disks $\overline{D}(\xi_j, r_j)$ removed:
$\{z \in \mathbb{C} : |z - c| < R_0 \text{ and } \forall j,\, |z - \xi_j| > r_j\}$. -/
@[expose] def Complex.diskMultiCutout {m : ℕ} (c : ℂ) (R₀ : ℝ)
    (ξ : Fin m → ℂ) (r : Fin m → ℝ) : Set ℂ :=
  {z : ℂ | ‖z - c‖ < R₀ ∧ ∀ j : Fin m, r j < ‖z - ξ j‖}

/-- Closed disk $\overline{D}(c, R_0)$ with $m$ open disks $D(\xi_j, r_j)$ removed:
$\{z \in \mathbb{C} : |z - c| \le R_0 \text{ and } \forall j,\, |z - \xi_j| \ge r_j\}$. -/
@[expose] def Complex.closedDiskMultiCutout {m : ℕ} (c : ℂ) (R₀ : ℝ)
    (ξ : Fin m → ℂ) (r : Fin m → ℝ) : Set ℂ :=
  {z : ℂ | ‖z - c‖ ≤ R₀ ∧ ∀ j : Fin m, r j ≤ ‖z - ξ j‖}

@[simp, grind =]
theorem Complex.mem_diskMultiCutout_iff {m : ℕ} {c z : ℂ} {R₀ : ℝ}
    {ξ : Fin m → ℂ} {r : Fin m → ℝ} :
    z ∈ Complex.diskMultiCutout c R₀ ξ r ↔ ‖z - c‖ < R₀ ∧ ∀ j : Fin m, r j < ‖z - ξ j‖ :=
  Iff.rfl

@[simp, grind =]
theorem Complex.mem_closedDiskMultiCutout_iff {m : ℕ} {c z : ℂ} {R₀ : ℝ}
    {ξ : Fin m → ℂ} {r : Fin m → ℝ} :
    z ∈ Complex.closedDiskMultiCutout c R₀ ξ r ↔
      ‖z - c‖ ≤ R₀ ∧ ∀ j : Fin m, r j ≤ ‖z - ξ j‖ :=
  Iff.rfl

theorem Complex.isOpen_diskMultiCutout {m : ℕ} (c : ℂ) (R₀ : ℝ)
    (ξ : Fin m → ℂ) (r : Fin m → ℝ) :
    IsOpen (Complex.diskMultiCutout c R₀ ξ r) := by
  have heq : Complex.diskMultiCutout c R₀ ξ r =
      {z : ℂ | ‖z - c‖ < R₀} ∩ ⋂ j : Fin m, {z : ℂ | r j < ‖z - ξ j‖} := by
    ext z; simp
  rw [heq]
  exact (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter
    (isOpen_iInter_of_finite fun j ↦
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)

theorem Complex.isClosed_closedDiskMultiCutout {m : ℕ} (c : ℂ) (R₀ : ℝ)
    (ξ : Fin m → ℂ) (r : Fin m → ℝ) :
    IsClosed (Complex.closedDiskMultiCutout c R₀ ξ r) := by
  have heq : Complex.closedDiskMultiCutout c R₀ ξ r =
      {z : ℂ | ‖z - c‖ ≤ R₀} ∩ ⋂ j : Fin m, {z : ℂ | r j ≤ ‖z - ξ j‖} := by
    ext z; simp
  rw [heq]
  exact (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).inter
    (isClosed_iInter fun j ↦
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm)

theorem Complex.isBounded_diskMultiCutout {m : ℕ} (c : ℂ) (R₀ : ℝ)
    (ξ : Fin m → ℂ) (r : Fin m → ℝ) :
    Bornology.IsBounded (Complex.diskMultiCutout c R₀ ξ r) :=
  (Metric.isBounded_ball (x := c) (r := R₀)).subset fun _ hz ↦
    Metric.mem_ball.mpr ((dist_eq_norm _ _).trans_lt hz.1)

/-- When the cutout disks lie strictly inside $D(c, R_0)$ and their closures are pairwise
disjoint, `closure (diskMultiCutout c R₀ ξ r) = closedDiskMultiCutout c R₀ ξ r`. -/
theorem Complex.closure_diskMultiCutout_eq {m : ℕ} {c : ℂ} {R₀ : ℝ}
    {ξ : Fin m → ℂ} {r : Fin m → ℝ} (hR₀ : 0 < R₀) (hr : ∀ j : Fin m, 0 < r j)
    (hinside : ∀ j : Fin m, ‖ξ j - c‖ + r j < R₀)
    (hsep : Pairwise fun i j : Fin m ↦ r i + r j < ‖ξ i - ξ j‖) :
    closure (Complex.diskMultiCutout c R₀ ξ r) =
      Complex.closedDiskMultiCutout c R₀ ξ r := by
  refine Subset.antisymm (closure_minimal (fun _ hz ↦ ⟨hz.1.le, fun j ↦ (hz.2 j).le⟩)
    (Complex.isClosed_closedDiskMultiCutout c R₀ ξ r)) fun z hz ↦ ?_
  rw [Complex.mem_closedDiskMultiCutout_iff] at hz
  by_cases hc_lt : ‖z - c‖ < R₀
  · by_cases hall : ∀ j : Fin m, r j < ‖z - ξ j‖
    · exact subset_closure ⟨hc_lt, hall⟩
    · push Not at hall
      obtain ⟨j₀, hj₀_le⟩ := hall
      have hj₀_eq : ‖z - ξ j₀‖ = r j₀ := le_antisymm hj₀_le (hz.2 j₀)
      have hzc_lt : ‖z - c‖ < R₀ := by
        have htri : ‖z - c‖ ≤ ‖z - ξ j₀‖ + ‖ξ j₀ - c‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z - ξ j₀) (ξ j₀ - c)
        linarith [hinside j₀]
      let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
      have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by dsimp only [t]; positivity
      have ht0 : Tendsto t atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      let f : ℕ → ℂ := fun n ↦ ξ j₀ + ((1 + t n : ℝ) : ℂ) * (z - ξ j₀)
      have hf_tend : Tendsto f atTop (𝓝 z) := by
        have h1 : Tendsto (fun n ↦ ((1 + t n : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) :=
          Complex.ofReal_one ▸ (Complex.continuous_ofReal.tendsto 1).comp
            (by simpa using tendsto_const_nhds.add ht0)
        have hf0 : Tendsto f atTop (𝓝 (ξ j₀ + 1 * (z - ξ j₀))) :=
          tendsto_const_nhds.add (h1.mul tendsto_const_nhds)
        simpa [one_mul, add_sub_cancel] using hf0
      refine mem_closure_of_tendsto hf_tend ?_
      have hev_c : ∀ᶠ n : ℕ in atTop, ‖f n - c‖ < R₀ :=
        ((continuous_norm.tendsto _).comp (hf_tend.sub tendsto_const_nhds)).eventually
          (gt_mem_nhds hzc_lt)
      have hev_j : ∀ j : Fin m, ∀ᶠ n : ℕ in atTop, r j < ‖f n - ξ j‖ := by
        intro j
        rcases eq_or_ne j j₀ with rfl | hne
        · refine Eventually.of_forall fun n ↦ ?_
          dsimp only [f]
          rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by linarith [ht_pos n]), hj₀_eq]
          nlinarith [ht_pos n, hr j]
        · have hj_gt : r j < ‖z - ξ j‖ := by
            have htri : ‖ξ j₀ - ξ j‖ ≤ ‖z - ξ j‖ + ‖z - ξ j₀‖ := by
              have h1 := norm_add_le (ξ j₀ - z) (z - ξ j)
              rw [sub_add_sub_cancel, norm_sub_rev (ξ j₀) z] at h1
              linarith
            linarith [hsep hne.symm]
          exact ((continuous_norm.tendsto _).comp (hf_tend.sub tendsto_const_nhds)).eventually
            (lt_mem_nhds hj_gt)
      filter_upwards [hev_c, Filter.eventually_all.mpr hev_j] with n hn_c hn_j
      exact ⟨hn_c, hn_j⟩
  · have hzc_eq : ‖z - c‖ = R₀ := le_antisymm hz.1 (not_lt.mp hc_lt)
    let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
    have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by dsimp only [t]; positivity
    have ht_lt1 : ∀ n : ℕ, t n < 1 := fun n ↦ by
      dsimp only [t]; rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n]
    have ht0 : Tendsto t atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let f : ℕ → ℂ := fun n ↦ c + ((1 - t n : ℝ) : ℂ) * (z - c)
    have hf_tend : Tendsto f atTop (𝓝 z) := by
      have h1 : Tendsto (fun n ↦ ((1 - t n : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) :=
        Complex.ofReal_one ▸ (Complex.continuous_ofReal.tendsto 1).comp
          (by simpa using tendsto_const_nhds.sub ht0)
      have hf0 : Tendsto f atTop (𝓝 (c + 1 * (z - c))) :=
        tendsto_const_nhds.add (h1.mul tendsto_const_nhds)
      simpa [one_mul, add_sub_cancel] using hf0
    refine mem_closure_of_tendsto hf_tend ?_
    have hev_j : ∀ j : Fin m, ∀ᶠ n : ℕ in atTop, r j < ‖f n - ξ j‖ := by
      intro j
      have hj_gt : r j < ‖z - ξ j‖ := by
        have htri : ‖z - c‖ ≤ ‖z - ξ j‖ + ‖ξ j - c‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z - ξ j) (ξ j - c)
        linarith [hinside j]
      exact ((continuous_norm.tendsto _).comp (hf_tend.sub tendsto_const_nhds)).eventually
        (lt_mem_nhds hj_gt)
    filter_upwards [Filter.eventually_all.mpr hev_j] with n hn_j
    refine ⟨?_, hn_j⟩
    dsimp only [f]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr (ht_lt1 n)), hzc_eq]
    nlinarith [ht_pos n]

/-- Under strict containment and pairwise separation, `frontier (diskMultiCutout c R₀ ξ r)`
equals the union of `sphere c R₀` and `sphere (ξ j) (r j)`. -/
theorem Complex.frontier_diskMultiCutout_eq {m : ℕ} {c : ℂ} {R₀ : ℝ}
    {ξ : Fin m → ℂ} {r : Fin m → ℝ} (hR₀ : 0 < R₀) (hr : ∀ j : Fin m, 0 < r j)
    (hinside : ∀ j : Fin m, ‖ξ j - c‖ + r j < R₀)
    (hsep : Pairwise fun i j : Fin m ↦ r i + r j < ‖ξ i - ξ j‖) :
    frontier (Complex.diskMultiCutout c R₀ ξ r) =
      Metric.sphere c R₀ ∪ ⋃ j : Fin m, Metric.sphere (ξ j) (r j) := by
  rw [(Complex.isOpen_diskMultiCutout c R₀ ξ r).frontier_eq,
    Complex.closure_diskMultiCutout_eq hR₀ hr hinside hsep]
  ext z
  rw [Set.mem_sdiff]
  simp only [Complex.mem_closedDiskMultiCutout_iff, Complex.mem_diskMultiCutout_iff,
    not_and_or, not_lt, not_forall, mem_union, Metric.mem_sphere, dist_eq_norm, mem_iUnion]
  constructor
  · rintro ⟨⟨h1, h2⟩, hgt | ⟨j, hj⟩⟩
    · exact Or.inl (le_antisymm h1 hgt)
    · exact Or.inr ⟨j, le_antisymm hj (h2 j)⟩
  · rintro (hc | ⟨j, hj⟩)
    · refine ⟨⟨hc.le, fun j ↦ ?_⟩, Or.inl hc.ge⟩
      have htri : ‖z - c‖ ≤ ‖z - ξ j‖ + ‖ξ j - c‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z - ξ j) (ξ j - c)
      linarith [hinside j]
    · refine ⟨⟨?_, fun i ↦ ?_⟩, Or.inr ⟨j, hj.le⟩⟩
      · have htri : ‖z - c‖ ≤ ‖z - ξ j‖ + ‖ξ j - c‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z - ξ j) (ξ j - c)
        linarith [hinside j]
      · rcases eq_or_ne i j with rfl | hne
        · exact hj.ge
        · have htri : ‖ξ i - ξ j‖ ≤ ‖z - ξ i‖ + ‖z - ξ j‖ := by
            have h1 := norm_add_le (ξ i - z) (z - ξ j)
            rw [sub_add_sub_cancel, norm_sub_rev (ξ i) z] at h1
            linarith
          linarith [hsep hne]

private noncomputable def diskMultiCutoutOuter (c : ℂ) (R₀ : ℝ) (s : ℝ) : ℂ :=
  c + (R₀ : ℂ) * Complex.exp (Complex.I * ((s / R₀ : ℝ) : ℂ))

private noncomputable def diskMultiCutoutInner {m : ℕ} (M : ℝ) (ξ : Fin m → ℂ)
    (r : Fin m → ℝ) (j : Fin m) (s : ℝ) : ℂ :=
  ξ j + (r j : ℂ) *
    Complex.exp (-Complex.I * (((s - ((j : ℕ) + 1 : ℝ) * M) / r j : ℝ) : ℂ))

private noncomputable def diskMultiCutoutParam {m : ℕ} (c : ℂ) (R₀ : ℝ)
    (ξ : Fin m → ℂ) (r : Fin m → ℝ) (s : ℝ) : ℂ :=
  let M : ℝ := 2 * Real.pi * R₀ + 1
  let k : ℤ := Int.floor ((s + 1 / 2) / M)
  if _ : k = 0 then diskMultiCutoutOuter c R₀ s
  else if hkm : 1 ≤ k ∧ k ≤ (m : ℤ) then
    diskMultiCutoutInner M ξ r ⟨(k - 1).toNat, by omega⟩ s
  else 0

private lemma diskMultiCutoutParam_eventuallyEq_outer {m : ℕ} (c : ℂ) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (ξ : Fin m → ℂ) (r : Fin m → ℝ) (s : ℝ) (hs1 : -(1 / 4 : ℝ) < s)
    (hs2 : s < 2 * Real.pi * R₀ + 1 / 4) :
    diskMultiCutoutParam c R₀ ξ r =ᶠ[𝓝 s] diskMultiCutoutOuter c R₀ := by
  let M : ℝ := 2 * Real.pi * R₀ + 1
  have hM : 0 < M := by positivity
  have hmem : s ∈ Ioo (-(1 / 4 : ℝ)) (2 * Real.pi * R₀ + 1 / 4) := ⟨hs1, hs2⟩
  filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
  have hk0 : Int.floor ((t + 1 / 2) / M) = 0 := by
    rw [Int.floor_eq_iff, Int.cast_zero, zero_add]
    exact ⟨div_nonneg (by linarith [ht.1]) hM.le,
      (div_lt_one hM).mpr (by dsimp only [M]; linarith [ht.2])⟩
  dsimp only [diskMultiCutoutParam]
  exact dite_eq_left hk0

private lemma diskMultiCutoutParam_eventuallyEq_inner {m : ℕ} (c : ℂ) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (ξ : Fin m → ℂ) (r : Fin m → ℝ) (j : Fin m) (s : ℝ)
    (hs1 : ((j : ℕ) + 1 : ℝ) * (2 * Real.pi * R₀ + 1) - 1 / 4 < s)
    (hs2 : s < ((j : ℕ) + 1 : ℝ) * (2 * Real.pi * R₀ + 1) + 2 * Real.pi * R₀ + 1 / 4) :
    diskMultiCutoutParam c R₀ ξ r =ᶠ[𝓝 s]
      diskMultiCutoutInner (2 * Real.pi * R₀ + 1) ξ r j := by
  let M : ℝ := 2 * Real.pi * R₀ + 1
  have hM : 0 < M := by positivity
  have hmem : s ∈ Ioo (((j : ℕ) + 1 : ℝ) * M - 1 / 4)
      (((j : ℕ) + 1 : ℝ) * M + 2 * Real.pi * R₀ + 1 / 4) := ⟨hs1, hs2⟩
  filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
  have hk : Int.floor ((t + 1 / 2) / M) = ((j : ℕ) + 1 : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast
    exact ⟨(le_div_iff₀ hM).mpr (by linarith [ht.1]),
      (div_lt_iff₀ hM).mpr (by dsimp only [M]; linarith [ht.2])⟩
  dsimp only [diskMultiCutoutParam]
  have hk_ne0 : Int.floor ((t + 1 / 2) / M) ≠ 0 := by rw [hk]; positivity
  have hk_bd : 1 ≤ Int.floor ((t + 1 / 2) / M) ∧ Int.floor ((t + 1 / 2) / M) ≤ (m : ℤ) := by
    rw [hk]; omega
  rw [dite_eq_right hk_ne0, dite_eq_left hk_bd]
  congr 1; refine Fin.ext ?_; dsimp only; rw [hk]; omega

private lemma diskMultiCutout_pairwise_disjoint_Icc {m : ℕ} (c : ℂ) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (ξ : Fin m → ℂ) (r : Fin m → ℝ) (hinside : ∀ j : Fin m, ‖ξ j - c‖ + r j < R₀) :
    let M : ℝ := 2 * Real.pi * R₀ + 1
    let L : Fin (m + 1) → ℝ := Fin.cases 0 fun j ↦ ((j : ℕ) + 1 : ℝ) * M
    let R : Fin (m + 1) → ℝ := Fin.cases (2 * Real.pi * R₀) fun j ↦
      ((j : ℕ) + 1 : ℝ) * M + 2 * Real.pi * r j
    Pairwise fun a b : Fin (m + 1) ↦ Disjoint (Icc (L a) (R a)) (Icc (L b) (R b)) := by
  intro M L R
  have hlt_ord : ∀ a b : Fin (m + 1), a < b → Disjoint (Icc (L a) (R a)) (Icc (L b) (R b)) := by
    intro a b hab
    rw [Set.disjoint_left]; intro s hsa hsb
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨ja, rfl⟩
    · obtain ⟨jb, rfl⟩ := Fin.exists_succ_eq.mpr hab.ne'
      have hM_nn : 0 ≤ (jb : ℝ) * M := by positivity
      dsimp [L, R] at hsa hsb; linarith [hsa.2, hsb.1]
    · obtain ⟨jb, rfl⟩ := Fin.exists_succ_eq.mpr ((Fin.zero_le _).trans_lt hab).ne'
      have hja_lt : ((ja : ℕ) + 1 : ℝ) ≤ (jb : ℕ) := by
        exact_mod_cast (Fin.succ_lt_succ_iff.mp hab)
      have hrja_lt : r ja < R₀ := by linarith [hinside ja, norm_nonneg (ξ ja - c)]
      have hlen : 2 * Real.pi * r ja < M := by
        dsimp only [M]
        have h2 : 2 * Real.pi * r ja < 2 * Real.pi * R₀ :=
          mul_lt_mul_of_pos_left hrja_lt (by positivity)
        linarith
      have hM : 0 < M := by positivity
      have h1 : (((ja : ℕ) + 1 : ℝ) * M) + M ≤ ((jb : ℕ) + 1 : ℝ) * M := by nlinarith
      dsimp [L, R] at hsa hsb; linarith [hsa.2, hsb.1, hlen]
  intro a b hab
  rcases lt_or_gt_of_ne hab with h | h
  · exact hlt_ord a b h
  · exact (hlt_ord b a h).symm

private lemma hasDerivAt_diskMultiCutoutOuter (c : ℂ) {R₀ : ℝ} (hR₀ : 0 < R₀) (s : ℝ) :
    HasDerivAt (diskMultiCutoutOuter c R₀)
      (Complex.I * Complex.exp (Complex.I * ((s / R₀ : ℝ) : ℂ))) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t / R₀ : ℝ)) (R₀⁻¹ : ℝ) s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const R₀⁻¹
  have h2 : HasDerivAt (fun t : ℝ ↦ Complex.I * ((t / R₀ : ℝ) : ℂ))
      (Complex.I * ((R₀⁻¹ : ℝ) : ℂ)) s := (HasDerivAt.ofReal_comp h1).const_mul Complex.I
  have h3 := (((Complex.hasDerivAt_exp _).comp s h2).const_mul (R₀ : ℂ)).const_add c
  have hfun : (fun x : ℝ ↦ c + (R₀ : ℂ) * (Complex.exp ∘
      fun t : ℝ ↦ Complex.I * ((t / R₀ : ℝ) : ℂ)) x) = diskMultiCutoutOuter c R₀ := rfl
  rw [hfun] at h3
  have hval : (R₀ : ℂ) *
      (Complex.exp (Complex.I * ((s / R₀ : ℝ) : ℂ)) * (Complex.I * ((R₀⁻¹ : ℝ) : ℂ))) =
      Complex.I * Complex.exp (Complex.I * ((s / R₀ : ℝ) : ℂ)) := by
    have hR0c : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₀.ne'
    push_cast; field_simp [hR0c]
  rwa [hval] at h3

private lemma hasDerivAt_diskMultiCutoutInner {m : ℕ} (M : ℝ) (ξ : Fin m → ℂ)
    {r : Fin m → ℝ} (hr : ∀ j : Fin m, 0 < r j) (j : Fin m) (s : ℝ) :
    HasDerivAt (diskMultiCutoutInner M ξ r j)
      (-Complex.I *
        Complex.exp (-Complex.I * (((s - ((j : ℕ) + 1 : ℝ) * M) / r j : ℝ) : ℂ))) s := by
  have hrj := hr j
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - ((j : ℕ) + 1 : ℝ) * M) / r j) (r j)⁻¹ s := by
    simpa [div_eq_mul_inv] using
      ((hasDerivAt_id s).sub_const (((j : ℕ) + 1 : ℝ) * M)).mul_const (r j)⁻¹
  have h2 : HasDerivAt
      (fun t : ℝ ↦ -Complex.I * (((t - ((j : ℕ) + 1 : ℝ) * M) / r j : ℝ) : ℂ))
      (-Complex.I * (((r j)⁻¹ : ℝ) : ℂ)) s := (HasDerivAt.ofReal_comp h1).const_mul (-Complex.I)
  have h3 := (((Complex.hasDerivAt_exp _).comp s h2).const_mul (r j : ℂ)).const_add (ξ j)
  have hfun : (fun x : ℝ ↦ ξ j + (r j : ℂ) * (Complex.exp ∘
      fun t : ℝ ↦ -Complex.I * (((t - ((j : ℕ) + 1 : ℝ) * M) / r j : ℝ) : ℂ)) x) =
      diskMultiCutoutInner M ξ r j := rfl
  rw [hfun] at h3
  have hval : (r j : ℂ) *
      (Complex.exp (-Complex.I * (((s - ((j : ℕ) + 1 : ℝ) * M) / r j : ℝ) : ℂ)) *
        (-Complex.I * (((r j)⁻¹ : ℝ) : ℂ))) =
      -Complex.I *
        Complex.exp (-Complex.I * (((s - ((j : ℕ) + 1 : ℝ) * M) / r j : ℝ) : ℂ)) := by
    have hrjc : (r j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrj.ne'
    push_cast; field_simp [hrjc]
  rwa [hval] at h3

private lemma image_diskMultiCutoutOuter_Icc (c : ℂ) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    diskMultiCutoutOuter c R₀ '' Icc 0 (2 * Real.pi * R₀) = Metric.sphere c R₀ := by
  ext z; simp only [mem_image, mem_Icc, Metric.mem_sphere, dist_eq_norm]
  constructor
  · rintro ⟨s, _, rfl⟩
    dsimp only [diskMultiCutoutOuter]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₀,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  · intro hz
    let θ : ℝ := if 0 ≤ Complex.arg (z - c) then Complex.arg (z - c) else
      Complex.arg (z - c) + 2 * Real.pi
    have hθ_lo : 0 ≤ θ := by
      dsimp only [θ]; split_ifs with h
      · exact h
      · linarith [Complex.neg_pi_lt_arg (z - c), Real.pi_pos]
    have hθ_hi : θ ≤ 2 * Real.pi := by
      dsimp only [θ]; split_ifs with h
      · linarith [Complex.arg_le_pi (z - c), Real.pi_pos]
      · linarith
    refine ⟨θ * R₀, ⟨mul_nonneg hθ_lo hR₀.le, mul_le_mul_of_nonneg_right hθ_hi hR₀.le⟩, ?_⟩
    dsimp only [diskMultiCutoutOuter]
    rw [mul_div_cancel_right₀ _ hR₀.ne']
    have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
        Complex.exp ((Complex.arg (z - c) : ℂ) * Complex.I) := by
      dsimp only [θ]; split_ifs with harg
      · ring_nf
      · push_cast
        rw [mul_add, Complex.exp_add,
          show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
          Complex.exp_two_pi_mul_I, mul_one]; ring_nf
    rw [hexp]
    have h := Complex.norm_mul_exp_arg_mul_I (z - c)
    rw [hz] at h; rw [h, add_sub_cancel]

private lemma image_diskMultiCutoutInner_Icc {m : ℕ} (M : ℝ) (ξ : Fin m → ℂ)
    {r : Fin m → ℝ} (hr : ∀ j : Fin m, 0 < r j) (j : Fin m) :
    diskMultiCutoutInner M ξ r j ''
      Icc (((j : ℕ) + 1 : ℝ) * M) (((j : ℕ) + 1 : ℝ) * M + 2 * Real.pi * r j) =
      Metric.sphere (ξ j) (r j) := by
  have hrj := hr j
  let s₀ : ℝ := ((j : ℕ) + 1 : ℝ) * M
  ext z; simp only [mem_image, mem_Icc, Metric.mem_sphere, dist_eq_norm]
  constructor
  · rintro ⟨s, _, rfl⟩
    dsimp only [diskMultiCutoutInner]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrj,
      show -Complex.I * (((s - s₀) / r j : ℝ) : ℂ) =
        ((-((s - s₀) / r j) : ℝ) : ℂ) * Complex.I by dsimp only [s₀]; push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  · intro hz
    let θ : ℝ := if 0 ≤ -Complex.arg (z - ξ j) then -Complex.arg (z - ξ j) else
      -Complex.arg (z - ξ j) + 2 * Real.pi
    have hθ_lo : 0 ≤ θ := by
      dsimp only [θ]; split_ifs with h
      · exact h
      · linarith [Complex.arg_le_pi (z - ξ j), Real.pi_pos]
    have hθ_hi : θ ≤ 2 * Real.pi := by
      dsimp only [θ]; split_ifs with h
      · linarith [Complex.neg_pi_lt_arg (z - ξ j), Real.pi_pos]
      · linarith
    refine ⟨s₀ + θ * r j, ⟨by dsimp only [s₀]; linarith [mul_nonneg hθ_lo hrj.le],
      by dsimp only [s₀]; linarith [mul_le_mul_of_nonneg_right hθ_hi hrj.le]⟩, ?_⟩
    dsimp only [diskMultiCutoutInner, s₀]
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hrj.ne']
    have hexp : Complex.exp (-Complex.I * (θ : ℂ)) =
        Complex.exp ((Complex.arg (z - ξ j) : ℂ) * Complex.I) := by
      dsimp only [θ]; split_ifs with harg
      · push_cast; ring_nf
      · push_cast
        have h2 : -Complex.I * (-(Complex.arg (z - ξ j) : ℂ) + 2 * (Real.pi : ℂ)) =
            (Complex.arg (z - ξ j) : ℂ) * Complex.I + -(2 * Real.pi * Complex.I) := by ring
        rw [h2, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
    rw [hexp]
    have h := Complex.norm_mul_exp_arg_mul_I (z - ξ j)
    rw [hz] at h; rw [h, add_sub_cancel]

private lemma intervalIntegral_diskMultiCutoutOuter (c : ℂ) {R₀ : ℝ} (hR₀ : 0 < R₀) (g : ℂ → ℂ) :
    (∫ s in (0 : ℝ)..(2 * Real.pi * R₀),
      deriv (diskMultiCutoutOuter c R₀) s • g (diskMultiCutoutOuter c R₀ s)) =
      TauCeti.Contour.Cycle.integral g (TauCeti.Contour.circleCycle c R₀) := by
  rw [TauCeti.Contour.Cycle.integral_circleCycle, circleIntegral]
  have hsub := intervalIntegral.integral_comp_mul_right
    (fun s : ℝ ↦ (deriv (diskMultiCutoutOuter c R₀) s •
      g (diskMultiCutoutOuter c R₀ s)) * (R₀ : ℂ)) hR₀.ne' (a := 0) (b := 2 * Real.pi)
  rw [zero_mul] at hsub
  have h1 : (∫ s in (0 : ℝ)..(2 * Real.pi * R₀),
      deriv (diskMultiCutoutOuter c R₀) s • g (diskMultiCutoutOuter c R₀ s)) =
      R₀⁻¹ • ∫ s in (0 : ℝ)..(2 * Real.pi * R₀),
        (deriv (diskMultiCutoutOuter c R₀) s • g (diskMultiCutoutOuter c R₀ s)) * (R₀ : ℂ) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Complex.real_smul, smul_eq_mul]
    have hR0c : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₀.ne'
    push_cast; field_simp [hR0c]
  rw [h1, ← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [(hasDerivAt_diskMultiCutoutOuter c hR₀ _).deriv, deriv_circleMap]
  dsimp only [diskMultiCutoutOuter, circleMap]
  rw [mul_div_cancel_right₀ _ hR₀.ne', smul_eq_mul, smul_eq_mul, mul_comm Complex.I (θ : ℂ)]
  ring

private lemma intervalIntegral_diskMultiCutoutInner {m : ℕ} (M : ℝ) (ξ : Fin m → ℂ)
    {r : Fin m → ℝ} (hr : ∀ j : Fin m, 0 < r j) (j : Fin m) (g : ℂ → ℂ) :
    (∫ s in (((j : ℕ) + 1 : ℝ) * M)..(((j : ℕ) + 1 : ℝ) * M + 2 * Real.pi * r j),
      deriv (diskMultiCutoutInner M ξ r j) s • g (diskMultiCutoutInner M ξ r j s)) =
      TauCeti.Contour.Cycle.integral g (-TauCeti.Contour.circleCycle (ξ j) (r j)) := by
  have hrj := hr j
  rw [map_neg, TauCeti.Contour.Cycle.integral_circleCycle, circleIntegral]
  let s₀ : ℝ := ((j : ℕ) + 1 : ℝ) * M
  have hshift := intervalIntegral.integral_comp_add_left
    (fun s : ℝ ↦ deriv (diskMultiCutoutInner M ξ r j) s •
      g (diskMultiCutoutInner M ξ r j s)) s₀ (a := 0) (b := 2 * Real.pi * r j)
  rw [add_zero] at hshift
  have hscale := intervalIntegral.integral_comp_mul_right
    (fun u : ℝ ↦ (deriv (diskMultiCutoutInner M ξ r j) (s₀ + u) •
      g (diskMultiCutoutInner M ξ r j (s₀ + u))) * (r j : ℂ))
    hrj.ne' (a := 0) (b := 2 * Real.pi)
  rw [zero_mul] at hscale
  have h1 : (∫ u in (0 : ℝ)..(2 * Real.pi * r j),
      deriv (diskMultiCutoutInner M ξ r j) (s₀ + u) •
        g (diskMultiCutoutInner M ξ r j (s₀ + u))) =
      (r j)⁻¹ • ∫ u in (0 : ℝ)..(2 * Real.pi * r j),
        (deriv (diskMultiCutoutInner M ξ r j) (s₀ + u) •
          g (diskMultiCutoutInner M ξ r j (s₀ + u))) * (r j : ℂ) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [Complex.real_smul, smul_eq_mul]
    have hrjc : (r j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrj.ne'
    push_cast; field_simp [hrjc]
  rw [← hshift, h1, ← hscale]
  have hrefl := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ (deriv (diskMultiCutoutInner M ξ r j) (s₀ + θ * r j) •
      g (diskMultiCutoutInner M ξ r j (s₀ + θ * r j))) * (r j : ℂ))
    (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
  rw [sub_self, sub_zero] at hrefl
  rw [← hrefl]
  simp only [intervalIntegral.integral_symm (a := 2 * Real.pi) (b := 0), neg_neg]
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr (E := ℂ) (μ := volume) fun φ _ ↦ ?_
  rw [(hasDerivAt_diskMultiCutoutInner M ξ hr j _).deriv, deriv_circleMap]
  dsimp only [diskMultiCutoutInner, circleMap, s₀]
  rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hrj.ne', smul_eq_mul, smul_eq_mul]
  have hexp : Complex.exp (-Complex.I * ((2 * Real.pi - φ : ℝ) : ℂ)) =
      Complex.exp ((φ : ℂ) * Complex.I) := by
    push_cast
    have h2 : -Complex.I * (2 * (Real.pi : ℂ) - (φ : ℂ)) =
        (φ : ℂ) * Complex.I + -(2 * Real.pi * Complex.I) := by ring
    rw [h2, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  rw [hexp]; ring

/-- **Multi-Disk Cutout `RectifiableBoundaryDomain`**: when $m$ closed disks
$\overline{D}(\xi_j, r_j)$ lie strictly inside $D(c, R_0)$ and are pairwise disjoint,
`Complex.diskMultiCutout c R₀ ξ r` carries a canonical `(m + 1)`-component rectifiable positively
oriented boundary domain. -/
noncomputable def Complex.rectifiableBoundaryDomain_diskMultiCutout {m : ℕ}
    (c : ℂ) {R₀ : ℝ} (hR₀ : 0 < R₀) (ξ : Fin m → ℂ) {r : Fin m → ℝ}
    (hr : ∀ j : Fin m, 0 < r j) (hinside : ∀ j : Fin m, ‖ξ j - c‖ + r j < R₀)
    (hsep : Pairwise fun i j : Fin m ↦ r i + r j < ‖ξ i - ξ j‖) :
    Complex.RectifiableBoundaryDomain (Complex.diskMultiCutout c R₀ ξ r) where
  isOpen_domain := Complex.isOpen_diskMultiCutout c R₀ ξ r
  isBounded_domain := Complex.isBounded_diskMultiCutout c R₀ ξ r
  numComponents := m + 1
  leftEnd := Fin.cases 0 fun j ↦ ((j : ℕ) + 1 : ℝ) * (2 * Real.pi * R₀ + 1)
  rightEnd := Fin.cases (2 * Real.pi * R₀) fun j ↦
    ((j : ℕ) + 1 : ℝ) * (2 * Real.pi * R₀ + 1) + 2 * Real.pi * r j
  leftEnd_lt_rightEnd k := by
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · dsimp; positivity
    · have hrj := hr j; dsimp; linarith [mul_pos (by positivity : (0 : ℝ) < 2 * Real.pi) hrj]
  pairwise_disjoint_Icc := diskMultiCutout_pairwise_disjoint_Icc c hR₀ ξ r hinside
  param := diskMultiCutoutParam c R₀ ξ r
  continuousOn_param_Icc k s hs := by
    let M : ℝ := 2 * Real.pi * R₀ + 1
    refine Fin.cases (fun hs0 ↦ ?_) (fun j hsj ↦ ?_) k hs
    · have heq := diskMultiCutoutParam_eventuallyEq_outer c hR₀ ξ r s
        (by dsimp at hs0; linarith [hs0.1]) (by dsimp at hs0; linarith [hs0.2])
      exact ((hasDerivAt_diskMultiCutoutOuter c hR₀ s).continuousAt
        |>.continuousWithinAt).congr_of_eventuallyEq
        (heq.filter_mono nhdsWithin_le_nhds) heq.eq_of_nhds
    · have hrj_lt : r j < R₀ := by linarith [hinside j, norm_nonneg (ξ j - c)]
      have h2pi_lt : 2 * Real.pi * r j < 2 * Real.pi * R₀ :=
        mul_lt_mul_of_pos_left hrj_lt (by positivity)
      have heq := diskMultiCutoutParam_eventuallyEq_inner c hR₀ ξ r j s
        (by dsimp at hsj; linarith [hsj.1]) (by dsimp at hsj; linarith [hsj.2, h2pi_lt])
      exact ((hasDerivAt_diskMultiCutoutInner M ξ hr j s).continuousAt
        |>.continuousWithinAt).congr_of_eventuallyEq
        (heq.filter_mono nhdsWithin_le_nhds) heq.eq_of_nhds
  injOn_param := by
    let M : ℝ := 2 * Real.pi * R₀ + 1
    have hval0 : ∀ s ∈ Ico 0 (2 * Real.pi * R₀),
        diskMultiCutoutParam c R₀ ξ r s = diskMultiCutoutOuter c R₀ s ∧
          diskMultiCutoutParam c R₀ ξ r s ∈ Metric.sphere c R₀ := fun s hs ↦ by
      have heq := (diskMultiCutoutParam_eventuallyEq_outer c hR₀ ξ r s
        (by linarith [hs.1]) (by linarith [hs.2])).eq_of_nhds
      refine ⟨heq, heq ▸ (image_diskMultiCutoutOuter_Icc c hR₀ ▸
        mem_image_of_mem _ (Ico_subset_Icc_self hs))⟩
    have hvalj : ∀ (j : Fin m) (s : ℝ),
        s ∈ Ico (((j : ℕ) + 1 : ℝ) * M) (((j : ℕ) + 1 : ℝ) * M + 2 * Real.pi * r j) →
        diskMultiCutoutParam c R₀ ξ r s = diskMultiCutoutInner M ξ r j s ∧
          diskMultiCutoutParam c R₀ ξ r s ∈ Metric.sphere (ξ j) (r j) := fun j s hs ↦ by
      have hrj_lt : r j < R₀ := by linarith [hinside j, norm_nonneg (ξ j - c)]
      have h2pi_lt : 2 * Real.pi * r j < 2 * Real.pi * R₀ :=
        mul_lt_mul_of_pos_left hrj_lt (by positivity)
      have heq := (diskMultiCutoutParam_eventuallyEq_inner c hR₀ ξ r j s
        (by linarith [hs.1]) (by linarith [hs.2, h2pi_lt])).eq_of_nhds
      refine ⟨heq, heq ▸ (image_diskMultiCutoutInner_Icc M ξ hr j ▸
        mem_image_of_mem _ (Ico_subset_Icc_self hs))⟩
    have hsphere_disj_oj : ∀ (j : Fin m) {z : ℂ},
        z ∈ Metric.sphere c R₀ → z ∈ Metric.sphere (ξ j) (r j) → False := by
      intro j z hz0 hzj
      rw [Metric.mem_sphere, dist_eq_norm] at hz0 hzj
      have htri : ‖z - c‖ ≤ ‖z - ξ j‖ + ‖ξ j - c‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z - ξ j) (ξ j - c)
      linarith [hinside j]
    have hsphere_disj_ij : ∀ {i j : Fin m}, i ≠ j → ∀ {z : ℂ},
        z ∈ Metric.sphere (ξ i) (r i) → z ∈ Metric.sphere (ξ j) (r j) → False := by
      intro i j hij z hzi hzj
      rw [Metric.mem_sphere, dist_eq_norm] at hzi hzj
      have htri : ‖ξ i - ξ j‖ ≤ ‖z - ξ i‖ + ‖z - ξ j‖ := by
        have h1 := norm_add_le (ξ i - z) (z - ξ j)
        rw [sub_add_sub_cancel, norm_sub_rev (ξ i) z] at h1
        linarith
      linarith [hsep hij]
    intro s hs t ht heq
    rw [mem_iUnion] at hs ht
    obtain ⟨ks, hks⟩ := hs
    obtain ⟨kt, hkt⟩ := ht
    rcases Fin.eq_zero_or_eq_succ ks with rfl | ⟨js, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ kt with rfl | ⟨jt, rfl⟩
    · dsimp at hks hkt
      rw [(hval0 s hks).1, (hval0 t hkt).1] at heq
      dsimp only [diskMultiCutoutOuter] at heq
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR₀.ne') (add_left_cancel heq))
      rw [mul_comm Complex.I ((s / R₀ : ℝ) : ℂ), mul_comm Complex.I ((t / R₀ : ℝ) : ℂ),
        show (k : ℂ) * (2 * Real.pi * Complex.I) =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        ← add_mul, ← Complex.ofReal_add] at hk
      have him := congrArg Complex.im hk
      simp only [Complex.mul_I_im, Complex.ofReal_re] at him
      have hs_hi : s / R₀ < 2 * Real.pi := (div_lt_iff₀ hR₀).mpr hks.2
      have ht_hi : t / R₀ < 2 * Real.pi := (div_lt_iff₀ hR₀).mpr hkt.2
      have hs_lo : 0 ≤ s / R₀ := div_nonneg hks.1 hR₀.le
      have ht_lo : 0 ≤ t / R₀ := div_nonneg hkt.1 hR₀.le
      have hk_int : (-1 : ℤ) < k ∧ k < 1 := by
        exact_mod_cast (⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ :
          (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1)
      have hk0 : k = 0 := by omega
      rw [hk0, Int.cast_zero, zero_mul, add_zero] at him
      exact (div_left_inj₀ hR₀.ne').mp him
    · exact False.elim (hsphere_disj_oj jt (hval0 s hks).2 (heq ▸ (hvalj jt t hkt).2))
    · exact False.elim (hsphere_disj_oj js (heq ▸ (hval0 t hkt).2) (hvalj js s hks).2)
    · dsimp at hks hkt
      rcases eq_or_ne js jt with rfl | hne
      · rw [(hvalj js s hks).1, (hvalj js t hkt).1] at heq
        dsimp only [diskMultiCutoutInner] at heq
        have hrj := hr js
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
          (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hrj.ne') (add_left_cancel heq))
        let s₀ : ℝ := ((js : ℕ) + 1 : ℝ) * M
        have hre_I : ∀ u : ℝ, -Complex.I * (u : ℂ) = ((-u : ℝ) : ℂ) * Complex.I := fun u ↦ by
          push_cast; ring
        rw [hre_I ((s - s₀) / r js), hre_I ((t - s₀) / r js),
          show (k : ℂ) * (2 * Real.pi * Complex.I) =
            (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          ← add_mul, ← Complex.ofReal_add] at hk
        have him := congrArg Complex.im hk
        simp only [Complex.mul_I_im, Complex.ofReal_re] at him
        have hs_lo : 0 ≤ (s - s₀) / r js := div_nonneg (sub_nonneg.mpr hks.1) hrj.le
        have ht_lo : 0 ≤ (t - s₀) / r js := div_nonneg (sub_nonneg.mpr hkt.1) hrj.le
        have hs_hi : (s - s₀) / r js < 2 * Real.pi :=
          (div_lt_iff₀ hrj).mpr (by dsimp only [s₀, M]; linarith [hks.2])
        have ht_hi : (t - s₀) / r js < 2 * Real.pi :=
          (div_lt_iff₀ hrj).mpr (by dsimp only [s₀, M]; linarith [hkt.2])
        have hk_int : (-1 : ℤ) < k ∧ k < 1 := by
          exact_mod_cast (⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ :
            (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1)
        have hk0 : k = 0 := by omega
        rw [hk0, Int.cast_zero, zero_mul, add_zero] at him
        have hdiv : (s - s₀) / r js = (t - s₀) / r js := by linarith
        linarith [(div_left_inj₀ hrj.ne').mp hdiv]
      · exact False.elim (hsphere_disj_ij hne (hvalj js s hks).2 (heq ▸ (hvalj jt t hkt).2))
  param_endpoints k := by
    let M : ℝ := 2 * Real.pi * R₀ + 1
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · dsimp
      have h2piR0 : 0 < 2 * Real.pi * R₀ := by positivity
      have h0 := (diskMultiCutoutParam_eventuallyEq_outer c hR₀ ξ r 0
        (by norm_num) (by linarith)).eq_of_nhds
      have h1 := (diskMultiCutoutParam_eventuallyEq_outer c hR₀ ξ r (2 * Real.pi * R₀)
        (by linarith) (by linarith)).eq_of_nhds
      rw [h0, h1]; dsimp only [diskMultiCutoutOuter]
      rw [zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        mul_div_cancel_right₀ _ hR₀.ne']
      push_cast
      rw [mul_comm Complex.I (2 * (Real.pi : ℂ)), show (2 * (Real.pi : ℂ)) * Complex.I =
        2 * Real.pi * Complex.I by ring, Complex.exp_two_pi_mul_I]
    · dsimp
      have hrj := hr j
      have hrj_lt : r j < R₀ := by linarith [hinside j, norm_nonneg (ξ j - c)]
      have h2pi_lt : 2 * Real.pi * r j < 2 * Real.pi * R₀ :=
        mul_lt_mul_of_pos_left hrj_lt (by positivity)
      have h2pirj : 0 < 2 * Real.pi * r j := by positivity
      have h0 := (diskMultiCutoutParam_eventuallyEq_inner c hR₀ ξ r j
        (((j : ℕ) + 1 : ℝ) * M) (by linarith) (by linarith [Real.pi_pos])).eq_of_nhds
      have h1 := (diskMultiCutoutParam_eventuallyEq_inner c hR₀ ξ r j
        (((j : ℕ) + 1 : ℝ) * M + 2 * Real.pi * r j) (by linarith) (by linarith)).eq_of_nhds
      rw [h0, h1]; dsimp only [diskMultiCutoutInner]
      rw [sub_self, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        add_sub_cancel_left, mul_div_cancel_right₀ _ hrj.ne']
      push_cast
      rw [show -Complex.I * (2 * (Real.pi : ℂ)) = -(2 * Real.pi * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  frontier_eq_image := by
    rw [Complex.frontier_diskMultiCutout_eq hR₀ hr hinside hsep]
    let L : Fin (m + 1) → ℝ := Fin.cases 0 fun j ↦ ((j : ℕ) + 1 : ℝ) * (2 * Real.pi * R₀ + 1)
    let R : Fin (m + 1) → ℝ := Fin.cases (2 * Real.pi * R₀) fun j ↦
      ((j : ℕ) + 1 : ℝ) * (2 * Real.pi * R₀ + 1) + 2 * Real.pi * r j
    have hunion : (⋃ k : Fin (m + 1), Icc (L k) (R k)) =
        Icc 0 (2 * Real.pi * R₀) ∪ ⋃ j : Fin m,
          Icc (((j : ℕ) + 1 : ℝ) * (2 * Real.pi * R₀ + 1))
            (((j : ℕ) + 1 : ℝ) * (2 * Real.pi * R₀ + 1) + 2 * Real.pi * r j) := by
      ext s; simp [L, R, Fin.exists_fin_succ]
    rw [hunion, image_union, image_iUnion]
    have himg0 : diskMultiCutoutParam c R₀ ξ r '' Icc 0 (2 * Real.pi * R₀) =
        Metric.sphere c R₀ := by
      rw [← image_diskMultiCutoutOuter_Icc c hR₀]
      exact image_congr fun s hs ↦ (diskMultiCutoutParam_eventuallyEq_outer c hR₀ ξ r s
        (by linarith [hs.1]) (by linarith [hs.2])).eq_of_nhds
    have himgj : ∀ j : Fin m, diskMultiCutoutParam c R₀ ξ r ''
        Icc (((j : ℕ) + 1 : ℝ) * (2 * Real.pi * R₀ + 1))
          (((j : ℕ) + 1 : ℝ) * (2 * Real.pi * R₀ + 1) + 2 * Real.pi * r j) =
        Metric.sphere (ξ j) (r j) := fun j ↦ by
      have hrj_lt : r j < R₀ := by linarith [hinside j, norm_nonneg (ξ j - c)]
      have h2pi_lt : 2 * Real.pi * r j < 2 * Real.pi * R₀ :=
        mul_lt_mul_of_pos_left hrj_lt (by positivity)
      rw [← image_diskMultiCutoutInner_Icc (2 * Real.pi * R₀ + 1) ξ hr j]
      exact image_congr fun s hs ↦ (diskMultiCutoutParam_eventuallyEq_inner c hR₀ ξ r j s
        (by linarith [hs.1]) (by linarith [hs.2, h2pi_lt])).eq_of_nhds
    simp_rw [himg0, himgj]
  ae_differentiableAt_and_norm_deriv := by
    let M : ℝ := 2 * Real.pi * R₀ + 1
    let L : Fin (m + 1) → ℝ := Fin.cases 0 fun j ↦ ((j : ℕ) + 1 : ℝ) * M
    let R : Fin (m + 1) → ℝ := Fin.cases (2 * Real.pi * R₀) fun j ↦
      ((j : ℕ) + 1 : ℝ) * M + 2 * Real.pi * r j
    have hmeas : MeasurableSet (⋃ k : Fin (m + 1), Icc (L k) (R k)) :=
      MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
    filter_upwards [ae_restrict_mem hmeas] with s hs
    rw [mem_iUnion, Fin.exists_fin_succ] at hs
    simp only [Fin.cases_zero, Fin.cases_succ] at hs
    rcases hs with hs0 | ⟨j, hsj⟩
    · have heq := diskMultiCutoutParam_eventuallyEq_outer c hR₀ ξ r s
        (by linarith [hs0.1]) (by linarith [hs0.2])
      refine ⟨(hasDerivAt_diskMultiCutoutOuter c hR₀ s).differentiableAt.congr_of_eventuallyEq heq,
        ?_⟩
      rw [heq.deriv_eq, (hasDerivAt_diskMultiCutoutOuter c hR₀ s).deriv, norm_mul, Complex.norm_I,
        one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    · have hrj_lt : r j < R₀ := by linarith [hinside j, norm_nonneg (ξ j - c)]
      have h2pi_lt : 2 * Real.pi * r j < 2 * Real.pi * R₀ :=
        mul_lt_mul_of_pos_left hrj_lt (by positivity)
      have heq := diskMultiCutoutParam_eventuallyEq_inner c hR₀ ξ r j s
        (by linarith [hsj.1]) (by linarith [hsj.2, h2pi_lt])
      refine ⟨(hasDerivAt_diskMultiCutoutInner M ξ hr j s).differentiableAt.congr_of_eventuallyEq
        heq, ?_⟩
      rw [heq.deriv_eq, (hasDerivAt_diskMultiCutoutInner M ξ hr j s).deriv, norm_mul, norm_neg,
        Complex.norm_I, one_mul, show -Complex.I *
          (((s - ((j : ℕ) + 1 : ℝ) * M) / r j : ℝ) : ℂ) =
          ((-((s - ((j : ℕ) + 1 : ℝ) * M) / r j) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  scalar_cauchy {U} hU hU_sub {f} hf z hz := by
    rw [Complex.mem_diskMultiCutout_iff] at hz
    let M : ℝ := 2 * Real.pi * R₀ + 1
    let g : ℂ → ℂ := fun w ↦ f w * (w - z)⁻¹
    let C_dom : TauCeti.Contour.Cycle :=
      TauCeti.Contour.circleCycle c R₀ - ∑ j : Fin m, TauCeti.Contour.circleCycle (ξ j) (r j)
    let L : Fin (m + 1) → ℝ := Fin.cases 0 fun j ↦ ((j : ℕ) + 1 : ℝ) * M
    let R : Fin (m + 1) → ℝ := Fin.cases (2 * Real.pi * R₀) fun j ↦
      ((j : ℕ) + 1 : ℝ) * M + 2 * Real.pi * r j
    have hdisj_Icc : Pairwise fun a b : Fin (m + 1) ↦
        Disjoint (Icc (L a) (R a)) (Icc (L b) (R b)) :=
      diskMultiCutout_pairwise_disjoint_Icc c hR₀ ξ r hinside
    have hcont_k : ∀ k : Fin (m + 1),
        ContinuousOn (fun s ↦ f (diskMultiCutoutParam c R₀ ξ r s) *
          ((diskMultiCutoutParam c R₀ ξ r s - z)⁻¹ *
            deriv (diskMultiCutoutParam c R₀ ξ r) s)) (Icc (L k) (R k)) := by
      intro k
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · have hcp : ContinuousOn (diskMultiCutoutParam c R₀ ξ r) (Icc (L 0) (R 0)) := by
          intro s hs
          have heq := diskMultiCutoutParam_eventuallyEq_outer c hR₀ ξ r s
            (by dsimp [L] at hs; linarith [hs.1]) (by dsimp [R] at hs; linarith [hs.2])
          exact ((hasDerivAt_diskMultiCutoutOuter c hR₀ s).continuousAt
            |>.continuousWithinAt).congr_of_eventuallyEq (heq.filter_mono nhdsWithin_le_nhds)
            heq.eq_of_nhds
        have hcd : ContinuousOn (deriv (diskMultiCutoutParam c R₀ ξ r)) (Icc (L 0) (R 0)) := by
          have hc : Continuous (fun s : ℝ ↦
              Complex.I * Complex.exp (Complex.I * ((s / R₀ : ℝ) : ℂ))) := by fun_prop
          refine hc.continuousOn.congr fun s hs ↦ ?_
          have heq := diskMultiCutoutParam_eventuallyEq_outer c hR₀ ξ r s
            (by dsimp [L] at hs; linarith [hs.1]) (by dsimp [R] at hs; linarith [hs.2])
          rw [heq.deriv_eq, (hasDerivAt_diskMultiCutoutOuter c hR₀ s).deriv]
        have hmU : ∀ s ∈ Icc (L 0) (R 0), diskMultiCutoutParam c R₀ ξ r s ∈ U := fun s hs ↦ by
          have heq := (diskMultiCutoutParam_eventuallyEq_outer c hR₀ ξ r s
            (by dsimp [L] at hs; linarith [hs.1])
            (by dsimp [R] at hs; linarith [hs.2])).eq_of_nhds
          have hmem : diskMultiCutoutOuter c R₀ s ∈ Metric.sphere c R₀ :=
            image_diskMultiCutoutOuter_Icc c hR₀ ▸ mem_image_of_mem _ hs
          rw [heq]; refine hU_sub ?_
          rw [Complex.closure_diskMultiCutout_eq hR₀ hr hinside hsep,
            Complex.mem_closedDiskMultiCutout_iff]
          rw [Metric.mem_sphere, dist_eq_norm] at hmem
          refine ⟨hmem.le, fun j ↦ ?_⟩
          have htri : ‖diskMultiCutoutOuter c R₀ s - c‖ ≤
              ‖diskMultiCutoutOuter c R₀ s - ξ j‖ + ‖ξ j - c‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le
              (diskMultiCutoutOuter c R₀ s - ξ j) (ξ j - c)
          linarith [hinside j]
        have hnz : ∀ s ∈ Icc (L 0) (R 0), diskMultiCutoutParam c R₀ ξ r s - z ≠ 0 := by
          intro s hs h0
          have heq := (diskMultiCutoutParam_eventuallyEq_outer c hR₀ ξ r s
            (by dsimp [L] at hs; linarith [hs.1])
            (by dsimp [R] at hs; linarith [hs.2])).eq_of_nhds
          have hmem : diskMultiCutoutOuter c R₀ s ∈ Metric.sphere c R₀ :=
            image_diskMultiCutoutOuter_Icc c hR₀ ▸ mem_image_of_mem _ hs
          rw [Metric.mem_sphere, dist_eq_norm] at hmem
          rw [heq, sub_eq_zero] at h0; linarith [h0 ▸ hmem, hz.1]
        exact (hf.continuousOn.comp hcp hmU).mul (((hcp.sub continuousOn_const).inv₀ hnz).mul hcd)
      · have hrj_lt : r j < R₀ := by linarith [hinside j, norm_nonneg (ξ j - c)]
        have h2pi_lt : 2 * Real.pi * r j < 2 * Real.pi * R₀ :=
          mul_lt_mul_of_pos_left hrj_lt (by positivity)
        have hcp : ContinuousOn (diskMultiCutoutParam c R₀ ξ r) (Icc (L j.succ) (R j.succ)) := by
          intro s hs
          have heq := diskMultiCutoutParam_eventuallyEq_inner c hR₀ ξ r j s
            (by dsimp [L] at hs; linarith [hs.1]) (by dsimp [R] at hs; linarith [hs.2, h2pi_lt])
          exact ((hasDerivAt_diskMultiCutoutInner M ξ hr j s).continuousAt
            |>.continuousWithinAt).congr_of_eventuallyEq (heq.filter_mono nhdsWithin_le_nhds)
            heq.eq_of_nhds
        have hcd : ContinuousOn (deriv (diskMultiCutoutParam c R₀ ξ r))
            (Icc (L j.succ) (R j.succ)) := by
          have hc : Continuous (fun s : ℝ ↦ -Complex.I *
              Complex.exp (-Complex.I * (((s - ((j : ℕ) + 1 : ℝ) * M) / r j : ℝ) : ℂ))) := by
            fun_prop
          refine hc.continuousOn.congr fun s hs ↦ ?_
          have heq := diskMultiCutoutParam_eventuallyEq_inner c hR₀ ξ r j s
            (by dsimp [L] at hs; linarith [hs.1]) (by dsimp [R] at hs; linarith [hs.2, h2pi_lt])
          rw [heq.deriv_eq, (hasDerivAt_diskMultiCutoutInner M ξ hr j s).deriv]
        have hmU : ∀ s ∈ Icc (L j.succ) (R j.succ), diskMultiCutoutParam c R₀ ξ r s ∈ U := by
          intro s hs
          have heq := (diskMultiCutoutParam_eventuallyEq_inner c hR₀ ξ r j s
            (by dsimp [L] at hs; linarith [hs.1])
            (by dsimp [R] at hs; linarith [hs.2, h2pi_lt])).eq_of_nhds
          have hmem : diskMultiCutoutInner M ξ r j s ∈ Metric.sphere (ξ j) (r j) :=
            image_diskMultiCutoutInner_Icc M ξ hr j ▸ mem_image_of_mem _ hs
          rw [heq]; refine hU_sub ?_
          rw [Complex.closure_diskMultiCutout_eq hR₀ hr hinside hsep,
            Complex.mem_closedDiskMultiCutout_iff]
          rw [Metric.mem_sphere, dist_eq_norm] at hmem
          refine ⟨?_, fun i ↦ ?_⟩
          · have htri : ‖diskMultiCutoutInner M ξ r j s - c‖ ≤
                ‖diskMultiCutoutInner M ξ r j s - ξ j‖ + ‖ξ j - c‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le
                (diskMultiCutoutInner M ξ r j s - ξ j) (ξ j - c)
            linarith [hinside j]
          · rcases eq_or_ne i j with rfl | hne
            · exact hmem.ge
            · have htri : ‖ξ i - ξ j‖ ≤ ‖diskMultiCutoutInner M ξ r j s - ξ i‖ +
                  ‖diskMultiCutoutInner M ξ r j s - ξ j‖ := by
                have h1 := norm_add_le (ξ i - diskMultiCutoutInner M ξ r j s)
                  (diskMultiCutoutInner M ξ r j s - ξ j)
                rw [sub_add_sub_cancel, norm_sub_rev (ξ i) (diskMultiCutoutInner M ξ r j s)] at h1
                linarith
              linarith [hsep hne]
        have hnz : ∀ s ∈ Icc (L j.succ) (R j.succ),
            diskMultiCutoutParam c R₀ ξ r s - z ≠ 0 := by
          intro s hs h0
          have heq := (diskMultiCutoutParam_eventuallyEq_inner c hR₀ ξ r j s
            (by dsimp [L] at hs; linarith [hs.1])
            (by dsimp [R] at hs; linarith [hs.2, h2pi_lt])).eq_of_nhds
          have hmem : diskMultiCutoutInner M ξ r j s ∈ Metric.sphere (ξ j) (r j) :=
            image_diskMultiCutoutInner_Icc M ξ hr j ▸ mem_image_of_mem _ hs
          rw [Metric.mem_sphere, dist_eq_norm] at hmem
          rw [heq, sub_eq_zero] at h0; linarith [h0 ▸ hmem, hz.2 j]
        exact (hf.continuousOn.comp hcp hmU).mul (((hcp.sub continuousOn_const).inv₀ hnz).mul hcd)
    have hsplit : (∫ s in (⋃ k : Fin (m + 1), Icc (L k) (R k)),
        f (diskMultiCutoutParam c R₀ ξ r s) *
          ((diskMultiCutoutParam c R₀ ξ r s - z)⁻¹ *
            deriv (diskMultiCutoutParam c R₀ ξ r) s)) =
        TauCeti.Contour.Cycle.integral g C_dom := by
      rw [integral_iUnion_fintype (fun _ ↦ measurableSet_Icc) hdisj_Icc
        (fun k ↦ (hcont_k k).integrableOn_Icc), Fin.sum_univ_succ]
      have hI0 : (∫ s in Icc (L 0) (R 0), f (diskMultiCutoutParam c R₀ ξ r s) *
          ((diskMultiCutoutParam c R₀ ξ r s - z)⁻¹ *
            deriv (diskMultiCutoutParam c R₀ ξ r) s)) =
          TauCeti.Contour.Cycle.integral g (TauCeti.Contour.circleCycle c R₀) := by
        dsimp [L, R]
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by positivity),
          ← intervalIntegral_diskMultiCutoutOuter c hR₀ g]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le (by positivity)] at hs
        have heq := diskMultiCutoutParam_eventuallyEq_outer c hR₀ ξ r s
          (by linarith [hs.1]) (by linarith [hs.2])
        rw [heq.eq_of_nhds, heq.deriv_eq, smul_eq_mul]; dsimp only [g]; ring
      have hIj : ∀ j : Fin m, (∫ s in Icc (L j.succ) (R j.succ),
          f (diskMultiCutoutParam c R₀ ξ r s) *
            ((diskMultiCutoutParam c R₀ ξ r s - z)⁻¹ *
              deriv (diskMultiCutoutParam c R₀ ξ r) s)) =
          -(TauCeti.Contour.Cycle.integral g (TauCeti.Contour.circleCycle (ξ j) (r j))) := by
        intro j
        have hrj := hr j
        have hrj_lt : r j < R₀ := by linarith [hinside j, norm_nonneg (ξ j - c)]
        have h2pi_lt : 2 * Real.pi * r j < 2 * Real.pi * R₀ :=
          mul_lt_mul_of_pos_left hrj_lt (by positivity)
        dsimp [L, R]
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (le_add_of_nonneg_right (by positivity)),
          ← map_neg, ← intervalIntegral_diskMultiCutoutInner M ξ hr j g]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le (le_add_of_nonneg_right (by positivity))] at hs
        have heq := diskMultiCutoutParam_eventuallyEq_inner c hR₀ ξ r j s
          (by linarith [hs.1]) (by linarith [hs.2, h2pi_lt])
        rw [heq.eq_of_nhds, heq.deriv_eq, smul_eq_mul]; dsimp only [g]; ring
      rw [hI0, Finset.sum_congr rfl fun j _ ↦ hIj j, Finset.sum_neg_distrib,
        show C_dom = TauCeti.Contour.circleCycle c R₀ -
          ∑ j : Fin m, TauCeti.Contour.circleCycle (ξ j) (r j) from rfl,
        map_sub, map_sum, sub_eq_add_neg]
    obtain ⟨ε, hε_pos, hball_dom⟩ :=
      Metric.isOpen_iff.mp (Complex.isOpen_diskMultiCutout c R₀ ξ r) z hz
    let δ : ℝ := ε / 2
    have hδ_pos : 0 < δ := half_pos hε_pos
    have hball_sub : Metric.closedBall z δ ⊆ Complex.diskMultiCutout c R₀ ξ r :=
      (Metric.closedBall_subset_ball (half_lt_self hε_pos)).trans hball_dom
    let C_z : TauCeti.Contour.Cycle := TauCeti.Contour.circleCycle z δ
    have hg_diff : DifferentiableOn ℂ g (U \ {z}) :=
      (hf.mono sdiff_subset).mul
        ((differentiableOn_id.sub (differentiableOn_const z)).inv fun _ hw ↦ sub_ne_zero.mpr hw.2)
    have hC_in : TauCeti.Contour.Cycle.IsIn C_dom (U \ {z}) := by
      rw [TauCeti.Contour.Cycle.isIn_iff]
      intro w hw
      have htr : TauCeti.Contour.Cycle.trace C_dom ⊆
          frontier (Complex.diskMultiCutout c R₀ ξ r) := by
        rw [Complex.frontier_diskMultiCutout_eq hR₀ hr hinside hsep]
        dsimp only [C_dom]
        rw [sub_eq_add_neg]
        refine (TauCeti.Contour.Cycle.trace_add_subset _ _).trans ?_
        refine union_subset_union
          (by rw [TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hR₀]) ?_
        rw [TauCeti.Contour.Cycle.trace_neg]
        refine (TauCeti.Contour.Cycle.trace_sum_subset _ _).trans ?_
        intro x hx
        simp only [mem_iUnion, Finset.mem_univ, exists_true_left] at hx ⊢
        obtain ⟨j, hj⟩ := hx
        rw [TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos (hr j)] at hj
        exact ⟨j, hj⟩
      have hw_fr := htr hw
      rw [(Complex.isOpen_diskMultiCutout c R₀ ξ r).frontier_eq] at hw_fr
      exact ⟨hU_sub hw_fr.1, fun hwz ↦ hw_fr.2 (hwz ▸ hz)⟩
    have hD_in : TauCeti.Contour.Cycle.IsIn C_z (U \ {z}) := by
      rw [TauCeti.Contour.Cycle.isIn_iff]
      intro w hw
      dsimp only [C_z] at hw
      rw [TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hδ_pos] at hw
      refine ⟨hU_sub (subset_closure (hball_sub (Metric.sphere_subset_closedBall hw))),
        fun hwz ↦ by rw [Metric.mem_sphere, hwz, dist_self] at hw; linarith⟩
    have hCU : TauCeti.Contour.Cycle.IsNullHomologous C_dom U := by
      rw [TauCeti.Contour.Cycle.isNullHomologous_iff]
      intro w hwU
      have hnw : w ∉ Complex.closedDiskMultiCutout c R₀ ξ r := fun hw ↦
        hwU (hU_sub ((Complex.closure_diskMultiCutout_eq hR₀ hr hinside hsep).symm ▸ hw))
      rw [Complex.mem_closedDiskMultiCutout_iff, not_and_or, not_le, not_forall] at hnw
      simp_rw [not_le] at hnw
      dsimp only [C_dom]
      rw [map_sub, map_sum]
      rcases hnw with hgt | ⟨j₀, hj₀⟩
      · have hw0 : TauCeti.Contour.Cycle.windingNumber w (TauCeti.Contour.circleCycle c R₀) = 0 :=
          TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR₀.le
            (by rw [dist_eq_norm]; exact hgt)
        have hwj : ∀ j : Fin m,
            TauCeti.Contour.Cycle.windingNumber w (TauCeti.Contour.circleCycle (ξ j) (r j)) = 0 :=
          fun j ↦ TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (hr j).le
            (by rw [dist_eq_norm]
                have htri : ‖w - c‖ ≤ ‖w - ξ j‖ + ‖ξ j - c‖ := by
                  simpa [sub_add_sub_cancel] using norm_add_le (w - ξ j) (ξ j - c)
                linarith [hinside j])
        simp [hw0, hwj]
      · have hw0 : TauCeti.Contour.Cycle.windingNumber w (TauCeti.Contour.circleCycle c R₀) = 1 :=
          TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
            (by rw [dist_eq_norm]
                have htri : ‖w - c‖ ≤ ‖w - ξ j₀‖ + ‖ξ j₀ - c‖ := by
                  simpa [sub_add_sub_cancel] using norm_add_le (w - ξ j₀) (ξ j₀ - c)
                linarith [hinside j₀])
        have hwj : ∀ j : Fin m,
            TauCeti.Contour.Cycle.windingNumber w (TauCeti.Contour.circleCycle (ξ j) (r j)) =
              if j = j₀ then 1 else 0 := fun j ↦ by
          split_ifs with hij
          · subst hij
            exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
              (by rw [dist_eq_norm]; exact hj₀)
          · exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (hr j).le
              (by rw [dist_eq_norm]
                  have htri : ‖ξ j₀ - ξ j‖ ≤ ‖w - ξ j‖ + ‖w - ξ j₀‖ := by
                    have h1 := norm_add_le (ξ j₀ - w) (w - ξ j)
                    rw [sub_add_sub_cancel, norm_sub_rev (ξ j₀) w] at h1; linarith
                  linarith [hsep (Ne.symm hij)])
        simp_rw [hwj, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left trivial, hw0, sub_self]
    have hDU : TauCeti.Contour.Cycle.IsNullHomologous C_z U := by
      rw [TauCeti.Contour.Cycle.isNullHomologous_iff]
      intro w hwU
      have hnw : w ∉ Metric.closedBall z δ :=
        fun hw ↦ hwU (hU_sub (subset_closure (hball_sub hw)))
      rw [Metric.mem_closedBall, not_le] at hnw
      exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hδ_pos.le hnw
    have hCD : ∀ w ∈ ({z} : Set ℂ),
        TauCeti.Contour.Cycle.windingNumber w C_dom =
          TauCeti.Contour.Cycle.windingNumber w C_z := by
      intro w hw
      rw [mem_singleton_iff] at hw; subst hw
      dsimp only [C_dom, C_z]
      rw [map_sub, map_sum]
      have hw0 : TauCeti.Contour.Cycle.windingNumber w (TauCeti.Contour.circleCycle c R₀) = 1 :=
        TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
          (by rw [dist_eq_norm]; exact hz.1)
      have hwj : ∀ j : Fin m,
          TauCeti.Contour.Cycle.windingNumber w (TauCeti.Contour.circleCycle (ξ j) (r j)) = 0 :=
        fun j ↦ TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (hr j).le
          (by rw [dist_eq_norm]; exact hz.2 j)
      have hwz : TauCeti.Contour.Cycle.windingNumber w (TauCeti.Contour.circleCycle w δ) = 1 :=
        TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
          (by rw [dist_self]; exact hδ_pos)
      simp [hw0, hwj, hwz]
    have heq_cyc := TauCeti.Contour.Cycle.integral_eq_of_windingNumber_eq
      hU isClosed_singleton hg_diff hC_in hD_in hCU hDU hCD
    rw [hsplit, heq_cyc]
    dsimp only [C_z]
    rw [TauCeti.Contour.Cycle.integral_circleCycle]
    have hcirc : (∮ w in C(z, δ), (w - z)⁻¹ • f w) =
        (2 * (Real.pi : ℂ) * Complex.I) • f z :=
      (hf.mono (hball_sub.trans (subset_closure.trans hU_sub))).circleIntegral_sub_inv_smul
        (Metric.mem_ball_self hδ_pos)
    have hcongr_circ : (∮ w in C(z, δ), g w) = ∮ w in C(z, δ), (w - z)⁻¹ • f w :=
      circleIntegral.integral_congr hδ_pos.le fun w _ ↦ by
        dsimp only [g]; rw [smul_eq_mul, mul_comm]
    rw [hcongr_circ, hcirc, smul_eq_mul]
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp [h2piI]

/-- Eccentric single-disk cutout region
$\{z \in \mathbb{C} : |z - c| < R_0 \text{ and } |z - \xi| > r\}$. -/
@[expose] def Complex.eccentricDiskCutout (c : ℂ) (R₀ : ℝ) (ξ : ℂ) (r : ℝ) : Set ℂ :=
  Complex.diskMultiCutout c R₀ (fun _ : Fin 1 ↦ ξ) (fun _ ↦ r)

/-- Canonical 2-component `RectifiableBoundaryDomain` on `Complex.eccentricDiskCutout c R₀ ξ r`
whenever `0 < R₀`, `0 < r`, and `‖ξ - c‖ + r < R₀`. -/
noncomputable def Complex.rectifiableBoundaryDomain_eccentricDiskCutout
    (c : ℂ) {R₀ : ℝ} (hR₀ : 0 < R₀) (ξ : ℂ) {r : ℝ} (hr : 0 < r)
    (hinside : ‖ξ - c‖ + r < R₀) :
    Complex.RectifiableBoundaryDomain (Complex.eccentricDiskCutout c R₀ ξ r) :=
  Complex.rectifiableBoundaryDomain_diskMultiCutout c hR₀ (fun _ : Fin 1 ↦ ξ)
    (fun _ ↦ hr) (fun _ ↦ hinside) fun i j hij ↦ absurd (Subsingleton.elim i j) hij

private lemma diskMultiCutout_outer_outwardHalfPlane
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) {m : ℕ} {c : ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (ξ : Fin m → ℂ) {r : Fin m → ℝ} (hr : ∀ j : Fin m, 0 < r j)
    (hinside : ∀ j : Fin m, ‖ξ j - c‖ + r j < R₀)
    (hsep : Pairwise fun i j : Fin m ↦ r i + r j < ‖ξ i - ξ j‖)
    (hW : closure A.numericalRange ⊆ Metric.closedBall c R₀) :
    let D := Complex.rectifiableBoundaryDomain_diskMultiCutout c hR₀ ξ hr hinside hsep
    ∀ᵐ s ∂volume.restrict (Icc 0 (2 * Real.pi * R₀)),
      A.numericalRange ⊆ Complex.outwardHalfPlane (D.param s) (deriv D.param s) := by
  intro D
  refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs z hz ↦ ?_
  have heq := diskMultiCutoutParam_eventuallyEq_outer c hR₀ ξ r s
    (by linarith [hs.1]) (by linarith [hs.2])
  have hp : D.param s = diskMultiCutoutOuter c R₀ s := heq.eq_of_nhds
  have hd : deriv D.param s = Complex.I * Complex.exp (Complex.I * ((s / R₀ : ℝ) : ℂ)) := by
    rw [show deriv D.param s = deriv (diskMultiCutoutParam c R₀ ξ r) s from rfl,
      heq.deriv_eq, (hasDerivAt_diskMultiCutoutOuter c hR₀ s).deriv]
  rw [Complex.mem_outwardHalfPlane_iff_re_outwardNormal, hp, hd]
  rw [mul_div_cancel_left₀ _ Complex.I_ne_zero]
  let u : ℂ := Complex.exp (Complex.I * ((s / R₀ : ℝ) : ℂ))
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hu_star : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; push_cast; ring
  have hcz : c - z = -(z - c) := by ring
  have hexp : u * star (diskMultiCutoutOuter c R₀ s - z) =
      (R₀ : ℂ) - u * star (z - c) := by
    rw [diskMultiCutoutOuter, add_sub_right_comm, add_comm (c - z), star_add, star_mul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, mul_add, ← mul_assoc]
    change u * star u * (R₀ : ℂ) + u * star (c - z) = (R₀ : ℂ) - u * star (z - c)
    rw [hu_star, one_mul, hcz, star_neg, mul_neg]; ring
  rw [hexp, Complex.sub_re, Complex.ofReal_re]
  have hz_le : ‖z - c‖ ≤ R₀ :=
    (dist_eq_norm z c) ▸ Metric.mem_closedBall.mp (hW (subset_closure hz))
  have hre_le : (u * star (z - c)).re ≤ ‖z - c‖ := by
    calc (u * star (z - c)).re ≤ |(u * star (z - c)).re| := le_abs_self _
      _ ≤ ‖u * star (z - c)‖ := Complex.abs_re_le_norm _
      _ = ‖u‖ * ‖star (z - c)‖ := norm_mul _ _
      _ = ‖z - c‖ := by rw [hu_norm, one_mul, norm_star]
  linarith

private lemma diskMultiCutout_inner_arc_eq
    {m : ℕ} {c : ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀) (ξ : Fin m → ℂ) {r : Fin m → ℝ}
    (hr : ∀ j : Fin m, 0 < r j) (hinside : ∀ j : Fin m, ‖ξ j - c‖ + r j < R₀)
    (hsep : Pairwise fun i j : Fin m ↦ r i + r j < ‖ξ i - ξ j‖) (j : Fin m) :
    let D := Complex.rectifiableBoundaryDomain_diskMultiCutout c hR₀ ξ hr hinside hsep
    let M : ℝ := 2 * Real.pi * R₀ + 1
    ∀ᵐ s ∂volume.restrict
        (Icc (((j : ℕ) + 1 : ℝ) * M) (((j : ℕ) + 1 : ℝ) * M + 2 * Real.pi * r j)),
      D.param s - ξ j = Complex.I * (r j : ℂ) * deriv D.param s := by
  intro D M
  refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_
  have hrj_lt : r j < R₀ := by linarith [hinside j, norm_nonneg (ξ j - c)]
  have h2pi_lt : 2 * Real.pi * r j < 2 * Real.pi * R₀ :=
    mul_lt_mul_of_pos_left hrj_lt (by positivity)
  have heq := diskMultiCutoutParam_eventuallyEq_inner c hR₀ ξ r j s
    (by dsimp only [M] at hs; linarith [hs.1]) (by dsimp only [M] at hs; linarith [hs.2, h2pi_lt])
  have hp : D.param s = diskMultiCutoutInner M ξ r j s := heq.eq_of_nhds
  have hd : deriv D.param s = -Complex.I *
      Complex.exp (-Complex.I * (((s - ((j : ℕ) + 1 : ℝ) * M) / r j : ℝ) : ℂ)) := by
    change deriv (diskMultiCutoutParam c R₀ ξ r) s = _
    rw [heq.deriv_eq, (hasDerivAt_diskMultiCutoutInner M ξ hr j s).deriv]
  rw [hp, hd, diskMultiCutoutInner, add_sub_cancel_left]
  calc (r j : ℂ) *
        Complex.exp (-Complex.I * (((s - ((j : ℕ) + 1 : ℝ) * M) / r j : ℝ) : ℂ))
      = (-(Complex.I ^ 2)) * ((r j : ℂ) *
          Complex.exp (-Complex.I * (((s - ((j : ℕ) + 1 : ℝ) * M) / r j : ℝ) : ℂ))) := by
        rw [Complex.I_sq]; ring
    _ = Complex.I * (r j : ℂ) *
          (-Complex.I *
            Complex.exp (-Complex.I * (((s - ((j : ℕ) + 1 : ℝ) * M) / r j : ℝ) : ℂ))) := by
        ring

/-- Concrete Section 4.2 theorem on `Complex.eccentricDiskCutout c R₀ ξ R⁻¹`: when
$\overline{W(A)} \subseteq D(c, R_0)$, $\xi \in \rho(A)$, $w((A - \xi I)^{-1}) < R$, and
$|\xi - c| + R^{-1} < R_0$, $\overline{D(c, R_0) \cap \{|z - \xi| > R^{-1}\}}$ is a
$4$-spectral set for $A$. -/
theorem ContinuousLinearMap.isKSpectralSet_closure_eccentricDiskCutout_four
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) {c ξ : ℂ} {R₀ R : ℝ} (hR₀ : 0 < R₀) (hR : 0 < R)
    (hinside : ‖ξ - c‖ + R⁻¹ < R₀)
    (hW : closure A.numericalRange ⊆ Metric.ball c R₀)
    (hξ : ξ ∈ resolventSet ℂ A) (hnum : (resolvent A ξ).numericalRadius < R) :
    ContinuousLinearMap.IsKSpectralSet A
      (closure (Complex.eccentricDiskCutout c R₀ ξ R⁻¹)) 4 := by
  have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr hR
  have hsp : spectrum ℂ A ⊆ Complex.eccentricDiskCutout c R₀ ξ R⁻¹ := by
    intro μ hμ
    rw [Complex.eccentricDiskCutout, Complex.mem_diskMultiCutout_iff]
    refine ⟨?_, fun _ ↦ ?_⟩
    · exact (dist_eq_norm μ c) ▸
        Metric.mem_ball.mp (hW (A.spectrum_subset_closure_numericalRange hμ))
    · have hu_ξ : IsUnit (algebraMap ℂ (H →L[ℂ] H) ξ - A) :=
        spectrum.mem_resolventSet_iff.mp hξ
      have hμ_ne : μ ≠ ξ := by rintro rfl; exact spectrum.mem_iff.mp hμ hu_ξ
      have hinv_sp : (ξ - μ)⁻¹ ∈ spectrum ℂ (resolvent A ξ) := by
        intro hu_inv
        have hu_inv' : IsUnit (algebraMap ℂ (H →L[ℂ] H) (ξ - μ)⁻¹ - resolvent A ξ) :=
          spectrum.mem_resolventSet_iff.mp hu_inv
        have hmul1 : (algebraMap ℂ (H →L[ℂ] H) ξ - A) * resolvent A ξ = 1 :=
          Ring.mul_inverse_cancel _ hu_ξ
        have hid : algebraMap ℂ (H →L[ℂ] H) μ - A =
            ((ξ - μ) • (algebraMap ℂ (H →L[ℂ] H) ξ - A)) *
              (algebraMap ℂ (H →L[ℂ] H) (ξ - μ)⁻¹ - resolvent A ξ) := by
          rw [smul_mul_assoc, mul_sub]
          simp only [Algebra.algebraMap_eq_smul_one]
          rw [mul_smul_comm, mul_one]
          have hmul1' : (ξ • (1 : H →L[ℂ] H) - A) * resolvent A ξ = 1 := by
            simpa [Algebra.algebraMap_eq_smul_one] using hmul1
          rw [hmul1', smul_sub, smul_smul,
            mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm hμ_ne)), one_smul, sub_smul]
          abel
        obtain ⟨u0, hu0_eq⟩ := hu_ξ
        have hu_left : IsUnit ((ξ - μ) • (algebraMap ℂ (H →L[ℂ] H) ξ - A)) :=
          ⟨⟨(ξ - μ) • (u0 : H →L[ℂ] H), (ξ - μ)⁻¹ • ((u0⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H),
            by rw [smul_mul_smul_comm, u0.mul_inv,
                mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm hμ_ne)), one_smul],
            by rw [smul_mul_smul_comm, u0.inv_mul,
                inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hμ_ne)), one_smul]⟩,
            by simp [hu0_eq]⟩
        exact spectrum.mem_iff.mp hμ (hid ▸ hu_left.mul hu_inv')
      have hinv_lt : ‖(ξ - μ)⁻¹‖ < R :=
        ((resolvent A ξ).norm_le_numericalRadius_of_mem_spectrum hinv_sp).trans_lt hnum
      rw [norm_inv, norm_sub_rev ξ μ] at hinv_lt
      exact (inv_lt_comm₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hμ_ne)) hR).mp hinv_lt
  let D := Complex.rectifiableBoundaryDomain_eccentricDiskCutout c hR₀ ξ hRinv_pos hinside
  let M : ℝ := 2 * Real.pi * R₀ + 1
  let S₁ : Set ℝ := Icc 0 (2 * Real.pi * R₀)
  let S₂ : Set ℝ := Icc M (M + 2 * Real.pi * R⁻¹)
  have hS₁ : MeasurableSet S₁ := measurableSet_Icc
  have hS₂ : MeasurableSet S₂ := measurableSet_Icc
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]; intro s hs₁ hs₂; dsimp only [S₁, S₂, M] at hs₁ hs₂
    linarith [hs₁.2, hs₂.1]
  have hunion : S₁ ∪ S₂ = D.paramDomain := by
    ext s
    simp only [Complex.RectifiableBoundaryDomain.paramDomain_def, mem_iUnion, mem_union]
    simp [D, Complex.rectifiableBoundaryDomain_eccentricDiskCutout,
      Complex.rectifiableBoundaryDomain_diskMultiCutout, S₁, S₂, M,
      Fin.exists_fin_succ, Fin.cases_zero, Fin.cases_succ]
  have hconv := diskMultiCutout_outer_outwardHalfPlane A hR₀ (fun _ : Fin 1 ↦ ξ)
    (fun _ ↦ hRinv_pos) (fun _ ↦ hinside)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (hW.trans Metric.ball_subset_closedBall)
  have harc_raw := diskMultiCutout_inner_arc_eq hR₀ (fun _ : Fin 1 ↦ ξ)
    (fun _ ↦ hRinv_pos) (fun _ ↦ hinside)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) 0
  have harc : ∀ᵐ s ∂volume.restrict S₂,
      D.param s - ξ = Complex.I * ((R⁻¹ : ℝ) : ℂ) * deriv D.param s := by
    simpa [D, Complex.rectifiableBoundaryDomain_eccentricDiskCutout, S₂, M] using harc_raw
  exact D.isKSpectralSet_closure_convexCutoutDisk_four
    hsp hS₁ hS₂ hdisj hunion hconv hξ hR hnum.le harc

/-- Concrete Section 4.4 multi-disk theorem on `Complex.diskMultiCutout c R₀ ξ r`. -/
theorem ContinuousLinearMap.isKSpectralSet_closure_diskMultiCutout_sum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) {m : ℕ} {c : ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    {ξ : Fin m → ℂ} {r : Fin m → ℝ} (hr : ∀ j : Fin m, 0 < r j)
    (hinside : ∀ j : Fin m, ‖ξ j - c‖ + r j < R₀)
    (hsep : Pairwise fun i j : Fin m ↦ r i + r j < ‖ξ i - ξ j‖)
    (hW : closure A.numericalRange ⊆ Metric.closedBall c R₀)
    (hsp : spectrum ℂ A ⊆ Complex.diskMultiCutout c R₀ ξ r)
    (hξ : ∀ j : Fin m, ξ j ∈ resolventSet ℂ A)
    (hnum : ∀ j : Fin m, r j * (resolvent A (ξ j)).numericalRadius ≤ 1) :
    ContinuousLinearMap.IsKSpectralSet A
      (closure (Complex.diskMultiCutout c R₀ ξ r))
      (2 + ∑ j : Fin m,
        Complex.RectifiableBoundaryDomain.cutoutMultiDiskWeight A ξ r j) := by
  let D := Complex.rectifiableBoundaryDomain_diskMultiCutout c hR₀ ξ hr hinside hsep
  let M : ℝ := 2 * Real.pi * R₀ + 1
  let S₀ : Set ℝ := Icc 0 (2 * Real.pi * R₀)
  let S : Fin m → Set ℝ := fun j ↦
    Icc (((j : ℕ) + 1 : ℝ) * M) (((j : ℕ) + 1 : ℝ) * M + 2 * Real.pi * r j)
  have hS₀ : MeasurableSet S₀ := measurableSet_Icc
  have hS : ∀ j : Fin m, MeasurableSet (S j) := fun _ ↦ measurableSet_Icc
  have hdisj₀ : ∀ j : Fin m, Disjoint S₀ (S j) := fun j ↦ by
    rw [Set.disjoint_left]; intro s hs0 hsj
    have hM_nn : 0 ≤ (j : ℝ) * M := by positivity
    dsimp only [S₀, S, M] at hs0 hsj; linarith [hs0.2, hsj.1]
  have hdisj : Pairwise fun i j : Fin m ↦ Disjoint (S i) (S j) := by
    have hord : ∀ i j : Fin m, i < j → Disjoint (S i) (S j) := fun i j hij ↦ by
      rw [Set.disjoint_left]; intro s hsi hsj
      have hij' : ((i : ℕ) + 1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast hij
      have hri_lt : r i < R₀ := by linarith [hinside i, norm_nonneg (ξ i - c)]
      have hlen : 2 * Real.pi * r i < M := by
        dsimp only [M]
        have h2 : 2 * Real.pi * r i < 2 * Real.pi * R₀ :=
          mul_lt_mul_of_pos_left hri_lt (by positivity)
        linarith
      have hM : 0 < M := by positivity
      have h1 : (((i : ℕ) + 1 : ℝ) * M) + M ≤ ((j : ℕ) + 1 : ℝ) * M := by nlinarith
      dsimp only [S, M] at hsi hsj; linarith [hsi.2, hsj.1, hlen]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hord i j h
    · exact (hord j i h).symm
  have hunion : S₀ ∪ (⋃ j : Fin m, S j) = D.paramDomain := by
    ext s
    simp only [Complex.RectifiableBoundaryDomain.paramDomain_def, mem_iUnion, mem_union]
    simp [D, Complex.rectifiableBoundaryDomain_diskMultiCutout, S₀, S, M,
      Fin.exists_fin_succ, Fin.cases_zero, Fin.cases_succ]
  exact D.isKSpectralSet_closure_convexCutoutMultiDisk_sum
    hsp hS₀ hS hdisj₀ hdisj hunion hr hξ hnum
    (diskMultiCutout_outer_outwardHalfPlane A hR₀ ξ hr hinside hsep hW)
    (fun j ↦ diskMultiCutout_inner_arc_eq hR₀ ξ hr hinside hsep j)

end ConcreteCutoutDomains

end Papers.arxiv_2609_22460
