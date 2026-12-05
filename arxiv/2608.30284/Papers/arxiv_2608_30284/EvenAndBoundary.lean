module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dragomir Grozev, Nikolai Nikolov, "A Note on the Converse Sendov Problem", arXiv:2608.30284
(2026-08-31), https://arxiv.org/abs/2608.30284. Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2608_30284.Defs

/-!
# Converse Sendov Problem: Boundary Cases, Fractional Inversion, and Even Degrees

Formalization of the boundary cases $r = 0$ and $r = 1$, the fractional inversion
$x = (z - r)^{-1}$, the Sofi–Shah inequality, the sharp even-degree bound $E(r) = \sqrt{1 - r^2}$,
its equality characterization, and the resulting formula for the even-degree converse Sendov
radius $R_n(r)$ from Dragomir Grozev and Nikolai Nikolov, *A Note on the Converse Sendov Problem*
(`arXiv:2608.30284`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2608_30284`:

- **Boundary `r = 0`**:
  - `infDist_zero_le_one`
  - `infDist_zero_eq_one_iff`
  - `isRoot_derivative_zero_and_infDist_eq_one_iff`
- **Sofi–Shah inequality and general bound**:
  - `exists_norm_sub_sq_le_of_isRoot_derivative`
  - `infDist_rootSet_le_converseSendovEvenBound`
- **Boundary `r = 1`**:
  - `infDist_eq_zero_and_two_le_rootMultiplicity_of_norm_eq_one`
  - `isRoot_derivative_and_infDist_eq_zero_iff_two_le_rootMultiplicity`
  - `infDist_eq_zero_iff_two_le_rootMultiplicity_of_norm_eq_one`
- **Fractional inversion `x = (z - r)⁻¹`**:
  - `norm_le_one_iff_norm_inv_sub_ge`
  - `norm_eq_one_iff_norm_inv_sub_eq`
  - `re_le_of_norm_le_and_norm_sub_ge`
  - `re_eq_iff_of_norm_le_and_norm_sub_ge`
- **Even-degree sharpness and equality characterization**:
  - `converseSendovEvenExtremal_rootSet_subset`
  - `isRoot_derivative_converseSendovEvenExtremal`
  - `infDist_converseSendovEvenExtremal`
  - `infDist_rootSet_eq_converseSendovEvenBound_iff`
- **Even-degree converse Sendov radius**:
  - `converseSendovRadius_even`

## Source correspondence

All references are to `Sendov_converse_problem.tex` (`arXiv:2608.30284`):
- Section 1 (Sofi–Shah inequality), Theorem 1, and equation (1):
  `exists_norm_sub_sq_le_of_isRoot_derivative`,
  `infDist_rootSet_le_converseSendovEvenBound`,
  `converseSendovRadius_even`.
- Boundary case $r = 0$ (Section 1; Section 3):
  `infDist_zero_le_one`, `infDist_zero_eq_one_iff`,
  `isRoot_derivative_zero_and_infDist_eq_one_iff`.
- Boundary case $r = 1$ (Section 1; Section 3):
  `infDist_eq_zero_and_two_le_rootMultiplicity_of_norm_eq_one`,
  `isRoot_derivative_and_infDist_eq_zero_iff_two_le_rootMultiplicity`,
  `infDist_eq_zero_iff_two_le_rootMultiplicity_of_norm_eq_one`.
- Fractional inversion, equations (5)–(6) (Section 3):
  `norm_le_one_iff_norm_inv_sub_ge`,
  `norm_eq_one_iff_norm_inv_sub_eq`,
  `re_le_of_norm_le_and_norm_sub_ge`,
  `re_eq_iff_of_norm_le_and_norm_sub_ge`.
- Even-degree extremal polynomial and equality characterization (Section 1; Section 3):
  `converseSendovEvenExtremal_rootSet_subset`,
  `isRoot_derivative_converseSendovEvenExtremal`,
  `infDist_converseSendovEvenExtremal`,
  `infDist_rootSet_eq_converseSendovEvenBound_iff`.
-/

@[expose] public section

open Polynomial
open scoped Polynomial

namespace Papers.arxiv_2608_30284

private lemma multiset_map_sum_nonneg {α : Type*} (s : Multiset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    0 ≤ (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons b t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hb : 0 ≤ f b := hf b (Multiset.mem_cons_self _ _)
    have ht : 0 ≤ (t.map f).sum := ih fun a ha ↦ hf a (Multiset.mem_cons_of_mem ha)
    linarith

private lemma multiset_map_sum_nonpos {α : Type*} (s : Multiset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, f a ≤ 0) :
    (s.map f).sum ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons b t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hb : f b ≤ 0 := hf b (Multiset.mem_cons_self _ _)
    have ht : (t.map f).sum ≤ 0 := ih fun a ha ↦ hf a (Multiset.mem_cons_of_mem ha)
    linarith

private lemma multiset_map_sum_eq_zero_of_nonpos {α : Type*} {s : Multiset α} {f : α → ℝ}
    (hf : ∀ a ∈ s, f a ≤ 0) (hsum : (s.map f).sum = 0) :
    ∀ a ∈ s, f a = 0 := by
  classical
  intro a ha
  have hfa : f a ≤ 0 := hf a ha
  have hrest : ((s.erase a).map f).sum ≤ 0 :=
    multiset_map_sum_nonpos (s.erase a) f fun b hb ↦ hf b (Multiset.mem_of_mem_erase hb)
  have hsplit : (s.map f).sum = f a + ((s.erase a).map f).sum := by
    conv_lhs => rw [← Multiset.cons_erase ha, Multiset.map_cons, Multiset.sum_cons]
  linarith

private lemma re_mul_inv_sub_eq {w z : ℂ} (hwz : w ≠ z) :
    (w * (w - z)⁻¹).re = (‖z - w‖ ^ 2 - (‖z‖ ^ 2 - ‖w‖ ^ 2)) / (2 * ‖w - z‖ ^ 2) := by
  have hd : Complex.normSq (w - z) ≠ 0 := mt Complex.normSq_eq_zero.mp (sub_ne_zero.mpr hwz)
  have hd' : Complex.normSq (z - w) = Complex.normSq (w - z) := by
    rw [← neg_sub, Complex.normSq_neg]
  rw [Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.sq_norm, Complex.sq_norm,
    Complex.sq_norm, Complex.sq_norm, hd']
  field_simp [hd]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

private lemma monic_eq_prod_roots {p : ℂ[X]} (hp : p.Monic) :
    p = (p.roots.map fun z ↦ X - C z).prod := by
  have h := (IsAlgClosed.splits p).eq_prod_roots
  rwa [hp.leadingCoeff, C_1, one_mul] at h

/-! ### Boundary `r = 0` -/

/-- If `p` is a monic complex polynomial of degree at least `2` whose zeros lie in the closed
unit disk, then `Metric.infDist 0 (p.rootSet ℂ) ≤ 1`. -/
theorem infDist_zero_le_one {p : ℂ[X]} (hp : p.Monic) (hdeg : 2 ≤ p.natDegree)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) :
    Metric.infDist 0 (p.rootSet ℂ) ≤ 1 := by
  have hcard : 0 < p.roots.card := by
    have hsplit : p.natDegree = p.roots.card := (IsAlgClosed.splits p).natDegree_eq_card_roots
    omega
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  have hz_mem : z ∈ p.rootSet ℂ := (mem_roots_iff_mem_rootSet hp.ne_zero).mp hz
  have hz_norm : ‖z‖ ≤ 1 := by simpa using hroots hz_mem
  calc
    Metric.infDist 0 (p.rootSet ℂ) ≤ dist (0 : ℂ) z := Metric.infDist_le_dist_of_mem hz_mem
    _ = ‖z‖ := by simp [dist_eq_norm]
    _ ≤ 1 := hz_norm

/-- When `0` is a critical point of a monic complex polynomial `p` of degree at least `2` with
all zeros in the closed unit disk, `Metric.infDist 0 (p.rootSet ℂ) = 1` holds if and only if
all roots have norm `1` and their sum is `0`. -/
theorem infDist_zero_eq_one_iff {p : ℂ[X]} (hp : p.Monic) (hdeg : 2 ≤ p.natDegree)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) (hw : p.derivative.IsRoot 0) :
    Metric.infDist 0 (p.rootSet ℂ) = 1 ↔ (∀ z ∈ p.roots, ‖z‖ = 1) ∧ p.roots.sum = 0 := by
  have hp_pos : 0 < p.natDegree := by omega
  constructor
  · intro hdist
    have hnorm : ∀ z ∈ p.roots, ‖z‖ = 1 := by
      intro z hz
      have hz_le : ‖z‖ ≤ 1 := by
        simpa using hroots ((mem_roots_iff_mem_rootSet hp.ne_zero).mp hz)
      have hz_ge : 1 ≤ ‖z‖ := by
        simpa using (le_infDist_rootSet_iff hp_pos).mp hdist.ge z hz
      exact le_antisymm hz_le hz_ge
    refine ⟨hnorm, ?_⟩
    have hp0 : p.eval 0 ≠ 0 := by
      intro hev
      have h0_mem : (0 : ℂ) ∈ p.roots := (mem_roots hp.ne_zero).mpr hev
      have h0_norm : ‖(0 : ℂ)‖ = 1 := hnorm 0 h0_mem
      simp at h0_norm
    have hinv : (p.roots.map fun z ↦ (0 - z)⁻¹).sum = 0 :=
      (isRoot_derivative_iff_sum_inv_eq_zero hp hp0).mp hw
    have hconj : (p.roots.map fun z ↦ (0 - z)⁻¹).sum = -starRingEnd ℂ p.roots.sum := by
      have hcongr :
          p.roots.map (fun z ↦ (0 - z)⁻¹) = p.roots.map (fun z ↦ -starRingEnd ℂ z) := by
        refine Multiset.map_congr rfl fun z hz ↦ ?_
        rw [zero_sub, inv_neg, Complex.inv_eq_conj (hnorm z hz)]
      rw [hcongr, Multiset.sum_map_neg, ← map_multiset_sum (starRingEnd ℂ)]
    rw [hconj, neg_eq_zero, map_eq_zero] at hinv
    exact hinv
  · rintro ⟨hnorm, _⟩
    have hge : 1 ≤ Metric.infDist 0 (p.rootSet ℂ) :=
      (le_infDist_rootSet_iff hp_pos).mpr fun z hz ↦ by simpa using (hnorm z hz).ge
    exact le_antisymm (infDist_zero_le_one hp hdeg hroots) hge

/-- For a monic complex polynomial `p` of degree at least `2` with all zeros in the closed unit
disk, `0` is a critical point with `Metric.infDist 0 (p.rootSet ℂ) = 1` if and only if all
zeros of `p` lie on the unit circle and sum to `0`. -/
theorem isRoot_derivative_zero_and_infDist_eq_one_iff {p : ℂ[X]} (hp : p.Monic)
    (hdeg : 2 ≤ p.natDegree) (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) :
    (p.derivative.IsRoot 0 ∧ Metric.infDist 0 (p.rootSet ℂ) = 1) ↔
      p.rootSet ℂ ⊆ Metric.sphere (0 : ℂ) 1 ∧ p.roots.sum = 0 := by
  constructor
  · rintro ⟨hw, hdist⟩
    obtain ⟨hnorm, hsum⟩ := (infDist_zero_eq_one_iff hp hdeg hroots hw).mp hdist
    refine ⟨fun z hz ↦ ?_, hsum⟩
    simpa [Metric.mem_sphere] using hnorm z ((mem_roots_iff_mem_rootSet hp.ne_zero).mpr hz)
  · rintro ⟨hsphere, hsum⟩
    have hnorm : ∀ z ∈ p.roots, ‖z‖ = 1 := fun z hz ↦ by
      simpa [Metric.mem_sphere] using hsphere ((mem_roots_iff_mem_rootSet hp.ne_zero).mp hz)
    have hp0 : p.eval 0 ≠ 0 := by
      intro hev
      have h0_mem : (0 : ℂ) ∈ p.roots := (mem_roots hp.ne_zero).mpr hev
      have h0_norm : ‖(0 : ℂ)‖ = 1 := hnorm 0 h0_mem
      simp at h0_norm
    have hw : p.derivative.IsRoot 0 := by
      rw [isRoot_derivative_iff_sum_inv_eq_zero hp hp0]
      have hcongr :
          p.roots.map (fun z ↦ (0 - z)⁻¹) = p.roots.map (fun z ↦ -starRingEnd ℂ z) := by
        refine Multiset.map_congr rfl fun z hz ↦ ?_
        rw [zero_sub, inv_neg, Complex.inv_eq_conj (hnorm z hz)]
      rw [hcongr, Multiset.sum_map_neg, ← map_multiset_sum (starRingEnd ℂ), hsum, map_zero,
        neg_zero]
    exact ⟨hw, (infDist_zero_eq_one_iff hp hdeg hroots hw).mpr ⟨hnorm, hsum⟩⟩

/-! ### Sofi–Shah Inequality and General Even Bound -/

/-- Sofi–Shah inequality: for any critical point `w` of a monic complex polynomial `p` of degree
at least `2`, there exists a root `z ∈ p.roots` satisfying `‖z - w‖ ^ 2 ≤ ‖z‖ ^ 2 - ‖w‖ ^ 2`. -/
theorem exists_norm_sub_sq_le_of_isRoot_derivative {p : ℂ[X]} (hp : p.Monic)
    (hdeg : 2 ≤ p.natDegree) {w : ℂ} (hw : p.derivative.IsRoot w) :
    ∃ z ∈ p.roots, ‖z - w‖ ^ 2 ≤ ‖z‖ ^ 2 - ‖w‖ ^ 2 := by
  by_cases hpw : p.eval w = 0
  · refine ⟨w, (mem_roots hp.ne_zero).mpr hpw, ?_⟩
    simp
  have hsum : (p.roots.map fun z ↦ (w - z)⁻¹).sum = 0 :=
    (isRoot_derivative_iff_sum_inv_eq_zero hp hpw).mp hw
  have hwsum : (p.roots.map fun z ↦ (w * (w - z)⁻¹).re).sum = 0 := by
    have hmul : (p.roots.map fun z ↦ w * (w - z)⁻¹).sum = 0 := by
      rw [Multiset.sum_map_mul_left, hsum, mul_zero]
    have hre :
        (p.roots.map fun z ↦ (w * (w - z)⁻¹).re).sum =
          ((p.roots.map fun z ↦ w * (w - z)⁻¹).sum).re := by
      simpa [Multiset.map_map] using
        (map_multiset_sum Complex.reAddGroupHom (p.roots.map fun z ↦ w * (w - z)⁻¹)).symm
    rw [hre, hmul, Complex.zero_re]
  by_contra! hgt
  have hpos_all : ∀ z ∈ p.roots, 0 < (w * (w - z)⁻¹).re := by
    intro z hz
    have hwz : w ≠ z := by
      rintro rfl
      exact hpw ((mem_roots hp.ne_zero).mp hz)
    rw [re_mul_inv_sub_eq hwz]
    have hden : 0 < 2 * ‖w - z‖ ^ 2 := by
      have hnz : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
      positivity
    exact div_pos (sub_pos.mpr (hgt z hz)) hden
  have hcard : 0 < p.roots.card := by
    have hsplit : p.natDegree = p.roots.card := (IsAlgClosed.splits p).natDegree_eq_card_roots
    omega
  obtain ⟨z₀, hz₀⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  have hrest : 0 ≤ ((p.roots.erase z₀).map fun z ↦ (w * (w - z)⁻¹).re).sum :=
    multiset_map_sum_nonneg _ _ fun z hz ↦ (hpos_all z (Multiset.mem_of_mem_erase hz)).le
  have hsplit :
      (p.roots.map fun z ↦ (w * (w - z)⁻¹).re).sum =
        (w * (w - z₀)⁻¹).re + ((p.roots.erase z₀).map fun z ↦ (w * (w - z)⁻¹).re).sum := by
    conv_lhs => rw [← Multiset.cons_erase hz₀, Multiset.map_cons, Multiset.sum_cons]
  linarith [hpos_all z₀ hz₀]

/-- For every monic complex polynomial `p` of degree at least `2` with all zeros in the closed
unit disk and any critical point `w`, the distance from `w` to `p.rootSet ℂ` is at most
`converseSendovEvenBound ‖w‖`. -/
theorem infDist_rootSet_le_converseSendovEvenBound {p : ℂ[X]} (hp : p.Monic)
    (hdeg : 2 ≤ p.natDegree) (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) {w : ℂ}
    (hw : p.derivative.IsRoot w) :
    Metric.infDist w (p.rootSet ℂ) ≤ converseSendovEvenBound ‖w‖ := by
  obtain ⟨z, hz, hsq⟩ := exists_norm_sub_sq_le_of_isRoot_derivative hp hdeg hw
  have hz_mem : z ∈ p.rootSet ℂ := (mem_roots_iff_mem_rootSet hp.ne_zero).mp hz
  have hz_norm : ‖z‖ ≤ 1 := by simpa using hroots hz_mem
  have hsq1 : ‖z - w‖ ^ 2 ≤ 1 - ‖w‖ ^ 2 := by
    have hz_sq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    linarith
  have hle : ‖z - w‖ ≤ converseSendovEvenBound ‖w‖ := by
    rw [converseSendovEvenBound_def]
    exact Real.le_sqrt_of_sq_le hsq1
  exact (infDist_rootSet_le_norm_sub_of_mem_roots hp.ne_zero hz).trans hle

/-! ### Boundary `r = 1` -/

/-- If `w` is a critical point with `‖w‖ = 1` of a monic complex polynomial `p` of degree at least
`2` whose zeros lie in the closed unit disk, then `w` is a zero of `p` of multiplicity at least
`2` (so `Metric.infDist w (p.rootSet ℂ) = 0`). -/
theorem infDist_eq_zero_and_two_le_rootMultiplicity_of_norm_eq_one {p : ℂ[X]} (hp : p.Monic)
    (hdeg : 2 ≤ p.natDegree) (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) {w : ℂ}
    (hw_norm : ‖w‖ = 1) (hw : p.derivative.IsRoot w) :
    Metric.infDist w (p.rootSet ℂ) = 0 ∧ 2 ≤ p.rootMultiplicity w := by
  obtain ⟨z, hz, hsq⟩ := exists_norm_sub_sq_le_of_isRoot_derivative hp hdeg hw
  have hz_mem : z ∈ p.rootSet ℂ := (mem_roots_iff_mem_rootSet hp.ne_zero).mp hz
  have hz_norm : ‖z‖ ≤ 1 := by simpa using hroots hz_mem
  have hz_eq : z = w := by
    have hnorm_sq : ‖z - w‖ ^ 2 ≤ 0 := by
      have hz_sq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      nlinarith [hw_norm]
    have hnorm0 : ‖z - w‖ = 0 := by nlinarith [norm_nonneg (z - w)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  rcases hz_eq with rfl
  refine ⟨Metric.infDist_zero_of_mem hz_mem, ?_⟩
  have hw_root : p.IsRoot z := (mem_roots hp.ne_zero).mp hz
  exact (one_lt_rootMultiplicity_iff_isRoot hp.ne_zero).mpr ⟨hw_root, hw⟩

/-- Under the standing hypotheses on `p` with `‖w‖ = 1`, `w` is a critical point with
`Metric.infDist w (p.rootSet ℂ) = 0` if and only if `w` is a root of multiplicity at least `2`.
-/
theorem isRoot_derivative_and_infDist_eq_zero_iff_two_le_rootMultiplicity {p : ℂ[X]}
    (hp : p.Monic) (hdeg : 2 ≤ p.natDegree)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) {w : ℂ} (hw_norm : ‖w‖ = 1) :
    (p.derivative.IsRoot w ∧ Metric.infDist w (p.rootSet ℂ) = 0) ↔ 2 ≤ p.rootMultiplicity w := by
  constructor
  · rintro ⟨hw, _⟩
    exact (infDist_eq_zero_and_two_le_rootMultiplicity_of_norm_eq_one hp hdeg hroots hw_norm hw).2
  · intro hmul
    obtain ⟨hw_root, hw_deriv⟩ :=
      (one_lt_rootMultiplicity_iff_isRoot hp.ne_zero).mp (Nat.lt_of_lt_of_le Nat.one_lt_two hmul)
    have hw_mem : w ∈ p.rootSet ℂ :=
      (mem_rootSet_of_ne hp.ne_zero).mpr (by simpa using hw_root)
    exact ⟨hw_deriv, Metric.infDist_zero_of_mem hw_mem⟩

/-- For a critical point `w` with `‖w‖ = 1` of a monic complex polynomial `p` of degree at least
`2` with all zeros in the closed unit disk, `Metric.infDist w (p.rootSet ℂ) = 0` if and only if
`2 ≤ p.rootMultiplicity w`. -/
theorem infDist_eq_zero_iff_two_le_rootMultiplicity_of_norm_eq_one {p : ℂ[X]} (hp : p.Monic)
    (hdeg : 2 ≤ p.natDegree) (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) {w : ℂ}
    (hw_norm : ‖w‖ = 1) (hw : p.derivative.IsRoot w) :
    Metric.infDist w (p.rootSet ℂ) = 0 ↔ 2 ≤ p.rootMultiplicity w := by
  rw [← isRoot_derivative_and_infDist_eq_zero_iff_two_le_rootMultiplicity hp hdeg hroots hw_norm]
  exact (and_iff_right hw).symm

/-! ### Fractional Inversion `x = (z - r)⁻¹` -/

private lemma norm_inv_sub_sq_sub_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ} (hz : z ≠ r) :
    ‖(z - (r : ℂ))⁻¹ - ((r / (1 - r ^ 2) : ℝ) : ℂ)‖ ^ 2 - (1 / (1 - r ^ 2)) ^ 2 =
      (1 - ‖z‖ ^ 2) / ((1 - r ^ 2) * ‖z - (r : ℂ)‖ ^ 2) := by
  have hdenom_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hdenom : 1 - r ^ 2 ≠ 0 := hdenom_pos.ne'
  have hzr : z - (r : ℂ) ≠ 0 := sub_ne_zero.mpr hz
  have hzr_norm : ‖z - (r : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hzr
  have hsub :
      (z - (r : ℂ))⁻¹ - ((r / (1 - r ^ 2) : ℝ) : ℂ) =
        (1 - (r : ℂ) * z) / ((1 - (r : ℂ) ^ 2) * (z - (r : ℂ))) := by
    have hden_c : (1 - (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hdenom
    push_cast
    field_simp [hzr, hden_c]
    ring
  have h1r : ‖(1 - (r : ℂ) ^ 2)‖ ^ 2 = (1 - r ^ 2) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnum : ‖1 - (r : ℂ) * z‖ ^ 2 - ‖z - (r : ℂ)‖ ^ 2 = (1 - r ^ 2) * (1 - ‖z‖ ^ 2) := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hsub, norm_div, norm_mul, div_pow, mul_pow, h1r]
  field_simp [hdenom, hzr_norm]
  linarith [hnum]

/-- For `0 < r < 1` and `z ≠ r`, `‖z‖ ≤ 1` holds if and only if
`1 / (1 - r ^ 2) ≤ ‖(z - (r : ℂ))⁻¹ - ((r / (1 - r ^ 2) : ℝ) : ℂ)‖`. -/
theorem norm_le_one_iff_norm_inv_sub_ge {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ}
    (hz : z ≠ r) :
    ‖z‖ ≤ 1 ↔ 1 / (1 - r ^ 2) ≤ ‖(z - (r : ℂ))⁻¹ - ((r / (1 - r ^ 2) : ℝ) : ℂ)‖ := by
  have hdenom_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hzr_pos : 0 < ‖z - (r : ℂ)‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
  have hden_pos : 0 < (1 - r ^ 2) * ‖z - (r : ℂ)‖ ^ 2 := mul_pos hdenom_pos hzr_pos
  have hid := norm_inv_sub_sq_sub_sq hr0 hr1 hz
  have hb_nonneg : 0 ≤ 1 / (1 - r ^ 2) := div_nonneg zero_le_one hdenom_pos.le
  constructor
  · intro hz1
    have hnum_nonneg : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hdiff_nonneg : 0 ≤ (1 - ‖z‖ ^ 2) / ((1 - r ^ 2) * ‖z - (r : ℂ)‖ ^ 2) :=
      div_nonneg hnum_nonneg hden_pos.le
    have hsq_le :
        (1 / (1 - r ^ 2)) ^ 2 ≤ ‖(z - (r : ℂ))⁻¹ - ((r / (1 - r ^ 2) : ℝ) : ℂ)‖ ^ 2 := by
      linarith
    nlinarith [norm_nonneg ((z - (r : ℂ))⁻¹ - ((r / (1 - r ^ 2) : ℝ) : ℂ))]
  · intro hge
    have hsq_le :
        (1 / (1 - r ^ 2)) ^ 2 ≤ ‖(z - (r : ℂ))⁻¹ - ((r / (1 - r ^ 2) : ℝ) : ℂ)‖ ^ 2 := by
      nlinarith
    have hdiff_nonneg : 0 ≤ (1 - ‖z‖ ^ 2) / ((1 - r ^ 2) * ‖z - (r : ℂ)‖ ^ 2) := by linarith
    have hnum_nonneg : 0 ≤ 1 - ‖z‖ ^ 2 := by
      simpa using (le_div_iff₀ hden_pos).mp hdiff_nonneg
    nlinarith [norm_nonneg z]

/-- For `0 < r < 1` and `z ≠ r`, `‖z‖ = 1` holds if and only if
`‖(z - (r : ℂ))⁻¹ - ((r / (1 - r ^ 2) : ℝ) : ℂ)‖ = 1 / (1 - r ^ 2)`. -/
theorem norm_eq_one_iff_norm_inv_sub_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ}
    (hz : z ≠ r) :
    ‖z‖ = 1 ↔ ‖(z - (r : ℂ))⁻¹ - ((r / (1 - r ^ 2) : ℝ) : ℂ)‖ = 1 / (1 - r ^ 2) := by
  have hdenom_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hzr_pos : 0 < ‖z - (r : ℂ)‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
  have hden_pos : 0 < (1 - r ^ 2) * ‖z - (r : ℂ)‖ ^ 2 := mul_pos hdenom_pos hzr_pos
  have hid := norm_inv_sub_sq_sub_sq hr0 hr1 hz
  have hb_nonneg : 0 ≤ 1 / (1 - r ^ 2) := div_nonneg zero_le_one hdenom_pos.le
  constructor
  · intro hz1
    have hdiff :
        ‖(z - (r : ℂ))⁻¹ - ((r / (1 - r ^ 2) : ℝ) : ℂ)‖ ^ 2 - (1 / (1 - r ^ 2)) ^ 2 = 0 := by
      rw [hid, hz1]
      simp
    nlinarith [norm_nonneg ((z - (r : ℂ))⁻¹ - ((r / (1 - r ^ 2) : ℝ) : ℂ))]
  · intro heq
    have hdiff : (1 - ‖z‖ ^ 2) / ((1 - r ^ 2) * ‖z - (r : ℂ)‖ ^ 2) = 0 := by
      rw [← hid, heq, sub_self]
    rw [div_eq_zero_iff] at hdiff
    have hnum : 1 - ‖z‖ ^ 2 = 0 := hdiff.resolve_right hden_pos.ne'
    nlinarith [norm_nonneg z]

private lemma two_mul_mul_re_eq (a : ℝ) (x : ℂ) :
    2 * a * x.re = ‖x‖ ^ 2 + a ^ 2 - ‖x - (a : ℂ)‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  ring

/-- Any `x : ℂ` satisfying `‖x‖ ≤ R` and `b ≤ ‖x - (a : ℂ)‖` for `a, b, R > 0` has
`x.re ≤ (R ^ 2 + a ^ 2 - b ^ 2) / (2 * a)`. -/
theorem re_le_of_norm_le_and_norm_sub_ge {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R)
    {x : ℂ} (hxR : ‖x‖ ≤ R) (hxb : b ≤ ‖x - (a : ℂ)‖) :
    x.re ≤ (R ^ 2 + a ^ 2 - b ^ 2) / (2 * a) := by
  have hx_sq : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x, hR]
  have hxb_sq : b ^ 2 ≤ ‖x - (a : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (x - (a : ℂ)), hb]
  have h2a : 0 < 2 * a := by linarith
  refine (le_div_iff₀ h2a).mpr ?_
  rw [mul_comm x.re (2 * a), two_mul_mul_re_eq]
  linarith

/-- Under `a, b, R > 0`, `‖x‖ ≤ R`, and `b ≤ ‖x - (a : ℂ)‖`, equality
`x.re = (R ^ 2 + a ^ 2 - b ^ 2) / (2 * a)` holds if and only if `‖x‖ = R` and
`‖x - (a : ℂ)‖ = b`. -/
theorem re_eq_iff_of_norm_le_and_norm_sub_ge {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R)
    {x : ℂ} (hxR : ‖x‖ ≤ R) (hxb : b ≤ ‖x - (a : ℂ)‖) :
    x.re = (R ^ 2 + a ^ 2 - b ^ 2) / (2 * a) ↔ ‖x‖ = R ∧ ‖x - (a : ℂ)‖ = b := by
  have h2a : (2 * a) ≠ 0 := by linarith
  have hx_sq : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x, hR]
  have hxb_sq : b ^ 2 ≤ ‖x - (a : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (x - (a : ℂ)), hb]
  rw [eq_div_iff h2a, mul_comm x.re (2 * a), two_mul_mul_re_eq]
  constructor
  · intro heq
    have hsq_r : ‖x‖ ^ 2 = R ^ 2 := by linarith
    have hsq_b : ‖x - (a : ℂ)‖ ^ 2 = b ^ 2 := by linarith
    exact ⟨by nlinarith [norm_nonneg x, hR], by nlinarith [norm_nonneg (x - (a : ℂ)), hb]⟩
  · rintro ⟨hr, hbx⟩
    rw [hr, hbx]

/-! ### Even-Degree Sharpness and Equality Characterization -/

private lemma norm_extremal_root {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ‖(r : ℂ) + Complex.I * Real.sqrt (1 - r ^ 2)‖ = 1 ∧
      ‖(r : ℂ) - Complex.I * Real.sqrt (1 - r ^ 2)‖ = 1 := by
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hsq_plus : ‖(r : ℂ) + Complex.I * Real.sqrt (1 - r ^ 2)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
      one_mul, add_zero, zero_add]
    nlinarith [Real.sq_sqrt h1r]
  have hsq_minus : ‖(r : ℂ) - Complex.I * Real.sqrt (1 - r ^ 2)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
      one_mul]
    nlinarith [Real.sq_sqrt h1r]
  exact ⟨by nlinarith [norm_nonneg ((r : ℂ) + Complex.I * Real.sqrt (1 - r ^ 2))],
    by nlinarith [norm_nonneg ((r : ℂ) - Complex.I * Real.sqrt (1 - r ^ 2))]⟩

/-- For `1 ≤ m` and `r ∈ [0, 1]`, every zero of `converseSendovEvenExtremal m r` lies in the
closed unit disk. -/
theorem converseSendovEvenExtremal_rootSet_subset {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    (converseSendovEvenExtremal m r).rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨hplus, hminus⟩ := norm_extremal_root hr0 hr1
  intro z hz
  have hz_roots : z ∈ (converseSendovEvenExtremal m r).roots :=
    (mem_roots_iff_mem_rootSet (monic_converseSendovEvenExtremal m r).ne_zero).mpr hz
  rw [roots_converseSendovEvenExtremal, Multiset.mem_add,
    Multiset.mem_nsmul_of_ne_zero hm0, Multiset.mem_nsmul_of_ne_zero hm0,
    Multiset.mem_singleton, Multiset.mem_singleton] at hz_roots
  rcases hz_roots with rfl | rfl
  · simpa [Metric.mem_closedBall] using hplus.le
  · simpa [Metric.mem_closedBall] using hminus.le

/-- For `1 ≤ m` and `r ∈ [0, 1]`, `(r : ℂ)` is a critical point of
`converseSendovEvenExtremal m r`. -/
theorem isRoot_derivative_converseSendovEvenExtremal {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    (converseSendovEvenExtremal m r).derivative.IsRoot (r : ℂ) := by
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
  set q : ℂ[X] := (X - C (r : ℂ)) ^ 2 + C ((1 - r ^ 2 : ℝ) : ℂ)
  have hfactor : converseSendovEvenExtremal m r = q ^ m := by
    rw [converseSendovEvenExtremal_def, ← mul_pow]
    congr 1
    have hs : (Real.sqrt (1 - r ^ 2) : ℂ) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt h1r
    calc
      (X - C ((r : ℂ) + Complex.I * Real.sqrt (1 - r ^ 2))) *
          (X - C ((r : ℂ) - Complex.I * Real.sqrt (1 - r ^ 2)))
        = (X - C (r : ℂ)) ^ 2 - C (Complex.I ^ 2 * (Real.sqrt (1 - r ^ 2) : ℂ) ^ 2) := by
          simp only [map_add, map_sub, map_mul, map_pow]
          ring
      _ = q := by
          rw [Complex.I_sq, hs]
          simp [q, sub_eq_add_neg]
  rw [hfactor, ← Nat.sub_add_cancel hm, IsRoot, derivative_pow_succ, eval_mul, eval_mul]
  have hq_deriv : q.derivative.eval (r : ℂ) = 0 := by
    rw [derivative_add, derivative_C, add_zero, derivative_pow, derivative_sub, derivative_X,
      derivative_C, sub_zero, mul_one]
    simp
  rw [hq_deriv, mul_zero]

/-- For `1 ≤ m` and `r ∈ [0, 1]`, the distance from `(r : ℂ)` to the zero set of
`converseSendovEvenExtremal m r` equals `converseSendovEvenBound r`. -/
theorem infDist_converseSendovEvenExtremal {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    Metric.infDist (r : ℂ) ((converseSendovEvenExtremal m r).rootSet ℂ) =
      converseSendovEvenBound r := by
  have hm0 : m ≠ 0 := by omega
  have hdeg_pos : 0 < (converseSendovEvenExtremal m r).natDegree := by
    rw [natDegree_converseSendovEvenExtremal]
    omega
  set zPlus : ℂ := (r : ℂ) + Complex.I * Real.sqrt (1 - r ^ 2)
  set zMinus : ℂ := (r : ℂ) - Complex.I * Real.sqrt (1 - r ^ 2)
  have hdist_plus : ‖zPlus - (r : ℂ)‖ = converseSendovEvenBound r := by
    rw [converseSendovEvenBound_def]
    simp [zPlus, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hdist_minus : ‖zMinus - (r : ℂ)‖ = converseSendovEvenBound r := by
    rw [converseSendovEvenBound_def]
    simp [zMinus, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hge :
      converseSendovEvenBound r ≤
        Metric.infDist (r : ℂ) ((converseSendovEvenExtremal m r).rootSet ℂ) := by
    refine (le_infDist_rootSet_iff hdeg_pos).mpr fun z hz ↦ ?_
    rw [roots_converseSendovEvenExtremal, Multiset.mem_add,
      Multiset.mem_nsmul_of_ne_zero hm0, Multiset.mem_nsmul_of_ne_zero hm0,
      Multiset.mem_singleton, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hdist_plus.ge
    · exact hdist_minus.ge
  have hle :
      Metric.infDist (r : ℂ) ((converseSendovEvenExtremal m r).rootSet ℂ) ≤
        converseSendovEvenBound r := by
    have hle' := infDist_rootSet_le_converseSendovEvenBound
      (monic_converseSendovEvenExtremal m r)
      (by rw [natDegree_converseSendovEvenExtremal]; omega)
      (converseSendovEvenExtremal_rootSet_subset hm hr0 hr1)
      (isRoot_derivative_converseSendovEvenExtremal hm hr0 hr1)
    rwa [Complex.norm_of_nonneg hr0] at hle'
  exact le_antisymm hle hge

private lemma sum_inv_sub_eq_zero_of_isRoot_derivative {p : ℂ[X]} (hp : p.Monic) {w : ℂ}
    (hpw : p.eval w ≠ 0) (hw : p.derivative.IsRoot w) :
    (p.roots.map fun z ↦ (z - w)⁻¹).sum = 0 := by
  have hinv := (isRoot_derivative_iff_sum_inv_eq_zero hp hpw).mp hw
  have hcongr : p.roots.map (fun z ↦ (w - z)⁻¹) = p.roots.map (fun z ↦ -(z - w)⁻¹) :=
    Multiset.map_congr rfl fun z _ ↦ by rw [← neg_sub z w, inv_neg]
  rw [hcongr, Multiset.sum_map_neg, neg_eq_zero] at hinv
  exact hinv

private lemma roots_mem_evenExtremal_pair_of_infDist_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {p : ℂ[X]} (hp : p.Monic) (hp_pos : 0 < p.natDegree)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) (hp_eval_ne : p.eval (r : ℂ) ≠ 0)
    (hx_sum : (p.roots.map fun z ↦ (z - (r : ℂ))⁻¹).sum = 0)
    (hdist : Metric.infDist (r : ℂ) (p.rootSet ℂ) = converseSendovEvenBound r) :
    ∀ z ∈ p.roots,
      z = (r : ℂ) + Complex.I * Real.sqrt (1 - r ^ 2) ∨
        z = (r : ℂ) - Complex.I * Real.sqrt (1 - r ^ 2) := by
  set d : ℝ := converseSendovEvenBound r
  have hd_pos : 0 < d := converseSendovEvenBound_pos hr0.le hr1
  have hd_sq : d ^ 2 = 1 - r ^ 2 :=
    converseSendovEvenBound_sq (abs_le.mpr ⟨by linarith, hr1.le⟩)
  have hdenom_pos : 0 < 1 - r ^ 2 := by nlinarith
  set a : ℝ := r / (1 - r ^ 2)
  set b : ℝ := 1 / (1 - r ^ 2)
  set R : ℝ := 1 / d
  have ha : 0 < a := div_pos hr0 hdenom_pos
  have hb : 0 < b := div_pos zero_lt_one hdenom_pos
  have hR : 0 < R := div_pos zero_lt_one hd_pos
  have halpha : (R ^ 2 + a ^ 2 - b ^ 2) / (2 * a) = 0 := by
    have hnum : R ^ 2 + a ^ 2 - b ^ 2 = 0 := by
      simp only [R, a, b, div_pow, one_pow, hd_sq]
      field_simp [hdenom_pos.ne']
      ring
    rw [hnum, zero_div]
  have hroot_bounds :
      ∀ z ∈ p.roots, ‖(z - (r : ℂ))⁻¹‖ ≤ R ∧ b ≤ ‖(z - (r : ℂ))⁻¹ - (a : ℂ)‖ := by
    intro z hz
    have hz_ne : z ≠ (r : ℂ) := by
      rintro rfl
      exact hp_eval_ne ((mem_roots hp.ne_zero).mp hz)
    have hd_le : d ≤ ‖z - (r : ℂ)‖ := (le_infDist_rootSet_iff hp_pos).mp hdist.ge z hz
    have hxR : ‖(z - (r : ℂ))⁻¹‖ ≤ R := by
      rw [norm_inv, show R = d⁻¹ by simp [R]]
      exact inv_anti₀ hd_pos hd_le
    have hz_ball : ‖z‖ ≤ 1 := by
      simpa using hroots ((mem_roots_iff_mem_rootSet hp.ne_zero).mp hz)
    exact ⟨hxR, (norm_le_one_iff_norm_inv_sub_ge hr0 hr1 hz_ne).mp hz_ball⟩
  have hre_nonpos : ∀ z ∈ p.roots, ((z - (r : ℂ))⁻¹).re ≤ 0 := by
    intro z hz
    obtain ⟨hxR, hxb⟩ := hroot_bounds z hz
    have hle := re_le_of_norm_le_and_norm_sub_ge ha hb hR hxR hxb
    rwa [halpha] at hle
  have hre_sum : (p.roots.map fun z ↦ ((z - (r : ℂ))⁻¹).re).sum = 0 := by
    have hre :
        (p.roots.map fun z ↦ ((z - (r : ℂ))⁻¹).re).sum =
          ((p.roots.map fun z ↦ (z - (r : ℂ))⁻¹).sum).re := by
      simpa [Multiset.map_map] using
        (map_multiset_sum Complex.reAddGroupHom (p.roots.map fun z ↦ (z - (r : ℂ))⁻¹)).symm
    rw [hre, hx_sum, Complex.zero_re]
  have hre_zero : ∀ z ∈ p.roots, ((z - (r : ℂ))⁻¹).re = 0 :=
    multiset_map_sum_eq_zero_of_nonpos hre_nonpos hre_sum
  intro z hz
  obtain ⟨hxR, hxb⟩ := hroot_bounds z hz
  have hxeq : ((z - (r : ℂ))⁻¹).re = (R ^ 2 + a ^ 2 - b ^ 2) / (2 * a) := by
    rw [halpha]
    exact hre_zero z hz
  have hxnorm : ‖(z - (r : ℂ))⁻¹‖ = R :=
    ((re_eq_iff_of_norm_le_and_norm_sub_ge ha hb hR hxR hxb).mp hxeq).1
  have hz_ne : z ≠ (r : ℂ) := by
    rintro rfl
    exact hp_eval_ne ((mem_roots hp.ne_zero).mp hz)
  have hznorm_zr : ‖z - (r : ℂ)‖ = d := by
    rw [norm_inv] at hxnorm
    exact inv_injective (by simpa [R] using hxnorm)
  have hzr_re : (z - (r : ℂ)).re = 0 := by
    have hre_inv := hre_zero z hz
    rw [Complex.inv_re, div_eq_zero_iff] at hre_inv
    exact hre_inv.resolve_right (mt Complex.normSq_eq_zero.mp (sub_ne_zero.mpr hz_ne))
  have hz_re : z.re = r := by simpa [Complex.sub_re, sub_eq_zero] using hzr_re
  have him_sq : z.im ^ 2 = Real.sqrt (1 - r ^ 2) ^ 2 := by
    have hsq_im : ‖z - (r : ℂ)‖ ^ 2 - (z - (r : ℂ)).re ^ 2 = (z - (r : ℂ)).im ^ 2 :=
      Complex.sq_norm_sub_sq_re (z - (r : ℂ))
    rw [hznorm_zr, hzr_re, zero_pow two_ne_zero, sub_zero, Complex.sub_im,
      Complex.ofReal_im, sub_zero, hd_sq] at hsq_im
    rw [Real.sq_sqrt hdenom_pos.le, ← hsq_im]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
  · left
    exact Complex.ext (by simp [hz_re]) (by simp [him])
  · right
    exact Complex.ext (by simp [hz_re]) (by simp [him])

/-- For `1 ≤ m` and `0 < r < 1`, a monic complex polynomial `p` of degree `2 * m` with all zeros
in the closed unit disk and critical point `(r : ℂ)` satisfies
`Metric.infDist (r : ℂ) (p.rootSet ℂ) = converseSendovEvenBound r` if and only if
`p = converseSendovEvenExtremal m r`. -/
theorem infDist_rootSet_eq_converseSendovEvenBound_iff {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {p : ℂ[X]} (hp : p.Monic) (hdeg : p.natDegree = 2 * m)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) (hw : p.derivative.IsRoot (r : ℂ)) :
    Metric.infDist (r : ℂ) (p.rootSet ℂ) = converseSendovEvenBound r ↔
      p = converseSendovEvenExtremal m r := by
  constructor
  · intro hdist
    have hd_pos : 0 < converseSendovEvenBound r := converseSendovEvenBound_pos hr0.le hr1
    have hdenom_pos : 0 < 1 - r ^ 2 := by nlinarith
    have hp_pos : 0 < p.natDegree := by omega
    have hp_eval_ne : p.eval (r : ℂ) ≠ 0 := by
      intro hev
      have hr_mem : (r : ℂ) ∈ p.rootSet ℂ :=
        (mem_rootSet_of_ne hp.ne_zero).mpr (by simpa using hev)
      have h0 : Metric.infDist (r : ℂ) (p.rootSet ℂ) = 0 := Metric.infDist_zero_of_mem hr_mem
      linarith [hdist, hd_pos]
    have hx_sum : (p.roots.map fun z ↦ (z - (r : ℂ))⁻¹).sum = 0 :=
      sum_inv_sub_eq_zero_of_isRoot_derivative hp hp_eval_ne hw
    set zPlus : ℂ := (r : ℂ) + Complex.I * Real.sqrt (1 - r ^ 2)
    set zMinus : ℂ := (r : ℂ) - Complex.I * Real.sqrt (1 - r ^ 2)
    have hroots_pm : ∀ z ∈ p.roots, z = zPlus ∨ z = zMinus :=
      roots_mem_evenExtremal_pair_of_infDist_eq hr0 hr1 hp hp_pos hroots hp_eval_ne hx_sum hdist
    have hz_pm_ne : zPlus ≠ zMinus := by
      intro h
      have him := congr_arg Complex.im h
      simp only [zPlus, zMinus, Complex.add_im, Complex.sub_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
        Complex.ofReal_re] at him
      have hs_pos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr hdenom_pos
      linarith
    set kPlus : ℕ := p.roots.count zPlus
    set kMinus : ℕ := p.roots.count zMinus
    have hroots_eq : p.roots = kPlus • {zPlus} + kMinus • {zMinus} := by
      ext z
      rw [Multiset.count_add, Multiset.count_nsmul, Multiset.count_nsmul,
        Multiset.count_singleton, Multiset.count_singleton]
      by_cases hzp : z = zPlus
      · subst hzp
        simp [hz_pm_ne, kPlus]
      · by_cases hzm : z = zMinus
        · subst hzm
          simp [hz_pm_ne.symm, kMinus]
        · have hz_not : z ∉ p.roots := fun hz ↦ by
            rcases hroots_pm z hz with rfl | rfl
            · exact hzp rfl
            · exact hzm rfl
          simp [Multiset.count_eq_zero.mpr hz_not, hzp, hzm]
    have hcard : kPlus + kMinus = 2 * m := by
      have h1 := congr_arg Multiset.card hroots_eq
      simp only [Multiset.card_add, Multiset.card_nsmul, Multiset.card_singleton, mul_one] at h1
      have h2 : p.natDegree = p.roots.card := (IsAlgClosed.splits p).natDegree_eq_card_roots
      linarith
    have hcount_eq : kPlus = kMinus := by
      have hsum_pm : ((kPlus : ℂ) - (kMinus : ℂ)) * (zPlus - (r : ℂ))⁻¹ = 0 := by
        have hminus_inv : (zMinus - (r : ℂ))⁻¹ = -(zPlus - (r : ℂ))⁻¹ := by
          rw [← inv_neg]
          congr 1
          simp [zPlus, zMinus]
        have hcalc :
            (p.roots.map fun z ↦ (z - (r : ℂ))⁻¹).sum =
              ((kPlus : ℂ) - (kMinus : ℂ)) * (zPlus - (r : ℂ))⁻¹ := by
          rw [hroots_eq, Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul,
            Multiset.map_nsmul, Multiset.map_singleton, Multiset.map_singleton,
            Multiset.sum_nsmul, Multiset.sum_nsmul, Multiset.sum_singleton,
            Multiset.sum_singleton, hminus_inv, nsmul_eq_mul, nsmul_eq_mul]
          ring
        rw [← hcalc, hx_sum]
      have hzp_ne : zPlus - (r : ℂ) ≠ 0 := by
        simp only [zPlus, add_sub_cancel_left, ne_eq, mul_eq_zero, Complex.I_ne_zero,
          Complex.ofReal_eq_zero, false_or]
        exact (Real.sqrt_pos.mpr hdenom_pos).ne'
      rw [mul_eq_zero] at hsum_pm
      exact Nat.cast_injective (R := ℂ)
        (sub_eq_zero.mp (hsum_pm.resolve_right (inv_ne_zero hzp_ne)))
    have hk_plus : kPlus = m := by omega
    have hk_minus : kMinus = m := by omega
    have hroots_final : p.roots = (converseSendovEvenExtremal m r).roots := by
      rw [hroots_eq, hk_plus, hk_minus, roots_converseSendovEvenExtremal]
    rw [monic_eq_prod_roots hp, monic_eq_prod_roots (monic_converseSendovEvenExtremal m r),
      hroots_final]
  · rintro rfl
    exact infDist_converseSendovEvenExtremal hm hr0.le hr1.le

/-! ### Even-Degree Converse Sendov Radius -/

/-- For even `n ≥ 2` and `r ∈ [0, 1]`, the converse Sendov radius `converseSendovRadius n r`
equals `converseSendovEvenBound r`. -/
theorem converseSendovRadius_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    converseSendovRadius n r = converseSendovEvenBound r := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by omega
  have hdeg_eq : m + m = 2 * m := by ring
  rw [converseSendovRadius_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (nonempty_converseSendovRadiusSet hn hr0 hr1) ?_
    rintro d ⟨p, w, hp, hdeg, hroots, hw_deriv, hw_norm, rfl⟩
    have hle := infDist_rootSet_le_converseSendovEvenBound hp (by omega) hroots hw_deriv
    rwa [hw_norm] at hle
  · refine le_csSup (bddAbove_converseSendovRadiusSet (by omega) r) ?_
    refine ⟨converseSendovEvenExtremal m r, (r : ℂ), monic_converseSendovEvenExtremal m r,
      ?_, converseSendovEvenExtremal_rootSet_subset hm hr0 hr1,
      isRoot_derivative_converseSendovEvenExtremal hm hr0 hr1, ?_, ?_⟩
    · rw [natDegree_converseSendovEvenExtremal, hdeg_eq]
    · simpa [Complex.norm_real] using hr0
    · exact (infDist_converseSendovEvenExtremal hm hr0 hr1).symm

end Papers.arxiv_2608_30284
