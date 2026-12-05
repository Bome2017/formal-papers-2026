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

public import Papers.arxiv_2609_22460.AnnulusAndTwoDisks

import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic

/-!
# Two-Disk Intersection Regions as $2$-Spectral Sets

This module formalizes the **Two-Disk Intersection Theorem** from Section 4.1 (lines 301–312,
Figure 2(b)) of Michel Crouzeix and Anne Greenbaum,
*Update to: Spectral sets: Numerical range and beyond* (`arXiv:2609.22460`):
for $\Omega = D_1 \cap D_2$ with $D_1 = \{z \in \mathbb{C} : |z - \omega_1| < R_1\}$ and
$D_2 = \{z \in \mathbb{C} : |z - \omega_2| > R_2^{-1}\}$, if $A \in B(H)$ satisfies
$\|A - \omega_1 I\| \le R_1$, $\omega_2 \in \rho(A)$, and $\|(A - \omega_2 I)^{-1}\| \le R_2$,
then $\overline{\Omega}$ and
$\{z : |z - \omega_1| \le R_1 \text{ and } |z - \omega_2| \ge R_2^{-1}\}$
are $2$-spectral sets for $A$.

## Main declarations

- `Papers.arxiv_2609_22460.Complex.twoDiskRegion` and
  `Papers.arxiv_2609_22460.Complex.closedTwoDiskRegion`: open and closed two-disk intersection
  regions $\{z \in \mathbb{C} : |z - \omega_1| < R_1 \text{ and } |z - \omega_2| > R_2^{-1}\}$ and
  $\{z \in \mathbb{C} : |z - \omega_1| \le R_1 \text{ and } |z - \omega_2| \ge R_2^{-1}\}$.
- `Papers.arxiv_2609_22460.Complex.closure_twoDiskRegion_eq`: when $\Omega \ne \emptyset$ and
  $R_1, R_2 > 0$, $\overline{\Omega}$ equals `Complex.closedTwoDiskRegion ω₁ ω₂ R₁ R₂`.
- `Papers.arxiv_2609_22460.ContinuousLinearMap.isKSpectralSet_closedTwoDiskRegion_two` and
  `Papers.arxiv_2609_22460.ContinuousLinearMap.isKSpectralSet_closure_twoDiskRegion_two`:
  the two-disk intersection is a $2$-spectral set for $A$.
- `Papers.arxiv_2609_22460.ContinuousLinearMap.twoDiskRegion_counterexample_empty_intersection`:
  counterexample showing $\Omega = D_1 \cap D_2$ and $\overline{\Omega}$ can be empty under the
  standing hypotheses when $D_1 \cap D_2 = \emptyset$ ($H = \mathbb{C}$, $A = I$,
  $\omega_1 = \omega_2 = 0$, $R_1 = R_2 = 1$).

## Source correspondence

- `CR_GR_n5more.tex`, Section 4.1 (lines 301–312, Figure 2(b)):
  - `Complex.twoDiskRegion`, `Complex.closedTwoDiskRegion`, `Complex.closure_twoDiskRegion_eq`,
  - `ContinuousLinearMap.isKSpectralSet_closedTwoDiskRegion_two`,
  - `ContinuousLinearMap.isKSpectralSet_closure_twoDiskRegion_two`,
  - `ContinuousLinearMap.twoDiskRegion_counterexample_empty_intersection`.

## Formalization Notes

- `CR_GR_n5more.tex`, Section 4.1 (lines 306–312): the open two-disk theorem assumes only
  $\|A - \omega_1 I\| \le R_1$ and $\|(A - \omega_2 I)^{-1}\| \le R_2$ without requiring
  $D_1 \cap D_2 \ne \emptyset$. When $D_1 \cap D_2 = \emptyset$ (e.g., $H = \mathbb{C}$, $A = I$,
  $\omega_1 = \omega_2 = 0$, $R_1 = R_2 = 1$), $\overline{D_1 \cap D_2} = \emptyset$ fails to
  contain $\mathrm{Sp}(A) = \{1\}$ (`twoDiskRegion_counterexample_empty_intersection`). The sharp
  repairs are `isKSpectralSet_closedTwoDiskRegion_two` (on $\overline{D_1} \cap \overline{D_2}$
  unconditionally) and `isKSpectralSet_closure_twoDiskRegion_two` (under
  $D_1 \cap D_2 \ne \emptyset$).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Real InnerProductSpace
open Complex

namespace Papers.arxiv_2609_22460

section TwoDiskRegion

/-- Open two-disk intersection region
$\Omega = D_1 \cap D_2 = \{z : |z - \omega_1| < R_1 \text{ and } |z - \omega_2| > R_2^{-1}\}$
(Section 4.1, lines 307–308). -/
@[expose] def Complex.twoDiskRegion (ω₁ ω₂ : ℂ) (R₁ R₂ : ℝ) : Set ℂ :=
  {z : ℂ | ‖z - ω₁‖ < R₁ ∧ R₂⁻¹ < ‖z - ω₂‖}

/-- Definitional expansion of `Complex.twoDiskRegion`. -/
theorem Complex.twoDiskRegion_def (ω₁ ω₂ : ℂ) (R₁ R₂ : ℝ) :
    Complex.twoDiskRegion ω₁ ω₂ R₁ R₂ = {z : ℂ | ‖z - ω₁‖ < R₁ ∧ R₂⁻¹ < ‖z - ω₂‖} := rfl

@[simp, grind =]
theorem Complex.mem_twoDiskRegion_iff {ω₁ ω₂ z : ℂ} {R₁ R₂ : ℝ} :
    z ∈ Complex.twoDiskRegion ω₁ ω₂ R₁ R₂ ↔ ‖z - ω₁‖ < R₁ ∧ R₂⁻¹ < ‖z - ω₂‖ := Iff.rfl

/-- Closed two-disk intersection region
$\{z \in \mathbb{C} : |z - \omega_1| \le R_1 \text{ and } |z - \omega_2| \ge R_2^{-1}\}$. -/
@[expose] def Complex.closedTwoDiskRegion (ω₁ ω₂ : ℂ) (R₁ R₂ : ℝ) : Set ℂ :=
  {z : ℂ | ‖z - ω₁‖ ≤ R₁ ∧ R₂⁻¹ ≤ ‖z - ω₂‖}

/-- Definitional expansion of `Complex.closedTwoDiskRegion`. -/
theorem Complex.closedTwoDiskRegion_def (ω₁ ω₂ : ℂ) (R₁ R₂ : ℝ) :
    Complex.closedTwoDiskRegion ω₁ ω₂ R₁ R₂ = {z : ℂ | ‖z - ω₁‖ ≤ R₁ ∧ R₂⁻¹ ≤ ‖z - ω₂‖} := rfl

@[simp, grind =]
theorem Complex.mem_closedTwoDiskRegion_iff {ω₁ ω₂ z : ℂ} {R₁ R₂ : ℝ} :
    z ∈ Complex.closedTwoDiskRegion ω₁ ω₂ R₁ R₂ ↔ ‖z - ω₁‖ ≤ R₁ ∧ R₂⁻¹ ≤ ‖z - ω₂‖ := Iff.rfl

/-- Openness of `Complex.twoDiskRegion`. -/
theorem Complex.isOpen_twoDiskRegion (ω₁ ω₂ : ℂ) (R₁ R₂ : ℝ) :
    IsOpen (Complex.twoDiskRegion ω₁ ω₂ R₁ R₂) :=
  (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)

/-- Closedness of `Complex.closedTwoDiskRegion`. -/
theorem Complex.isClosed_closedTwoDiskRegion (ω₁ ω₂ : ℂ) (R₁ R₂ : ℝ) :
    IsClosed (Complex.closedTwoDiskRegion ω₁ ω₂ R₁ R₂) :=
  (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).inter
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)

/-- Boundedness of `Complex.closedTwoDiskRegion`. -/
theorem Complex.isBounded_closedTwoDiskRegion (ω₁ ω₂ : ℂ) (R₁ R₂ : ℝ) :
    Bornology.IsBounded (Complex.closedTwoDiskRegion ω₁ ω₂ R₁ R₂) :=
  (Metric.isBounded_closedBall (x := ω₁) (r := R₁)).subset fun z hz ↦
    Metric.mem_closedBall.mpr ((dist_eq_norm z ω₁).trans_le hz.1)

/-- Compactness of `Complex.closedTwoDiskRegion`. -/
theorem Complex.isCompact_closedTwoDiskRegion (ω₁ ω₂ : ℂ) (R₁ R₂ : ℝ) :
    IsCompact (Complex.closedTwoDiskRegion ω₁ ω₂ R₁ R₂) :=
  Metric.isCompact_of_isClosed_isBounded (Complex.isClosed_closedTwoDiskRegion ω₁ ω₂ R₁ R₂)
    (Complex.isBounded_closedTwoDiskRegion ω₁ ω₂ R₁ R₂)

private lemma norm_ofReal_mul (r : ℝ) (z : ℂ) : ‖(r : ℂ) * z‖ = |r| * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_sq_add_ofReal_mul (u d : ℂ) (t : ℝ) :
    ‖u + (t : ℂ) * d‖ ^ 2 = ‖u‖ ^ 2 + 2 * t * (u * star d).re + t ^ 2 * ‖d‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
    Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, ← star_def,
    show u * star ((t : ℂ) * d) = (t : ℂ) * (u * star d) by
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]; ring,
    mul_re, ofReal_re, ofReal_im]; ring

/-- When `Complex.twoDiskRegion ω₁ ω₂ R₁ R₂` is nonempty and `0 < R₁`, `0 < R₂`, its topological
closure equals `Complex.closedTwoDiskRegion ω₁ ω₂ R₁ R₂`. -/
theorem Complex.closure_twoDiskRegion_eq {ω₁ ω₂ : ℂ} {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hne : (Complex.twoDiskRegion ω₁ ω₂ R₁ R₂).Nonempty) :
    closure (Complex.twoDiskRegion ω₁ ω₂ R₁ R₂) = Complex.closedTwoDiskRegion ω₁ ω₂ R₁ R₂ := by
  refine Subset.antisymm (closure_minimal (fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩)
    (Complex.isClosed_closedTwoDiskRegion ω₁ ω₂ R₁ R₂)) fun z hz ↦ ?_
  have hR₂inv_pos : 0 < R₂⁻¹ := inv_pos.mpr hR₂
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by dsimp only [t]; positivity
  have ht_lt1 : ∀ n : ℕ, t n < 1 := fun n ↦ by
    dsimp only [t]; rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht0 : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htc0 : Tendsto (fun n ↦ (t n : ℂ)) atTop (𝓝 0) :=
    Complex.ofReal_zero ▸ (Complex.continuous_ofReal.tendsto 0).comp ht0
  have hev : ∀ (c : ℝ) {δ : ℝ}, 0 < δ → ∀ᶠ n in atTop, t n * c < δ := fun c {δ} hδ ↦
    (by simpa using ht0.mul tendsto_const_nhds :
      Tendsto (fun n ↦ t n * c) atTop (𝓝 0)).eventually (gt_mem_nhds hδ)
  rcases hz.1.lt_or_eq with h1_lt | h1_eq
  · refine mem_closure_of_tendsto (f := fun n ↦ z + (t n : ℂ) * (z - ω₂))
      (by simpa using tendsto_const_nhds.add (htc0.mul tendsto_const_nhds)) ?_
    filter_upwards [hev ‖z - ω₂‖ (sub_pos.mpr h1_lt)] with n hn
    rw [Complex.mem_twoDiskRegion_iff]; refine ⟨?_, ?_⟩
    · have hle := norm_add_le (z - ω₁) ((t n : ℂ) * (z - ω₂))
      rw [show (z - ω₁) + (t n : ℂ) * (z - ω₂) = z + (t n : ℂ) * (z - ω₂) - ω₁ by ring,
        norm_ofReal_mul, abs_of_pos (ht_pos n)] at hle; linarith
    · rw [show z + (t n : ℂ) * (z - ω₂) - ω₂ = ((1 + t n : ℝ) : ℂ) * (z - ω₂) by
          push_cast; ring, norm_ofReal_mul, abs_of_pos (by linarith [ht_pos n])]
      nlinarith only [hz.2, ht_pos n, hR₂inv_pos]
  · rcases hz.2.lt_or_eq with h2_lt | h2_eq
    · obtain ⟨w₀, hw₀₁, hw₀₂⟩ := hne
      refine mem_closure_of_tendsto (f := fun n ↦ z + (t n : ℂ) * (w₀ - z))
        (by simpa using tendsto_const_nhds.add (htc0.mul tendsto_const_nhds)) ?_
      filter_upwards [hev ‖w₀ - z‖ (sub_pos.mpr h2_lt)] with n hn
      rw [Complex.mem_twoDiskRegion_iff]; refine ⟨?_, ?_⟩
      · have hle1 := norm_add_le (((1 - t n : ℝ) : ℂ) * (z - ω₁)) ((t n : ℂ) * (w₀ - ω₁))
        rw [norm_ofReal_mul, norm_ofReal_mul, abs_of_pos (sub_pos.mpr (ht_lt1 n)),
          abs_of_pos (ht_pos n), show ((1 - t n : ℝ) : ℂ) * (z - ω₁) + (t n : ℂ) * (w₀ - ω₁) =
            z + (t n : ℂ) * (w₀ - z) - ω₁ by push_cast; ring] at hle1
        have := mul_le_mul_of_nonneg_left hz.1 (sub_nonneg.mpr (ht_lt1 n).le)
        have := mul_lt_mul_of_pos_left hw₀₁ (ht_pos n); linarith
      · have hrev := norm_sub_norm_le (z - ω₂) (-((t n : ℂ) * (w₀ - z)))
        rw [norm_neg, norm_ofReal_mul, abs_of_pos (ht_pos n),
          show z - ω₂ - -((t n : ℂ) * (w₀ - z)) = z + (t n : ℂ) * (w₀ - z) - ω₂ by ring] at hrev
        linarith
    · let u₁ : ℂ := z - ω₁; let u₂ : ℂ := z - ω₂
      let e₁ : ℂ := ((R₁⁻¹ : ℝ) : ℂ) * u₁; let e₂ : ℂ := ((R₂ : ℝ) : ℂ) * u₂
      have he₁_norm : ‖e₁‖ = 1 := by
        dsimp only [e₁, u₁]; rw [norm_ofReal_mul, abs_of_pos (inv_pos.mpr hR₁), h1_eq,
          inv_mul_cancel₀ hR₁.ne']
      have he₂_norm : ‖e₂‖ = 1 := by
        dsimp only [e₂, u₂]; rw [norm_ofReal_mul, abs_of_pos hR₂, ← h2_eq, mul_inv_cancel₀ hR₂.ne']
      by_cases heq : e₂ = e₁
      · let c : ℝ := R₁⁻¹ * R₂⁻¹; have hc_pos : 0 < c := mul_pos (inv_pos.mpr hR₁) hR₂inv_pos
        have hu₂_eq : u₂ = (c : ℂ) * u₁ := by
          have h2 := congrArg (fun w : ℂ ↦ ((R₂⁻¹ : ℝ) : ℂ) * w) heq
          simp only [e₁, e₂, ← mul_assoc] at h2
          rwa [show ((R₂⁻¹ : ℝ) : ℂ) * ((R₂ : ℝ) : ℂ) = 1 by
              push_cast; exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hR₂.ne'), one_mul,
            show ((R₂⁻¹ : ℝ) : ℂ) * ((R₁⁻¹ : ℝ) : ℂ) = (c : ℂ) by
              dsimp only [c]; push_cast; ring] at h2
        have hc_lt1 : c < 1 := by
          by_contra hnot; push Not at hnot; obtain ⟨w₀, hw₀₁, hw₀₂⟩ := hne
          have hnorm_diff : ‖u₁ - u₂‖ = (c - 1) * R₁ := by
            rw [show u₁ - u₂ = ((1 - c : ℝ) : ℂ) * u₁ by rw [hu₂_eq]; push_cast; ring,
              norm_ofReal_mul, abs_of_nonpos (sub_nonpos.mpr hnot), neg_sub, h1_eq]
          have hle := norm_sub_le (w₀ - ω₁) (u₁ - u₂)
          rw [show (w₀ - ω₁) - (u₁ - u₂) = w₀ - ω₂ by dsimp only [u₁, u₂]; ring] at hle
          linarith [show c * R₁ = R₂⁻¹ by dsimp only [c]; field_simp [hR₁.ne', hR₂.ne']]
        let β : ℝ := (1 + c⁻¹) / 4
        have hβ_gt : 1 / 2 < β := by
          have : 1 < c⁻¹ := (one_lt_inv₀ hc_pos).mpr hc_lt1; dsimp only [β]; linarith
        have hcβ_lt : 2 * c * β < 1 := by
          have : 2 * c * β = (c + 1) / 2 := by dsimp only [β]; field_simp [hc_pos.ne']; ring
          linarith
        let seq : ℕ → ℂ := fun n ↦ z - ((β * (t n) ^ 2 : ℝ) : ℂ) * u₁ + (t n : ℂ) * I * u₁
        have hc1 : Tendsto (fun n ↦ ((β * (t n) ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) :=
          Complex.ofReal_zero ▸ (Complex.continuous_ofReal.tendsto 0).comp
            (by simpa using tendsto_const_nhds.mul (ht0.pow 2))
        have hseq : Tendsto seq atTop (𝓝 z) := by
          simpa [seq] using (tendsto_const_nhds.sub (hc1.mul tendsto_const_nhds)).add
            ((htc0.mul tendsto_const_nhds).mul tendsto_const_nhds)
        refine mem_closure_of_tendsto hseq ?_
        have hcoeff_sq : ∀ (r : ℝ) (n : ℕ),
            ‖((r - β * (t n) ^ 2 : ℝ) : ℂ) + (t n : ℂ) * Complex.I‖ ^ 2 =
              r ^ 2 + (1 - 2 * r * β) * (t n) ^ 2 + β ^ 2 * (t n) ^ 4 := fun r n ↦ by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, add_im, mul_im, zero_add]; ring
        filter_upwards [(by simpa using tendsto_const_nhds.mul (ht0.pow 2) :
          Tendsto (fun n ↦ β ^ 2 * (t n) ^ 2) atTop (𝓝 0)).eventually
          (gt_mem_nhds (by linarith : (0 : ℝ) < 2 * β - 1))] with n hn
        have ht2 : 0 < (t n) ^ 2 := sq_pos_of_pos (ht_pos n)
        have h4 : β ^ 2 * (t n) ^ 4 = (β ^ 2 * (t n) ^ 2) * (t n) ^ 2 := by ring
        rw [Complex.mem_twoDiskRegion_iff]; refine ⟨?_, ?_⟩
        · refine lt_of_pow_lt_pow_left₀ 2 hR₁.le ?_
          rw [show seq n - ω₁ = (((1 - β * (t n) ^ 2 : ℝ) : ℂ) +
            (t n : ℂ) * Complex.I) * u₁ by dsimp only [seq, u₁]; push_cast; ring,
            norm_mul, mul_pow, hcoeff_sq 1 n, h1_eq]
          nlinarith only [show 1 ^ 2 + (1 - 2 * 1 * β) * (t n) ^ 2 + β ^ 2 * (t n) ^ 4 < 1 by
            nlinarith only [ht2, hn, h4], sq_pos_of_pos hR₁]
        · have hgt_c : c ^ 2 < c ^ 2 + (1 - 2 * c * β) * (t n) ^ 2 + β ^ 2 * (t n) ^ 4 := by
            have h4pos : 0 ≤ β ^ 2 * (t n) ^ 4 := by positivity
            nlinarith only [ht2, hcβ_lt, h4pos]
          refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
          rw [show seq n - ω₂ = (((c - β * (t n) ^ 2 : ℝ) : ℂ) +
            (t n : ℂ) * Complex.I) * u₁ by
            rw [show seq n - ω₂ = u₂ - ((β * (t n) ^ 2 : ℝ) : ℂ) * u₁ +
              (t n : ℂ) * Complex.I * u₁ by dsimp only [seq, u₂]; ring, hu₂_eq]; push_cast; ring,
            norm_mul, mul_pow, hcoeff_sq c n, h1_eq]
          nlinarith only [hgt_c, show (c * R₁) ^ 2 = (R₂⁻¹) ^ 2 by
            dsimp only [c]; field_simp [hR₁.ne', hR₂.ne'], sq_pos_of_pos hR₁]
      · let d : ℂ := e₂ - e₁
        have hconj : (e₂ * star e₁).re = (e₁ * star e₂).re := by
          rw [← show star (e₁ * star e₂) = e₂ * star e₁ by rw [star_mul, star_star, mul_comm],
            star_def, conj_re]
        have h11 : (e₁ * star e₁).re = 1 := by
          rw [star_def, mul_conj, ofReal_re, normSq_eq_norm_sq, he₁_norm, one_pow]
        have h22 : (e₂ * star e₂).re = 1 := by
          rw [star_def, mul_conj, ofReal_re, normSq_eq_norm_sq, he₂_norm, one_pow]
        have hd_sq : ‖d‖ ^ 2 = 2 - 2 * (e₁ * star e₂).re := by
          have hexp : (d * star d).re =
              (e₂ * star e₂ - e₂ * star e₁ - e₁ * star e₂ + e₁ * star e₁).re := by
            congr 1; dsimp only [d]; rw [star_sub]; ring
          rw [star_def, Complex.mul_conj, ofReal_re, Complex.normSq_eq_norm_sq] at hexp
          simp only [← star_def] at hexp
          rw [hexp, add_re, sub_re, sub_re, h22, h11, hconj]; ring
        have hre_lt1 : (e₁ * star e₂).re < 1 := by
          have : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr heq)); linarith
        have hu₁d_re : (u₁ * star d).re < 0 := by
          rw [show u₁ = (R₁ : ℂ) * e₁ by
              dsimp only [e₁]; rw [← mul_assoc]; push_cast
              rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hR₁.ne'), one_mul],
            mul_assoc, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
            show (e₁ * star d).re = (e₁ * star e₂).re - 1 by
              dsimp only [d]; rw [star_sub, mul_sub, sub_re, h11]]
          exact mul_neg_of_pos_of_neg hR₁ (sub_neg.mpr hre_lt1)
        have hu₂d_re : 0 < (u₂ * star d).re := by
          rw [show u₂ = ((R₂⁻¹ : ℝ) : ℂ) * e₂ by
              dsimp only [e₂]; rw [← mul_assoc]; push_cast
              rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hR₂.ne'), one_mul],
            mul_assoc, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
            show (e₂ * star d).re = 1 - (e₁ * star e₂).re by
              dsimp only [d]; rw [star_sub, mul_sub, sub_re, h22, hconj]]
          exact mul_pos hR₂inv_pos (sub_pos.mpr hre_lt1)
        refine mem_closure_of_tendsto (f := fun n ↦ z + (t n : ℂ) * d)
          (by simpa using tendsto_const_nhds.add (htc0.mul tendsto_const_nhds)) ?_
        filter_upwards [hev (‖d‖ ^ 2) (by linarith : (0 : ℝ) < -2 * (u₁ * star d).re)] with n hn
        rw [Complex.mem_twoDiskRegion_iff]; refine ⟨?_, ?_⟩
        · refine lt_of_pow_lt_pow_left₀ 2 hR₁.le ?_
          rw [show z + (t n : ℂ) * d - ω₁ = u₁ + (t n : ℂ) * d by dsimp only [u₁]; ring,
            norm_sq_add_ofReal_mul, h1_eq]
          have : (t n) ^ 2 * ‖d‖ ^ 2 = t n * (t n * ‖d‖ ^ 2) := by ring
          nlinarith only [ht_pos n, hn, this]
        · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
          rw [show z + (t n : ℂ) * d - ω₂ = u₂ + (t n : ℂ) * d by dsimp only [u₂]; ring,
            norm_sq_add_ofReal_mul, ← h2_eq]
          have htn := ht_pos n; have hpos : 0 ≤ (t n) ^ 2 * ‖d‖ ^ 2 := by positivity
          nlinarith only [htn, hu₂d_re, hpos]

end TwoDiskRegion

section MobiusInvariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def mobiusNum (a b : ℂ) : Polynomial ℂ := .C a * .X + .C b
private noncomputable def mobiusDen (c d : ℂ) : Polynomial ℂ := .C c * .X + .C d
private noncomputable def mobiusFun (a b c d z : ℂ) : ℂ := (a * z + b) / (c * z + d)
private lemma mobiusNum_eval (a b z : ℂ) : (mobiusNum a b).eval z = a * z + b := by simp [mobiusNum]
private lemma mobiusDen_eval (c d z : ℂ) : (mobiusDen c d).eval z = c * z + d := by simp [mobiusDen]

private lemma mobiusFun_inv {a b c d z : ℂ} (hdet : a * d - b * c ≠ 0) (hden : c * z + d ≠ 0) :
    (-c) * mobiusFun a b c d z + a ≠ 0 ∧ mobiusFun d (-b) (-c) a (mobiusFun a b c d z) = z := by
  have h1 : (-c) * mobiusFun a b c d z + a = (a * d - b * c) / (c * z + d) := by
    dsimp only [mobiusFun]; field_simp [hden]; ring
  have hne : (-c) * mobiusFun a b c d z + a ≠ 0 := h1 ▸ div_ne_zero hdet hden
  refine ⟨hne, ?_⟩
  have h2 : d * mobiusFun a b c d z + -b = z * ((a * d - b * c) / (c * z + d)) := by
    dsimp only [mobiusFun]; apply mul_right_cancel₀ hden
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden, mul_assoc, div_mul_cancel₀ _ hden]; ring
  change (d * mobiusFun a b c d z + -b) / (-c * mobiusFun a b c d z + a) = z
  rw [h2, ← h1, mul_div_cancel_right₀ _ hne]

private noncomputable def mobiusHomog (a b c d : ℂ) (N : ℕ) (p : Polynomial ℂ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (N + 1), .C (p.coeff i) * (mobiusNum a b) ^ i * (mobiusDen c d) ^ (N - i)

private lemma mobiusHomog_eval {a b c d z : ℂ} (hden : c * z + d ≠ 0)
    {N : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ N) :
    (mobiusHomog a b c d N p).eval z = p.eval (mobiusFun a b c d z) * (c * z + d) ^ N := by
  dsimp only [mobiusHomog]; change (Polynomial.evalRingHom z) _ = _
  rw [map_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; change Polynomial.eval z _ = _
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    mobiusNum_eval, mobiusDen_eval, mobiusFun]
  have hpowN : (c * z + d) ^ N = (c * z + d) ^ i * (c * z + d) ^ (N - i) := by
    rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hi)]
  have hdiv : ((a * z + b) / (c * z + d)) ^ i * (c * z + d) ^ i = (a * z + b) ^ i := by
    rw [← mul_pow, div_mul_cancel₀ _ hden]
  rw [hpowN]; linear_combination -p.coeff i * (c * z + d) ^ (N - i) * hdiv

private def holomorphicEvalAt (U : TopologicalSpace.Opens ℂ) (z : U) :
    TauCeti.holomorphicFunctions U →ₐ[ℂ] ℂ where
  toFun f := f.1 z; map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl
  map_add' _ _ := rfl; commutes' _ := rfl

section CompleteMobius

variable [CompleteSpace H]

private theorem spectrum_ratEval_mobius_subset (A : H →L[ℂ] H) {X : Set ℂ}
    (hsp : spectrum ℂ A ⊆ X) {a b c d : ℂ} (hden : ∀ z ∈ X, c * z + d ≠ 0) :
    spectrum ℂ (ContinuousLinearMap.ratEval A (mobiusNum a b) (mobiusDen c d)) ⊆
      mobiusFun a b c d '' X := by
  intro w hw; by_contra hw_not; apply hw; rw [resolventSet, Set.mem_ofPred_eq]
  have h1 : algebraMap ℂ (H →L[ℂ] H) w = ContinuousLinearMap.ratEval A (Polynomial.C w) 1 := by
    simp [ContinuousLinearMap.ratEval_def, Algebra.algebraMap_eq_smul_one]
  have hsub : algebraMap ℂ (H →L[ℂ] H) w -
      ContinuousLinearMap.ratEval A (mobiusNum a b) (mobiusDen c d) = ContinuousLinearMap.ratEval
        A (Polynomial.C w * mobiusDen c d - mobiusNum a b * 1) (1 * mobiusDen c d) :=
    h1 ▸ (ContinuousLinearMap.ratEval_sub A (Polynomial.C w) (mobiusNum a b)
      (fun _ _ ↦ by simp) (fun z hz ↦ by rw [mobiusDen_eval]; exact hden z (hsp hz))).symm
  rw [hsub, ContinuousLinearMap.ratEval_def]; refine IsUnit.mul ?_ (IsUnit.ringInverse ?_)
  · refine ContinuousLinearMap.isUnit_aeval_of_forall_mem_spectrum_ne_zero A fun z hz h0 ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, mul_one,
      mobiusDen_eval, mobiusNum_eval] at h0
    exact hw_not ⟨z, hsp hz, by
      dsimp only [mobiusFun]; rw [div_eq_iff (hden z (hsp hz))]; linear_combination -h0⟩
  · exact ContinuousLinearMap.isUnit_aeval_of_forall_mem_spectrum_ne_zero A fun z hz h0 ↦
      hden z (hsp hz) (by simpa [mobiusDen_eval] using h0)

private theorem ratEval_mobiusHomog (A : H →L[ℂ] H) {X : Set ℂ} (hsp : spectrum ℂ A ⊆ X)
    {a b c d : ℂ} (hden : ∀ z ∈ X, c * z + d ≠ 0) {p q : Polynomial ℂ}
    (hqY : ∀ w ∈ mobiusFun a b c d '' X, q.eval w ≠ 0) {N : ℕ}
    (hpN : p.natDegree ≤ N) (hqN : q.natDegree ≤ N) :
    ContinuousLinearMap.ratEval A (mobiusHomog a b c d N p) (mobiusHomog a b c d N q) =
      ContinuousLinearMap.ratEval
        (ContinuousLinearMap.ratEval A (mobiusNum a b) (mobiusDen c d)) p q := by
  let B := ContinuousLinearMap.ratEval A (mobiusNum a b) (mobiusDen c d)
  let pH := mobiusHomog a b c d N p; let qH := mobiusHomog a b c d N q
  have hqHX : ∀ z ∈ X, qH.eval z ≠ 0 := fun z hz ↦ by
    dsimp only [qH]; rw [mobiusHomog_eval (hden z hz) hqN]
    exact mul_ne_zero (hqY _ ⟨z, hz, rfl⟩) (pow_ne_zero N (hden z hz))
  let U : Set ℂ := {z : ℂ | (mobiusDen c d).eval z ≠ 0 ∧ qH.eval z ≠ 0}
  have hU_open : IsOpen U :=
    (isOpen_ne.preimage (mobiusDen c d).continuous).inter (isOpen_ne.preimage qH.continuous)
  have hspU : spectrum ℂ A ⊆ U := fun z hz ↦
    ⟨by rw [mobiusDen_eval]; exact hden z (hsp hz), hqHX z (hsp hz)⟩
  let Uo : TopologicalSpace.Opens ℂ := ⟨U, hU_open⟩
  let Φ := TauCeti.holomorphicCalculusOn A Uo hspU
  let ψf : TauCeti.holomorphicFunctions Uo := TauCeti.HolomorphicFunctions.of Uo
    (fun z ↦ (mobiusNum a b).eval z / (mobiusDen c d).eval z)
    ((mobiusNum a b).differentiable.differentiableOn.div
      (mobiusDen c d).differentiable.differentiableOn fun _ hz ↦ hz.1)
  let rf : TauCeti.holomorphicFunctions Uo := TauCeti.HolomorphicFunctions.of Uo
    (fun z ↦ pH.eval z / qH.eval z)
    (pH.differentiable.differentiableOn.div qH.differentiable.differentiableOn fun _ hz ↦ hz.2)
  have hB_eq : B = Φ ψf := ContinuousLinearMap.ratEval_eq_holomorphicCalculusOn A hU_open hspU
    (mobiusNum a b) fun _ hz ↦ hz.1
  have hr_eq : ContinuousLinearMap.ratEval A pH qH = Φ rf :=
    ContinuousLinearMap.ratEval_eq_holomorphicCalculusOn A hU_open hspU pH fun _ hz ↦ hz.2
  have hprod : rf * Polynomial.aeval ψf q = Polynomial.aeval ψf p := by
    apply Subtype.ext; ext z
    have hψz : holomorphicEvalAt Uo z ψf = mobiusFun a b c d z.1 := by
      change ψf.1 z = _; rw [TauCeti.HolomorphicFunctions.of_apply, mobiusNum_eval, mobiusDen_eval]
      rfl
    have haev : ∀ f : Polynomial ℂ,
        holomorphicEvalAt Uo z (Polynomial.aeval ψf f) = f.eval (mobiusFun a b c d z.1) :=
      fun f ↦ by rw [← Polynomial.aeval_algHom_apply, hψz]; simp [Polynomial.aeval_def]
    change rf.1 z * holomorphicEvalAt Uo z (Polynomial.aeval ψf q) =
      holomorphicEvalAt Uo z (Polynomial.aeval ψf p)
    rw [show rf.1 z = pH.eval z.1 / qH.eval z.1 by
      dsimp only [rf]; rw [TauCeti.HolomorphicFunctions.of_apply], haev q, haev p]
    have hcz : c * z.1 + d ≠ 0 := by simpa [mobiusDen_eval] using z.2.1
    have hpe := mobiusHomog_eval (a := a) (b := b) (c := c) (d := d) hcz hpN
    have hqe := mobiusHomog_eval (a := a) (b := b) (c := c) (d := d) hcz hqN
    rw [hpe, hqe, mul_div_mul_right _ _ (pow_ne_zero N hcz),
      div_mul_cancel₀ _ (left_ne_zero_of_mul (hqe ▸ z.2.2))]
  have hΦ_prod : ContinuousLinearMap.ratEval A pH qH * Polynomial.aeval B q =
      Polynomial.aeval B p := by
    simpa [map_mul, ← Polynomial.aeval_algHom_apply, hB_eq, hr_eq] using congrArg Φ hprod
  have hunit_q : IsUnit (Polynomial.aeval B q) :=
    ContinuousLinearMap.isUnit_aeval_of_forall_mem_spectrum_ne_zero B
      fun w hw ↦ hqY w (spectrum_ratEval_mobius_subset A hsp hden hw)
  rw [ContinuousLinearMap.ratEval_def B p q, ← hΦ_prod, mul_assoc,
    Ring.mul_inverse_cancel _ hunit_q, mul_one]

private theorem isKSpectralSet_mobius_of_isKSpectralSet (A : H →L[ℂ] H) {X : Set ℂ} {K : ℝ}
    {a b c d : ℂ} (hY : IsClosed (mobiusFun a b c d '' X)) (hden : ∀ z ∈ X, c * z + d ≠ 0)
    (hA : ContinuousLinearMap.IsKSpectralSet A X K) :
    ContinuousLinearMap.IsKSpectralSet
      (ContinuousLinearMap.ratEval A (mobiusNum a b) (mobiusDen c d))
      (mobiusFun a b c d '' X) K := by
  let Y := mobiusFun a b c d '' X; rw [ContinuousLinearMap.isKSpectralSet_def]
  refine ⟨hY, spectrum_ratEval_mobius_subset A hA.spectrum_subset hden, fun p q hqY hbddY ↦ ?_⟩
  let N := max p.natDegree q.natDegree
  let pH := mobiusHomog a b c d N p; let qH := mobiusHomog a b c d N q
  have hpN : p.natDegree ≤ N := le_max_left _ _; have hqN : q.natDegree ≤ N := le_max_right _ _
  have hqHX : ∀ z ∈ X, qH.eval z ≠ 0 := fun z hz ↦ by
    dsimp only [qH]; rw [mobiusHomog_eval (hden z hz) hqN]
    exact mul_ne_zero (hqY _ ⟨z, hz, rfl⟩) (pow_ne_zero N (hden z hz))
  have hratio : ∀ z ∈ X, pH.eval z / qH.eval z =
      p.eval (mobiusFun a b c d z) / q.eval (mobiusFun a b c d z) := fun z hz ↦ by
    dsimp only [pH, qH]; rw [mobiusHomog_eval (hden z hz) hpN, mobiusHomog_eval (hden z hz) hqN]
    exact mul_div_mul_right _ _ (pow_ne_zero N (hden z hz))
  have himg_eq : ((fun z ↦ ‖pH.eval z / qH.eval z‖) '' X) =
      ((fun w ↦ ‖p.eval w / q.eval w‖) '' Y) := by
    ext r; exact ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, congrArg norm (hratio z hz).symm⟩,
      by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, congrArg norm (hratio z hz)⟩⟩
  rw [← ratEval_mobiusHomog A hA.spectrum_subset hden hqY hpN hqN,
    Complex.uniformNormOn_def, ← himg_eq, ← Complex.uniformNormOn_def]
  exact hA.norm_ratEval_le hqHX (by rwa [himg_eq])

omit [CompleteSpace H] in
private theorem ratEval_mobius_inv (A : H →L[ℂ] H) {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (hunit : IsUnit (c • A + d • 1)) : ContinuousLinearMap.ratEval
      (ContinuousLinearMap.ratEval A (mobiusNum a b) (mobiusDen c d))
      (mobiusNum d (-b)) (mobiusDen (-c) a) = A := by
  let N₁ : H →L[ℂ] H := a • A + b • 1; let U₁ : H →L[ℂ] H := c • A + d • 1
  let U₁inv : H →L[ℂ] H := Ring.inverse U₁
  have hN₁ : Polynomial.aeval A (mobiusNum a b) = N₁ := by
    simp [mobiusNum, Algebra.algebraMap_eq_smul_one, N₁]
  have hU₁ : Polynomial.aeval A (mobiusDen c d) = U₁ := by
    simp [mobiusDen, Algebra.algebraMap_eq_smul_one, U₁]
  let B : H →L[ℂ] H := ContinuousLinearMap.ratEval A (mobiusNum a b) (mobiusDen c d)
  have hB : B = N₁ * U₁inv := by
    dsimp only [B, U₁inv]; rw [ContinuousLinearMap.ratEval_def, hN₁, hU₁]
  have hcomm : Commute N₁ U₁ := by
    rw [← hN₁, ← hU₁]; exact (Commute.all _ _).map (Polynomial.aeval A)
  have hU₁_inv_mul : U₁inv * U₁ = 1 := Ring.inverse_mul_cancel U₁ hunit
  let N₂ : H →L[ℂ] H := d • B + (-b) • 1; let U₂ : H →L[ℂ] H := (-c) • B + a • 1
  have hN₂ : Polynomial.aeval B (mobiusNum d (-b)) = N₂ := by
    simp [mobiusNum, Algebra.algebraMap_eq_smul_one, N₂]
  have hU₂ : Polynomial.aeval B (mobiusDen (-c) a) = U₂ := by
    simp [mobiusDen, Algebra.algebraMap_eq_smul_one, U₂]
  have hU₂U₁ : U₂ * U₁ = (a * d - b * c) • 1 := by
    dsimp only [U₂]; rw [hB, add_mul, smul_mul_assoc, mul_assoc, hU₁_inv_mul, mul_one,
      smul_mul_assoc, one_mul]; dsimp only [N₁, U₁]; simp only [smul_add, smul_smul]; module
  have hU₁U₂ : U₁ * U₂ = (a * d - b * c) • 1 := by
    have hcommB : Commute U₁ B := hB ▸ hcomm.symm.mul_right
      (by change U₁ * U₁inv = U₁inv * U₁; rw [Ring.mul_inverse_cancel U₁ hunit, hU₁_inv_mul])
    rw [((hcommB.smul_right (-c)).add_right ((Commute.one_right U₁).smul_right a)).eq, hU₂U₁]
  let Δ : ℂ := a * d - b * c; let v : H →L[ℂ] H := Δ⁻¹ • U₁
  have hv1 : U₂ * v = 1 := by
    dsimp only [v]; rw [mul_smul_comm, hU₂U₁, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have hv2 : v * U₂ = 1 := by
    dsimp only [v]; rw [smul_mul_assoc, hU₁U₂, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have hU₂_inv : Ring.inverse U₂ = v := calc
    Ring.inverse U₂ = Ring.inverse U₂ * (U₂ * v) := by rw [hv1, mul_one]
    _ = v := by rw [← mul_assoc, Ring.inverse_mul_cancel _ ⟨⟨U₂, v, hv1, hv2⟩, rfl⟩, one_mul]
  rw [ContinuousLinearMap.ratEval_def, hN₂, hU₂, hU₂_inv]; dsimp only [N₂, v]
  rw [mul_smul_comm, add_mul, smul_mul_assoc, hB, mul_assoc, hU₁_inv_mul, mul_one,
    smul_mul_assoc, one_mul]; dsimp only [N₁, U₁]; simp only [smul_add, smul_smul]
  rw [show (Δ⁻¹ * (d * a)) • A + (Δ⁻¹ * (d * b)) • 1 +
      ((Δ⁻¹ * (-b * c)) • A + (Δ⁻¹ * (-b * d)) • 1) = (Δ⁻¹ * Δ) • A by dsimp only [Δ]; module,
    inv_mul_cancel₀ hdet, one_smul]

private theorem isKSpectralSet_mobius_iff (A : H →L[ℂ] H) {X : Set ℂ} {K : ℝ} {a b c d : ℂ}
    (hdet : a * d - b * c ≠ 0) (hX : IsClosed X) (hY : IsClosed (mobiusFun a b c d '' X))
    (hden : ∀ z ∈ X, c * z + d ≠ 0) (hunit : IsUnit (c • A + d • 1)) :
    ContinuousLinearMap.IsKSpectralSet A X K ↔
      ContinuousLinearMap.IsKSpectralSet
        (ContinuousLinearMap.ratEval A (mobiusNum a b) (mobiusDen c d))
        (mobiusFun a b c d '' X) K := by
  refine ⟨isKSpectralSet_mobius_of_isKSpectralSet A hY hden, fun hB ↦ ?_⟩
  have hden' : ∀ w ∈ mobiusFun a b c d '' X, (-c) * w + a ≠ 0 := by
    rintro _ ⟨z, hz, rfl⟩; exact (mobiusFun_inv hdet (hden z hz)).1
  have himg' : mobiusFun d (-b) (-c) a '' (mobiusFun a b c d '' X) = X := by
    ext z; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [(mobiusFun_inv hdet (hden w hw)).2]
    · intro hz; exact ⟨mobiusFun a b c d z, ⟨z, hz, rfl⟩, (mobiusFun_inv hdet (hden z hz)).2⟩
  have hres := isKSpectralSet_mobius_of_isKSpectralSet
    (ContinuousLinearMap.ratEval A (mobiusNum a b) (mobiusDen c d)) (himg'.symm ▸ hX) hden' hB
  rwa [himg', ratEval_mobius_inv A hdet hunit] at hres

/-- **Affine Invariance of $K$-Spectral Sets**: for $a \ne 0$ and $b \in \mathbb{C}$, $X$ is a
$K$-spectral set for $A$ iff $a X + b$ is a $K$-spectral set for $a A + b I$. -/
theorem ContinuousLinearMap.isKSpectralSet_affine_iff (A : H →L[ℂ] H) {X : Set ℂ} {K : ℝ} {a b : ℂ}
    (ha : a ≠ 0) : ContinuousLinearMap.IsKSpectralSet A X K ↔
      ContinuousLinearMap.IsKSpectralSet (a • A + b • 1) ((fun z ↦ a * z + b) '' X) K := by
  have heq_fun : (fun z ↦ a * z + b) '' X = mobiusFun a b 0 1 '' X := by ext w; simp [mobiusFun]
  have heq_op : a • A + b • 1 = ContinuousLinearMap.ratEval A (mobiusNum a b) (mobiusDen 0 1) := by
    simp [ContinuousLinearMap.ratEval_def, mobiusNum, mobiusDen, Algebra.algebraMap_eq_smul_one]
  let hhomeo := (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)
  have himg : (fun z ↦ a * z + b) '' X = hhomeo '' X := by ext w; dsimp only [hhomeo]; simp
  rw [heq_fun, heq_op]
  refine ⟨fun hA ↦ isKSpectralSet_mobius_of_isKSpectralSet A
    (by rw [← heq_fun, himg]; exact hhomeo.isClosed_image.mpr hA.isClosed)
    (fun _ _ ↦ by simp) hA, fun hB ↦ ?_⟩
  have hX : IsClosed X := hhomeo.isClosed_image.mp (by rw [← himg, heq_fun]; exact hB.isClosed)
  exact (isKSpectralSet_mobius_iff A (a := a) (b := b) (c := 0) (d := 1)
    (by simpa using ha) hX hB.isClosed (fun _ _ ↦ by simp) (by simp)).mpr hB

end CompleteMobius

end MobiusInvariance

section DiskAndCayleyIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma norm_sq_ofReal_smul_add_ofReal_smul (c₁ c₂ : ℝ) (u v : H) :
    ‖(c₁ : ℂ) • u + (c₂ : ℂ) • v‖ ^ 2 =
      c₁ ^ 2 * ‖u‖ ^ 2 + 2 * c₁ * c₂ * (⟪u, v⟫_ℂ).re + c₂ ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right]
  simp only [Complex.conj_ofReal, RCLike.re_to_complex,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [show ((c₁ : ℂ) * ((c₂ : ℂ) * ⟪u, v⟫_ℂ)).re = c₁ * c₂ * (⟪u, v⟫_ℂ).re by
    simp only [mul_re, ofReal_re, ofReal_im]; ring]; ring

private theorem inner_cayley_identity (u v : H) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ⟪u + ζ • v, u - ζ • v⟫_ℂ =
      ((‖u‖ ^ 2 - ‖v‖ ^ 2 : ℝ) : ℂ) + (star ζ * ⟪v, u⟫_ℂ - ζ * ⟪u, v⟫_ℂ) := by
  rw [inner_add_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  have hζ2 : star ζ * ζ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hζ, Complex.ofReal_one, one_pow]
  have hterm : (starRingEnd ℂ) ζ * (ζ * (↑‖v‖ ^ 2 : ℂ)) = (↑‖v‖ ^ 2 : ℂ) := by
    have h := congrArg (· * ((‖v‖ ^ 2 : ℝ) : ℂ)) hζ2
    simp only [RCLike.star_def, mul_assoc, one_mul] at h ⊢; simpa [ofReal_pow] using h
  simp only [Complex.coe_algebraMap, RCLike.star_def]; rw [hterm]; push_cast; ring

private lemma norm_ofReal_smul_op (r : ℝ) (T : H →L[ℂ] H) : ‖(r : ℂ) • T‖ = |r| * ‖T‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

private lemma resolventSet_iff_isUnit_sub {B : H →L[ℂ] H} {z : ℂ} :
    z ∈ resolventSet ℂ B ↔ IsUnit (B - z • 1) := by
  rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one,
    show z • (1 : H →L[ℂ] H) - B = -(B - z • 1) by module]
  exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ by simpa using h.neg⟩

private lemma ratEval_linear_eq (B : H →L[ℂ] H) (a b c d : ℂ) :
    ContinuousLinearMap.ratEval B
      (Polynomial.C a * Polynomial.X + Polynomial.C b)
      (Polynomial.C c * Polynomial.X + Polynomial.C d) =
      (a • B + b • 1) * Ring.inverse (c • B + d • 1) := by
  rw [ContinuousLinearMap.ratEval_def]; simp [Algebra.algebraMap_eq_smul_one]

variable [CompleteSpace H]

private theorem norm_diskAutomorphism_le_one
    {α : ℝ} (hα : |α| < 1) {B : H →L[ℂ] H} (hB : ‖B‖ ≤ 1) :
    IsUnit ((α : ℂ) • B + 1) ∧
      ‖ContinuousLinearMap.ratEval B
        (Polynomial.X + Polynomial.C (α : ℂ))
        (Polynomial.C (α : ℂ) * Polynomial.X + 1)‖ ≤ 1 := by
  have hnorm_lt : ‖-((α : ℂ) • B)‖ < 1 := by
    rw [norm_neg, norm_ofReal_smul_op]; nlinarith [abs_nonneg α, norm_nonneg B]
  have hunit : IsUnit ((α : ℂ) • B + 1) := by
    have hu := isUnit_one_sub_of_norm_lt_one hnorm_lt; rwa [sub_neg_eq_add, add_comm] at hu
  refine ⟨hunit, ?_⟩
  let J : H →L[ℂ] H := Ring.inverse ((α : ℂ) • B + 1)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, show ContinuousLinearMap.ratEval B (Polynomial.X + Polynomial.C (α : ℂ))
    (Polynomial.C (α : ℂ) * Polynomial.X + 1) = (B + (α : ℂ) • 1) * J by
    simpa [J] using ratEval_linear_eq B 1 (α : ℂ) (α : ℂ) 1]
  let y : H := J x
  have h1 : ((α : ℂ) • B + 1) y = x := by
    dsimp only [y, J]; rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hunit, one_apply_eq_self]
  have hy_eq : x = y + (α : ℂ) • B y := by
    simp only [add_apply, smul_apply, one_apply_eq_self] at h1; rw [add_comm] at h1; exact h1.symm
  rw [mul_apply_eq_comp, show ((B + (α : ℂ) • (1 : H →L[ℂ] H)) y) = B y + (α : ℂ) • y by
    simp only [add_apply, smul_apply, one_apply_eq_self]]
  have hsq1 : ‖y + (α : ℂ) • B y‖ ^ 2 =
      ‖y‖ ^ 2 + 2 * α * (⟪y, B y⟫_ℂ).re + α ^ 2 * ‖B y‖ ^ 2 := by
    simpa using norm_sq_ofReal_smul_add_ofReal_smul 1 α y (B y)
  have hsq2 : ‖B y + (α : ℂ) • y‖ ^ 2 =
      ‖B y‖ ^ 2 + 2 * α * (⟪y, B y⟫_ℂ).re + α ^ 2 * ‖y‖ ^ 2 := by
    have h := norm_sq_ofReal_smul_add_ofReal_smul 1 α (B y) y
    have hconj : (⟪B y, y⟫_ℂ).re = (⟪y, B y⟫_ℂ).re := by rw [← inner_conj_symm]; rfl
    simp only [one_pow, one_mul, mul_one, Complex.ofReal_one, one_smul, hconj] at h; exact h
  have hdiff : ‖y + (α : ℂ) • B y‖ ^ 2 - ‖B y + (α : ℂ) • y‖ ^ 2 =
      (1 - α ^ 2) * (‖y‖ ^ 2 - ‖B y‖ ^ 2) := by rw [hsq1, hsq2]; ring
  have hα2 : α ^ 2 < 1 := by have hlt := abs_lt.mp hα; nlinarith [abs_nonneg α]
  have hBy : ‖B y‖ ≤ ‖y‖ := (B.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y) hB)
  have hnonneg : 0 ≤ (1 - α ^ 2) * (‖y‖ ^ 2 - ‖B y‖ ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hα2.le) (by nlinarith [norm_nonneg (B y)])
  rw [hy_eq]; nlinarith [norm_nonneg (B y + (α : ℂ) • y), norm_nonneg (y + (α : ℂ) • B y)]

omit [CompleteSpace H] in
private theorem re_inner_cayleyTransform_nonpos
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {B : H →L[ℂ] H} (hζ_res : ζ ∈ resolventSet ℂ B) (hB : ‖B‖ ≤ 1)
    (x : H) :
    (⟪ContinuousLinearMap.ratEval B
      (Polynomial.X + Polynomial.C ζ) (Polynomial.X - Polynomial.C ζ) x, x⟫_ℂ).re ≤ 0 := by
  let Rζ : H →L[ℂ] H := Ring.inverse (B - ζ • 1)
  rw [show ContinuousLinearMap.ratEval B (Polynomial.X + Polynomial.C ζ)
    (Polynomial.X - Polynomial.C ζ) = (B + ζ • 1) * Rζ by
    simpa [Rζ, sub_eq_add_neg] using ratEval_linear_eq B 1 ζ 1 (-ζ), mul_apply_eq_comp]
  let y : H := Rζ x
  have h1 : (B - ζ • (1 : H →L[ℂ] H)) y = x := by
    dsimp only [y, Rζ]; rw [← mul_apply_eq_comp,
      Ring.mul_inverse_cancel _ (resolventSet_iff_isUnit_sub.mp hζ_res), one_apply_eq_self]
  have hy_eq : x = B y - ζ • y := by
    simp only [sub_apply, smul_apply, one_apply_eq_self] at h1; exact h1.symm
  rw [show (B + ζ • (1 : H →L[ℂ] H)) y = B y + ζ • y by
    simp only [add_apply, smul_apply, one_apply_eq_self], hy_eq, inner_cayley_identity (B y) y hζ]
  have hconj : (star ζ * ⟪y, B y⟫_ℂ - ζ * ⟪B y, y⟫_ℂ).re = 0 := by
    have hs : star (ζ * ⟪B y, y⟫_ℂ) = star ζ * ⟪y, B y⟫_ℂ := by
      rw [star_mul, mul_comm, RCLike.star_def, inner_conj_symm]
    rw [sub_re, ← hs, star_def, conj_re, sub_self]
  rw [add_re, ofReal_re, hconj, add_zero]
  have hBy : ‖B y‖ ≤ ‖y‖ := (B.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y) hB)
  nlinarith [norm_nonneg (B y)]

end DiskAndCayleyIdentities

section NormalizedTwoDisk

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma isUnit_smul_of_ne_zero {u : ℂ} (hu : u ≠ 0) {T : H →L[ℂ] H} (hT : IsUnit T) :
    IsUnit (u • T) := by
  have hu1 : IsUnit (u • (1 : H →L[ℂ] H)) := ⟨⟨u • 1, u⁻¹ • 1,
    by rw [smul_mul_smul, mul_inv_cancel₀ hu, one_mul, one_smul],
    by rw [smul_mul_smul, inv_mul_cancel₀ hu, one_mul, one_smul]⟩, rfl⟩
  rw [← smul_one_mul]; exact hu1.mul hT

private lemma ring_inverse_smul_of_ne_zero {u : ℂ} (hu : u ≠ 0) (T : H →L[ℂ] H) :
    Ring.inverse (u • T) = u⁻¹ • Ring.inverse T := by
  by_cases hT : IsUnit T
  · have huT := isUnit_smul_of_ne_zero hu hT
    exact huT.mul_right_inj.mp (by rw [Ring.mul_inverse_cancel _ huT, smul_mul_smul,
      mul_inv_cancel₀ hu, Ring.mul_inverse_cancel _ hT, one_smul])
  · rw [Ring.inverse_non_unit _ (fun h ↦ hT <| by
      simpa [hu] using isUnit_smul_of_ne_zero (inv_ne_zero hu) h), Ring.inverse_non_unit _ hT,
      smul_zero]

private lemma ring_inverse_neg {R : Type*} [Ring R] (x : R) :
    Ring.inverse (-x) = -Ring.inverse x := by
  by_cases hx : IsUnit x
  · exact hx.neg.mul_right_inj.mp
      (by rw [Ring.mul_inverse_cancel _ hx.neg, neg_mul_neg, Ring.mul_inverse_cancel _ hx])
  · rw [Ring.inverse_non_unit _ (fun h ↦ hx (by simpa using h.neg)),
      Ring.inverse_non_unit _ hx, neg_zero]

private lemma diskAutomorphism_quadratic_params
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hin : a + r < 1) :
    ∃ α : ℝ, a < α ∧ α < 1 ∧ a * α < 1 ∧ a * α ^ 2 - (1 + a ^ 2 - r ^ 2) * α + a = 0 := by
  let b : ℝ := (1 + a ^ 2 - r ^ 2) / (2 * a)
  have hb_gt1 : 1 < b := by
    dsimp only [b]; rw [one_lt_div (by positivity)]
    have hpos : 0 < (1 - a - r) * (1 - a + r) := mul_pos (by linarith) (by linarith)
    linarith [show 1 + a ^ 2 - r ^ 2 - 2 * a = (1 - a - r) * (1 - a + r) by ring]
  have hb2_pos : 0 < b ^ 2 - 1 := by nlinarith
  let α : ℝ := b - Real.sqrt (b ^ 2 - 1)
  have hsq_lt : Real.sqrt (b ^ 2 - 1) < b := by rw [Real.sqrt_lt' (by linarith)]; linarith
  have hα_lt1 : α < 1 := by
    have h1 : b - 1 < Real.sqrt (b ^ 2 - 1) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ b - 1)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    dsimp only [α]; linarith
  have hquad : a * α ^ 2 - (1 + a ^ 2 - r ^ 2) * α + a = 0 := by
    have hα_quad : α ^ 2 - 2 * b * α + 1 = 0 := by
      dsimp only [α]; linear_combination Real.sq_sqrt hb2_pos.le
    have h2ab : 2 * a * b = 1 + a ^ 2 - r ^ 2 := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero ha.ne')
    linear_combination a * hα_quad + α * h2ab
  have ha_lt_α : a < α := by
    by_contra hle; push Not at hle
    have hdiff : (α - a) * (1 - a * α) = r ^ 2 * α := by linear_combination -hquad
    have hα_pos : 0 < α := sub_pos.mpr hsq_lt
    nlinarith [show 0 < 1 - a * α by nlinarith, show 0 < r ^ 2 * α by positivity,
      sub_nonpos.mpr hle]
  refine ⟨α, ha_lt_α, hα_lt1, by nlinarith [ha.trans ha_lt_α], hquad⟩

private lemma scalar_diskAutomorphism_circle_id {a r α : ℝ} (hα_pos : 0 < α) (haα : a * α < 1)
    (hquad : a * α ^ 2 - (1 + a ^ 2 - r ^ 2) * α + a = 0) (w : ℂ) :
    let lam := (α - a) / (α * (1 - a * α)); let mu := (1 - α ^ 2) / (1 - a * α)
    ‖w + (α : ℂ)‖ ^ 2 - lam * ‖1 + (α : ℂ) * w‖ ^ 2 = mu * (‖w + (a : ℂ)‖ ^ 2 - r ^ 2) := by
  dsimp only
  have hw_α : ‖w + (α : ℂ)‖ ^ 2 = ‖w‖ ^ 2 + 2 * α * w.re + α ^ 2 := by
    simpa using norm_sq_add_ofReal_mul w 1 α
  have h1_αw : ‖1 + (α : ℂ) * w‖ ^ 2 = 1 + 2 * α * w.re + α ^ 2 * ‖w‖ ^ 2 := by
    have h := norm_sq_add_ofReal_mul 1 w α
    simp only [norm_one, one_pow, one_mul, star_def, conj_re] at h; linarith [h]
  have hw_a : ‖w + (a : ℂ)‖ ^ 2 = ‖w‖ ^ 2 + 2 * a * w.re + a ^ 2 := by
    simpa using norm_sq_add_ofReal_mul w 1 a
  rw [hw_α, h1_αw, hw_a]
  field_simp [hα_pos.ne', sub_ne_zero.mpr haα.ne', show 1 - α * a ≠ 0 by linarith]
  linear_combination (1 - α ^ 2) * hquad

private lemma hilbert_diskAutomorphism_circle_id {a r α : ℝ} (hα_pos : 0 < α) (haα : a * α < 1)
    (hquad : a * α ^ 2 - (1 + a ^ 2 - r ^ 2) * α + a = 0) (B : H →L[ℂ] H) (z : H) :
    let lam := (α - a) / (α * (1 - a * α)); let mu := (1 - α ^ 2) / (1 - a * α)
    ‖B z + (α : ℂ) • z‖ ^ 2 - lam * ‖z + (α : ℂ) • B z‖ ^ 2 =
      mu * (‖B z + (a : ℂ) • z‖ ^ 2 - r ^ 2 * ‖z‖ ^ 2) := by
  dsimp only
  have h1 : ‖B z + (α : ℂ) • z‖ ^ 2 = ‖B z‖ ^ 2 + 2 * α * (⟪B z, z⟫_ℂ).re + α ^ 2 * ‖z‖ ^ 2 := by
    simpa using norm_sq_ofReal_smul_add_ofReal_smul 1 α (B z) z
  have h2 : ‖z + (α : ℂ) • B z‖ ^ 2 = α ^ 2 * ‖B z‖ ^ 2 + 2 * α * (⟪B z, z⟫_ℂ).re + ‖z‖ ^ 2 := by
    simpa [add_comm] using norm_sq_ofReal_smul_add_ofReal_smul α 1 (B z) z
  have h3 : ‖B z + (a : ℂ) • z‖ ^ 2 = ‖B z‖ ^ 2 + 2 * a * (⟪B z, z⟫_ℂ).re + a ^ 2 * ‖z‖ ^ 2 := by
    simpa using norm_sq_ofReal_smul_add_ofReal_smul 1 a (B z) z
  rw [h1, h2, h3]
  field_simp [hα_pos.ne', sub_ne_zero.mpr haα.ne', show 1 - α * a ≠ 0 by linarith]
  linear_combination (1 - α ^ 2) * ‖z‖ ^ 2 * hquad

private lemma resolvent_neg_self (B : H →L[ℂ] H) (z : ℂ) :
    resolvent B z = -Ring.inverse (B - z • 1) := by
  rw [resolvent, show algebraMap ℂ (H →L[ℂ] H) z - B = -(B - z • 1) by
    simp [Algebra.algebraMap_eq_smul_one], ring_inverse_neg]

private lemma isUnit_add_ofReal_and_inv_norm {a : ℝ} {B : H →L[ℂ] H}
    (ha_res : -(a : ℂ) ∈ resolventSet ℂ B) :
    IsUnit (B + (a : ℂ) • 1) ∧ ‖Ring.inverse (B + (a : ℂ) • 1)‖ = ‖resolvent B (-(a : ℂ))‖ := by
  refine ⟨by simpa [sub_neg_eq_add] using resolventSet_iff_isUnit_sub.mp ha_res, ?_⟩
  rw [resolvent_neg_self, show B - (-(a : ℂ)) • 1 = B + (a : ℂ) • 1 by simp [sub_neg_eq_add],
    norm_neg]

private lemma norm_le_inv_mul_norm_add_ofReal_smul {a r : ℝ} (hr : 0 < r)
    {B : H →L[ℂ] H} (ha_res : -(a : ℂ) ∈ resolventSet ℂ B)
    (hBinv : ‖resolvent B (-(a : ℂ))‖ ≤ r⁻¹) (z : H) :
    r * ‖z‖ ≤ ‖B z + (a : ℂ) • z‖ := by
  obtain ⟨hUₐ_unit, hUₐ_eq⟩ := isUnit_add_ofReal_and_inv_norm ha_res
  have hUₐinv_norm : ‖Ring.inverse (B + (a : ℂ) • 1)‖ ≤ r⁻¹ := hUₐ_eq ▸ hBinv
  have h1 : Ring.inverse (B + (a : ℂ) • 1) (B z + (a : ℂ) • z) = z := by
    rw [show B z + (a : ℂ) • z = (B + (a : ℂ) • 1) z by simp [add_apply, smul_apply],
      ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hUₐ_unit]; rfl
  calc r * ‖z‖ = r * ‖Ring.inverse (B + (a : ℂ) • 1) (B z + (a : ℂ) • z)‖ := by rw [h1]
    _ ≤ r * (‖Ring.inverse (B + (a : ℂ) • 1)‖ * ‖B z + (a : ℂ) • z‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hr.le
    _ ≤ r * (r⁻¹ * ‖B z + (a : ℂ) • z‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hUₐinv_norm (norm_nonneg _)) hr.le
    _ = ‖B z + (a : ℂ) • z‖ := by rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

variable [CompleteSpace H]

private theorem strict_spectrum_bounds
    {a r : ℝ} (hr : 0 < r) {B : H →L[ℂ] H} (hB_lt : ‖B‖ < 1)
    (ha_res : -(a : ℂ) ∈ resolventSet ℂ B) (hBinv_lt : ‖resolvent B (-(a : ℂ))‖ < r⁻¹) :
    ∀ w ∈ spectrum ℂ B, ‖w‖ < 1 ∧ r < ‖w + (a : ℂ)‖ := by
  let U : H →L[ℂ] H := B + (a : ℂ) • 1
  obtain ⟨hU_unit, hU_eq⟩ := isUnit_add_ofReal_and_inv_norm ha_res
  have hUinv_norm : ‖Ring.inverse U‖ < r⁻¹ := hU_eq ▸ hBinv_lt
  intro w hw; refine ⟨?_, ?_⟩
  · by_contra hge; push Not at hge
    have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hge; linarith [norm_nonneg B]
    have hsm : ‖w⁻¹ • B‖ < 1 := by
      rw [norm_smul, norm_inv, ← div_eq_inv_mul, div_lt_one (norm_pos_iff.mpr hw_ne)]
      exact hB_lt.trans_le hge
    exact hw (by
      change IsUnit (algebraMap ℂ (H →L[ℂ] H) w - B)
      rw [show algebraMap ℂ (H →L[ℂ] H) w - B = w • (1 - w⁻¹ • B) by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hw_ne, one_smul, Algebra.algebraMap_eq_smul_one]]
      exact (isUnit_smul_of_ne_zero hw_ne isUnit_one).mul (isUnit_one_sub_of_norm_lt_one hsm))
  · by_contra hle; push Not at hle
    have hsmall : ‖(w + (a : ℂ)) • Ring.inverse U‖ < 1 := by
      rw [norm_smul]; exact ((mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hUinv_norm hr)).trans_eq (mul_inv_cancel₀ hr.ne')
    exact hw (by
      change IsUnit (algebraMap ℂ (H →L[ℂ] H) w - B)
      rw [show algebraMap ℂ (H →L[ℂ] H) w - B = -(U * (1 - (w + (a : ℂ)) • Ring.inverse U)) by
        rw [mul_sub, mul_one, mul_smul_comm, Ring.mul_inverse_cancel _ hU_unit]
        simp only [U, Algebra.algebraMap_eq_smul_one]; module]
      exact (hU_unit.mul (isUnit_one_sub_of_norm_lt_one hsmall)).neg)

private theorem normalizedTwoDisk_case_outer_disjoint
    {a r : ℝ} (hr : 0 < r) (hout : 1 + r ≤ a) {B : H →L[ℂ] H} (hB : ‖B‖ ≤ 1) :
    ContinuousLinearMap.IsKSpectralSet B (Complex.closedTwoDiskRegion 0 (-(a : ℂ)) 1 r⁻¹) 2 := by
  have hset_eq : Complex.closedTwoDiskRegion 0 (-(a : ℂ)) 1 r⁻¹ = Metric.closedBall (0 : ℂ) 1 := by
    ext w; simp only [Complex.mem_closedTwoDiskRegion_iff, sub_zero, inv_inv, sub_neg_eq_add,
      Metric.mem_closedBall, dist_zero_right]
    refine ⟨fun h ↦ h.1, fun hw1 ↦ ⟨hw1, ?_⟩⟩
    have hrev := norm_sub_norm_le ((a : ℂ)) (-w)
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      show (a : ℂ) - -w = w + (a : ℂ) by ring] at hrev; linarith
  rw [hset_eq]
  exact (ContinuousLinearMap.isKSpectralSet_closure_numericalRange_two B).mono_set
    Metric.isClosed_closedBall (closure_minimal (B.numericalRange_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall hB)) Metric.isClosed_closedBall) (by norm_num)

private theorem inner_nested_zero_center {r : ℝ} (hr : 0 < r) (hr_lt1 : r < 1) {B : H →L[ℂ] H}
    (hB : ‖B‖ ≤ 1) (h0_resB : (0 : ℂ) ∈ resolventSet ℂ B) (hBinv : ‖resolvent B (0 : ℂ)‖ ≤ r⁻¹) :
    ContinuousLinearMap.IsKSpectralSet B (Complex.closedTwoDiskRegion 0 0 1 r⁻¹) 2 := by
  let R₀ : ℝ := (Real.sqrt r)⁻¹; have hsqr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hR₀ : 1 < R₀ := (one_lt_inv₀ hsqr_pos).mpr
    (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hr.le hr_lt1)
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  have hR₀_sq : R₀ ^ 2 = r⁻¹ := by dsimp only [R₀]; rw [inv_pow, Real.sq_sqrt hr.le]
  have hR₀_inv : R₀⁻¹ = Real.sqrt r := inv_inv (Real.sqrt r)
  let B₀ : H →L[ℂ] H := (R₀ : ℂ) • B
  have hB₀_norm : ‖B₀‖ ≤ R₀ := by
    dsimp only [B₀]; rw [norm_ofReal_smul_op, abs_of_pos hR₀_pos]
    exact mul_le_of_le_one_right hR₀_pos.le hB
  have h1 : algebraMap ℂ (H →L[ℂ] H) (0 : ℂ) - B₀ =
      (R₀ : ℂ) • (algebraMap ℂ (H →L[ℂ] H) (0 : ℂ) - B) := by
    dsimp only [B₀]; simp [Algebra.algebraMap_eq_smul_one]
  have h0_res : (0 : ℂ) ∈ resolventSet ℂ B₀ := by
    rw [resolventSet, Set.mem_ofPred_eq] at h0_resB ⊢
    rw [h1]; exact isUnit_smul_of_ne_zero (Complex.ofReal_ne_zero.mpr hR₀_pos.ne') h0_resB
  have hB₀inv_norm : ‖resolvent B₀ (0 : ℂ)‖ ≤ R₀ := by
    rw [resolvent, h1, ring_inverse_smul_of_ne_zero (Complex.ofReal_ne_zero.mpr hR₀_pos.ne'),
      ← Complex.ofReal_inv R₀, ← resolvent, norm_ofReal_smul_op, abs_of_pos (inv_pos.mpr hR₀_pos)]
    calc R₀⁻¹ * ‖resolvent B (0 : ℂ)‖ ≤ R₀⁻¹ * R₀ ^ 2 :=
          mul_le_mul_of_nonneg_left (hR₀_sq ▸ hBinv) (inv_nonneg.mpr hR₀_pos.le)
      _ = R₀ := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hR₀_pos.ne', one_mul]
  have himg : (fun z : ℂ ↦ (R₀ : ℂ) * z + 0) ''
      Complex.closedTwoDiskRegion 0 0 1 r⁻¹ = Complex.closedConcentricAnnulus R₀ := by
    ext ζ; simp only [add_zero, mem_image, Complex.mem_closedTwoDiskRegion_iff, sub_zero, inv_inv,
      Complex.mem_closedConcentricAnnulus_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩; rw [norm_ofReal_mul, abs_of_pos hR₀_pos]
      refine ⟨?_, mul_le_of_le_one_right hR₀_pos.le hw1⟩
      calc R₀⁻¹ = Real.sqrt r := hR₀_inv
        _ = (Real.sqrt r)⁻¹ * (Real.sqrt r * Real.sqrt r) := by
            rw [← mul_assoc, inv_mul_cancel₀ hsqr_pos.ne', one_mul]
        _ = R₀ * r := by rw [Real.mul_self_sqrt hr.le]
        _ ≤ R₀ * ‖w‖ := mul_le_mul_of_nonneg_left hw2 hR₀_pos.le
    · intro ⟨hlo, hhi⟩; refine ⟨((R₀⁻¹ : ℝ) : ℂ) * ζ, ⟨?_, ?_⟩, ?_⟩
      · rw [norm_ofReal_mul, abs_of_pos (inv_pos.mpr hR₀_pos)]
        calc R₀⁻¹ * ‖ζ‖ ≤ R₀⁻¹ * R₀ := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hR₀_pos.le)
          _ = 1 := inv_mul_cancel₀ hR₀_pos.ne'
      · rw [norm_ofReal_mul, abs_of_pos (inv_pos.mpr hR₀_pos)]
        calc r = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt hr.le).symm
          _ = R₀⁻¹ * R₀⁻¹ := by rw [hR₀_inv]
          _ ≤ R₀⁻¹ * ‖ζ‖ := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hR₀_pos.le)
      · rw [← mul_assoc]; push_cast
        rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hR₀_pos.ne'), one_mul]
  rw [ContinuousLinearMap.isKSpectralSet_affine_iff B (a := (R₀ : ℂ)) (b := 0)
    (Complex.ofReal_ne_zero.mpr hR₀_pos.ne'), show (R₀ : ℂ) • B + (0 : ℂ) • 1 = B₀ by simp [B₀],
    himg]
  exact ContinuousLinearMap.isKSpectralSet_closedConcentricAnnulus_two B₀ hR₀ hB₀_norm h0_res
    hB₀inv_norm

private lemma inner_nested_mobius_image
    {a r α R₀ : ℝ} (hr : 0 < r) (ha_lt_α : a < α) (hα_pos : 0 < α) (hα1 : α < 1) (haα : a * α < 1)
    (hquad : a * α ^ 2 - (1 + a ^ 2 - r ^ 2) * α + a = 0) (hR₀_pos : 0 < R₀)
    (hR₀_inv : R₀⁻¹ = Real.sqrt (Real.sqrt ((α - a) / (α * (1 - a * α))))) :
    mobiusFun (R₀ : ℂ) ((R₀ * α : ℝ) : ℂ) (α : ℂ) 1 ''
      Complex.closedTwoDiskRegion 0 (-(a : ℂ)) 1 r⁻¹ = Complex.closedConcentricAnnulus R₀ := by
  let lam : ℝ := (α - a) / (α * (1 - a * α)); let mu : ℝ := (1 - α ^ 2) / (1 - a * α)
  have hlam_pos : 0 < lam := div_pos (sub_pos.mpr ha_lt_α) (mul_pos hα_pos (sub_pos.mpr haα))
  have hmu_pos : 0 < mu := div_pos (by nlinarith) (sub_pos.mpr haα)
  let ρ₀ : ℝ := Real.sqrt lam
  have hρ₀_pos : 0 < ρ₀ := Real.sqrt_pos.mpr hlam_pos
  have hρ₀_sq : ρ₀ ^ 2 = lam := Real.sq_sqrt hlam_pos.le
  have hR₀_inv_sq : R₀⁻¹ * R₀⁻¹ = ρ₀ := by rw [hR₀_inv]; exact Real.mul_self_sqrt hρ₀_pos.le
  have hRρ : R₀⁻¹ = R₀ * ρ₀ := by rw [← hR₀_inv_sq]; field_simp [hR₀_pos.ne']
  have hid := scalar_diskAutomorphism_circle_id hα_pos haα hquad
  have hnorm_diff : ∀ w : ℂ, ‖(α : ℂ) * w + 1‖ ^ 2 - ‖w + (α : ℂ)‖ ^ 2 =
      (1 - α ^ 2) * (1 - ‖w‖ ^ 2) := fun w ↦ by
    have ha1 := norm_sq_add_ofReal_mul 1 w α; have ha2 := norm_sq_add_ofReal_mul w 1 α
    simp only [norm_one, one_pow, one_mul, mul_one, map_one, star_def, conj_re] at ha1 ha2
    rw [add_comm ((α : ℂ) * w) 1, ha1, ha2]; ring
  ext ζ; simp only [mem_image, Complex.mem_closedTwoDiskRegion_iff, sub_zero, inv_inv,
    sub_neg_eq_add, Complex.mem_closedConcentricAnnulus_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    have hden_w : (α : ℂ) * w + 1 ≠ 0 := fun h0 ↦ by
      have h2 : ‖(α : ℂ) * w‖ = 1 := by rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_one]
      rw [norm_ofReal_mul, abs_of_pos hα_pos] at h2; nlinarith
    rw [show mobiusFun (R₀ : ℂ) ((R₀ * α : ℝ) : ℂ) (α : ℂ) 1 w =
      (R₀ : ℂ) * ((w + (α : ℂ)) / (1 + (α : ℂ) * w)) by dsimp only [mobiusFun]; push_cast; ring,
      norm_ofReal_mul, norm_div, abs_of_pos hR₀_pos, add_comm 1 ((α : ℂ) * w)]
    refine ⟨?_, ?_⟩
    · have hw_sq : r ^ 2 ≤ ‖w + (a : ℂ)‖ ^ 2 := by
        nlinarith only [hw2, norm_nonneg (w + (a : ℂ)), hr]
      have hge2 : (ρ₀ * ‖(α : ℂ) * w + 1‖) ^ 2 ≤ ‖w + (α : ℂ)‖ ^ 2 := by
        calc (ρ₀ * ‖(α : ℂ) * w + 1‖) ^ 2 = lam * ‖1 + (α : ℂ) * w‖ ^ 2 := by
              rw [mul_pow, hρ₀_sq, add_comm ((α : ℂ) * w) 1]
          _ ≤ ‖w + (α : ℂ)‖ ^ 2 := sub_nonneg.mp ((hid w).symm ▸
              mul_nonneg hmu_pos.le (sub_nonneg.mpr hw_sq))
      rw [hRρ]; refine mul_le_mul_of_nonneg_left ?_ hR₀_pos.le
      rw [le_div_iff₀ (norm_pos_iff.mpr hden_w)]
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hge2
    · have hnd := hnorm_diff w
      have hnonneg : 0 ≤ (1 - α ^ 2) * (1 - ‖w‖ ^ 2) :=
        mul_nonneg (by nlinarith) (by nlinarith only [hw1, norm_nonneg w])
      refine mul_le_of_le_one_right hR₀_pos.le ?_
      rw [div_le_one (norm_pos_iff.mpr hden_w)]
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by linarith)
  · intro ⟨hlo, hhi⟩; let u : ℂ := ((R₀⁻¹ : ℝ) : ℂ) * ζ
    have hu_lo : ρ₀ ≤ ‖u‖ := by
      dsimp only [u]; rw [norm_ofReal_mul, abs_of_pos (inv_pos.mpr hR₀_pos), ← hR₀_inv_sq]
      exact mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hR₀_pos.le)
    have hu_hi : ‖u‖ ≤ 1 := by
      dsimp only [u]
      rw [norm_ofReal_mul, abs_of_pos (inv_pos.mpr hR₀_pos), ← inv_mul_cancel₀ hR₀_pos.ne']
      exact mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hR₀_pos.le)
    have hu_sq_ge : lam ≤ ‖u‖ ^ 2 := by rw [← hρ₀_sq]; exact pow_le_pow_left₀ hρ₀_pos.le hu_lo 2
    have hden_u : 1 - (α : ℂ) * u ≠ 0 := fun h0 ↦ by
      have h2 : ‖(α : ℂ) * u‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
      rw [norm_ofReal_mul, abs_of_pos hα_pos] at h2
      have hle : α * ‖u‖ ≤ α * 1 := mul_le_mul_of_nonneg_left hu_hi hα_pos.le; linarith
    have hden_u' : 1 - u * (α : ℂ) ≠ 0 := fun h0 ↦ hden_u (by rwa [mul_comm])
    let w : ℂ := (u - (α : ℂ)) / (1 - (α : ℂ) * u)
    have h1α2 : (1 : ℂ) - (α : ℂ) ^ 2 ≠ 0 := by
      rw [show (1 : ℂ) - (α : ℂ) ^ 2 = ((1 - α ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_ne_zero]; nlinarith
    have hden_eq : 1 + (α : ℂ) * w = (1 - (α : ℂ) ^ 2) / (1 - (α : ℂ) * u) := by
      dsimp only [w]; field_simp [hden_u, hden_u']; ring
    have hw_u : (w + (α : ℂ)) / (1 + (α : ℂ) * w) = u := by
      have hnum : w + (α : ℂ) = u * (1 - (α : ℂ) ^ 2) / (1 - (α : ℂ) * u) := by
        dsimp only [w]; field_simp [hden_u, hden_u']; ring
      rw [hnum, hden_eq, div_div_div_cancel_right₀ hden_u, mul_div_cancel_right₀ _ h1α2]
    have hden_w : 1 + (α : ℂ) * w ≠ 0 := hden_eq ▸ div_ne_zero h1α2 hden_u
    have hu_div : ‖w + (α : ℂ)‖ = ‖u‖ * ‖1 + (α : ℂ) * w‖ := by
      rw [show w + (α : ℂ) = u * (1 + (α : ℂ) * w) by rw [← hw_u, div_mul_cancel₀ _ hden_w],
        norm_mul]
    have hpos_den : 0 < ‖1 + (α : ℂ) * w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden_w)
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · have hnd := hnorm_diff w; rw [add_comm ((α : ℂ) * w) 1, hu_div, mul_pow] at hnd
      have hu2_le : ‖u‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg u) hu_hi 2
      have hprod : 0 ≤ (1 - α ^ 2) * (1 - ‖w‖ ^ 2) := by
        rw [← hnd, ← one_sub_mul]; exact mul_nonneg (sub_nonneg.mpr hu2_le) hpos_den.le
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one
        (by linarith [nonneg_of_mul_nonneg_right hprod (by nlinarith)])
    · have hprod : 0 ≤ mu * (‖w + (a : ℂ)‖ ^ 2 - r ^ 2) := by
        rw [← hid w, hu_div, mul_pow, ← sub_mul]
        exact mul_nonneg (sub_nonneg.mpr hu_sq_ge) hpos_den.le
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
        (by linarith [nonneg_of_mul_nonneg_right hprod hmu_pos])
    · rw [show mobiusFun (R₀ : ℂ) ((R₀ * α : ℝ) : ℂ) (α : ℂ) 1 w =
        (R₀ : ℂ) * ((w + (α : ℂ)) / (1 + (α : ℂ) * w)) by dsimp only [mobiusFun]; push_cast; ring,
        hw_u]; dsimp only [u]; rw [← mul_assoc]; push_cast
      rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hR₀_pos.ne'), one_mul]

private lemma inner_nested_operator_bounds
    {a r α ρ₀ R₀ : ℝ} (ha : 0 < a) (hr : 0 < r) (hin : a + r < 1)
    (ha_lt_α : a < α) (hα_pos : 0 < α) (hα1 : α < 1) (haα : a * α < 1)
    (hquad : a * α ^ 2 - (1 + a ^ 2 - r ^ 2) * α + a = 0)
    (hρ₀_pos : 0 < ρ₀) (hρ₀_sq : ρ₀ ^ 2 = (α - a) / (α * (1 - a * α)))
    (hR₀_pos : 0 < R₀) (hR₀_sq : R₀ ^ 2 = ρ₀⁻¹)
    {B : H →L[ℂ] H} (hB : ‖B‖ ≤ 1)
    (ha_res : -(a : ℂ) ∈ resolventSet ℂ B) (hBinv : ‖resolvent B (-(a : ℂ))‖ ≤ r⁻¹) :
    IsUnit ((α : ℂ) • B + (1 : ℂ) • 1) ∧
      let B₂ := ContinuousLinearMap.ratEval B
        (mobiusNum (R₀ : ℂ) ((R₀ * α : ℝ) : ℂ)) (mobiusDen (α : ℂ) 1)
      ‖B₂‖ ≤ R₀ ∧ (0 : ℂ) ∈ resolventSet ℂ B₂ ∧ ‖resolvent B₂ (0 : ℂ)‖ ≤ R₀ := by
  obtain ⟨hunit_J, hΦ_norm⟩ := norm_diskAutomorphism_le_one (abs_lt.mpr ⟨by linarith, hα1⟩) hB
  refine ⟨by simpa using hunit_J, ?_⟩; dsimp only
  let B₂ := ContinuousLinearMap.ratEval B
    (mobiusNum (R₀ : ℂ) ((R₀ * α : ℝ) : ℂ)) (mobiusDen (α : ℂ) 1)
  let Φ₁ := ContinuousLinearMap.ratEval B
    (Polynomial.X + Polynomial.C (α : ℂ)) (Polynomial.C (α : ℂ) * Polynomial.X + 1)
  have hB₂_eq : B₂ = (R₀ : ℂ) • Φ₁ := by
    dsimp only [B₂, Φ₁, mobiusNum, mobiusDen]
    rw [show Polynomial.C (R₀ : ℂ) * Polynomial.X + Polynomial.C ((R₀ * α : ℝ) : ℂ) =
      Polynomial.C (R₀ : ℂ) * (Polynomial.X + Polynomial.C (α : ℂ)) by ext n; simp [mul_add],
      show Polynomial.C (α : ℂ) * Polynomial.X + Polynomial.C (1 : ℂ) =
      Polynomial.C (α : ℂ) * Polynomial.X + 1 by simp, ContinuousLinearMap.ratEval_C_mul]
  have hB₂_norm : ‖B₂‖ ≤ R₀ := by
    rw [hB₂_eq, norm_ofReal_smul_op, abs_of_pos hR₀_pos]
    exact mul_le_of_le_one_right hR₀_pos.le hΦ_norm
  let Uₐ : H →L[ℂ] H := B + (a : ℂ) • 1
  obtain ⟨hUₐ_unit, hUₐ_eq⟩ := isUnit_add_ofReal_and_inv_norm ha_res
  have hUₐinv_norm : ‖Ring.inverse Uₐ‖ ≤ r⁻¹ := hUₐ_eq ▸ hBinv
  let Nα : H →L[ℂ] H := B + (α : ℂ) • 1; let Dα : H →L[ℂ] H := (α : ℂ) • B + 1
  have hdiff : (α - a) * (1 - a * α) = r ^ 2 * α := by linear_combination -hquad
  have hlt_r : α - a < r := lt_of_mul_lt_mul_right
    (by
      rw [hdiff, show r ^ 2 * α = r * (r * α) by ring]
      exact mul_lt_mul_of_pos_left (by nlinarith) hr)
    (by linarith)
  have hNα_unit : IsUnit Nα := by
    have hfac : Nα = Uₐ * (1 - (-(((α - a : ℝ) : ℂ) • Ring.inverse Uₐ))) := by
      rw [sub_neg_eq_add, mul_add, mul_one, mul_smul_comm, Ring.mul_inverse_cancel _ hUₐ_unit]
      dsimp only [Nα, Uₐ]; rw [add_assoc, ← add_smul, ← Complex.ofReal_add, add_sub_cancel]
    have hsm' : ‖-(((α - a : ℝ) : ℂ) • Ring.inverse Uₐ)‖ < 1 := by
      rw [norm_neg, norm_ofReal_smul_op, abs_of_pos (sub_pos.mpr ha_lt_α)]
      calc (α - a) * ‖Ring.inverse Uₐ‖ ≤ (α - a) * r⁻¹ :=
            mul_le_mul_of_nonneg_left hUₐinv_norm (sub_nonneg.mpr ha_lt_α.le)
        _ < r * r⁻¹ := mul_lt_mul_of_pos_right hlt_r (inv_pos.mpr hr)
        _ = 1 := mul_inv_cancel₀ hr.ne'
    rw [hfac]; exact hUₐ_unit.mul (isUnit_one_sub_of_norm_lt_one hsm')
  have hΦ₁_eq : Φ₁ = Nα * Ring.inverse Dα := by
    simpa [Φ₁, Nα, Dα] using ratEval_linear_eq B 1 (α : ℂ) (α : ℂ) 1
  have hΦ₁_unit : IsUnit Φ₁ := hΦ₁_eq ▸ hNα_unit.mul (IsUnit.ringInverse hunit_J)
  have h0_res₂ : (0 : ℂ) ∈ resolventSet ℂ B₂ := by
    rw [resolventSet, Set.mem_ofPred_eq,
      show algebraMap ℂ (H →L[ℂ] H) (0 : ℂ) - B₂ = -B₂ by simp [Algebra.algebraMap_eq_smul_one]]
    exact (hB₂_eq ▸ isUnit_smul_of_ne_zero (Complex.ofReal_ne_zero.mpr hR₀_pos.ne') hΦ₁_unit).neg
  have hΦ₁inv_norm : ‖Ring.inverse Φ₁‖ ≤ ρ₀⁻¹ := by
    let mu : ℝ := (1 - α ^ 2) / (1 - a * α)
    have hmu_pos : 0 < mu := div_pos (by nlinarith) (by linarith)
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hρ₀_pos.le) fun x ↦ ?_
    let w : H := Ring.inverse Φ₁ x; let z : H := Ring.inverse Dα w
    have hΦw : Φ₁ w = x := by rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hΦ₁_unit]; rfl
    have hDz : Dα z = w := by rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hunit_J]; rfl
    have hNz_eq : Nα z = B z + (α : ℂ) • z := by simp [Nα, one_apply_eq_self]
    have hDz_eq : Dα z = z + (α : ℂ) • B z := by simp [Dα, one_apply_eq_self, add_comm]
    have h2 := norm_le_inv_mul_norm_add_ofReal_smul hr ha_res hBinv z
    have hrhs : 0 ≤ mu * (‖B z + (a : ℂ) • z‖ ^ 2 - r ^ 2 * ‖z‖ ^ 2) :=
      mul_nonneg hmu_pos.le (by rw [← mul_pow]; nlinarith [mul_nonneg hr.le (norm_nonneg z)])
    have hhz := hilbert_diskAutomorphism_circle_id hα_pos haα hquad B z; dsimp only at hhz
    have hl : (ρ₀ * ‖w‖) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [mul_pow, ← hDz, hDz_eq, ← show Nα z = x by rw [← hΦw, hΦ₁_eq, mul_apply_eq_comp],
        hNz_eq, hρ₀_sq]; linarith [hhz, hrhs]
    rw [le_inv_mul_iff₀ hρ₀_pos]; exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) hl
  have hB₂inv_norm : ‖resolvent B₂ (0 : ℂ)‖ ≤ R₀ := by
    rw [resolvent, show algebraMap ℂ (H →L[ℂ] H) (0 : ℂ) - B₂ = -B₂ by
        simp [Algebra.algebraMap_eq_smul_one], ring_inverse_neg, hB₂_eq,
      ring_inverse_smul_of_ne_zero (Complex.ofReal_ne_zero.mpr hR₀_pos.ne'),
      ← Complex.ofReal_inv R₀, norm_neg, norm_ofReal_smul_op, abs_of_pos (inv_pos.mpr hR₀_pos)]
    calc R₀⁻¹ * ‖Ring.inverse Φ₁‖ ≤ R₀⁻¹ * R₀ ^ 2 :=
          mul_le_mul_of_nonneg_left (hR₀_sq ▸ hΦ₁inv_norm) (inv_nonneg.mpr hR₀_pos.le)
      _ = R₀ := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hR₀_pos.ne', one_mul]
  exact ⟨hB₂_norm, h0_res₂, hB₂inv_norm⟩

private theorem normalizedTwoDisk_case_inner_nested
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hin : a + r < 1) {B : H →L[ℂ] H} (hB : ‖B‖ ≤ 1)
    (ha_res : -(a : ℂ) ∈ resolventSet ℂ B) (hBinv : ‖resolvent B (-(a : ℂ))‖ ≤ r⁻¹) :
    ContinuousLinearMap.IsKSpectralSet B (Complex.closedTwoDiskRegion 0 (-(a : ℂ)) 1 r⁻¹) 2 := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [show (-(0 : ℝ) : ℂ) = (0 : ℂ) by simp]
    exact inner_nested_zero_center hr (by linarith) hB
      (by simpa using ha_res) (by simpa using hBinv)
  · obtain ⟨α, ha_lt_α, hα_lt1, haα_lt1, hquad⟩ := diskAutomorphism_quadratic_params ha_pos hr hin
    have hα_pos : 0 < α := ha_pos.trans ha_lt_α
    let lam : ℝ := (α - a) / (α * (1 - a * α))
    have hlam_pos : 0 < lam := div_pos (by linarith) (mul_pos hα_pos (by linarith))
    have hlam_lt1 : lam < 1 := by
      dsimp only [lam]; rw [div_lt_one (mul_pos hα_pos (by linarith))]
      linarith [mul_pos ha_pos (by nlinarith : 0 < 1 - α ^ 2),
        show α * (1 - a * α) - (α - a) = a * (1 - α ^ 2) by ring]
    let ρ₀ : ℝ := Real.sqrt lam
    have hρ₀_pos : 0 < ρ₀ := Real.sqrt_pos.mpr hlam_pos
    let R₀ : ℝ := (Real.sqrt ρ₀)⁻¹
    have hR₀ : 1 < R₀ := (one_lt_inv₀ (Real.sqrt_pos.mpr hρ₀_pos)).mpr (by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρ₀_pos.le
        (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hlam_pos.le hlam_lt1))
    have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
    obtain ⟨hunit_op, hB₂_norm, h0_res₂, hB₂inv_norm⟩ := inner_nested_operator_bounds ha_pos hr hin
      ha_lt_α hα_pos hα_lt1 haα_lt1 hquad hρ₀_pos (Real.sq_sqrt hlam_pos.le) hR₀_pos
      (by dsimp only [R₀]; rw [inv_pow, Real.sq_sqrt hρ₀_pos.le]) hB ha_res hBinv
    have himg := inner_nested_mobius_image hr ha_lt_α hα_pos hα_lt1 haα_lt1 hquad hR₀_pos
      (inv_inv (Real.sqrt ρ₀))
    have hdet : (R₀ : ℂ) * 1 - ((R₀ * α : ℝ) : ℂ) * (α : ℂ) ≠ 0 := by
      rw [show (R₀ : ℂ) * 1 - ((R₀ * α : ℝ) : ℂ) * (α : ℂ) =
        ((R₀ * (1 - α ^ 2) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_ne_zero]
      exact mul_ne_zero hR₀_pos.ne' (by nlinarith)
    have hden_X : ∀ w ∈ Complex.closedTwoDiskRegion 0 (-(a : ℂ)) 1 r⁻¹,
        (α : ℂ) * w + 1 ≠ 0 := fun w hw h0 ↦ by
      rw [Complex.mem_closedTwoDiskRegion_iff, sub_zero] at hw
      have hnorm : ‖(α : ℂ) * w‖ = 1 := by rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_one]
      rw [norm_ofReal_mul, abs_of_pos hα_pos] at hnorm; nlinarith [hw.1]
    rw [isKSpectralSet_mobius_iff B hdet
      (Complex.isClosed_closedTwoDiskRegion 0 (-(a : ℂ)) 1 r⁻¹)
      (himg ▸ Complex.isClosed_closedConcentricAnnulus R₀) hden_X (by simpa using hunit_op), himg]
    exact ContinuousLinearMap.isKSpectralSet_closedConcentricAnnulus_two _ hR₀ hB₂_norm h0_res₂
      hB₂inv_norm

omit [CompleteSpace H] in
private lemma intersecting_circles_witness
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (h1 : |1 - r| ≤ a) (h2 : a < 1 + r) (h3 : 1 ≤ a + r) :
    ∃ ζ₀ : ℂ, ‖ζ₀‖ = 1 ∧ ‖ζ₀ + (a : ℂ)‖ = r ∧
      ∃ (c₂ : ℂ) (d₂ : ℝ),
        (∀ w : ℂ, w ≠ ζ₀ →
          ‖w - ζ₀‖ ^ 2 * (2 * (c₂ * ((w + ζ₀) / (w - ζ₀))).re + d₂) =
            4 * (‖w + (a : ℂ)‖ ^ 2 - r ^ 2)) ∧
        (∀ (u v : H), ‖u - ζ₀ • v‖ = 1 →
          2 * (c₂ * ⟪u - ζ₀ • v, u + ζ₀ • v⟫_ℂ).re + d₂ =
            4 * (‖u + (a : ℂ) • v‖ ^ 2 - r ^ 2 * ‖v‖ ^ 2)) := by
  let x₀ : ℝ := if a = 0 then 1 else (r ^ 2 - 1 - a ^ 2) / (2 * a)
  have hx₀_bounds : -1 ≤ x₀ ∧ x₀ ≤ 1 ∧ 2 * a * x₀ = r ^ 2 - 1 - a ^ 2 := by
    by_cases ha0 : a = 0
    · subst ha0; simp only [abs_le] at h1; norm_num [x₀, show r = 1 by linarith]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1' := abs_le.mp h1; dsimp only [x₀]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (ha0 h)]
      refine ⟨(le_div_iff₀ (by positivity)).mpr (by nlinarith),
        (div_le_iff₀ (by positivity)).mpr (by nlinarith),
        mul_div_cancel₀ _ (mul_ne_zero two_ne_zero ha_pos.ne')⟩
  obtain ⟨hx₀_lo, hx₀_hi, hx₀_eq⟩ := hx₀_bounds
  let y₀ : ℝ := Real.sqrt (1 - x₀ ^ 2)
  have hy₀_sq : y₀ ^ 2 = 1 - x₀ ^ 2 := Real.sq_sqrt (by nlinarith)
  let ζ₀ : ℂ := (x₀ : ℂ) + (y₀ : ℂ) * Complex.I
  have hζ₀_re : ζ₀.re = x₀ := by simp [ζ₀]
  have hζ₀_im : ζ₀.im = y₀ := by simp [ζ₀]
  have hζ₀_norm : ‖ζ₀‖ = 1 := by
    nlinarith [norm_nonneg ζ₀, show ‖ζ₀‖ ^ 2 = 1 by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hζ₀_re, hζ₀_im]; linarith]
  have hζ₀_a_norm : ‖ζ₀ + (a : ℂ)‖ = r := by
    nlinarith [norm_nonneg (ζ₀ + (a : ℂ)), show ‖ζ₀ + (a : ℂ)‖ ^ 2 = r ^ 2 by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [add_re, hζ₀_re, ofReal_re, add_im, hζ₀_im, ofReal_im, add_zero]; linarith]
  let c₂ : ℂ := (ζ₀ + (a : ℂ)) * star (ζ₀ - (a : ℂ)) + ((r ^ 2 : ℝ) : ℂ)
  let d₂ : ℝ := ‖ζ₀ - (a : ℂ)‖ ^ 2 - r ^ 2
  have hd₂_eq : d₂ = 2 * (1 + a ^ 2 - r ^ 2) := by
    dsimp only [d₂]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, hζ₀_re, ofReal_re, sub_im, hζ₀_im, ofReal_im, sub_zero]; linarith
  refine ⟨ζ₀, hζ₀_norm, hζ₀_a_norm, c₂, d₂, ?_, ?_⟩
  · intro w hw
    have hsub_ne : w - ζ₀ ≠ 0 := sub_ne_zero.mpr hw
    have hnorm_sub : ((‖w - ζ₀‖ ^ 2 : ℝ) : ℂ) = (w - ζ₀) * star (w - ζ₀) := by
      rw [← Complex.normSq_eq_norm_sq, star_def, Complex.mul_conj]
    have hre1 : ‖w - ζ₀‖ ^ 2 * (2 * (c₂ * ((w + ζ₀) / (w - ζ₀))).re) =
        2 * (c₂ * ((w + ζ₀) * star (w - ζ₀))).re := by
      have h1' := congrArg (fun z : ℂ ↦ (c₂ * z).re) (show ((‖w - ζ₀‖ ^ 2 : ℝ) : ℂ) *
        ((w + ζ₀) / (w - ζ₀)) = (w + ζ₀) * star (w - ζ₀) by rw [hnorm_sub]; field_simp [hsub_ne])
      rw [mul_left_comm c₂, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at h1'; linarith
    have hre2 : ‖w - ζ₀‖ ^ 2 * d₂ = (((d₂ : ℝ) : ℂ) * ((w - ζ₀) * star (w - ζ₀))).re := by
      rw [← hnorm_sub, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, ofReal_re, mul_comm]
    rw [mul_add, hre1, hre2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [c₂, hd₂_eq, ζ₀, add_re, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
      add_im, sub_im, mul_im, star_def, conj_re, conj_im]
    linear_combination
      (2 * (w.re ^ 2 + w.im ^ 2) + 8 * a * w.re - 2 * (x₀ ^ 2 + y₀ ^ 2) +
        4 * (a ^ 2 - r ^ 2)) * hy₀_sq + (-4 * x₀ * w.re - 4 * y₀ * w.im) * hx₀_eq
  · intro u v hx
    have h1 : 1 = ‖u‖ ^ 2 - 2 * (ζ₀ * ⟪u, v⟫_ℂ).re + ‖v‖ ^ 2 := by
      rw [← one_pow 2, ← hx, sub_eq_add_neg, norm_add_sq (𝕜 := ℂ), inner_neg_right,
        inner_smul_right, norm_neg, norm_smul, hζ₀_norm, one_mul, RCLike.re_to_complex, neg_re]
      ring
    have hcay : ⟪u - ζ₀ • v, u + ζ₀ • v⟫_ℂ =
        ((‖u‖ ^ 2 - ‖v‖ ^ 2 : ℝ) : ℂ) + (ζ₀ * ⟪u, v⟫_ℂ - star ζ₀ * ⟪v, u⟫_ℂ) := by
      have h := congrArg star (inner_cayley_identity u v hζ₀_norm)
      simp only [RCLike.star_def, inner_conj_symm, map_add, map_sub,
        map_mul, starRingEnd_self_apply, Complex.conj_ofReal] at h ⊢; rw [h]
    rw [hcay, show ‖u + (a : ℂ) • v‖ ^ 2 = ‖u‖ ^ 2 + 2 * a * (⟪u, v⟫_ℂ).re + a ^ 2 * ‖v‖ ^ 2 by
      simpa using norm_sq_ofReal_smul_add_ofReal_smul 1 a u v]
    let z := ⟪u, v⟫_ℂ
    change 2 * (c₂ * (((‖u‖ ^ 2 - ‖v‖ ^ 2 : ℝ) : ℂ) + (ζ₀ * z - star ζ₀ * ⟪v, u⟫_ℂ))).re + d₂ = _
    rw [show ⟪v, u⟫_ℂ = star z by simp only [z, RCLike.star_def, inner_conj_symm],
      show d₂ = d₂ * (‖u‖ ^ 2 - 2 * (ζ₀ * z).re + ‖v‖ ^ 2) by rw [← h1, mul_one]]
    simp only [c₂, hd₂_eq, ζ₀, add_re, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
      add_im, sub_im, mul_im, star_def, conj_re, conj_im]
    linear_combination 8 * a * z.re * hy₀_sq + (-4 * x₀ * z.re + 4 * y₀ * z.im) * hx₀_eq +
      2 * (‖u‖ ^ 2 - ‖v‖ ^ 2) * hy₀_sq

private theorem normalizedTwoDisk_case_intersecting
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (h1 : |1 - r| ≤ a) (h2 : a < 1 + r) (h3 : 1 ≤ a + r)
    {B : H →L[ℂ] H} (hB_lt : ‖B‖ < 1)
    (ha_res : -(a : ℂ) ∈ resolventSet ℂ B) (hBinv_lt : ‖resolvent B (-(a : ℂ))‖ < r⁻¹) :
    ContinuousLinearMap.IsKSpectralSet B (Complex.closedTwoDiskRegion 0 (-(a : ℂ)) 1 r⁻¹) 2 := by
  obtain ⟨ζ₀, hζ₀_norm, _, c₂, d₂, hscal, hhilb⟩ :=
    intersecting_circles_witness (H := H) ha hr h1 h2 h3
  have hζ₀_ne : ζ₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hζ₀_norm; norm_num at hζ₀_norm
  have hζ₀_res : ζ₀ ∈ resolventSet ℂ B := by
    by_contra hnot; linarith [(strict_spectrum_bounds hr hB_lt ha_res hBinv_lt ζ₀ hnot).1]
  let Cζ : H →L[ℂ] H := ContinuousLinearMap.ratEval B
    (Polynomial.X + Polynomial.C ζ₀) (Polynomial.X - Polynomial.C ζ₀)
  let H₁ : Set ℂ := {η : ℂ | η.re ≤ 0}; let H₂ : Set ℂ := {η : ℂ | 0 ≤ 2 * (c₂ * η).re + d₂}
  have hH_closed : IsClosed (H₁ ∩ H₂) :=
    (isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_le continuous_const (by fun_prop))
  have hW_sub : closure Cζ.numericalRange ⊆ H₁ ∩ H₂ := by
    refine closure_minimal ?_ hH_closed
    rintro _ ⟨x, hx, rfl⟩
    have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    refine ⟨?_, ?_⟩
    · change (⟪x, Cζ x⟫_ℂ).re ≤ 0; rw [← inner_conj_symm, Complex.conj_re]
      exact re_inner_cayleyTransform_nonpos hζ₀_norm hζ₀_res hB_lt.le x
    · change 0 ≤ 2 * (c₂ * ⟪x, Cζ x⟫_ℂ).re + d₂
      let Rζ : H →L[ℂ] H := Ring.inverse (B - ζ₀ • 1); let y : H := Rζ x
      have hy_eq : x = B y - ζ₀ • y := by
        have h1' : (B - ζ₀ • (1 : H →L[ℂ] H)) y = x := by
          rw [← mul_apply_eq_comp,
            Ring.mul_inverse_cancel _ (resolventSet_iff_isUnit_sub.mp hζ₀_res)]; rfl
        simpa [sub_apply, smul_apply, one_apply_eq_self] using h1'.symm
      have hCx : Cζ x = B y + ζ₀ • y := by
        rw [show Cζ = (B + ζ₀ • 1) * Rζ by
            simpa [Cζ, Rζ, sub_eq_add_neg] using ratEval_linear_eq B 1 ζ₀ 1 (-ζ₀),
          mul_apply_eq_comp]
        change (B + ζ₀ • 1) y = _; simp [one_apply_eq_self]
      rw [hCx, hy_eq, hhilb (B y) y (hy_eq ▸ hx_norm)]
      have h2' := norm_le_inv_mul_norm_add_ofReal_smul hr ha_res hBinv_lt.le y
      have hsq : r ^ 2 * ‖y‖ ^ 2 ≤ ‖B y + (a : ℂ) • y‖ ^ 2 := by
        rw [← mul_pow]; nlinarith [mul_nonneg hr.le (norm_nonneg y)]
      linarith
  have hspec_H : ContinuousLinearMap.IsKSpectralSet Cζ (H₁ ∩ H₂) 2 :=
    (ContinuousLinearMap.isKSpectralSet_closure_numericalRange_two Cζ).mono_set
      hH_closed hW_sub (by norm_num)
  let X : Set ℂ := Complex.closedTwoDiskRegion 0 (-(a : ℂ)) 1 r⁻¹
  have hX_compact : IsCompact X := Complex.isCompact_closedTwoDiskRegion 0 (-(a : ℂ)) 1 r⁻¹
  have hsp_X : spectrum ℂ B ⊆ X := fun w hw ↦ by
    obtain ⟨hw1, hw2⟩ := strict_spectrum_bounds hr hB_lt ha_res hBinv_lt w hw
    simpa [X, sub_neg_eq_add] using ⟨hw1.le, hw2.le⟩
  have hB_eq : ContinuousLinearMap.ratEval Cζ (mobiusNum (-ζ₀) (-ζ₀)) (mobiusDen (-1) 1) = B := by
    rw [show Cζ = ContinuousLinearMap.ratEval B (mobiusNum 1 ζ₀) (mobiusDen 1 (-ζ₀)) by
      dsimp only [Cζ, mobiusNum, mobiusDen]; simp [sub_eq_add_neg]]
    exact ratEval_mobius_inv B
      (by rw [show (1 : ℂ) * (-ζ₀) - ζ₀ * 1 = (-2 : ℂ) * ζ₀ by ring]
          exact mul_ne_zero (by norm_num) hζ₀_ne)
      (by simpa [sub_eq_add_neg] using resolventSet_iff_isUnit_sub.mp hζ₀_res)
  have hden_H : ∀ η ∈ H₁ ∩ H₂, (-1 : ℂ) * η + 1 ≠ 0 := fun η hη h0 ↦ by
    have hη1 : η = 1 := by linear_combination -h0
    have hre : η.re ≤ 0 := hη.1; rw [hη1, Complex.one_re] at hre; linarith
  have himg_H : mobiusFun (-ζ₀) (-ζ₀) (-1) 1 '' (H₁ ∩ H₂) ⊆ X := by
    rintro _ ⟨η, ⟨(hη1 : η.re ≤ 0), (hη2 : 0 ≤ 2 * (c₂ * η).re + d₂)⟩, rfl⟩
    have hsub1 : η - 1 ≠ 0 := fun h0 ↦ hden_H η ⟨hη1, hη2⟩ (by linear_combination -h0)
    set w := mobiusFun (-ζ₀) (-ζ₀) (-1) 1 η
    have hw_eq : w = ζ₀ * ((η + 1) / (η - 1)) := by
      dsimp only [w, mobiusFun]; rw [show (-1 : ℂ) * η + 1 = -(η - 1) by ring]
      field_simp [hsub1]; ring
    have hw_ne : w ≠ ζ₀ := by
      rw [hw_eq]; intro h0
      have h1' : (η + 1) / (η - 1) = 1 := by
        simpa [← mul_assoc, inv_mul_cancel₀ hζ₀_ne] using congrArg (fun z : ℂ ↦ ζ₀⁻¹ * z) h0
      have hre := congrArg Complex.re ((div_eq_one_iff_eq hsub1).mp h1')
      simp only [add_re, sub_re, one_re] at hre; linarith
    have hψ_w : (w + ζ₀) / (w - ζ₀) = η := by rw [hw_eq]; field_simp [hsub1, hζ₀_ne]; ring
    rw [Complex.mem_closedTwoDiskRegion_iff, sub_zero, inv_inv, sub_neg_eq_add]
    refine ⟨?_, ?_⟩
    · rw [hw_eq, norm_mul, norm_div, hζ₀_norm, one_mul, div_le_one (norm_pos_iff.mpr hsub1)]
      have hdiff : ‖η - 1‖ ^ 2 - ‖η + 1‖ ^ 2 = -4 * η.re := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, add_im, add_zero]; ring
      nlinarith [norm_nonneg (η + 1), norm_nonneg (η - 1)]
    · have hsc := hscal w hw_ne; rw [hψ_w] at hsc
      have hsub_pos : 0 < ‖w - ζ₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne))
      have hnonneg : 0 ≤ ‖w + (a : ℂ)‖ ^ 2 - r ^ 2 := by nlinarith
      nlinarith [norm_nonneg (w + (a : ℂ))]
  rw [ContinuousLinearMap.isKSpectralSet_iff_of_isCompact hX_compact]
  refine ⟨hsp_X, fun p q hqX ↦ ?_⟩
  let N : ℕ := max p.natDegree q.natDegree
  let p1 : Polynomial ℂ := mobiusHomog (-ζ₀) (-ζ₀) (-1) 1 N p
  let q1 : Polynomial ℂ := mobiusHomog (-ζ₀) (-ζ₀) (-1) 1 N q
  have hpN : p.natDegree ≤ N := le_max_left _ _; have hqN : q.natDegree ≤ N := le_max_right _ _
  have hq1H : ∀ η ∈ H₁ ∩ H₂, q1.eval η ≠ 0 := fun η hη ↦ by
    dsimp only [q1]; rw [mobiusHomog_eval (hden_H η hη) hqN]
    exact mul_ne_zero (hqX _ (himg_H ⟨η, hη, rfl⟩)) (pow_ne_zero N (hden_H η hη))
  have hratio : ∀ η ∈ H₁ ∩ H₂, p1.eval η / q1.eval η =
      p.eval (mobiusFun (-ζ₀) (-ζ₀) (-1) 1 η) / q.eval (mobiusFun (-ζ₀) (-ζ₀) (-1) 1 η) :=
    fun η hη ↦ by dsimp only [p1, q1]; rw [mobiusHomog_eval (hden_H η hη) hpN,
      mobiusHomog_eval (hden_H η hη) hqN, mul_div_mul_right _ _ (pow_ne_zero N (hden_H η hη))]
  have hbddH : BddAbove ((fun η ↦ ‖p1.eval η / q1.eval η‖) '' (H₁ ∩ H₂)) := by
    obtain ⟨M₀, hM₀⟩ := (hX_compact.image_of_continuousOn
      (p.continuous.continuousOn.div q.continuous.continuousOn hqX).norm).bddAbove
    exact ⟨M₀, by
      rintro _ ⟨η, hη, rfl⟩; dsimp only; rw [hratio η hη]; exact hM₀ ⟨_, himg_H ⟨η, hη, rfl⟩, rfl⟩⟩
  have hsup_le : Complex.uniformNormOn (fun η ↦ p1.eval η / q1.eval η) (H₁ ∩ H₂) ≤
      Complex.uniformNormOn (fun w ↦ p.eval w / q.eval w) X :=
    Complex.uniformNormOn_le_of_forall_le (Complex.uniformNormOn_nonneg _ X) fun η hη ↦
      (hratio η hη) ▸ Complex.norm_le_uniformNormOn_of_isCompact hX_compact
        (p.continuous.continuousOn.div q.continuous.continuousOn hqX) (himg_H ⟨η, hη, rfl⟩)
  have hrat : ContinuousLinearMap.ratEval Cζ p1 q1 = ContinuousLinearMap.ratEval B p q :=
    hB_eq ▸ ratEval_mobiusHomog Cζ hspec_H.spectrum_subset hden_H
      (fun _ hw ↦ hqX _ (himg_H hw)) hpN hqN
  exact le_trans (hrat ▸ hspec_H.norm_ratEval_le hq1H hbddH)
    (mul_le_mul_of_nonneg_left hsup_le (by norm_num))

private theorem normalizedTwoDisk_strict
    [Nontrivial H] {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    {B : H →L[ℂ] H} (hB_lt : ‖B‖ < 1)
    (ha_res : -(a : ℂ) ∈ resolventSet ℂ B) (hBinv_lt : ‖resolvent B (-(a : ℂ))‖ < r⁻¹) :
    ContinuousLinearMap.IsKSpectralSet B (Complex.closedTwoDiskRegion 0 (-(a : ℂ)) 1 r⁻¹) 2 := by
  by_cases hout : 1 + r ≤ a
  · exact normalizedTwoDisk_case_outer_disjoint hr hout hB_lt.le
  · by_cases hin : a + r < 1
    · exact normalizedTwoDisk_case_inner_nested ha hr hin hB_lt.le ha_res hBinv_lt.le
    · obtain ⟨w₀, hw₀⟩ := spectrum.nonempty B
      obtain ⟨hw₀1, hw₀2⟩ := strict_spectrum_bounds hr hB_lt ha_res hBinv_lt w₀ hw₀
      have hr_lt : r < 1 + a := by
        have htri := norm_add_le w₀ (a : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] at htri; linarith
      exact normalizedTwoDisk_case_intersecting ha hr
        (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith) (by linarith) hB_lt ha_res hBinv_lt

end NormalizedTwoDisk

section MainTwoDiskTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Two-Disk Intersection $2$-Spectral Set Theorem (Strict Bounds, Section 4.1, lines 306–312)**:
for $R_1, R_2 > 0$, $\|A - \omega_1 I\| < R_1$, $\omega_2 \in \rho(A)$, and
$\|(A - \omega_2 I)^{-1}\| < R_2$, the closed two-disk intersection
$\{z \in \mathbb{C} : |z - \omega_1| \le R_1 \text{ and } |z - \omega_2| \ge R_2^{-1}\}$ is a
$2$-spectral set for $A$. -/
theorem ContinuousLinearMap.isKSpectralSet_closedTwoDiskRegion_two_of_lt
    (A : H →L[ℂ] H) {ω₁ ω₂ : ℂ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hA₁ : ‖A - ω₁ • 1‖ < R₁) (hω₂ : ω₂ ∈ resolventSet ℂ A) (hA₂ : ‖resolvent A ω₂‖ < R₂) :
    ContinuousLinearMap.IsKSpectralSet A (Complex.closedTwoDiskRegion ω₁ ω₂ R₁ R₂) 2 := by
  rcases subsingleton_or_nontrivial H with _ | _
  · rw [ContinuousLinearMap.isKSpectralSet_def]
    refine ⟨Complex.isClosed_closedTwoDiskRegion ω₁ ω₂ R₁ R₂, fun z hz ↦ False.elim <| hz
      ⟨⟨algebraMap ℂ (H →L[ℂ] H) z - A, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩,
      fun p q _ _ ↦ ?_⟩
    rw [show ContinuousLinearMap.ratEval A p q = 0 from Subsingleton.elim _ _, norm_zero]
    exact mul_nonneg (by norm_num) (Complex.uniformNormOn_nonneg _ _)
  · let a : ℝ := ‖ω₁ - ω₂‖ / R₁; let r : ℝ := (R₁ * R₂)⁻¹
    have ha_nonneg : 0 ≤ a := div_nonneg (norm_nonneg _) hR₁.le
    have hr_pos : 0 < r := inv_pos.mpr (mul_pos hR₁ hR₂)
    let u : ℂ := if ω₁ = ω₂ then ((R₁⁻¹ : ℝ) : ℂ) else
      ((R₁⁻¹ : ℝ) : ℂ) * (star (ω₁ - ω₂) / ((‖ω₁ - ω₂‖ : ℝ) : ℂ))
    have hu_norm : ‖u‖ = R₁⁻¹ := by
      by_cases hω : ω₁ = ω₂
      · simp [u, hω, abs_of_pos hR₁]
      · have hne := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hω)
        dsimp only [u]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hω h), norm_mul, norm_div,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hR₁).le,
          Real.norm_of_nonneg (norm_nonneg _), norm_star, div_self hne, mul_one]
    have hu_ne : u ≠ 0 := by rw [← norm_ne_zero_iff, hu_norm]; exact (inv_pos.mpr hR₁).ne'
    have hu_diff : u * (ω₁ - ω₂) = (a : ℂ) := by
      by_cases hω : ω₁ = ω₂
      · subst hω; simp [u, a]
      · have hnorm_ne : ((‖ω₁ - ω₂‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hω))
        dsimp only [u, a]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hω h), mul_assoc,
          div_mul_eq_mul_div, star_def, Complex.conj_mul', sq,
          mul_div_cancel_right₀ _ hnorm_ne]; push_cast; ring
    let B : H →L[ℂ] H := u • A + (-u * ω₁) • 1
    have hB_eq : B = u • (A - ω₁ • 1) := by dsimp only [B]; module
    have hB_lt : ‖B‖ < 1 := by rw [hB_eq, norm_smul, hu_norm, inv_mul_lt_iff₀ hR₁]; linarith
    have hBa_eq : B + (a : ℂ) • 1 = u • (A - ω₂ • 1) := by rw [hB_eq, ← hu_diff]; module
    have hres_arg : algebraMap ℂ (H →L[ℂ] H) (-(a : ℂ)) - B =
        u • (algebraMap ℂ (H →L[ℂ] H) ω₂ - A) := by
      simp only [Algebra.algebraMap_eq_smul_one]
      rw [show -(a : ℂ) • (1 : H →L[ℂ] H) - B = -(B + (a : ℂ) • 1) by module, hBa_eq]; module
    have ha_res : -(a : ℂ) ∈ resolventSet ℂ B := by
      rw [resolventSet, Set.mem_ofPred_eq] at hω₂ ⊢
      rw [hres_arg]; exact isUnit_smul_of_ne_zero hu_ne hω₂
    have hBinv_lt : ‖resolvent B (-(a : ℂ))‖ < r⁻¹ := by
      rw [show resolvent B (-(a : ℂ)) = u⁻¹ • resolvent A ω₂ by
        dsimp only [resolvent]; rw [hres_arg, ring_inverse_smul_of_ne_zero hu_ne],
        norm_smul, norm_inv, hu_norm, inv_inv, show r⁻¹ = R₁ * R₂ from inv_inv _]
      exact mul_lt_mul_of_pos_left hA₂ hR₁
    have himg : (fun z : ℂ ↦ u * z + (-u * ω₁)) '' Complex.closedTwoDiskRegion ω₁ ω₂ R₁ R₂ =
        Complex.closedTwoDiskRegion 0 (-(a : ℂ)) 1 r⁻¹ := by
      ext w; simp only [mem_image, Complex.mem_closedTwoDiskRegion_iff, sub_zero, inv_inv,
        sub_neg_eq_add]; refine ⟨?_, ?_⟩
      · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
        rw [show u * z + (-u * ω₁) = u * (z - ω₁) by ring,
          show u * (z - ω₁) + (a : ℂ) = u * (z - ω₂) by rw [← hu_diff]; ring,
          norm_mul, norm_mul, hu_norm]
        exact ⟨by rw [inv_mul_le_iff₀ hR₁, mul_one]; exact hz1, by
          dsimp only [r]; rw [mul_inv]; exact mul_le_mul_of_nonneg_left hz2 (inv_pos.mpr hR₁).le⟩
      · intro ⟨hw1, hw2⟩; refine ⟨ω₁ + u⁻¹ * w, ⟨?_, ?_⟩, by field_simp [hu_ne]; ring⟩
        · rw [show ω₁ + u⁻¹ * w - ω₁ = u⁻¹ * w by ring, norm_mul, norm_inv, hu_norm, inv_inv]
          exact mul_le_of_le_one_right hR₁.le hw1
        · rw [show ω₁ + u⁻¹ * w - ω₂ = u⁻¹ * (w + (a : ℂ)) by
              rw [← hu_diff]; field_simp [hu_ne]; ring, norm_mul, norm_inv, hu_norm, inv_inv]
          have h2 : R₁ * r = R₂⁻¹ := by dsimp only [r]; field_simp [hR₁.ne', hR₂.ne']
          linarith [mul_le_mul_of_nonneg_left hw2 hR₁.le]
    rw [ContinuousLinearMap.isKSpectralSet_affine_iff A hu_ne, himg]
    exact normalizedTwoDisk_strict ha_nonneg hr_pos hB_lt ha_res hBinv_lt

/-- **Two-Disk Intersection $2$-Spectral Set Theorem (Closed Bounds, Section 4.1, lines 306–312)**:
for $R_1, R_2 > 0$, $\|A - \omega_1 I\| \le R_1$, $\omega_2 \in \rho(A)$, and
$\|(A - \omega_2 I)^{-1}\| \le R_2$, the closed two-disk intersection
$\{z \in \mathbb{C} : |z - \omega_1| \le R_1 \text{ and } |z - \omega_2| \ge R_2^{-1}\}$ is a
$2$-spectral set for $A$. -/
theorem ContinuousLinearMap.isKSpectralSet_closedTwoDiskRegion_two
    (A : H →L[ℂ] H) {ω₁ ω₂ : ℂ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hA₁ : ‖A - ω₁ • 1‖ ≤ R₁) (hω₂ : ω₂ ∈ resolventSet ℂ A) (hA₂ : ‖resolvent A ω₂‖ ≤ R₂) :
    ContinuousLinearMap.IsKSpectralSet A (Complex.closedTwoDiskRegion ω₁ ω₂ R₁ R₂) 2 := by
  let X : Set ℂ := Complex.closedTwoDiskRegion ω₁ ω₂ R₁ R₂
  have hX_compact : IsCompact X := Complex.isCompact_closedTwoDiskRegion ω₁ ω₂ R₁ R₂
  let Kseq : ℕ → Set ℂ := fun n ↦
    Complex.closedTwoDiskRegion ω₁ ω₂ (R₁ + ((n : ℝ) + 1)⁻¹) (R₂ + ((n : ℝ) + 1)⁻¹)
  have hK_anti : Antitone Kseq := fun m n hmn z hz ↦ by
    rw [Complex.mem_closedTwoDiskRegion_iff] at hz ⊢
    have hm : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr hmn])
    exact ⟨by linarith [hz.1], le_trans (inv_anti₀ (by positivity) (by linarith)) hz.2⟩
  have hK_inter : (⋂ n : ℕ, Kseq n) = X := by
    ext z; simp only [mem_iInter, Kseq, X, Complex.mem_closedTwoDiskRegion_iff]
    refine ⟨fun h ↦ ⟨le_of_forall_pos_le_add fun ε hε ↦ ?_, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩,
      fun ⟨h1, h2⟩ n ↦ ⟨le_add_of_le_of_nonneg h1 (by positivity), ?_⟩⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
      linarith [(h n).1, show ((n : ℝ) + 1)⁻¹ < ε by rw [inv_lt_comm₀ (by positivity) hε]; linarith]
    · obtain ⟨n, hn⟩ := exists_nat_gt (ε * R₂ ^ 2)⁻¹
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      let e := ((n : ℝ) + 1)⁻¹
      have hlt : e < ε * R₂ ^ 2 := by
        dsimp only [e]; rw [inv_lt_comm₀ hpos (mul_pos hε (sq_pos_of_pos hR₂))]; linarith
      have hdiv : R₂⁻¹ - (R₂ + e)⁻¹ ≤ ε := by
        rw [show R₂⁻¹ - (R₂ + e)⁻¹ = e / (R₂ * (R₂ + e)) by
          field_simp [hR₂.ne', (show R₂ + e ≠ 0 by positivity)]; ring,
          div_le_iff₀ (mul_pos hR₂ (by positivity))]
        nlinarith [show R₂ ^ 2 ≤ R₂ * (R₂ + e) by nlinarith [inv_pos.mpr hpos]]
      linarith [(h n).2]
    · linarith [inv_anti₀ hR₂ (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹))]
  have hspec_all : ∀ n : ℕ, ContinuousLinearMap.IsKSpectralSet A (Kseq n) 2 := fun n ↦ by
    have he : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    exact ContinuousLinearMap.isKSpectralSet_closedTwoDiskRegion_two_of_lt A (add_pos hR₁ he)
      (add_pos hR₂ he) (lt_of_le_of_lt hA₁ (lt_add_of_pos_right R₁ he)) hω₂
      (lt_of_le_of_lt hA₂ (lt_add_of_pos_right R₂ he))
  rw [ContinuousLinearMap.isKSpectralSet_iff_of_isCompact hX_compact]
  refine ⟨hK_inter ▸ subset_iInter fun n ↦ (hspec_all n).spectrum_subset, fun p q hq ↦ ?_⟩
  let f : ℂ → ℂ := fun z ↦ p.eval z / q.eval z; let U₀ : Set ℂ := {z : ℂ | q.eval z ≠ 0}
  have hf_cont : ContinuousOn f U₀ :=
    p.continuous.continuousOn.div q.continuous.continuousOn fun _ hz ↦ hz
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let M : ℝ := Complex.uniformNormOn f X + δ / 2
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (Complex.uniformNormOn_nonneg f X) (half_pos hδ)
  let V : Set ℂ := U₀ ∩ ((fun z ↦ ‖f z‖) ⁻¹' Iio M)
  have hV_open : IsOpen V :=
    hf_cont.norm.isOpen_inter_preimage (isOpen_ne.preimage q.continuous) isOpen_Iio
  have hXV : X ⊆ V := fun x hx ↦ ⟨hq x hx, mem_Iio.mpr <| by
    have := Complex.norm_le_uniformNormOn_of_isCompact hX_compact (hf_cont.mono hq) hx
    dsimp only [M]; linarith⟩
  have hF_disj : Disjoint (Kseq 0) (⋂ n : ℕ, Kseq n ∩ Vᶜ) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← iInter_inter, hK_inter]; ext z
    simpa only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and,
      not_not] using fun _ hzX ↦ hXV hzX
  obtain ⟨s, hs⟩ := (Complex.isCompact_closedTwoDiskRegion ω₁ ω₂ _ _).elim_finite_subfamily_closed
    (fun n ↦ Kseq n ∩ Vᶜ)
    (fun n ↦ (Complex.isClosed_closedTwoDiskRegion ω₁ ω₂ _ _).inter hV_open.isClosed_compl) hF_disj
  let N : ℕ := s.sup id + 1
  have hKN_sub_V : Kseq N ⊆ V := fun z hz ↦ by
    by_contra hzV; refine Set.disjoint_left.mp hs (hK_anti (Nat.zero_le N) hz) ?_
    simp only [mem_iInter]; intro n hn
    exact ⟨hK_anti (Nat.le_succ_of_le (Finset.le_sup (f := id) hn)) hz, hzV⟩
  have hbdd_N : BddAbove ((fun z ↦ ‖f z‖) '' Kseq N) :=
    ((Complex.isCompact_closedTwoDiskRegion ω₁ ω₂ _ _).image_of_continuousOn
      ((hf_cont.mono fun z (hz : z ∈ V) ↦ hz.1).mono hKN_sub_V).norm).bddAbove
  have hnorm_N := (hspec_all N).norm_ratEval_le (fun _ hz ↦ (hKN_sub_V hz).1) hbdd_N
  have hsup_le := Complex.uniformNormOn_le_of_forall_le hM_pos.le (f := f) fun z hz ↦
    (hKN_sub_V hz).2.le
  dsimp only [M] at hsup_le; linarith

/-- **Two-Disk Intersection $2$-Spectral Set Theorem (Closure of Open Region, Section 4.1,
lines 306–312)**: when $\Omega = D_1 \cap D_2$ is nonempty and $R_1, R_2 > 0$,
$\|A - \omega_1 I\| \le R_1$, $\omega_2 \in \rho(A)$, and $\|(A - \omega_2 I)^{-1}\| \le R_2$,
$\overline{\Omega}$ is a $2$-spectral set for $A$. -/
theorem ContinuousLinearMap.isKSpectralSet_closure_twoDiskRegion_two
    (A : H →L[ℂ] H) {ω₁ ω₂ : ℂ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hne : (Complex.twoDiskRegion ω₁ ω₂ R₁ R₂).Nonempty) (hA₁ : ‖A - ω₁ • 1‖ ≤ R₁)
    (hω₂ : ω₂ ∈ resolventSet ℂ A) (hA₂ : ‖resolvent A ω₂‖ ≤ R₂) :
    ContinuousLinearMap.IsKSpectralSet A (closure (Complex.twoDiskRegion ω₁ ω₂ R₁ R₂)) 2 := by
  rw [Complex.closure_twoDiskRegion_eq hR₁ hR₂ hne]
  exact ContinuousLinearMap.isKSpectralSet_closedTwoDiskRegion_two A hR₁ hR₂ hA₁ hω₂ hA₂

/-- **Counterexample to the literal open-closure Two-Disk claim when $D_1 \cap D_2 = \emptyset$
(Section 4.1, lines 306–312)**: for $H = \mathbb{C}$, $A = I$, $\omega_1 = \omega_2 = 0$, and
$R_1 = R_2 = 1$, all standing hypotheses hold yet $D_1 \cap D_2 = \emptyset$, so neither
`twoDiskRegion 0 0 1 1` nor its closure contains $\mathrm{Sp}(A) = \{1\}$. -/
theorem ContinuousLinearMap.twoDiskRegion_counterexample_empty_intersection :
    let A : ℂ →L[ℂ] ℂ := 1
    0 < (1 : ℝ) ∧ ‖A - (0 : ℂ) • 1‖ ≤ (1 : ℝ) ∧ (0 : ℂ) ∈ resolventSet ℂ A ∧
      ‖resolvent A (0 : ℂ)‖ ≤ (1 : ℝ) ∧ Complex.twoDiskRegion 0 0 1 1 = ∅ ∧
      ¬ ContinuousLinearMap.IsKSpectralSet A (Complex.twoDiskRegion 0 0 1 1) 2 ∧
      ¬ ContinuousLinearMap.IsKSpectralSet A (closure (Complex.twoDiskRegion 0 0 1 1)) 2 := by
  dsimp only
  have hnorm1 : ‖(1 : ℂ →L[ℂ] ℂ)‖ = 1 := ContinuousLinearMap.norm_id
  have hunit : IsUnit (-(1 : ℂ →L[ℂ] ℂ)) := ⟨⟨-1, -1, by ext; simp, by ext; simp⟩, rfl⟩
  have hinv : Ring.inverse (-(1 : ℂ →L[ℂ] ℂ)) = -1 := hunit.mul_left_inj.mp
    (by rw [Ring.inverse_mul_cancel _ hunit]; ext; simp)
  have hemp : Complex.twoDiskRegion 0 0 1 1 = ∅ := by
    ext z; simp only [Complex.mem_twoDiskRegion_iff, sub_zero, inv_one, mem_empty_iff_false,
      iff_false, not_and]; intro h; linarith
  have hsp1 : (1 : ℂ) ∈ spectrum ℂ (1 : ℂ →L[ℂ] ℂ) := by
    intro hu; rw [spectrum.mem_resolventSet_iff, map_one, sub_self] at hu; obtain ⟨u, hu⟩ := hu
    have h0 : ((0 : ℂ →L[ℂ] ℂ) * (u⁻¹ : (ℂ →L[ℂ] ℂ)ˣ)) 1 = (1 : ℂ →L[ℂ] ℂ) 1 := by
      rw [← hu, u.mul_inv]
    simp only [zero_mul, zero_apply, one_apply_eq_self] at h0; exact zero_ne_one h0
  refine ⟨zero_lt_one, by simp [hnorm1], ?_, ?_, hemp, ?_, ?_⟩
  · rw [resolventSet, Set.mem_ofPred_eq, map_zero, zero_sub]; exact hunit
  · rw [resolvent, map_zero, zero_sub, hinv, norm_neg, hnorm1]
  · intro hk; have h1 := hk.spectrum_subset hsp1; rwa [hemp] at h1
  · intro hk; have h1 := hk.spectrum_subset hsp1; rwa [hemp, closure_empty] at h1

end MainTwoDiskTheorems

end Papers.arxiv_2609_22460
