module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Zhang, Jian Dang, Zaichen Zhang,
   "Code-Domain Grouped Index Modulation for Spectrally Efficient Spread-Spectrum
   Communications", arXiv:2608.24642 (v1), https://arxiv.org/abs/2608.24642. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24642.ReceiverML
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms

/-!
# Greedy Detection, ML Equivalence, and Detection Complexity for CGIM

Formalization of Section III (Greedy Detection), Appendix B (Corollary 1: exact equivalence
between greedy detection and group-wise / joint block-wise maximum-likelihood detection up to
zero-probability Gaussian ties), and Section V (real-multiplication complexity analysis) from
`CGIM.tex` (`arXiv:2608.24642v1`) under standard Lean axioms:

* Nearest-PAM slicer, greedy active code-index selection, single-branch and group-wise greedy
  detectors (`eq:gd_detection`), and canonical selector realizations.
* Completing the square for the branch ML metric (`eq:appendix_gd_branch_metric`), equivalence
  with nearest-PAM slicing, branch score `Λ(t)` (`eq:appendix_gd_score`), even symmetry, and
  strict monotonicity in `|t|` (`eq:appendix_gd_monotonicity`).
* Corollary 1: deterministic equivalence between greedy decisions and branch, group-wise, and
  joint block-wise ML minimizers (`corollary_1_gd_ml_equivalence`), and almost-sure
  uniqueness and equivalence under centered proper complex Gaussian noise
  (`corollary_1_gd_ml_almost_surely`).
* Real-multiplication (RM) counts and stage decompositions for group-wise despreading, direct
  group-wise ML search, and separable greedy detection (`sec:se_complexity`), proving strict
  complexity reduction `gdAdditionalRMs < groupMLAdditionalRMs`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder

namespace Papers.arxiv_2608_24642

/-! ### Greedy Detector Definitions and Canonical Realizations -/

/-- Nearest-PAM slicer predicate: `a ∈ 𝒜` minimizes Euclidean distance `|x - a|` over `𝒜`. -/
def IsNearestPamSlicer (𝒜 : Finset ℝ) (x a : ℝ) : Prop :=
  a ∈ 𝒜 ∧ ∀ a' ∈ 𝒜, |x - a| ≤ |x - a'|

/-- Definitional unfolding of `IsNearestPamSlicer`. -/
theorem isNearestPamSlicer_def (𝒜 : Finset ℝ) (x a : ℝ) :
    IsNearestPamSlicer 𝒜 x a ↔ a ∈ 𝒜 ∧ ∀ a' ∈ 𝒜, |x - a| ≤ |x - a'| :=
  Iff.rfl

/-- Greedy active code-index selection `p ∈ argmax_{p' ∈ Fin P} |y_{p'}|` (`eq:gd_index`). -/
def IsGDActiveIndex {P : ℕ} (y : Fin P → ℝ) (p : Fin P) : Prop :=
  ∀ p' : Fin P, |y p'| ≤ |y p|

/-- Definitional unfolding of `IsGDActiveIndex`. -/
theorem isGDActiveIndex_def {P : ℕ} (y : Fin P → ℝ) (p : Fin P) :
    IsGDActiveIndex y p ↔ ∀ p' : Fin P, |y p'| ≤ |y p| :=
  Iff.rfl

/-- Single-branch greedy detector decision `(p, a)` selecting `p` maximizing `|y_p|` and
quantizing `√G · y_p / H` to the nearest PAM level `a ∈ 𝒜` (`eq:gd_detection`). -/
def IsGDBranchDecision (H : ℝ) (G : ℕ) (𝒜 : Finset ℝ) {P : ℕ}
    (y : Fin P → ℝ) (p : Fin P) (a : ℝ) : Prop :=
  IsGDActiveIndex y p ∧ IsNearestPamSlicer 𝒜 (Real.sqrt G * y p / H) a

/-- Definitional unfolding of `IsGDBranchDecision`. -/
theorem isGDBranchDecision_def (H : ℝ) (G : ℕ) (𝒜 : Finset ℝ) {P : ℕ}
    (y : Fin P → ℝ) (p : Fin P) (a : ℝ) :
    IsGDBranchDecision H G 𝒜 y p a ↔
      IsGDActiveIndex y p ∧ IsNearestPamSlicer 𝒜 (Real.sqrt G * y p / H) a :=
  Iff.rfl

/-- Group-wise greedy detector decision `u = ⟨p_I, p_Q, a_I, a_Q⟩` applying single-branch GD
independently to `Re(z_p)` and `Im(z_p)` (`eq:gd_detection`). -/
def IsGDGroupDecision (H : ℝ) (G : ℕ) (𝒜 : Finset ℝ) {P : ℕ}
    (z : Fin P → ℂ) (u : CgimGroupState P) : Prop :=
  IsGDBranchDecision H G 𝒜 (fun p ↦ (z p).re) u.pI u.aI ∧
    IsGDBranchDecision H G 𝒜 (fun p ↦ (z p).im) u.pQ u.aQ

/-- Definitional unfolding of `IsGDGroupDecision`. -/
theorem isGDGroupDecision_def (H : ℝ) (G : ℕ) (𝒜 : Finset ℝ) {P : ℕ}
    (z : Fin P → ℂ) (u : CgimGroupState P) :
    IsGDGroupDecision H G 𝒜 z u ↔
      IsGDBranchDecision H G 𝒜 (fun p ↦ (z p).re) u.pI u.aI ∧
        IsGDBranchDecision H G 𝒜 (fun p ↦ (z p).im) u.pQ u.aQ := by rfl

/-- Canonical active code-index selector choosing an index maximizing `|y p|`. -/
def gdActiveIndex {P : ℕ} [NeZero P] (y : Fin P → ℝ) : Fin P :=
  Classical.choose
    (Finset.exists_max_image (Finset.univ : Finset (Fin P)) (fun p ↦ |y p|)
      Finset.univ_nonempty)

/-- Definitional formula for `gdActiveIndex`. -/
theorem gdActiveIndex_def {P : ℕ} [NeZero P] (y : Fin P → ℝ) :
    gdActiveIndex y =
      Classical.choose
        (Finset.exists_max_image (Finset.univ : Finset (Fin P)) (fun p ↦ |y p|)
          Finset.univ_nonempty) := by
  rfl

/-- `gdActiveIndex y` satisfies `IsGDActiveIndex y`. -/
theorem isGDActiveIndex_gdActiveIndex {P : ℕ} [NeZero P] (y : Fin P → ℝ) :
    IsGDActiveIndex y (gdActiveIndex y) := by
  have hspec :=
    (Classical.choose_spec
      (Finset.exists_max_image (Finset.univ : Finset (Fin P)) (fun p ↦ |y p|)
        Finset.univ_nonempty)).2
  intro p'
  exact hspec p' (Finset.mem_univ p')

/-- Canonical nearest-PAM slicer choosing a minimizer of `|x - a|` over nonempty `𝒜`. -/
def nearestPamSlice (𝒜 : Finset ℝ) (h𝒜 : 𝒜.Nonempty) (x : ℝ) : ℝ :=
  Classical.choose (Finset.exists_min_image 𝒜 (fun a ↦ |x - a|) h𝒜)

/-- Definitional formula for `nearestPamSlice`. -/
theorem nearestPamSlice_def (𝒜 : Finset ℝ) (h𝒜 : 𝒜.Nonempty) (x : ℝ) :
    nearestPamSlice 𝒜 h𝒜 x =
      Classical.choose (Finset.exists_min_image 𝒜 (fun a ↦ |x - a|) h𝒜) := by
  rfl

/-- `nearestPamSlice 𝒜 h𝒜 x` satisfies `IsNearestPamSlicer 𝒜 x`. -/
theorem isNearestPamSlicer_nearestPamSlice (𝒜 : Finset ℝ) (h𝒜 : 𝒜.Nonempty) (x : ℝ) :
    IsNearestPamSlicer 𝒜 x (nearestPamSlice 𝒜 h𝒜 x) := by
  have hspec := Classical.choose_spec (Finset.exists_min_image 𝒜 (fun a ↦ |x - a|) h𝒜)
  exact ⟨hspec.1, fun a' ha' ↦ hspec.2 a' ha'⟩

/-- Canonical single-branch greedy detector returning `(p̂, â)`. -/
def gdBranchDecision (H : ℝ) (G : ℕ) (𝒜 : Finset ℝ) (h𝒜 : 𝒜.Nonempty) {P : ℕ} [NeZero P]
    (y : Fin P → ℝ) : Fin P × ℝ :=
  let p := gdActiveIndex y
  (p, nearestPamSlice 𝒜 h𝒜 (Real.sqrt G * y p / H))

/-- Definitional formula for `gdBranchDecision`. -/
theorem gdBranchDecision_def (H : ℝ) (G : ℕ) (𝒜 : Finset ℝ) (h𝒜 : 𝒜.Nonempty) {P : ℕ} [NeZero P]
    (y : Fin P → ℝ) :
    gdBranchDecision H G 𝒜 h𝒜 y =
      let p := gdActiveIndex y
      (p, nearestPamSlice 𝒜 h𝒜 (Real.sqrt G * y p / H)) := by
  rfl

/-- `gdBranchDecision` satisfies `IsGDBranchDecision`. -/
theorem isGDBranchDecision_gdBranchDecision (H : ℝ) (G : ℕ) (𝒜 : Finset ℝ) (h𝒜 : 𝒜.Nonempty)
    {P : ℕ} [NeZero P] (y : Fin P → ℝ) :
    IsGDBranchDecision H G 𝒜 y
      (gdBranchDecision H G 𝒜 h𝒜 y).1 (gdBranchDecision H G 𝒜 h𝒜 y).2 :=
  ⟨isGDActiveIndex_gdActiveIndex y,
    isNearestPamSlicer_nearestPamSlice 𝒜 h𝒜 (Real.sqrt G * y (gdActiveIndex y) / H)⟩

/-- Canonical group-wise greedy detector returning `⟨p̂_I, p̂_Q, â_I, â_Q⟩`. -/
def gdGroupDecision (H : ℝ) (G : ℕ) (𝒜 : Finset ℝ) (h𝒜 : 𝒜.Nonempty) {P : ℕ} [NeZero P]
    (z : Fin P → ℂ) : CgimGroupState P :=
  let dI := gdBranchDecision H G 𝒜 h𝒜 (fun p ↦ (z p).re)
  let dQ := gdBranchDecision H G 𝒜 h𝒜 (fun p ↦ (z p).im)
  ⟨dI.1, dQ.1, dI.2, dQ.2⟩

/-- Definitional formula for `gdGroupDecision`. -/
theorem gdGroupDecision_def (H : ℝ) (G : ℕ) (𝒜 : Finset ℝ) (h𝒜 : 𝒜.Nonempty) {P : ℕ} [NeZero P]
    (z : Fin P → ℂ) :
    gdGroupDecision H G 𝒜 h𝒜 z =
      let dI := gdBranchDecision H G 𝒜 h𝒜 (fun p ↦ (z p).re)
      let dQ := gdBranchDecision H G 𝒜 h𝒜 (fun p ↦ (z p).im)
      ⟨dI.1, dQ.1, dI.2, dQ.2⟩ := by
  rfl

/-- `gdGroupDecision` satisfies `IsGDGroupDecision`. -/
theorem isGDGroupDecision_gdGroupDecision (H : ℝ) (G : ℕ) (𝒜 : Finset ℝ) (h𝒜 : 𝒜.Nonempty)
    {P : ℕ} [NeZero P] (z : Fin P → ℂ) :
    IsGDGroupDecision H G 𝒜 z (gdGroupDecision H G 𝒜 h𝒜 z) :=
  ⟨isGDBranchDecision_gdBranchDecision H G 𝒜 h𝒜 (fun p ↦ (z p).re),
    isGDBranchDecision_gdBranchDecision H G 𝒜 h𝒜 (fun p ↦ (z p).im)⟩

/-! ### Appendix B: Completing the Square and Branch Score Monotonicity -/

/-- **Completing the square (`eq:appendix_gd_branch_metric`)**: for `0 < H` and `0 < G`,
`branchMLMetric H G y p a = (H / G) (a - (√G / H) y_p)^2 - y_p^2 / H`. -/
theorem branchMLMetric_eq_completing_square {P : ℕ} {H : ℝ} {G : ℕ}
    (hH : 0 < H) (hG : 0 < G) (y : Fin P → ℝ) (p : Fin P) (a : ℝ) :
    branchMLMetric H G y p a =
      (H / G) * (a - (Real.sqrt G / H) * y p) ^ 2 - (y p) ^ 2 / H := by
  have hGpos : (0 : ℝ) < G := Nat.cast_pos.mpr hG
  let s : ℝ := Real.sqrt G
  have hsqrt : s ^ 2 = (G : ℝ) := Real.sq_sqrt hGpos.le
  have hHne : H ≠ 0 := hH.ne'
  have hGne : (G : ℝ) ≠ 0 := hGpos.ne'
  have hsqne : s ≠ 0 := (Real.sqrt_pos.mpr hGpos).ne'
  calc
    branchMLMetric H G y p a
      = -(2 / s) * a * y p + (H / (G : ℝ)) * a ^ 2 := branchMLMetric_apply H G y p a
    _ = (H / (G : ℝ)) * (a ^ 2 - 2 * a * (s / H) * y p +
          (s ^ 2 / H ^ 2) * y p ^ 2) - y p ^ 2 / H := by
        field_simp [hHne, hGne, hsqne]
        rw [show (G : ℝ) = s ^ 2 from hsqrt.symm]
        ring
    _ = (H / (G : ℝ)) * (a - (Real.sqrt G / H) * y p) ^ 2 - (y p) ^ 2 / H := by
        dsimp [s]; ring

/-- For fixed code index `p` (`0 < H`, `0 < G`), nearest-PAM slicing of `√G · y_p / H` is
equivalent to minimizing `branchMLMetric H G y p a` over `a ∈ 𝒜`. -/
theorem isNearestPamSlicer_iff_isMinOn_branchMLMetric {P : ℕ} {H : ℝ} {G : ℕ}
    (hH : 0 < H) (hG : 0 < G) (𝒜 : Finset ℝ) (y : Fin P → ℝ) (p : Fin P) (a : ℝ) :
    IsNearestPamSlicer 𝒜 (Real.sqrt G * y p / H) a ↔
      a ∈ 𝒜 ∧ ∀ a' ∈ 𝒜, branchMLMetric H G y p a ≤ branchMLMetric H G y p a' := by
  have hGpos : (0 : ℝ) < G := Nat.cast_pos.mpr hG
  have hHGpos : 0 < H / (G : ℝ) := div_pos hH hGpos
  rw [isNearestPamSlicer_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun a' _ ↦ ?_
  rw [branchMLMetric_eq_completing_square hH hG, branchMLMetric_eq_completing_square hH hG,
    sub_le_sub_iff_right, mul_le_mul_iff_right₀ hHGpos, sq_le_sq,
    abs_sub_comm a, abs_sub_comm a', div_mul_eq_mul_div]

/-- Branch score `Λ(t) = max_{a ∈ 𝒜} { 2 a t / √G - (H / G) a^2 }` (`eq:appendix_gd_score`). -/
def branchScore (H : ℝ) (G : ℕ) (𝒜 : Finset ℝ) (h𝒜 : 𝒜.Nonempty) (t : ℝ) : ℝ :=
  𝒜.sup' h𝒜 (fun a ↦ 2 * a * t / Real.sqrt G - (H / G) * a ^ 2)

/-- Definitional formula for `branchScore`. -/
theorem branchScore_def (H : ℝ) (G : ℕ) (𝒜 : Finset ℝ) (h𝒜 : 𝒜.Nonempty) :
    branchScore H G 𝒜 h𝒜 = fun t ↦
      𝒜.sup' h𝒜 (fun a ↦ 2 * a * t / Real.sqrt G - (H / G) * a ^ 2) := by
  rfl

/-- Evaluation lemma for `branchScore`. -/
@[simp]
theorem branchScore_apply (H : ℝ) (G : ℕ) (𝒜 : Finset ℝ) (h𝒜 : 𝒜.Nonempty) (t : ℝ) :
    branchScore H G 𝒜 h𝒜 t =
      𝒜.sup' h𝒜 (fun a ↦ 2 * a * t / Real.sqrt G - (H / G) * a ^ 2) := by
  rfl

/-- Negated branch ML metric is bounded above by `branchScore` at `y p`. -/
theorem neg_branchMLMetric_le_branchScore {P : ℕ} (H : ℝ) (G : ℕ) {𝒜 : Finset ℝ}
    (h𝒜 : 𝒜.Nonempty) (y : Fin P → ℝ) (p : Fin P) {a : ℝ} (ha : a ∈ 𝒜) :
    -branchMLMetric H G y p a ≤ branchScore H G 𝒜 h𝒜 (y p) := by
  have heq :
      -branchMLMetric H G y p a = 2 * a * y p / Real.sqrt G - (H / G) * a ^ 2 := by
    rw [branchMLMetric_apply]; ring
  rw [heq, branchScore_apply]
  exact Finset.le_sup' (fun b ↦ 2 * b * y p / Real.sqrt G - (H / G) * b ^ 2) ha

/-- `branchScore` at `y p` is attained as `-branchMLMetric H G y p a` for some `a ∈ 𝒜`. -/
theorem exists_mem_branchScore_eq_neg_branchMLMetric {P : ℕ} (H : ℝ) (G : ℕ) {𝒜 : Finset ℝ}
    (h𝒜 : 𝒜.Nonempty) (y : Fin P → ℝ) (p : Fin P) :
    ∃ a ∈ 𝒜, branchScore H G 𝒜 h𝒜 (y p) = -branchMLMetric H G y p a := by
  obtain ⟨a, ha, hmax⟩ :=
    Finset.exists_mem_eq_sup' h𝒜 (fun b ↦ 2 * b * y p / Real.sqrt G - (H / G) * b ^ 2)
  refine ⟨a, ha, ?_⟩
  rw [branchScore_apply, hmax, branchMLMetric_apply]
  ring

/-- For `a ∈ 𝒜`, minimizing `branchMLMetric H G y p` over `𝒜` is equivalent to attaining
`branchScore H G 𝒜 h𝒜 (y p) = -branchMLMetric H G y p a`. -/
theorem branchScore_eq_neg_branchMLMetric_iff {P : ℕ} (H : ℝ) (G : ℕ) {𝒜 : Finset ℝ}
    (h𝒜 : 𝒜.Nonempty) (y : Fin P → ℝ) (p : Fin P) {a : ℝ} (ha : a ∈ 𝒜) :
    (∀ a' ∈ 𝒜, branchMLMetric H G y p a ≤ branchMLMetric H G y p a') ↔
      branchScore H G 𝒜 h𝒜 (y p) = -branchMLMetric H G y p a := by
  constructor
  · intro hmin
    apply le_antisymm
    · rw [branchScore_apply]
      refine Finset.sup'_le h𝒜 _ fun a' ha' ↦ ?_
      have heq :
          2 * a' * y p / Real.sqrt G - (H / G) * a' ^ 2 = -branchMLMetric H G y p a' := by
        rw [branchMLMetric_apply]; ring
      rw [heq]
      exact neg_le_neg (hmin a' ha')
    · exact neg_branchMLMetric_le_branchScore H G h𝒜 y p ha
  · intro hscore a' ha'
    have hle := neg_branchMLMetric_le_branchScore H G h𝒜 y p ha'
    rw [hscore] at hle
    exact neg_le_neg_iff.mp hle

private theorem branchScore_neg_le (H : ℝ) (G : ℕ) {𝒜 : Finset ℝ}
    (hA : IsSymmetricZeroFreeAlphabet 𝒜) (t : ℝ) :
    branchScore H G 𝒜 hA.nonempty (-t) ≤ branchScore H G 𝒜 hA.nonempty t := by
  rw [branchScore_apply]
  refine Finset.sup'_le hA.nonempty _ fun a ha ↦ ?_
  have hneg : -a ∈ 𝒜 := hA.neg_mem ha
  have heq :
      2 * a * (-t) / Real.sqrt G - (H / G) * a ^ 2 =
        2 * (-a) * t / Real.sqrt G - (H / G) * (-a) ^ 2 := by
    ring
  rw [heq, branchScore_apply]
  exact Finset.le_sup' (fun b ↦ 2 * b * t / Real.sqrt G - (H / G) * b ^ 2) hneg

/-- Even symmetry `Λ(-t) = Λ(t)` for any sign-symmetric PAM alphabet (`Appendix B`). -/
theorem branchScore_neg (H : ℝ) (G : ℕ) {𝒜 : Finset ℝ}
    (hA : IsSymmetricZeroFreeAlphabet 𝒜) (t : ℝ) :
    branchScore H G 𝒜 hA.nonempty (-t) = branchScore H G 𝒜 hA.nonempty t := by
  apply le_antisymm (branchScore_neg_le H G hA t)
  simpa using branchScore_neg_le H G hA (-t)

/-- `Λ(|t|) = Λ(t)` for any sign-symmetric PAM alphabet. -/
theorem branchScore_abs (H : ℝ) (G : ℕ) {𝒜 : Finset ℝ}
    (hA : IsSymmetricZeroFreeAlphabet 𝒜) (t : ℝ) :
    branchScore H G 𝒜 hA.nonempty |t| = branchScore H G 𝒜 hA.nonempty t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, branchScore_neg H G hA t]

/-- **Strict monotonicity on `[0, ∞)` (`eq:appendix_gd_strict_increase`)**: for `0 < G` and a
symmetric zero-free PAM alphabet `𝒜`, `Λ(t)` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_branchScore (H : ℝ) {G : ℕ} (hG : 0 < G) {𝒜 : Finset ℝ}
    (hA : IsSymmetricZeroFreeAlphabet 𝒜) :
    StrictMonoOn (branchScore H G 𝒜 hA.nonempty) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ _ hlt
  change (0 : ℝ) ≤ t₁ at ht₁
  have hsqrt : 0 < Real.sqrt G := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hG)
  obtain ⟨a₀, ha₀, hmax⟩ :=
    Finset.exists_mem_eq_sup' hA.nonempty
      (fun a ↦ 2 * a * t₁ / Real.sqrt G - (H / G) * a ^ 2)
  have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ hA.zero_notMem (h0 ▸ ha₀)
  let a₁ : ℝ := if 0 < a₀ then a₀ else -a₀
  have ha₁ : a₁ ∈ 𝒜 := by
    dsimp [a₁]
    split_ifs
    · exact ha₀
    · exact hA.neg_mem ha₀
  have ha₁_pos : 0 < a₁ := by
    dsimp [a₁]
    split_ifs with hpos
    · exact hpos
    · exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) ha₀_ne)
  have ha₀_le_a₁ : a₀ ≤ a₁ := by
    dsimp [a₁]
    split_ifs with hpos
    · exact le_rfl
    · linarith
  have ha₁_sq : a₁ ^ 2 = a₀ ^ 2 := by
    dsimp [a₁]
    split_ifs <;> ring
  have hstep1 :
      branchScore H G 𝒜 hA.nonempty t₁ ≤
        2 * a₁ * t₁ / Real.sqrt G - (H / G) * a₁ ^ 2 := by
    rw [branchScore_apply, hmax, ha₁_sq]
    have hmul : 2 * a₀ * t₁ ≤ 2 * a₁ * t₁ := by nlinarith
    have hdiv : 2 * a₀ * t₁ / Real.sqrt G ≤ 2 * a₁ * t₁ / Real.sqrt G :=
      div_le_div_of_nonneg_right hmul hsqrt.le
    linarith
  have hstep2 :
      2 * a₁ * t₁ / Real.sqrt G - (H / G) * a₁ ^ 2 <
        2 * a₁ * t₂ / Real.sqrt G - (H / G) * a₁ ^ 2 := by
    have hmul : 2 * a₁ * t₁ < 2 * a₁ * t₂ := by nlinarith
    have hdiv : 2 * a₁ * t₁ / Real.sqrt G < 2 * a₁ * t₂ / Real.sqrt G :=
      div_lt_div_of_pos_right hmul hsqrt
    linarith
  have hstep3 :
      2 * a₁ * t₂ / Real.sqrt G - (H / G) * a₁ ^ 2 ≤
        branchScore H G 𝒜 hA.nonempty t₂ := by
    rw [branchScore_apply]
    exact Finset.le_sup' (fun b ↦ 2 * b * t₂ / Real.sqrt G - (H / G) * b ^ 2) ha₁
  exact lt_of_le_of_lt hstep1 (lt_of_lt_of_le hstep2 hstep3)

/-- `Λ(t₁) < Λ(t₂) ↔ |t₁| < |t₂|` for `0 < G` and a symmetric zero-free alphabet `𝒜`. -/
theorem branchScore_lt_iff_abs_lt (H : ℝ) {G : ℕ} (hG : 0 < G) {𝒜 : Finset ℝ}
    (hA : IsSymmetricZeroFreeAlphabet 𝒜) (t₁ t₂ : ℝ) :
    branchScore H G 𝒜 hA.nonempty t₁ < branchScore H G 𝒜 hA.nonempty t₂ ↔ |t₁| < |t₂| := by
  rw [← branchScore_abs H G hA t₁, ← branchScore_abs H G hA t₂]
  exact (strictMonoOn_branchScore H hG hA).lt_iff_lt (abs_nonneg t₁) (abs_nonneg t₂)

/-- `Λ(t₁) ≤ Λ(t₂) ↔ |t₁| ≤ |t₂|` for `0 < G` and a symmetric zero-free alphabet `𝒜`. -/
theorem branchScore_le_iff_abs_le (H : ℝ) {G : ℕ} (hG : 0 < G) {𝒜 : Finset ℝ}
    (hA : IsSymmetricZeroFreeAlphabet 𝒜) (t₁ t₂ : ℝ) :
    branchScore H G 𝒜 hA.nonempty t₁ ≤ branchScore H G 𝒜 hA.nonempty t₂ ↔ |t₁| ≤ |t₂| := by
  rw [← branchScore_abs H G hA t₁, ← branchScore_abs H G hA t₂]
  exact (strictMonoOn_branchScore H hG hA).le_iff_le (abs_nonneg t₁) (abs_nonneg t₂)

/-! ### Corollary 1: Deterministic and Almost-Sure GD–ML Equivalence -/

/-- Single-branch ML minimizer `(p, a) ∈ Fin P × 𝒜` minimizing `branchMLMetric H G y p a`. -/
def IsBranchMLMinimizer (H : ℝ) (G : ℕ) (𝒜 : Finset ℝ) {P : ℕ}
    (y : Fin P → ℝ) (p : Fin P) (a : ℝ) : Prop :=
  a ∈ 𝒜 ∧ ∀ (p' : Fin P) (a' : ℝ), a' ∈ 𝒜 → branchMLMetric H G y p a ≤ branchMLMetric H G y p' a'

/-- Definitional unfolding of `IsBranchMLMinimizer`. -/
theorem isBranchMLMinimizer_def (H : ℝ) (G : ℕ) (𝒜 : Finset ℝ) {P : ℕ}
    (y : Fin P → ℝ) (p : Fin P) (a : ℝ) :
    IsBranchMLMinimizer H G 𝒜 y p a ↔
      a ∈ 𝒜 ∧
        ∀ (p' : Fin P) (a' : ℝ), a' ∈ 𝒜 → branchMLMetric H G y p a ≤ branchMLMetric H G y p' a' :=
  Iff.rfl

/-- Unique single-branch ML minimizer `(p, a) ∈ Fin P × 𝒜`. -/
def IsUniqueBranchMLMinimizer (H : ℝ) (G : ℕ) (𝒜 : Finset ℝ) {P : ℕ}
    (y : Fin P → ℝ) (p : Fin P) (a : ℝ) : Prop :=
  a ∈ 𝒜 ∧
    ∀ (p' : Fin P) (a' : ℝ), a' ∈ 𝒜 → (p', a') ≠ (p, a) →
      branchMLMetric H G y p a < branchMLMetric H G y p' a'

/-- Definitional unfolding of `IsUniqueBranchMLMinimizer`. -/
theorem isUniqueBranchMLMinimizer_def (H : ℝ) (G : ℕ) (𝒜 : Finset ℝ) {P : ℕ}
    (y : Fin P → ℝ) (p : Fin P) (a : ℝ) :
    IsUniqueBranchMLMinimizer H G 𝒜 y p a ↔
      a ∈ 𝒜 ∧
        ∀ (p' : Fin P) (a' : ℝ), a' ∈ 𝒜 → (p', a') ≠ (p, a) →
          branchMLMetric H G y p a < branchMLMetric H G y p' a' :=
  Iff.rfl

/-- Absence of active-index ties (`|y_{p'}| = |y_p|` for `p' ≠ p`) and nearest-PAM slicer ties
(`|√G · y_p / H - a'| = |√G · y_p / H - a|` for `a' ≠ a` in `𝒜`). -/
def NoBranchTies (𝒜 : Finset ℝ) (H : ℝ) (G : ℕ) {P : ℕ} (y : Fin P → ℝ) : Prop :=
  (∀ p p' : Fin P, p ≠ p' → |y p| ≠ |y p'|) ∧
    (∀ (p : Fin P) (a a' : ℝ), a ∈ 𝒜 → a' ∈ 𝒜 → a ≠ a' →
      |Real.sqrt G * y p / H - a| ≠ |Real.sqrt G * y p / H - a'|)

/-- Definitional unfolding of `NoBranchTies`. -/
theorem noBranchTies_def (𝒜 : Finset ℝ) (H : ℝ) (G : ℕ) {P : ℕ} (y : Fin P → ℝ) :
    NoBranchTies 𝒜 H G y ↔
      (∀ p p' : Fin P, p ≠ p' → |y p| ≠ |y p'|) ∧
        (∀ (p : Fin P) (a a' : ℝ), a ∈ 𝒜 → a' ∈ 𝒜 → a ≠ a' →
          |Real.sqrt G * y p / H - a| ≠ |Real.sqrt G * y p / H - a'|) :=
  Iff.rfl

/-- Absence of I-branch or Q-branch GD ties in a group. -/
def NoGroupTies (𝒜 : Finset ℝ) (H : ℝ) (G : ℕ) {P : ℕ} (z : Fin P → ℂ) : Prop :=
  NoBranchTies 𝒜 H G (fun p ↦ (z p).re) ∧ NoBranchTies 𝒜 H G (fun p ↦ (z p).im)

/-- Definitional unfolding of `NoGroupTies`. -/
theorem noGroupTies_def (𝒜 : Finset ℝ) (H : ℝ) (G : ℕ) {P : ℕ} (z : Fin P → ℂ) :
    NoGroupTies 𝒜 H G z ↔
      NoBranchTies 𝒜 H G (fun p ↦ (z p).re) ∧ NoBranchTies 𝒜 H G (fun p ↦ (z p).im) :=
  Iff.rfl

/-- Set of valid CGIM group states `⟨p_I, p_Q, a_I, a_Q⟩` with PAM amplitudes `a_I, a_Q ∈ 𝒜`. -/
def cgimGroupCandidateSet (P : ℕ) (𝒜 : Finset ℝ) : Set (CgimGroupState P) :=
  {u : CgimGroupState P | u.aI ∈ 𝒜 ∧ u.aQ ∈ 𝒜}

/-- Definitional formula for `cgimGroupCandidateSet`. -/
theorem cgimGroupCandidateSet_def (P : ℕ) (𝒜 : Finset ℝ) :
    cgimGroupCandidateSet P 𝒜 = {u : CgimGroupState P | u.aI ∈ 𝒜 ∧ u.aQ ∈ 𝒜} := by
  rfl

/-- Membership characterization for `cgimGroupCandidateSet`. -/
@[simp]
theorem mem_cgimGroupCandidateSet_iff {P : ℕ} {𝒜 : Finset ℝ} (u : CgimGroupState P) :
    u ∈ cgimGroupCandidateSet P 𝒜 ↔ u.aI ∈ 𝒜 ∧ u.aQ ∈ 𝒜 := by rfl

/-- Single-branch GD decisions coincide with single-branch ML minimizers for `0 < H`, `0 < G`,
and any symmetric zero-free PAM alphabet `𝒜`. -/
theorem isGDBranchDecision_iff_isBranchMLMinimizer {P : ℕ} {H : ℝ} {G : ℕ}
    (hH : 0 < H) (hG : 0 < G) {𝒜 : Finset ℝ} (hA : IsSymmetricZeroFreeAlphabet 𝒜)
    (y : Fin P → ℝ) (p : Fin P) (a : ℝ) :
    IsGDBranchDecision H G 𝒜 y p a ↔ IsBranchMLMinimizer H G 𝒜 y p a := by
  rw [isGDBranchDecision_def, isBranchMLMinimizer_def,
    isNearestPamSlicer_iff_isMinOn_branchMLMetric hH hG]
  constructor
  · rintro ⟨hidx, ha, hslicer⟩
    refine ⟨ha, fun p' a' ha' ↦ ?_⟩
    have hscore_p := (branchScore_eq_neg_branchMLMetric_iff H G hA.nonempty y p ha).mp hslicer
    have hscore_le := (branchScore_le_iff_abs_le H hG hA (y p') (y p)).mpr (hidx p')
    have hneg_le := neg_branchMLMetric_le_branchScore H G hA.nonempty y p' ha'
    linarith
  · rintro ⟨ha, hmin⟩
    have hslicer : ∀ a' ∈ 𝒜, branchMLMetric H G y p a ≤ branchMLMetric H G y p a' :=
      fun a' ha' ↦ hmin p a' ha'
    refine ⟨fun p' ↦ ?_, ha, hslicer⟩
    have hscore_p := (branchScore_eq_neg_branchMLMetric_iff H G hA.nonempty y p ha).mp hslicer
    obtain ⟨a', ha', hscore_p'⟩ :=
      exists_mem_branchScore_eq_neg_branchMLMetric H G hA.nonempty y p'
    have hle : branchScore H G 𝒜 hA.nonempty (y p') ≤ branchScore H G 𝒜 hA.nonempty (y p) := by
      have hpa := hmin p' a' ha'
      linarith
    exact (branchScore_le_iff_abs_le H hG hA (y p') (y p)).mp hle

/-- Away from branch ties (`NoBranchTies`), single-branch GD decisions coincide with unique
single-branch ML minimizers. -/
theorem isGDBranchDecision_iff_isUniqueBranchMLMinimizer {P : ℕ} {H : ℝ} {G : ℕ}
    (hH : 0 < H) (hG : 0 < G) {𝒜 : Finset ℝ} (hA : IsSymmetricZeroFreeAlphabet 𝒜)
    {y : Fin P → ℝ} (hties : NoBranchTies 𝒜 H G y) (p : Fin P) (a : ℝ) :
    IsGDBranchDecision H G 𝒜 y p a ↔ IsUniqueBranchMLMinimizer H G 𝒜 y p a := by
  rw [isUniqueBranchMLMinimizer_def]
  constructor
  · intro hgd
    have hml := (isGDBranchDecision_iff_isBranchMLMinimizer hH hG hA y p a).mp hgd
    obtain ⟨hidx, hslicer⟩ := (isGDBranchDecision_def H G 𝒜 y p a).mp hgd
    refine ⟨hml.1, fun p' a' ha' hne ↦ ?_⟩
    by_cases hpp' : p' = p
    · subst hpp'
      have haa' : a ≠ a' := fun h ↦ hne (Prod.ext rfl h.symm)
      have hdist_le :=
        ((isNearestPamSlicer_def 𝒜 (Real.sqrt G * y p' / H) a).mp hslicer).2 a' ha'
      have hdist_ne := hties.2 p' a a' hml.1 ha' haa'
      have hdist_lt : |Real.sqrt G * y p' / H - a| < |Real.sqrt G * y p' / H - a'| :=
        lt_of_le_of_ne hdist_le hdist_ne
      have hGpos : (0 : ℝ) < G := Nat.cast_pos.mpr hG
      have hHGpos : 0 < H / (G : ℝ) := div_pos hH hGpos
      rw [branchMLMetric_eq_completing_square hH hG, branchMLMetric_eq_completing_square hH hG,
        sub_lt_sub_iff_right, mul_lt_mul_iff_right₀ hHGpos, sq_lt_sq,
        abs_sub_comm a, abs_sub_comm a', div_mul_eq_mul_div]
      exact hdist_lt
    · have habs_le := hidx p'
      have habs_ne := hties.1 p' p hpp'
      have habs_lt : |y p'| < |y p| := lt_of_le_of_ne habs_le habs_ne
      have hscore_lt := (branchScore_lt_iff_abs_lt H hG hA (y p') (y p)).mpr habs_lt
      have hslicer_min :=
        ((isNearestPamSlicer_iff_isMinOn_branchMLMetric hH hG 𝒜 y p a).mp hslicer).2
      have hscore_p :=
        (branchScore_eq_neg_branchMLMetric_iff H G hA.nonempty y p hml.1).mp hslicer_min
      have hneg_le := neg_branchMLMetric_le_branchScore H G hA.nonempty y p' ha'
      linarith
  · rintro ⟨ha, huniq⟩
    rw [isGDBranchDecision_iff_isBranchMLMinimizer hH hG hA y p a]
    refine ⟨ha, fun p' a' ha' ↦ ?_⟩
    by_cases heq : (p', a') = (p, a)
    · have hp : p' = p := (Prod.mk.inj heq).1
      have ha_eq : a' = a := (Prod.mk.inj heq).2
      subst hp ha_eq
      exact le_rfl
    · exact le_of_lt (huniq p' a' ha' heq)

/-- Group-wise GD decisions coincide with minimizers of `expandedGroupMetric` over
`cgimGroupCandidateSet P 𝒜`. -/
theorem isGDGroupDecision_iff_isMinOn_expandedGroupMetric {P : ℕ} {H : ℝ} {G : ℕ}
    (hH : 0 < H) (hG : 0 < G) {𝒜 : Finset ℝ} (hA : IsSymmetricZeroFreeAlphabet 𝒜)
    (z : Fin P → ℂ) (u : CgimGroupState P) :
    IsGDGroupDecision H G 𝒜 z u ↔
      u ∈ cgimGroupCandidateSet P 𝒜 ∧
        ∀ u' ∈ cgimGroupCandidateSet P 𝒜,
          expandedGroupMetric H G z u ≤ expandedGroupMetric H G z u' := by
  rw [isGDGroupDecision_def,
    isGDBranchDecision_iff_isBranchMLMinimizer hH hG hA,
    isGDBranchDecision_iff_isBranchMLMinimizer hH hG hA]
  constructor
  · rintro ⟨⟨haI, hminI⟩, ⟨haQ, hminQ⟩⟩
    refine ⟨⟨haI, haQ⟩, fun u' ⟨haI', haQ'⟩ ↦ ?_⟩
    simp only [expandedGroupMetric_apply]
    exact add_le_add (hminI u'.pI u'.aI haI') (hminQ u'.pQ u'.aQ haQ')
  · rintro ⟨⟨haI, haQ⟩, hmin⟩
    refine ⟨⟨haI, fun p' a' ha' ↦ ?_⟩, ⟨haQ, fun p' a' ha' ↦ ?_⟩⟩
    · have hle := hmin ⟨p', u.pQ, a', u.aQ⟩ ⟨ha', haQ⟩
      simp only [expandedGroupMetric_apply] at hle
      linarith
    · have hle := hmin ⟨u.pI, p', u.aI, a'⟩ ⟨haI, ha'⟩
      simp only [expandedGroupMetric_apply] at hle
      linarith

private theorem sum_norm_sq_pos_of_ne_zero {Nr : ℕ} {h : Fin Nr → ℂ} (hh : h ≠ 0) :
    0 < ∑ r : Fin Nr, ‖h r‖ ^ 2 := by
  have hex : ∃ r : Fin Nr, h r ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hh (funext hall)
  obtain ⟨r₀, hr₀⟩ := hex
  have hr₀_pos : 0 < ‖h r₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr₀)
  exact lt_of_lt_of_le hr₀_pos
    (Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖h r‖) (Finset.mem_univ r₀))

/-- Group-wise GD decisions coincide with `IsGroupMLMinimizer` over `cgimGroupCandidateSet P 𝒜`
whenever `0 < G` and `h ≠ 0`. -/
theorem isGDGroupDecision_iff_isGroupMLMinimizer (G : ℕ) {Nr P : ℕ} (hG : 0 < G)
    {𝒜 : Finset ℝ} (hA : IsSymmetricZeroFreeAlphabet 𝒜) {h : Fin Nr → ℂ} (hh : h ≠ 0)
    (Rg : Matrix (Fin Nr) (Fin P) ℂ) (u : CgimGroupState P) :
    IsGDGroupDecision (∑ r : Fin Nr, ‖h r‖ ^ 2) G 𝒜 (matchedFilterOutput h Rg) u ↔
      IsGroupMLMinimizer G h Rg (cgimGroupCandidateSet P 𝒜) u := by
  have hH : 0 < ∑ r : Fin Nr, ‖h r‖ ^ 2 := sum_norm_sq_pos_of_ne_zero hh
  rw [isGDGroupDecision_iff_isMinOn_expandedGroupMetric hH hG hA, isGroupMLMinimizer_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun u' _ ↦ ?_
  exact (groupMLObjective_le_iff_expandedGroupMetric_le G hG h Rg u u').symm

/-- Away from group ties (`NoGroupTies`), group-wise GD decisions coincide with unique
group-wise ML minimizers (`IsUniqueGroupMLMinimizer`). -/
theorem isGDGroupDecision_iff_isUniqueGroupMLMinimizer (G : ℕ) {Nr P : ℕ} (hG : 0 < G)
    {𝒜 : Finset ℝ} (hA : IsSymmetricZeroFreeAlphabet 𝒜) {h : Fin Nr → ℂ} (hh : h ≠ 0)
    {Rg : Matrix (Fin Nr) (Fin P) ℂ}
    (hties : NoGroupTies 𝒜 (∑ r : Fin Nr, ‖h r‖ ^ 2) G (matchedFilterOutput h Rg))
    (u : CgimGroupState P) :
    IsGDGroupDecision (∑ r : Fin Nr, ‖h r‖ ^ 2) G 𝒜 (matchedFilterOutput h Rg) u ↔
      IsUniqueGroupMLMinimizer G h Rg (cgimGroupCandidateSet P 𝒜) u := by
  have hH : 0 < ∑ r : Fin Nr, ‖h r‖ ^ 2 := sum_norm_sq_pos_of_ne_zero hh
  rw [isGDGroupDecision_def,
    isGDBranchDecision_iff_isUniqueBranchMLMinimizer hH hG hA hties.1,
    isGDBranchDecision_iff_isUniqueBranchMLMinimizer hH hG hA hties.2,
    isUniqueGroupMLMinimizer_def]
  constructor
  · rintro ⟨⟨haI, huniqI⟩, ⟨haQ, huniqQ⟩⟩
    refine ⟨⟨haI, haQ⟩, fun u' ⟨haI', haQ'⟩ hne ↦ ?_⟩
    rw [groupMLObjective_lt_iff_expandedGroupMetric_lt G hG h Rg]
    simp only [expandedGroupMetric_apply]
    have hleI :
        branchMLMetric (∑ r : Fin Nr, ‖h r‖ ^ 2) G
            (fun p ↦ (matchedFilterOutput h Rg p).re) u.pI u.aI ≤
          branchMLMetric (∑ r : Fin Nr, ‖h r‖ ^ 2) G
            (fun p ↦ (matchedFilterOutput h Rg p).re) u'.pI u'.aI := by
      by_cases hI : (u'.pI, u'.aI) = (u.pI, u.aI)
      · have hp := (Prod.mk.inj hI).1
        have ha := (Prod.mk.inj hI).2
        rw [hp, ha]
      · exact le_of_lt (huniqI u'.pI u'.aI haI' hI)
    have hleQ :
        branchMLMetric (∑ r : Fin Nr, ‖h r‖ ^ 2) G
            (fun p ↦ (matchedFilterOutput h Rg p).im) u.pQ u.aQ ≤
          branchMLMetric (∑ r : Fin Nr, ‖h r‖ ^ 2) G
            (fun p ↦ (matchedFilterOutput h Rg p).im) u'.pQ u'.aQ := by
      by_cases hQ : (u'.pQ, u'.aQ) = (u.pQ, u.aQ)
      · have hp := (Prod.mk.inj hQ).1
        have ha := (Prod.mk.inj hQ).2
        rw [hp, ha]
      · exact le_of_lt (huniqQ u'.pQ u'.aQ haQ' hQ)
    by_cases hI : (u'.pI, u'.aI) = (u.pI, u.aI)
    · have hQ : (u'.pQ, u'.aQ) ≠ (u.pQ, u.aQ) := by
        intro hQ
        apply hne
        exact CgimGroupState.ext
          (Prod.mk.inj hI).1 (Prod.mk.inj hQ).1 (Prod.mk.inj hI).2 (Prod.mk.inj hQ).2
      exact add_lt_add_of_le_of_lt hleI (huniqQ u'.pQ u'.aQ haQ' hQ)
    · exact add_lt_add_of_lt_of_le (huniqI u'.pI u'.aI haI' hI) hleQ
  · rintro ⟨⟨haI, haQ⟩, huniq⟩
    refine ⟨⟨haI, fun p' a' ha' hneI ↦ ?_⟩, ⟨haQ, fun p' a' ha' hneQ ↦ ?_⟩⟩
    · have hne : (⟨p', u.pQ, a', u.aQ⟩ : CgimGroupState P) ≠ u := by
        intro heq
        apply hneI
        exact Prod.ext (congrArg CgimGroupState.pI heq) (congrArg CgimGroupState.aI heq)
      have hlt := huniq ⟨p', u.pQ, a', u.aQ⟩ ⟨ha', haQ⟩ hne
      rw [groupMLObjective_lt_iff_expandedGroupMetric_lt G hG h Rg] at hlt
      simp only [expandedGroupMetric_apply] at hlt
      linarith
    · have hne : (⟨u.pI, p', u.aI, a'⟩ : CgimGroupState P) ≠ u := by
        intro heq
        apply hneQ
        exact Prod.ext (congrArg CgimGroupState.pQ heq) (congrArg CgimGroupState.aQ heq)
      have hlt := huniq ⟨u.pI, p', u.aI, a'⟩ ⟨haI, ha'⟩ hne
      rw [groupMLObjective_lt_iff_expandedGroupMetric_lt G hG h Rg] at hlt
      simp only [expandedGroupMetric_apply] at hlt
      linarith

/-- **Corollary 1 (deterministic GD–ML equivalence)**: under an orthonormal code bank `C`,
`0 < G`, `h ≠ 0`, and a symmetric zero-free PAM alphabet `𝒜`, group-wise greedy detection
is equivalent to joint block-wise ML detection over `cgimGroupCandidateSet P 𝒜`, and away
from ties (`NoGroupTies`) both yield the unique joint ML decision. -/
theorem corollary_1_gd_ml_equivalence {G Nr P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (hG : 0 < G) {𝒜 : Finset ℝ} (hA : IsSymmetricZeroFreeAlphabet 𝒜)
    {h : Fin Nr → ℂ} (hh : h ≠ 0) (Y : Matrix (Fin Nr) (Fin L) ℂ)
    (u : Fin G → CgimGroupState P) :
    ((∀ g : Fin G,
        IsGDGroupDecision (∑ r : Fin Nr, ‖h r‖ ^ 2) G 𝒜
          (matchedFilterOutput h (despreadGroup Y (C g))) (u g)) ↔
      IsJointMLMinimizer h C Y (fun _ ↦ cgimGroupCandidateSet P 𝒜) u) ∧
    ((∀ g : Fin G,
        NoGroupTies 𝒜 (∑ r : Fin Nr, ‖h r‖ ^ 2) G
          (matchedFilterOutput h (despreadGroup Y (C g)))) →
      ((∀ g : Fin G,
          IsGDGroupDecision (∑ r : Fin Nr, ‖h r‖ ^ 2) G 𝒜
            (matchedFilterOutput h (despreadGroup Y (C g))) (u g)) ↔
        IsUniqueJointMLMinimizer h C Y (fun _ ↦ cgimGroupCandidateSet P 𝒜) u)) := by
  refine ⟨?_, fun hties ↦ ?_⟩
  · rw [isJointMLMinimizer_iff_forall_isGroupMLMinimizer hC]
    exact forall_congr' fun g ↦
      isGDGroupDecision_iff_isGroupMLMinimizer G hG hA hh (despreadGroup Y (C g)) (u g)
  · rw [isUniqueJointMLMinimizer_iff_forall_isUniqueGroupMLMinimizer hC]
    exact forall_congr' fun g ↦
      isGDGroupDecision_iff_isUniqueGroupMLMinimizer G hG hA hh (hties g) (u g)

private def branchSteeringVec {G Nr P L : ℕ} (h : Fin Nr → ℂ)
    (C : Fin G → Matrix (Fin P) (Fin L) ℝ) (g : Fin G) (p : Fin P) :
    (Fin Nr × Fin L) → ℂ :=
  fun rl ↦ h rl.1 * (C g p rl.2 : ℂ)

private theorem matchedFilter_despread_noise_complex {G Nr P L : ℕ} (h : Fin Nr → ℂ)
    (C : Fin G → Matrix (Fin P) (Fin L) ℝ) (g : Fin G) (p : Fin P)
    (n : (Fin Nr × Fin L) → ℂ) :
    matchedFilterOutput h (despreadGroup (Matrix.of fun r l ↦ n (r, l)) (C g)) p =
      star (branchSteeringVec h C g p) ⬝ᵥ n := by
  simp only [matchedFilterOutput_apply, despreadGroup_apply, Matrix.of_apply, dotProduct,
    Pi.star_apply, branchSteeringVec, Fintype.sum_prod_type, Finset.mul_sum, star_mul,
    Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private theorem matchedFilter_despread_noise_re {G Nr P L : ℕ} (h : Fin Nr → ℂ)
    (C : Fin G → Matrix (Fin P) (Fin L) ℝ) (g : Fin G) (p : Fin P)
    (n : (Fin Nr × Fin L) → ℂ) :
    (matchedFilterOutput h (despreadGroup (Matrix.of fun r l ↦ n (r, l)) (C g)) p).re =
      (star (branchSteeringVec h C g p) ⬝ᵥ n).re :=
  congrArg Complex.re (matchedFilter_despread_noise_complex h C g p n)

private theorem matchedFilter_despread_noise_im {G Nr P L : ℕ} (h : Fin Nr → ℂ)
    (C : Fin G → Matrix (Fin P) (Fin L) ℝ) (g : Fin G) (p : Fin P)
    (n : (Fin Nr × Fin L) → ℂ) :
    (matchedFilterOutput h (despreadGroup (Matrix.of fun r l ↦ n (r, l)) (C g)) p).im =
      (star (Complex.I • branchSteeringVec h C g p) ⬝ᵥ n).re := by
  have hdot :
      star (Complex.I • branchSteeringVec h C g p) ⬝ᵥ n =
        -Complex.I * (star (branchSteeringVec h C g p) ⬝ᵥ n) := by
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
      Complex.star_def, Complex.conj_I, Finset.mul_sum]
    refine Finset.sum_congr rfl fun rl _ ↦ ?_
    ring
  rw [hdot, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
    matchedFilter_despread_noise_complex]
  ring

private theorem star_I_smul_dotProduct_I_smul {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    star (Complex.I • w) ⬝ᵥ (Complex.I • w) = star w ⬝ᵥ w := by
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
    Complex.star_def, Complex.conj_I]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    star (w i) * -Complex.I * (Complex.I * w i)
      = (-Complex.I * Complex.I) * (star (w i) * w i) := by ring
    _ = star (w i) * w i := by rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul]

private theorem re_dotProduct_rankOneVec {Nr L : ℕ} (h : Fin Nr → ℂ) (c : Fin L → ℝ) :
    (star (fun rl : Fin Nr × Fin L ↦ h rl.1 * (c rl.2 : ℂ)) ⬝ᵥ
        (fun rl : Fin Nr × Fin L ↦ h rl.1 * (c rl.2 : ℂ))).re =
      (∑ r : Fin Nr, ‖h r‖ ^ 2) * (∑ l : Fin L, c l ^ 2) := by
  have hdot :
      star (fun rl : Fin Nr × Fin L ↦ h rl.1 * (c rl.2 : ℂ)) ⬝ᵥ
          (fun rl : Fin Nr × Fin L ↦ h rl.1 * (c rl.2 : ℂ)) =
        (((∑ r : Fin Nr, ‖h r‖ ^ 2) * (∑ l : Fin L, c l ^ 2) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply,
      Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hnorm : star (h r) * h r = (‖h r‖ : ℂ) ^ 2 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj']
    calc
      star (h r * (c l : ℂ)) * (h r * (c l : ℂ))
        = (star (h r) * h r) * ((c l : ℂ) ^ 2) := by
            simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
      _ = (‖h r‖ : ℂ) ^ 2 * ((c l : ℂ) ^ 2) := by rw [hnorm]
  rw [hdot, Complex.ofReal_re]

private theorem normSq_branchSteeringVec {G Nr P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (h : Fin Nr → ℂ) (g : Fin G) (p : Fin P) :
    (star (branchSteeringVec h C g p) ⬝ᵥ branchSteeringVec h C g p).re =
      ∑ r : Fin Nr, ‖h r‖ ^ 2 := by
  change (star (fun rl : Fin Nr × Fin L ↦ h rl.1 * (C g p rl.2 : ℂ)) ⬝ᵥ
      (fun rl : Fin Nr × Fin L ↦ h rl.1 * (C g p rl.2 : ℂ))).re = _
  rw [re_dotProduct_rankOneVec, hC.sum_sq_entry g p, mul_one]

private theorem normSq_branchSteeringVec_sub {G Nr P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (h : Fin Nr → ℂ) (g : Fin G) {p p' : Fin P} (hpp' : p ≠ p') :
    (star (branchSteeringVec h C g p - branchSteeringVec h C g p') ⬝ᵥ
        (branchSteeringVec h C g p - branchSteeringVec h C g p')).re =
      2 * ∑ r : Fin Nr, ‖h r‖ ^ 2 := by
  have hvec :
      branchSteeringVec h C g p - branchSteeringVec h C g p' =
        fun rl : Fin Nr × Fin L ↦ h rl.1 * ((C g p rl.2 - C g p' rl.2 : ℝ) : ℂ) := by
    ext ⟨r, l⟩
    simp only [Pi.sub_apply, branchSteeringVec, Complex.ofReal_sub]
    ring
  have hcode : ∑ l : Fin L, (C g p l - C g p' l) ^ 2 = 2 := by
    have hexp :
        ∑ l : Fin L, (C g p l - C g p' l) ^ 2 =
          (∑ l : Fin L, C g p l ^ 2) - 2 * (C g p ⬝ᵥ C g p') + ∑ l : Fin L, C g p' l ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, dotProduct, mul_assoc,
        ← Finset.mul_sum]
    rw [hexp, hC.sum_sq_entry g p, hC.sum_sq_entry g p',
      hC.dotProduct_of_ne (Or.inr hpp')]
    ring
  rw [hvec, re_dotProduct_rankOneVec h (fun l ↦ C g p l - C g p' l), hcode]
  ring

private theorem normSq_branchSteeringVec_add {G Nr P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (h : Fin Nr → ℂ) (g : Fin G) {p p' : Fin P} (hpp' : p ≠ p') :
    (star (branchSteeringVec h C g p + branchSteeringVec h C g p') ⬝ᵥ
        (branchSteeringVec h C g p + branchSteeringVec h C g p')).re =
      2 * ∑ r : Fin Nr, ‖h r‖ ^ 2 := by
  have hvec :
      branchSteeringVec h C g p + branchSteeringVec h C g p' =
        fun rl : Fin Nr × Fin L ↦ h rl.1 * ((C g p rl.2 + C g p' rl.2 : ℝ) : ℂ) := by
    ext ⟨r, l⟩
    simp only [Pi.add_apply, branchSteeringVec, Complex.ofReal_add]
    ring
  have hcode : ∑ l : Fin L, (C g p l + C g p' l) ^ 2 = 2 := by
    have hexp :
        ∑ l : Fin L, (C g p l + C g p' l) ^ 2 =
          (∑ l : Fin L, C g p l ^ 2) + 2 * (C g p ⬝ᵥ C g p') + ∑ l : Fin L, C g p' l ^ 2 := by
      simp only [add_sq, Finset.sum_add_distrib, dotProduct, mul_assoc, ← Finset.mul_sum]
    rw [hexp, hC.sum_sq_entry g p, hC.sum_sq_entry g p',
      hC.dotProduct_of_ne (Or.inr hpp')]
    ring
  rw [hvec, re_dotProduct_rankOneVec h (fun l ↦ C g p l + C g p' l), hcode]
  ring

private theorem ae_re_dotProduct_ne {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] [DecidableEq ι] {N₀ : ℝ} (hN₀ : 0 < N₀)
    {N : Ω → ι → ℂ}
    (hN : HasLaw N
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N₀ : ℂ) • (1 : Matrix ι ι ℂ))) μ)
    {q : ι → ℂ} (hq : 0 < (star q ⬝ᵥ q).re) (c : ℝ) :
    ∀ᵐ ω ∂μ, (star q ⬝ᵥ N ω).re ≠ c := by
  have hCov : ((N₀ : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
    have hsmul : ((N₀ : ℂ) • (1 : Matrix ι ι ℂ)) = N₀ • (1 : Matrix ι ι ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [hsmul]
    exact Matrix.PosSemidef.one.smul hN₀.le
  have hlaw := hN.re_dotProduct_properComplexGaussianMeasure hCov q
  have hvar_pos :
      0 < (star q ⬝ᵥ ((N₀ : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ q).re / 2 := by
    have hquad :
        (star q ⬝ᵥ ((N₀ : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ q).re =
          N₀ * (star q ⬝ᵥ q).re := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hquad]
    positivity
  have hvar_ne :
      ((star q ⬝ᵥ ((N₀ : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ q).re / 2).toNNReal ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr hvar_pos)
  have hnull :
      NullSingletonClass
        (gaussianReal (star q ⬝ᵥ (0 : ι → ℂ)).re
          ((star q ⬝ᵥ ((N₀ : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ q).re / 2).toNNReal) :=
    nullSingletonClass_gaussianReal hvar_ne
  have hmeas_zero : μ {ω | (star q ⬝ᵥ N ω).re = c} = 0 := by
    rw [hlaw.measure_eq (p := fun x : ℝ ↦ x = c) (measurableSet_singleton c)]
    exact measure_singleton c
  rw [ae_iff]
  have hset : {ω | ¬ (star q ⬝ᵥ N ω).re ≠ c} = {ω | (star q ⬝ᵥ N ω).re = c} := by
    ext ω; simp
  rw [hset]
  exact hmeas_zero

private theorem ae_slicer_no_tie {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] [DecidableEq ι] {N₀ : ℝ} (hN₀ : 0 < N₀)
    {N : Ω → ι → ℂ}
    (hN : HasLaw N
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N₀ : ℂ) • (1 : Matrix ι ι ℂ))) μ)
    {q : ι → ℂ} (hq : 0 < (star q ⬝ᵥ q).re)
    {s H : ℝ} (hs : 0 < s) (hH : 0 < H) (m a a' : ℝ) (haa' : a ≠ a') :
    ∀ᵐ ω ∂μ,
      |s * (m + (star q ⬝ᵥ N ω).re) / H - a| ≠
        |s * (m + (star q ⬝ᵥ N ω).re) / H - a'| := by
  let target : ℝ := H * (a + a') / (2 * s) - m
  filter_upwards [ae_re_dotProduct_ne hN₀ hN hq target] with ω hne habs
  have hsq :
      (s * (m + (star q ⬝ᵥ N ω).re) / H - a) ^ 2 =
        (s * (m + (star q ⬝ᵥ N ω).re) / H - a') ^ 2 := by
    calc
      (s * (m + (star q ⬝ᵥ N ω).re) / H - a) ^ 2
        = |s * (m + (star q ⬝ᵥ N ω).re) / H - a| ^ 2 := (sq_abs _).symm
      _ = |s * (m + (star q ⬝ᵥ N ω).re) / H - a'| ^ 2 := by rw [habs]
      _ = (s * (m + (star q ⬝ᵥ N ω).re) / H - a') ^ 2 := sq_abs _
  have hmid : s * (m + (star q ⬝ᵥ N ω).re) / H = (a + a') / 2 := by
    have hprod :
        (a' - a) * (2 * (s * (m + (star q ⬝ᵥ N ω).re) / H) - (a + a')) = 0 := by
      linarith
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact absurd (sub_eq_zero.mp h1).symm haa'
    · linarith
  apply hne
  have hHne : H ≠ 0 := hH.ne'
  have hsne : s ≠ 0 := hs.ne'
  dsimp [target]
  field_simp [hHne, hsne] at hmid ⊢
  linarith

/-- Under centered proper complex Gaussian noise (`0 < N₀`, `0 < G`, `h ≠ 0`), active-index and
nearest-PAM slicer ties occur with probability `0` across all groups and I/Q branches. -/
theorem ae_noGroupTies_cgimReceivedBlock
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G Nr P L : ℕ} {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (𝒜 : Finset ℝ) (hG : 0 < G) {N₀ : ℝ} (hN₀ : 0 < N₀) {h : Fin Nr → ℂ} (hh : h ≠ 0)
    (x : Fin L → ℂ) {N : Ω → (Fin Nr × Fin L) → ℂ}
    (hN : HasLaw N
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N₀ : ℂ) • (1 : Matrix (Fin Nr × Fin L) (Fin Nr × Fin L) ℂ))) μ) :
    ∀ᵐ ω ∂μ, ∀ g : Fin G,
      NoGroupTies 𝒜 (∑ r : Fin Nr, ‖h r‖ ^ 2) G
        (matchedFilterOutput h
          (despreadGroup (cgimReceivedBlock h x (Matrix.of fun r l ↦ N ω (r, l))) (C g))) := by
  have hHpos : 0 < ∑ r : Fin Nr, ‖h r‖ ^ 2 := sum_norm_sq_pos_of_ne_zero hh
  have hsqrt : 0 < Real.sqrt G := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hG)
  let m0 (g : Fin G) (p : Fin P) : ℂ :=
    matchedFilterOutput h (despreadGroup (noiselessBlockResponse h x) (C g)) p
  let mf (ω : Ω) (g : Fin G) (p : Fin P) : ℂ :=
    matchedFilterOutput h
      (despreadGroup (cgimReceivedBlock h x (Matrix.of fun r l ↦ N ω (r, l))) (C g)) p
  have hz_split :
      ∀ (ω : Ω) (g : Fin G) (p : Fin P),
        mf ω g p =
          m0 g p +
            matchedFilterOutput h
              (despreadGroup (Matrix.of fun r l ↦ N ω (r, l)) (C g)) p := by
    intro ω g p
    dsimp [mf, m0]
    rw [cgimReceivedBlock_eq_noiseless_add, despreadGroup_add]
    simp only [matchedFilterOutput_apply, Matrix.add_apply, mul_add]
    exact Finset.sum_add_distrib
  have hidxI_sub :
      ∀ (g : Fin G) (p p' : Fin P), p ≠ p' →
        ∀ᵐ ω ∂μ, (mf ω g p).re - (mf ω g p').re ≠ 0 := by
    intro g p p' hpp'
    have hq :
        0 < (star (branchSteeringVec h C g p - branchSteeringVec h C g p') ⬝ᵥ
          (branchSteeringVec h C g p - branchSteeringVec h C g p')).re := by
      rw [normSq_branchSteeringVec_sub hC h g hpp']; positivity
    filter_upwards [ae_re_dotProduct_ne hN₀ hN hq ((m0 g p').re - (m0 g p).re)] with ω hne
    simp only [hz_split, Complex.add_re, matchedFilter_despread_noise_re] at hne ⊢
    have hsub :
        (star (branchSteeringVec h C g p - branchSteeringVec h C g p') ⬝ᵥ N ω).re =
          (star (branchSteeringVec h C g p) ⬝ᵥ N ω).re -
            (star (branchSteeringVec h C g p') ⬝ᵥ N ω).re := by
      simp [sub_dotProduct, star_sub]
    rw [hsub] at hne
    intro heq; apply hne; linarith
  have hidxI_add :
      ∀ (g : Fin G) (p p' : Fin P), p ≠ p' →
        ∀ᵐ ω ∂μ, (mf ω g p).re + (mf ω g p').re ≠ 0 := by
    intro g p p' hpp'
    have hq :
        0 < (star (branchSteeringVec h C g p + branchSteeringVec h C g p') ⬝ᵥ
          (branchSteeringVec h C g p + branchSteeringVec h C g p')).re := by
      rw [normSq_branchSteeringVec_add hC h g hpp']; positivity
    filter_upwards [ae_re_dotProduct_ne hN₀ hN hq (-((m0 g p).re + (m0 g p').re))] with ω hne
    simp only [hz_split, Complex.add_re, matchedFilter_despread_noise_re] at hne ⊢
    have hadd :
        (star (branchSteeringVec h C g p + branchSteeringVec h C g p') ⬝ᵥ N ω).re =
          (star (branchSteeringVec h C g p) ⬝ᵥ N ω).re +
            (star (branchSteeringVec h C g p') ⬝ᵥ N ω).re := by
      simp [add_dotProduct, star_add]
    rw [hadd] at hne
    intro heq; apply hne; linarith
  have hidxQ_sub :
      ∀ (g : Fin G) (p p' : Fin P), p ≠ p' →
        ∀ᵐ ω ∂μ, (mf ω g p).im - (mf ω g p').im ≠ 0 := by
    intro g p p' hpp'
    have hq :
        0 < (star (Complex.I • (branchSteeringVec h C g p - branchSteeringVec h C g p')) ⬝ᵥ
          (Complex.I • (branchSteeringVec h C g p - branchSteeringVec h C g p'))).re := by
      rw [star_I_smul_dotProduct_I_smul, normSq_branchSteeringVec_sub hC h g hpp']
      positivity
    filter_upwards [ae_re_dotProduct_ne hN₀ hN hq ((m0 g p').im - (m0 g p).im)] with ω hne
    simp only [hz_split, Complex.add_im, matchedFilter_despread_noise_im] at hne ⊢
    have hsub :
        (star (Complex.I • (branchSteeringVec h C g p - branchSteeringVec h C g p')) ⬝ᵥ N ω).re =
          (star (Complex.I • branchSteeringVec h C g p) ⬝ᵥ N ω).re -
            (star (Complex.I • branchSteeringVec h C g p') ⬝ᵥ N ω).re := by
      rw [smul_sub, star_sub, sub_dotProduct, Complex.sub_re]
    rw [hsub] at hne
    intro heq; apply hne; linarith
  have hidxQ_add :
      ∀ (g : Fin G) (p p' : Fin P), p ≠ p' →
        ∀ᵐ ω ∂μ, (mf ω g p).im + (mf ω g p').im ≠ 0 := by
    intro g p p' hpp'
    have hq :
        0 < (star (Complex.I • (branchSteeringVec h C g p + branchSteeringVec h C g p')) ⬝ᵥ
          (Complex.I • (branchSteeringVec h C g p + branchSteeringVec h C g p'))).re := by
      rw [star_I_smul_dotProduct_I_smul, normSq_branchSteeringVec_add hC h g hpp']
      positivity
    filter_upwards [ae_re_dotProduct_ne hN₀ hN hq (-((m0 g p).im + (m0 g p').im))] with ω hne
    simp only [hz_split, Complex.add_im, matchedFilter_despread_noise_im] at hne ⊢
    have hadd :
        (star (Complex.I • (branchSteeringVec h C g p + branchSteeringVec h C g p')) ⬝ᵥ N ω).re =
          (star (Complex.I • branchSteeringVec h C g p) ⬝ᵥ N ω).re +
            (star (Complex.I • branchSteeringVec h C g p') ⬝ᵥ N ω).re := by
      rw [smul_add, star_add, add_dotProduct, Complex.add_re]
    rw [hadd] at hne
    intro heq; apply hne; linarith
  have hslicerI :
      ∀ (g : Fin G) (p : Fin P) (a a' : ℝ), a ≠ a' →
        ∀ᵐ ω ∂μ,
          |Real.sqrt G * (mf ω g p).re / (∑ r : Fin Nr, ‖h r‖ ^ 2) - a| ≠
            |Real.sqrt G * (mf ω g p).re / (∑ r : Fin Nr, ‖h r‖ ^ 2) - a'| := by
    intro g p a a' haa'
    have hq : 0 < (star (branchSteeringVec h C g p) ⬝ᵥ branchSteeringVec h C g p).re := by
      rw [normSq_branchSteeringVec hC h g p]; exact hHpos
    filter_upwards [ae_slicer_no_tie hN₀ hN hq hsqrt hHpos (m0 g p).re a a' haa'] with ω hne
    simpa only [hz_split, Complex.add_re, matchedFilter_despread_noise_re] using hne
  have hslicerQ :
      ∀ (g : Fin G) (p : Fin P) (a a' : ℝ), a ≠ a' →
        ∀ᵐ ω ∂μ,
          |Real.sqrt G * (mf ω g p).im / (∑ r : Fin Nr, ‖h r‖ ^ 2) - a| ≠
            |Real.sqrt G * (mf ω g p).im / (∑ r : Fin Nr, ‖h r‖ ^ 2) - a'| := by
    intro g p a a' haa'
    have hq :
        0 < (star (Complex.I • branchSteeringVec h C g p) ⬝ᵥ
          (Complex.I • branchSteeringVec h C g p)).re := by
      rw [star_I_smul_dotProduct_I_smul, normSq_branchSteeringVec hC h g p]
      exact hHpos
    filter_upwards [ae_slicer_no_tie hN₀ hN hq hsqrt hHpos (m0 g p).im a a' haa'] with ω hne
    simpa only [hz_split, Complex.add_im, matchedFilter_despread_noise_im] using hne
  have hall_idxI_sub :
      ∀ᵐ ω ∂μ, ∀ (g : Fin G) (p p' : Fin P), p ≠ p' →
        (mf ω g p).re - (mf ω g p').re ≠ 0 := by
    rw [ae_all_iff]; intro g
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro p'
    rw [ae_all_iff]; intro hpp'
    exact hidxI_sub g p p' hpp'
  have hall_idxI_add :
      ∀ᵐ ω ∂μ, ∀ (g : Fin G) (p p' : Fin P), p ≠ p' →
        (mf ω g p).re + (mf ω g p').re ≠ 0 := by
    rw [ae_all_iff]; intro g
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro p'
    rw [ae_all_iff]; intro hpp'
    exact hidxI_add g p p' hpp'
  have hall_idxQ_sub :
      ∀ᵐ ω ∂μ, ∀ (g : Fin G) (p p' : Fin P), p ≠ p' →
        (mf ω g p).im - (mf ω g p').im ≠ 0 := by
    rw [ae_all_iff]; intro g
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro p'
    rw [ae_all_iff]; intro hpp'
    exact hidxQ_sub g p p' hpp'
  have hall_idxQ_add :
      ∀ᵐ ω ∂μ, ∀ (g : Fin G) (p p' : Fin P), p ≠ p' →
        (mf ω g p).im + (mf ω g p').im ≠ 0 := by
    rw [ae_all_iff]; intro g
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro p'
    rw [ae_all_iff]; intro hpp'
    exact hidxQ_add g p p' hpp'
  have hall_slicerI :
      ∀ᵐ ω ∂μ, ∀ (g : Fin G) (p : Fin P) (a a' : 𝒜), (a : ℝ) ≠ (a' : ℝ) →
        |Real.sqrt G * (mf ω g p).re / (∑ r : Fin Nr, ‖h r‖ ^ 2) - (a : ℝ)| ≠
          |Real.sqrt G * (mf ω g p).re / (∑ r : Fin Nr, ‖h r‖ ^ 2) - (a' : ℝ)| := by
    rw [ae_all_iff]; intro g
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro a
    rw [ae_all_iff]; intro a'
    rw [ae_all_iff]; intro haa'
    exact hslicerI g p a.1 a'.1 haa'
  have hall_slicerQ :
      ∀ᵐ ω ∂μ, ∀ (g : Fin G) (p : Fin P) (a a' : 𝒜), (a : ℝ) ≠ (a' : ℝ) →
        |Real.sqrt G * (mf ω g p).im / (∑ r : Fin Nr, ‖h r‖ ^ 2) - (a : ℝ)| ≠
          |Real.sqrt G * (mf ω g p).im / (∑ r : Fin Nr, ‖h r‖ ^ 2) - (a' : ℝ)| := by
    rw [ae_all_iff]; intro g
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro a
    rw [ae_all_iff]; intro a'
    rw [ae_all_iff]; intro haa'
    exact hslicerQ g p a.1 a'.1 haa'
  filter_upwards [hall_idxI_sub, hall_idxI_add, hall_idxQ_sub, hall_idxQ_add,
    hall_slicerI, hall_slicerQ] with ω hIsub hIadd hQsub hQadd hIs hQs g
  refine ⟨⟨fun p p' hpp' habs ↦ ?_, fun p a a' ha ha' haa' ↦ hIs g p ⟨a, ha⟩ ⟨a', ha'⟩ haa'⟩,
    ⟨fun p p' hpp' habs ↦ ?_, fun p a a' ha ha' haa' ↦ hQs g p ⟨a, ha⟩ ⟨a', ha'⟩ haa'⟩⟩
  · rcases abs_eq_abs.mp habs with h1 | h2
    · exact hIsub g p p' hpp' (sub_eq_zero.mpr h1)
    · exact hIadd g p p' hpp' (by linarith)
  · rcases abs_eq_abs.mp habs with h1 | h2
    · exact hQsub g p p' hpp' (sub_eq_zero.mpr h1)
    · exact hQadd g p p' hpp' (by linarith)

/-- **Corollary 1 (almost-sure GD–ML equivalence, `CGIM.tex:287–290`)**: under an orthonormal
code bank `C`, symmetric zero-free PAM alphabet `𝒜`, `0 < G`, `0 < N₀`, `h ≠ 0`, and centered
proper complex Gaussian noise `N ~ 𝒞𝒩(0, N₀ I)`, with probability `1` every group has no GD
ties and group-wise greedy detection uniquely coincides with joint block-wise ML detection. -/
theorem corollary_1_gd_ml_almost_surely
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G Nr P L : ℕ} {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    {𝒜 : Finset ℝ} (hA : IsSymmetricZeroFreeAlphabet 𝒜)
    (hG : 0 < G) {N₀ : ℝ} (hN₀ : 0 < N₀) {h : Fin Nr → ℂ} (hh : h ≠ 0)
    (x : Fin L → ℂ) {N : Ω → (Fin Nr × Fin L) → ℂ}
    (hN : HasLaw N
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N₀ : ℂ) • (1 : Matrix (Fin Nr × Fin L) (Fin Nr × Fin L) ℂ))) μ) :
    ∀ᵐ ω ∂μ, ∀ u : Fin G → CgimGroupState P,
      (∀ g : Fin G,
        IsGDGroupDecision (∑ r : Fin Nr, ‖h r‖ ^ 2) G 𝒜
          (matchedFilterOutput h
            (despreadGroup (cgimReceivedBlock h x (Matrix.of fun r l ↦ N ω (r, l))) (C g)))
          (u g)) ↔
        IsUniqueJointMLMinimizer h C
          (cgimReceivedBlock h x (Matrix.of fun r l ↦ N ω (r, l)))
          (fun _ ↦ cgimGroupCandidateSet P 𝒜) u := by
  filter_upwards [ae_noGroupTies_cgimReceivedBlock hC 𝒜 hG hN₀ hh x hN] with ω hties u
  exact (corollary_1_gd_ml_equivalence hC hG hA hh
    (cgimReceivedBlock h x (Matrix.of fun r l ↦ N ω (r, l))) u).2 hties

/-! ### Detection Real-Multiplication Complexity (`sec:se_complexity`) -/

/-- Real multiplications (RMs) for group-wise despreading `R_g = Y C_gᵀ` across all `G` groups:
`2 G N_r P L` (`CGIM.tex:427–430`). -/
def despreadRMs (G Nr P L : ℕ) : ℕ :=
  2 * G * Nr * P * L

/-- Definitional formula for `despreadRMs`. -/
theorem despreadRMs_def (G Nr P L : ℕ) :
    despreadRMs G Nr P L = 2 * G * Nr * P * L := by
  rfl

/-- Evaluation lemma for `despreadRMs`. -/
@[simp]
theorem despreadRMs_apply (G Nr P L : ℕ) :
    despreadRMs G Nr P L = 2 * G * Nr * P * L := by
  rfl

/-- Real multiplications per group to compute the squared channel norm `‖h‖₂²`: `2 N_r`. -/
def channelNormRMs (Nr : ℕ) : ℕ :=
  2 * Nr

/-- Definitional formula for `channelNormRMs`. -/
theorem channelNormRMs_def (Nr : ℕ) :
    channelNormRMs Nr = 2 * Nr := by
  rfl

/-- Evaluation lemma for `channelNormRMs`. -/
@[simp]
theorem channelNormRMs_apply (Nr : ℕ) :
    channelNormRMs Nr = 2 * Nr := by
  rfl

/-- Real multiplications per group to compute the `P` matched-filter outputs
`z_{g,p} = hᴴ r_{g,p}`: `4 N_r P`. -/
def matchedFilterRMs (Nr P : ℕ) : ℕ :=
  4 * Nr * P

/-- Definitional formula for `matchedFilterRMs`. -/
theorem matchedFilterRMs_def (Nr P : ℕ) :
    matchedFilterRMs Nr P = 4 * Nr * P := by
  rfl

/-- Evaluation lemma for `matchedFilterRMs`. -/
@[simp]
theorem matchedFilterRMs_apply (Nr P : ℕ) :
    matchedFilterRMs Nr P = 4 * Nr * P := by
  rfl

/-- Real multiplications per group for direct ML candidate metric search across `P^2 M` states:
`3 P^2 M`. -/
def candidateSearchRMs (P M : ℕ) : ℕ :=
  3 * P ^ 2 * M

/-- Definitional formula for `candidateSearchRMs`. -/
theorem candidateSearchRMs_def (P M : ℕ) :
    candidateSearchRMs P M = 3 * P ^ 2 * M := by
  rfl

/-- Evaluation lemma for `candidateSearchRMs`. -/
@[simp]
theorem candidateSearchRMs_apply (P M : ℕ) :
    candidateSearchRMs P M = 3 * P ^ 2 * M := by
  rfl

/-- Real multiplications per group for greedy detector branch scaling (`√G / ‖h‖₂²` on I/Q):
`2`. -/
def gdScalingRMs : ℕ :=
  2

/-- Definitional formula for `gdScalingRMs`. -/
theorem gdScalingRMs_def : gdScalingRMs = 2 := by
  rfl

/-- Post-despreading real multiplications for direct group-wise ML detection across `G` groups:
`G (2 N_r + 4 N_r P + 3 P^2 M)` (`CGIM.tex:430–433`). -/
def groupMLAdditionalRMs (G Nr P M : ℕ) : ℕ :=
  G * (2 * Nr + 4 * Nr * P + 3 * P ^ 2 * M)

/-- Definitional formula for `groupMLAdditionalRMs`. -/
theorem groupMLAdditionalRMs_def (G Nr P M : ℕ) :
    groupMLAdditionalRMs G Nr P M = G * (2 * Nr + 4 * Nr * P + 3 * P ^ 2 * M) := by
  rfl

/-- Evaluation lemma for `groupMLAdditionalRMs`. -/
@[simp]
theorem groupMLAdditionalRMs_apply (G Nr P M : ℕ) :
    groupMLAdditionalRMs G Nr P M = G * (2 * Nr + 4 * Nr * P + 3 * P ^ 2 * M) := by
  rfl

/-- Post-despreading real multiplications for separable greedy detection across `G` groups:
`G (2 N_r + 4 N_r P + 2)` (`CGIM.tex:433–436`). -/
def gdAdditionalRMs (G Nr P : ℕ) : ℕ :=
  G * (2 * Nr + 4 * Nr * P + 2)

/-- Definitional formula for `gdAdditionalRMs`. -/
theorem gdAdditionalRMs_def (G Nr P : ℕ) :
    gdAdditionalRMs G Nr P = G * (2 * Nr + 4 * Nr * P + 2) := by
  rfl

/-- Evaluation lemma for `gdAdditionalRMs`. -/
@[simp]
theorem gdAdditionalRMs_apply (G Nr P : ℕ) :
    gdAdditionalRMs G Nr P = G * (2 * Nr + 4 * Nr * P + 2) := by
  rfl

/-- Total block real multiplications for group-wise ML detection including despreading. -/
def groupMLTotalRMs (G Nr P L M : ℕ) : ℕ :=
  despreadRMs G Nr P L + groupMLAdditionalRMs G Nr P M

/-- Definitional formula for `groupMLTotalRMs`. -/
theorem groupMLTotalRMs_def (G Nr P L M : ℕ) :
    groupMLTotalRMs G Nr P L M = despreadRMs G Nr P L + groupMLAdditionalRMs G Nr P M := by
  rfl

/-- Evaluation lemma for `groupMLTotalRMs`. -/
@[simp]
theorem groupMLTotalRMs_apply (G Nr P L M : ℕ) :
    groupMLTotalRMs G Nr P L M = despreadRMs G Nr P L + groupMLAdditionalRMs G Nr P M := by
  rfl

/-- Total block real multiplications for greedy detection including despreading. -/
def gdTotalRMs (G Nr P L : ℕ) : ℕ :=
  despreadRMs G Nr P L + gdAdditionalRMs G Nr P

/-- Definitional formula for `gdTotalRMs`. -/
theorem gdTotalRMs_def (G Nr P L : ℕ) :
    gdTotalRMs G Nr P L = despreadRMs G Nr P L + gdAdditionalRMs G Nr P := by
  rfl

/-- Evaluation lemma for `gdTotalRMs`. -/
@[simp]
theorem gdTotalRMs_apply (G Nr P L : ℕ) :
    gdTotalRMs G Nr P L = despreadRMs G Nr P L + gdAdditionalRMs G Nr P := by
  rfl

/-- Stage decomposition of `groupMLAdditionalRMs` into channel-norm, matched-filter, and
candidate-search real multiplications. -/
theorem groupMLAdditionalRMs_eq_stages (G Nr P M : ℕ) :
    groupMLAdditionalRMs G Nr P M =
      G * (channelNormRMs Nr + matchedFilterRMs Nr P + candidateSearchRMs P M) := by
  rfl

/-- Stage decomposition of `gdAdditionalRMs` into channel-norm, matched-filter, and
branch-scaling real multiplications. -/
theorem gdAdditionalRMs_eq_stages (G Nr P : ℕ) :
    gdAdditionalRMs G Nr P =
      G * (channelNormRMs Nr + matchedFilterRMs Nr P + gdScalingRMs) := by
  rfl

/-- Greedy detection strictly reduces post-despreading real multiplications compared with direct
group-wise ML search whenever `1 ≤ G`, `1 ≤ P`, and `1 ≤ M` (`sec:se_complexity`). -/
theorem gdAdditionalRMs_lt_groupMLAdditionalRMs {G Nr P M : ℕ}
    (hG : 1 ≤ G) (hP : 1 ≤ P) (hM : 1 ≤ M) :
    gdAdditionalRMs G Nr P < groupMLAdditionalRMs G Nr P M := by
  have hP2 : 1 ≤ P ^ 2 := Nat.one_le_pow 2 P hP
  have hPM : 1 ≤ P ^ 2 * M := Nat.mul_pos hP2 hM
  have h3 : 3 ≤ 3 * P ^ 2 * M := by nlinarith
  simp only [gdAdditionalRMs_apply, groupMLAdditionalRMs_apply]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hG

/-- Greedy detection strictly reduces total block real multiplications compared with group-wise
ML detection whenever `1 ≤ G`, `1 ≤ P`, and `1 ≤ M`. -/
theorem gdTotalRMs_lt_groupMLTotalRMs {G Nr P L M : ℕ}
    (hG : 1 ≤ G) (hP : 1 ≤ P) (hM : 1 ≤ M) :
    gdTotalRMs G Nr P L < groupMLTotalRMs G Nr P L M :=
  Nat.add_lt_add_left (gdAdditionalRMs_lt_groupMLAdditionalRMs hG hP hM) _

end Papers.arxiv_2608_24642

attribute [nolint defsWithUnderscore]
  Papers.arxiv_2608_24642.IsNearestPamSlicer Papers.arxiv_2608_24642.IsGDActiveIndex
  Papers.arxiv_2608_24642.IsGDBranchDecision Papers.arxiv_2608_24642.IsGDGroupDecision
  Papers.arxiv_2608_24642.nearestPamSlice Papers.arxiv_2608_24642.gdActiveIndex
  Papers.arxiv_2608_24642.gdBranchDecision Papers.arxiv_2608_24642.gdGroupDecision
  Papers.arxiv_2608_24642.branchScore Papers.arxiv_2608_24642.cgimGroupCandidateSet
  Papers.arxiv_2608_24642.IsBranchMLMinimizer Papers.arxiv_2608_24642.IsUniqueBranchMLMinimizer
  Papers.arxiv_2608_24642.NoBranchTies Papers.arxiv_2608_24642.NoGroupTies
  Papers.arxiv_2608_24642.despreadRMs Papers.arxiv_2608_24642.candidateSearchRMs
  Papers.arxiv_2608_24642.groupMLAdditionalRMs Papers.arxiv_2608_24642.groupMLTotalRMs
  Papers.arxiv_2608_24642.matchedFilterRMs Papers.arxiv_2608_24642.channelNormRMs
  Papers.arxiv_2608_24642.gdScalingRMs Papers.arxiv_2608_24642.gdAdditionalRMs
  Papers.arxiv_2608_24642.gdTotalRMs
