module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Lind, "On the $p$-variation of
   Riemann's "nondifferentiable'' function", arXiv:2608.21146, https://arxiv.org/abs/2608.21146.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.PVariation.Basic
public import PaperLib.Analysis.BoundedVariation.PVariation.Calculus
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Foundations, Oscillation $p$-Variation, and Riemann's Function

Foundational definitions and introductory results for Martin Lind's paper on the Wiener
$p$-variation of Riemann's function (`arXiv:2608.21146`), formalized under standard Lean axioms.

## Main declarations

- `eOscOn`, `oscOn`: extended and real oscillation $\mathrm{osc}(f; E)$ of a map `f : ℝ → E` on
  `s : Set ℝ`.
- `IsNonOverlappingIccFamily`, `eIntervalPVar`, `intervalPVar`: non-overlapping closed-interval
  families in `[a, b]` and the corresponding oscillation-based $p$-variation, shown equal to
  `ePVariationOn` and `pVariationSeminorm` (`eIntervalPVar_eq_ePVariationOn`,
  `intervalPVar_eq_pVariationSeminorm`).
- `IsDisjointIntervalFamily`, `eDisjointIntervalPVar`, `disjointIntervalPVar`: setwise disjoint
  interval families in `[a, b]`, with universal two-sided comparison (`≤` and `≤ 2 * ·`) to
  `ePVariationOn` and exact equality for continuous maps on `[a, b]`.
- `hasFinitePVariationOn_of_lt`: exponent embedding
  $\mathcal{BV}_p(0, P) \subset \mathcal{BV}_q(0, P)$ for `1 ≤ p < q`.
- `riemannR`, `riemannRConj`, `riemannPhi`: Riemann's series $R$, its conjugate Fourier series
  $\widetilde{R}$, and the complex companion series $\Phi$, with summability, continuity,
  $2$-periodicity, symmetries, uniform bounds, and $\pi \Phi(x) = R(x) + i \widetilde{R}(x)$.
- `norm_riemannPhi_sub_le`, `oscOn_riemannPhi_Icc_le`, `hasFinitePVariationOn_two_riemannPhi`,
  `pVariationSeminorm_two_riemannPhi_le`: Duistermaat's global $1/2$-Hölder bound and the
  consequence $\Phi \in \mathcal{BV}_2(0, 2)$.
- `CriticalPVariationConjecture`: the open critical-exponent conjecture
  $\Phi \in \mathcal{BV}_{4/3}(0, 2)$.

## Source correspondence

Corresponds to Section 1 and equation `(2.3)` of Martin Lind (`arXiv:2608.21146`):
- Oscillation $\mathrm{osc}(f; E)$ and Eq. `(1.2)`: `eOscOn`, `oscOn`,
  `IsNonOverlappingIccFamily`, `eIntervalPVar`, `intervalPVar`, `IsDisjointIntervalFamily`,
  `eDisjointIntervalPVar`, `disjointIntervalPVar`, `eIntervalPVar_eq_ePVariationOn`,
  `intervalPVar_eq_pVariationSeminorm`, `eDisjointIntervalPVar_le_ePVariationOn`,
  `ePVariationOn_le_two_mul_eDisjointIntervalPVar`,
  `eDisjointIntervalPVar_ne_top_iff_hasFinitePVariationOn`,
  `eDisjointIntervalPVar_eq_ePVariationOn_of_continuousOn`,
  `disjointIntervalPVar_eq_pVariationSeminorm_of_continuousOn`.
- Eq. `(1.3)`: `hasFinitePVariationOn_of_lt`.
- Eq. `(1.1)`, `(1.4)`, `(2.3)`, and `(1.5)`: `riemannR`, `riemannRConj`,
  `riemannPhi`, `pi_mul_riemannPhi`, `re_pi_mul_riemannPhi`, `im_pi_mul_riemannPhi`.
- Eq. `(1.7)`, $\Phi \in \mathcal{BV}_2(0, 2)$, and the critical-value
  conjecture: `norm_riemannPhi_sub_le`, `oscOn_riemannPhi_Icc_le`,
  `hasFinitePVariationOn_two_riemannPhi`, `pVariationSeminorm_two_riemannPhi_le`,
  `CriticalPVariationConjecture`.

## Formalization Notes

None for the definitions and Section 1 statements formalized in this module.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_21146

/-! ### Oscillation and interval-family Wiener $p$-variation -/

section Oscillation

variable {E : Type*}

/-- Extended oscillation of `f : ℝ → E` on `s : Set ℝ`, defined as `Metric.ediam (f '' s)`. -/
noncomputable def eOscOn [PseudoEMetricSpace E] (f : ℝ → E) (s : Set ℝ) : ℝ≥0∞ :=
  Metric.ediam (f '' s)

/-- Explicit unfolding of `eOscOn`. -/
theorem eOscOn_def [PseudoEMetricSpace E] (f : ℝ → E) (s : Set ℝ) :
    eOscOn f s = Metric.ediam (f '' s) := by rfl

/-- Real oscillation of `f : ℝ → E` on `s : Set ℝ`, defined as `Metric.diam (f '' s)`. -/
noncomputable def oscOn [PseudoMetricSpace E] (f : ℝ → E) (s : Set ℝ) : ℝ :=
  Metric.diam (f '' s)

/-- Explicit unfolding of `oscOn`. -/
theorem oscOn_def [PseudoMetricSpace E] (f : ℝ → E) (s : Set ℝ) :
    oscOn f s = Metric.diam (f '' s) := by rfl

/-- Extended oscillation on the empty set is `0`. -/
@[simp, grind =] theorem eOscOn_empty [PseudoEMetricSpace E] (f : ℝ → E) :
    eOscOn f ∅ = 0 := by
  simp [eOscOn_def]

/-- Real oscillation on the empty set is `0`. -/
@[simp, grind =] theorem oscOn_empty [PseudoMetricSpace E] (f : ℝ → E) :
    oscOn f ∅ = 0 := by
  simp [oscOn_def]

/-- Extended oscillation on a singleton set is `0`. -/
@[simp, grind =] theorem eOscOn_singleton [PseudoEMetricSpace E] (f : ℝ → E) (x : ℝ) :
    eOscOn f {x} = 0 := by
  simp [eOscOn_def]

/-- Real oscillation on a singleton set is `0`. -/
@[simp, grind =] theorem oscOn_singleton [PseudoMetricSpace E] (f : ℝ → E) (x : ℝ) :
    oscOn f {x} = 0 := by
  simp [oscOn_def]

/-- Extended oscillation on a subsingleton set is `0`. -/
theorem eOscOn_subsingleton [PseudoEMetricSpace E] (f : ℝ → E) {s : Set ℝ} (hs : s.Subsingleton) :
    eOscOn f s = 0 :=
  Metric.ediam_subsingleton (hs.image f)

/-- Real oscillation on a subsingleton set is `0`. -/
theorem oscOn_subsingleton [PseudoMetricSpace E] (f : ℝ → E) {s : Set ℝ} (hs : s.Subsingleton) :
    oscOn f s = 0 :=
  Metric.diam_subsingleton (hs.image f)

/-- Real oscillation is always nonnegative. -/
theorem oscOn_nonneg [PseudoMetricSpace E] (f : ℝ → E) (s : Set ℝ) : 0 ≤ oscOn f s :=
  Metric.diam_nonneg

/-- Real oscillation equals `(eOscOn f s).toReal`. -/
theorem oscOn_eq_toReal_eOscOn [PseudoMetricSpace E] (f : ℝ → E) (s : Set ℝ) :
    oscOn f s = (eOscOn f s).toReal := by rfl

/-- For a bounded image `f '' s`, `ENNReal.ofReal (oscOn f s) = eOscOn f s`. -/
theorem ofReal_oscOn [PseudoMetricSpace E] {f : ℝ → E} {s : Set ℝ}
    (hb : Bornology.IsBounded (f '' s)) : ENNReal.ofReal (oscOn f s) = eOscOn f s :=
  ENNReal.ofReal_toReal hb.ediam_ne_top

/-- Extended oscillation is monotone with respect to domain inclusion. -/
theorem eOscOn_mono [PseudoEMetricSpace E] (f : ℝ → E) {s t : Set ℝ} (hst : s ⊆ t) :
    eOscOn f s ≤ eOscOn f t :=
  Metric.ediam_mono (image_mono hst)

/-- Characterization of `eOscOn f s ≤ d` via pairwise `edist` bounds on `s`. -/
theorem eOscOn_le_iff [PseudoEMetricSpace E] {f : ℝ → E} {s : Set ℝ} {d : ℝ≥0∞} :
    eOscOn f s ≤ d ↔ ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) ≤ d := by
  simp only [eOscOn_def, Metric.ediam_image_le_iff]

/-- Pairwise extended distance on `s` is bounded by `eOscOn f s`. -/
theorem edist_le_eOscOn [PseudoEMetricSpace E] {f : ℝ → E} {s : Set ℝ} {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) : edist (f x) (f y) ≤ eOscOn f s :=
  Metric.edist_le_ediam_of_mem (mem_image_of_mem f hx) (mem_image_of_mem f hy)

/-- On a bounded image `f '' s`, pairwise distance on `s` is bounded by `oscOn f s`. -/
theorem dist_le_oscOn [PseudoMetricSpace E] {f : ℝ → E} {s : Set ℝ}
    (hb : Bornology.IsBounded (f '' s)) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    dist (f x) (f y) ≤ oscOn f s :=
  Metric.dist_le_diam_of_mem hb (mem_image_of_mem f hx) (mem_image_of_mem f hy)

/-- Upper bound for `oscOn f s` from a nonnegative pointwise oscillation bound. -/
theorem oscOn_le_of_forall_dist_le [PseudoMetricSpace E] {f : ℝ → E} {s : Set ℝ} {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C) : oscOn f s ≤ C :=
  Metric.diam_le_of_forall_dist_le hC0 (forall_mem_image.mpr fun x hx ↦
    forall_mem_image.mpr fun y hy ↦ hC x hx y hy)

/-- Characterization of `oscOn f s` as the supremum of pairwise distances on a nonempty bounded
image. -/
theorem oscOn_eq_sSup [PseudoMetricSpace E] {f : ℝ → E} {s : Set ℝ}
    (hs : (f '' s).Nonempty) (hb : Bornology.IsBounded (f '' s)) :
    oscOn f s = sSup (Set.image2 (fun x y ↦ dist (f x) (f y)) s s) := by
  have hs' : s.Nonempty := hs.of_image
  have hne : (Set.image2 (fun x y ↦ dist (f x) (f y)) s s).Nonempty := by
    obtain ⟨x, hx⟩ := hs'
    exact ⟨dist (f x) (f x), Set.mem_image2_of_mem hx hx⟩
  have hbdd : BddAbove (Set.image2 (fun x y ↦ dist (f x) (f y)) s s) := by
    refine ⟨oscOn f s, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact dist_le_oscOn hb hx hy
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le_of_nonempty hs ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact le_csSup hbdd (Set.mem_image2_of_mem hx hy)
  · refine csSup_le hne ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact dist_le_oscOn hb hx hy

end Oscillation

section IntervalVariation

variable {E : Type*} [PseudoEMetricSpace E]

/-- A finite family of closed intervals `[q.1, q.2]` contained in `[a, b]` whose open interiors
are pairwise disjoint. -/
def IsNonOverlappingIccFamily (a b : ℝ) (ℐ : Finset (ℝ × ℝ)) : Prop :=
  (∀ q ∈ ℐ, a ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ b) ∧
    ∀ q₁ ∈ ℐ, ∀ q₂ ∈ ℐ, q₁ ≠ q₂ → Disjoint (Set.Ioo q₁.1 q₁.2) (Set.Ioo q₂.1 q₂.2)

/-- Explicit unfolding of `IsNonOverlappingIccFamily`. -/
theorem isNonOverlappingIccFamily_iff (a b : ℝ) (ℐ : Finset (ℝ × ℝ)) :
    IsNonOverlappingIccFamily a b ℐ ↔
      (∀ q ∈ ℐ, a ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ b) ∧
        ∀ q₁ ∈ ℐ, ∀ q₂ ∈ ℐ, q₁ ≠ q₂ → Disjoint (Set.Ioo q₁.1 q₁.2) (Set.Ioo q₂.1 q₂.2) :=
  Iff.rfl

/-- Extended oscillation-based $p$-variation of `f : ℝ → E` over non-overlapping closed subintervals
of `[a, b]`. -/
noncomputable def eIntervalPVar (p : ℝ) (f : ℝ → E) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ (ℐ : Finset (ℝ × ℝ)) (_ : IsNonOverlappingIccFamily a b ℐ),
    ∑ q ∈ ℐ, eOscOn f (Set.Icc q.1 q.2) ^ p

/-- Explicit unfolding of `eIntervalPVar`. -/
theorem eIntervalPVar_def (p : ℝ) (f : ℝ → E) (a b : ℝ) :
    eIntervalPVar p f a b =
      ⨆ (ℐ : Finset (ℝ × ℝ)) (_ : IsNonOverlappingIccFamily a b ℐ),
        ∑ q ∈ ℐ, eOscOn f (Set.Icc q.1 q.2) ^ p := by rfl

/-- Real oscillation-based $p$-variation `(eIntervalPVar p f a b).toReal ^ (1 / p)` over
non-overlapping closed subintervals of `[a, b]`. -/
noncomputable def intervalPVar (p : ℝ) (f : ℝ → E) (a b : ℝ) : ℝ :=
  (eIntervalPVar p f a b).toReal ^ (1 / p)

/-- Explicit unfolding of `intervalPVar`. -/
theorem intervalPVar_def (p : ℝ) (f : ℝ → E) (a b : ℝ) :
    intervalPVar p f a b = (eIntervalPVar p f a b).toReal ^ (1 / p) := by rfl

/-- A finite family of setwise pairwise disjoint intervals contained in `[a, b]`. -/
def IsDisjointIntervalFamily (a b : ℝ) (ℐ : Finset (Set ℝ)) : Prop :=
  (∀ I ∈ ℐ, I ⊆ Set.Icc a b ∧ I.OrdConnected) ∧ (ℐ : Set (Set ℝ)).PairwiseDisjoint id

/-- Explicit unfolding of `IsDisjointIntervalFamily`. -/
theorem isDisjointIntervalFamily_iff (a b : ℝ) (ℐ : Finset (Set ℝ)) :
    IsDisjointIntervalFamily a b ℐ ↔
      (∀ I ∈ ℐ, I ⊆ Set.Icc a b ∧ I.OrdConnected) ∧ (ℐ : Set (Set ℝ)).PairwiseDisjoint id :=
  Iff.rfl

/-- Extended oscillation-based $p$-variation of `f : ℝ → E` over setwise pairwise disjoint
subintervals of `[a, b]`. -/
noncomputable def eDisjointIntervalPVar (p : ℝ) (f : ℝ → E) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ (ℐ : Finset (Set ℝ)) (_ : IsDisjointIntervalFamily a b ℐ),
    ∑ I ∈ ℐ, eOscOn f I ^ p

/-- Explicit unfolding of `eDisjointIntervalPVar`. -/
theorem eDisjointIntervalPVar_def (p : ℝ) (f : ℝ → E) (a b : ℝ) :
    eDisjointIntervalPVar p f a b =
      ⨆ (ℐ : Finset (Set ℝ)) (_ : IsDisjointIntervalFamily a b ℐ),
        ∑ I ∈ ℐ, eOscOn f I ^ p := by rfl

/-- Real oscillation-based $p$-variation `(eDisjointIntervalPVar p f a b).toReal ^ (1 / p)` over
setwise pairwise disjoint subintervals of `[a, b]`. -/
noncomputable def disjointIntervalPVar (p : ℝ) (f : ℝ → E) (a b : ℝ) : ℝ :=
  (eDisjointIntervalPVar p f a b).toReal ^ (1 / p)

/-- Explicit unfolding of `disjointIntervalPVar`. -/
theorem disjointIntervalPVar_def (p : ℝ) (f : ℝ → E) (a b : ℝ) :
    disjointIntervalPVar p f a b = (eDisjointIntervalPVar p f a b).toReal ^ (1 / p) := by rfl

private lemma eOscOn_rpow_le_ePVariationOn {p : ℝ} (hp : 0 < p) (f : ℝ → E) (s : Set ℝ) :
    eOscOn f s ^ p ≤ ePVariationOn p f s := by
  have hle : eOscOn f s ≤ ePVariationOn p f s ^ (1 / p) := by
    rw [eOscOn_le_iff]
    intro x hx y hy
    have h1 : edist (f x) (f y) ^ p ≤ ePVariationOn p f s := edist_rpow_le_ePVariationOn hx hy
    have h2 := ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hp.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at h2
  have hpow := ENNReal.rpow_le_rpow hle hp.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hpow

private lemma sum_eOscOn_Icc_rpow_le_ePVariationOn_aux {p : ℝ} (hp : 0 < p) (f : ℝ → E) (a : ℝ) :
    ∀ (n : ℕ) (b : ℝ) (ℐ : Finset (ℝ × ℝ)),
      ℐ.card = n →
      IsNonOverlappingIccFamily a b ℐ →
      (∀ q ∈ ℐ, q.1 < q.2) →
      ∑ q ∈ ℐ, eOscOn f (Set.Icc q.1 q.2) ^ p ≤ ePVariationOn p f (Set.Icc a b) := by
  intro n
  induction n with
  | zero =>
    intro b ℐ hcard _ _
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
    exact bot_le
  | succ n ih =>
    intro b ℐ hcard hℐ hlt
    have hne : ℐ.Nonempty := Finset.card_pos.mp (by omega)
    let S : Finset ℝ := ℐ.image Prod.fst
    have hSne : S.Nonempty := hne.image Prod.fst
    let c : ℝ := S.max' hSne
    have hc_mem : c ∈ S := Finset.max'_mem S hSne
    obtain ⟨q₀, hq₀_mem, hq₀_fst⟩ := Finset.mem_image.mp hc_mem
    have hq₀_bounds := hℐ.1 q₀ hq₀_mem
    have hq₀_lt : q₀.1 < q₀.2 := hlt q₀ hq₀_mem
    have hac : a ≤ c := hq₀_fst ▸ hq₀_bounds.1
    have hcb : c ≤ b := hq₀_fst ▸ hq₀_bounds.2.1.trans hq₀_bounds.2.2
    have h_erase_bounds : ∀ q ∈ ℐ.erase q₀, a ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ c := by
      intro q hq
      obtain ⟨hq_ne, hq_mem⟩ := Finset.mem_erase.mp hq
      have hqb := hℐ.1 q hq_mem
      have hq_fst_le : q.1 ≤ c := Finset.le_max' S q.1 (Finset.mem_image_of_mem Prod.fst hq_mem)
      have hdisj : Disjoint (Set.Ioo q.1 q.2) (Set.Ioo q₀.1 q₀.2) :=
        hℐ.2 q hq_mem q₀ hq₀_mem hq_ne
      have hq_snd_le : q.2 ≤ c := by
        by_contra hgt
        push Not at hgt
        rw [← hq₀_fst] at hgt hq_fst_le
        let m : ℝ := (q₀.1 + min q.2 q₀.2) / 2
        have hm_lt : m < min q.2 q₀.2 := by dsimp only [m]; linarith [lt_min hgt hq₀_lt]
        have hq₀_lt_m : q₀.1 < m := by dsimp only [m]; linarith [lt_min hgt hq₀_lt]
        have hm1 : m ∈ Set.Ioo q.1 q.2 :=
          ⟨hq_fst_le.trans_lt hq₀_lt_m, hm_lt.trans_le (min_le_left _ _)⟩
        have hm2 : m ∈ Set.Ioo q₀.1 q₀.2 := ⟨hq₀_lt_m, hm_lt.trans_le (min_le_right _ _)⟩
        exact Set.disjoint_left.mp hdisj hm1 hm2
      exact ⟨hqb.1, hqb.2.1, hq_snd_le⟩
    have hℐ_erase : IsNonOverlappingIccFamily a c (ℐ.erase q₀) :=
      ⟨h_erase_bounds, fun q₁ h₁ q₂ h₂ hne' ↦
        hℐ.2 q₁ (Finset.mem_of_mem_erase h₁) q₂ (Finset.mem_of_mem_erase h₂) hne'⟩
    have hcard_erase : (ℐ.erase q₀).card = n := by
      rw [Finset.card_erase_of_mem hq₀_mem, hcard, Nat.add_sub_cancel]
    have hIH := ih c (ℐ.erase q₀) hcard_erase hℐ_erase fun q hq ↦
      hlt q (Finset.mem_of_mem_erase hq)
    have hq₀_sub : Set.Icc q₀.1 q₀.2 ⊆ Set.Icc c b :=
      Set.Icc_subset_Icc hq₀_fst.symm.le hq₀_bounds.2.2
    have hq₀_le : eOscOn f (Set.Icc q₀.1 q₀.2) ^ p ≤ ePVariationOn p f (Set.Icc c b) :=
      (eOscOn_rpow_le_ePVariationOn hp f _).trans (ePVariationOn.mono f hq₀_sub)
    calc ∑ q ∈ ℐ, eOscOn f (Set.Icc q.1 q.2) ^ p
        = eOscOn f (Set.Icc q₀.1 q₀.2) ^ p + ∑ q ∈ ℐ.erase q₀, eOscOn f (Set.Icc q.1 q.2) ^ p :=
          (Finset.add_sum_erase ℐ (fun q ↦ eOscOn f (Set.Icc q.1 q.2) ^ p) hq₀_mem).symm
      _ ≤ ePVariationOn p f (Set.Icc c b) + ePVariationOn p f (Set.Icc a c) :=
          add_le_add hq₀_le hIH
      _ = ePVariationOn p f (Set.Icc a c) + ePVariationOn p f (Set.Icc c b) := add_comm _ _
      _ ≤ ePVariationOn p f (Set.Icc a b) := ePVariationOn_Icc_add_Icc_le f hac hcb

/-- Exact equivalence between non-overlapping closed-interval oscillation $p$-variation and
`ePVariationOn` for `0 < p`. -/
theorem eIntervalPVar_eq_ePVariationOn {p : ℝ} (hp : 0 < p) (f : ℝ → E) (a b : ℝ) :
    eIntervalPVar p f a b = ePVariationOn p f (Set.Icc a b) := by
  refine le_antisymm ?_ ?_
  · rw [eIntervalPVar_def]
    refine iSup₂_le fun ℐ hℐ ↦ ?_
    let ℐ' : Finset (ℝ × ℝ) := ℐ.filter fun q ↦ q.1 < q.2
    have hzero : ∑ q ∈ ℐ.filter (fun q ↦ ¬ q.1 < q.2), eOscOn f (Set.Icc q.1 q.2) ^ p = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [Finset.mem_filter] at hq
      have heq : q.1 = q.2 := le_antisymm (hℐ.1 q hq.1).2.1 (le_of_not_gt hq.2)
      rw [heq, Set.Icc_self, eOscOn_singleton, ENNReal.zero_rpow_of_pos hp]
    have hsum_eq : ∑ q ∈ ℐ, eOscOn f (Set.Icc q.1 q.2) ^ p =
        ∑ q ∈ ℐ', eOscOn f (Set.Icc q.1 q.2) ^ p := by
      rw [← Finset.sum_filter_add_sum_filter_not ℐ (fun q ↦ q.1 < q.2), hzero, add_zero]
    rw [hsum_eq]
    have hℐ' : IsNonOverlappingIccFamily a b ℐ' :=
      ⟨fun q hq ↦ hℐ.1 q (Finset.mem_filter.mp hq).1,
        fun q₁ h₁ q₂ h₂ hne ↦
          hℐ.2 q₁ (Finset.mem_filter.mp h₁).1 q₂ (Finset.mem_filter.mp h₂).1 hne⟩
    exact sum_eOscOn_Icc_rpow_le_ePVariationOn_aux hp f a ℐ'.card b ℐ' rfl hℐ' fun q hq ↦
      (Finset.mem_filter.mp hq).2
  · rw [ePVariationOn_eq_strictMonoOn hp f (Set.Icc a b)]
    refine iSup_le fun ⟨n, u, hu_strict, hu_mem⟩ ↦ ?_
    let g : ℕ → ℝ × ℝ := fun i ↦ (u i, u (i + 1))
    let ℐ : Finset (ℝ × ℝ) := (Finset.range n).image g
    have hinj : Set.InjOn g (Finset.range n) := by
      intro i hi j hj hij
      rw [Finset.coe_range, Set.mem_Iio] at hi hj
      exact hu_strict.injOn (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr hj.le) (congrArg Prod.fst hij)
    have hℐ : IsNonOverlappingIccFamily a b ℐ := by
      refine ⟨?_, ?_⟩
      · intro q hq
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
        rw [Finset.mem_range] at hi
        exact ⟨(hu_mem i (Set.mem_Iic.mpr hi.le)).1,
          (hu_strict (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr hi) (Nat.lt_succ_self i)).le,
          (hu_mem (i + 1) (Set.mem_Iic.mpr hi)).2⟩
      · intro q₁ h₁ q₂ h₂ hne
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h₂
        rw [Finset.mem_range] at hi hj
        have hij : i ≠ j := fun h ↦ hne (congrArg g h)
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · have hle : u (i + 1) ≤ u j := by
            rcases eq_or_lt_of_le (Nat.add_one_le_iff.mpr hlt) with heq | hlt'
            · rw [heq]
            · exact (hu_strict (Set.mem_Iic.mpr hi) (Set.mem_Iic.mpr hj.le) hlt').le
          exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
            not_le_of_gt (hx₁.2.trans_le hle) hx₂.1.le
        · have hle : u (j + 1) ≤ u i := by
            rcases eq_or_lt_of_le (Nat.add_one_le_iff.mpr hlt) with heq | hlt'
            · rw [heq]
            · exact (hu_strict (Set.mem_Iic.mpr hj) (Set.mem_Iic.mpr hi.le) hlt').le
          exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
            not_le_of_gt (hx₂.2.trans_le hle) hx₁.1.le
    calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ p
        ≤ ∑ i ∈ Finset.range n, eOscOn f (Set.Icc (u i) (u (i + 1))) ^ p := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hle : u i ≤ u (i + 1) :=
            (hu_strict (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr hi) (Nat.lt_succ_self i)).le
          exact ENNReal.rpow_le_rpow (edist_le_eOscOn (Set.right_mem_Icc.mpr hle)
            (Set.left_mem_Icc.mpr hle)) hp.le
      _ = ∑ q ∈ ℐ, eOscOn f (Set.Icc q.1 q.2) ^ p :=
          (Finset.sum_image (f := fun q : ℝ × ℝ ↦ eOscOn f (Set.Icc q.1 q.2) ^ p) hinj).symm
      _ ≤ eIntervalPVar p f a b :=
          le_iSup₂ (f := fun (ℐ : Finset (ℝ × ℝ)) (_ : IsNonOverlappingIccFamily a b ℐ) ↦
            ∑ q ∈ ℐ, eOscOn f (Set.Icc q.1 q.2) ^ p) ℐ hℐ

/-- Exact equality between real interval-family $p$-variation and `pVariationSeminorm` (`0 < p`). -/
theorem intervalPVar_eq_pVariationSeminorm {p : ℝ} (hp : 0 < p) (f : ℝ → E) (a b : ℝ) :
    intervalPVar p f a b = pVariationSeminorm p f (Set.Icc a b) := by
  rw [intervalPVar_def, pVariationSeminorm_def, eIntervalPVar_eq_ePVariationOn hp]

/-- Any finite disjoint interval family oscillation $p$-sum is bounded by `ePVariationOn`
(`0 < p`). -/
theorem eDisjointIntervalPVar_le_ePVariationOn {p : ℝ} (hp : 0 < p) (f : ℝ → E) (a b : ℝ) :
    eDisjointIntervalPVar p f a b ≤ ePVariationOn p f (Set.Icc a b) := by
  classical
  rw [← eIntervalPVar_eq_ePVariationOn hp f a b, eDisjointIntervalPVar_def]
  refine iSup₂_le fun ℐ hℐ ↦ ?_
  let ℐ' : Finset (Set ℝ) := ℐ.filter fun I ↦ I.Nontrivial
  have hzero : ∑ I ∈ ℐ.filter (fun I ↦ ¬ I.Nontrivial), eOscOn f I ^ p = 0 := by
    refine Finset.sum_eq_zero fun I hI ↦ ?_
    rw [Finset.mem_filter] at hI
    rw [eOscOn_subsingleton f (Set.not_nontrivial_iff.mp hI.2), ENNReal.zero_rpow_of_pos hp]
  have hsum_eq : ∑ I ∈ ℐ, eOscOn f I ^ p = ∑ I ∈ ℐ', eOscOn f I ^ p := by
    rw [← Finset.sum_filter_add_sum_filter_not ℐ (fun I ↦ I.Nontrivial), hzero, add_zero]
  rw [hsum_eq]
  let φ : Set ℝ → ℝ × ℝ := fun I ↦ (sInf I, sSup I)
  have hIoo_sub : ∀ I ∈ ℐ', Set.Ioo (sInf I) (sSup I) ⊆ I := by
    intro I hI z hz
    have hI_mem := (Finset.mem_filter.mp hI).1
    have hI_nt : I.Nontrivial := (Finset.mem_filter.mp hI).2
    have hI_sub : I ⊆ Set.Icc a b := (hℐ.1 I hI_mem).1
    have hbb : BddBelow I := ⟨a, fun _ hx ↦ (hI_sub hx).1⟩
    have hba : BddAbove I := ⟨b, fun _ hx ↦ (hI_sub hx).2⟩
    obtain ⟨u, hu, huz⟩ := (csInf_lt_iff hbb hI_nt.nonempty).mp hz.1
    obtain ⟨v, hv, hzv⟩ := (lt_csSup_iff hba hI_nt.nonempty).mp hz.2
    exact (hℐ.1 I hI_mem).2.out hu hv ⟨huz.le, hzv.le⟩
  have hI_lt : ∀ I ∈ ℐ', sInf I < sSup I := by
    intro I hI
    have hI_mem := (Finset.mem_filter.mp hI).1
    have hI_sub : I ⊆ Set.Icc a b := (hℐ.1 I hI_mem).1
    have hbb : BddBelow I := ⟨a, fun _ hx ↦ (hI_sub hx).1⟩
    have hba : BddAbove I := ⟨b, fun _ hx ↦ (hI_sub hx).2⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := (Finset.mem_filter.mp hI).2
    rcases lt_or_gt_of_ne hxy with h | h
    · exact (csInf_le hbb hx).trans_lt (h.trans_le (le_csSup hba hy))
    · exact (csInf_le hbb hy).trans_lt (h.trans_le (le_csSup hba hx))
  have hinj : Set.InjOn φ (ℐ' : Set (Set ℝ)) := by
    intro I₁ h₁ I₂ h₂ hφ
    by_contra hne
    have hdisj : Disjoint I₁ I₂ :=
      hℐ.2 (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne
    have hlt1 : sInf I₁ < sSup I₁ := hI_lt I₁ h₁
    let m : ℝ := (sInf I₁ + sSup I₁) / 2
    have hm1 : m ∈ I₁ := hIoo_sub I₁ h₁ ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
    have hm2 : m ∈ I₂ := by
      have h1' : sInf I₁ = sInf I₂ := congrArg Prod.fst hφ
      have h2' : sSup I₁ = sSup I₂ := congrArg Prod.snd hφ
      exact hIoo_sub I₂ h₂ ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
    exact Set.disjoint_left.mp hdisj hm1 hm2
  let 𝒥 : Finset (ℝ × ℝ) := ℐ'.image φ
  have h𝒥 : IsNonOverlappingIccFamily a b 𝒥 := by
    refine ⟨?_, ?_⟩
    · intro q hq
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hq
      have hI_mem := (Finset.mem_filter.mp hI).1
      have hI_sub : I ⊆ Set.Icc a b := (hℐ.1 I hI_mem).1
      have hI_ne : I.Nonempty := (Finset.mem_filter.mp hI).2.nonempty
      exact ⟨le_csInf hI_ne fun _ hx ↦ (hI_sub hx).1, (hI_lt I hI).le,
        csSup_le hI_ne fun _ hx ↦ (hI_sub hx).2⟩
    · intro q₁ h₁ q₂ h₂ hne
      obtain ⟨I₁, hI₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨I₂, hI₂, rfl⟩ := Finset.mem_image.mp h₂
      have hIne : I₁ ≠ I₂ := fun h ↦ hne (congrArg φ h)
      have hdisj : Disjoint I₁ I₂ :=
        hℐ.2 (Finset.mem_filter.mp hI₁).1 (Finset.mem_filter.mp hI₂).1 hIne
      exact hdisj.mono (hIoo_sub I₁ hI₁) (hIoo_sub I₂ hI₂)
  calc ∑ I ∈ ℐ', eOscOn f I ^ p
      ≤ ∑ I ∈ ℐ', eOscOn f (Set.Icc (sInf I) (sSup I)) ^ p := by
        refine Finset.sum_le_sum fun I hI ↦ ?_
        have hI_sub : I ⊆ Set.Icc a b := (hℐ.1 I (Finset.mem_filter.mp hI).1).1
        have hbb : BddBelow I := ⟨a, fun _ hx ↦ (hI_sub hx).1⟩
        have hba : BddAbove I := ⟨b, fun _ hx ↦ (hI_sub hx).2⟩
        exact ENNReal.rpow_le_rpow
          (eOscOn_mono f fun x hx ↦ ⟨csInf_le hbb hx, le_csSup hba hx⟩) hp.le
    _ = ∑ q ∈ 𝒥, eOscOn f (Set.Icc q.1 q.2) ^ p :=
        (Finset.sum_image (f := fun q : ℝ × ℝ ↦ eOscOn f (Set.Icc q.1 q.2) ^ p) hinj).symm
    _ ≤ eIntervalPVar p f a b :=
        le_iSup₂ (f := fun (𝒥 : Finset (ℝ × ℝ)) (_ : IsNonOverlappingIccFamily a b 𝒥) ↦
          ∑ q ∈ 𝒥, eOscOn f (Set.Icc q.1 q.2) ^ p) 𝒥 h𝒥

private lemma sum_strictMono_subset_le_eDisjointIntervalPVar {p : ℝ} (hp : 0 < p) (f : ℝ → E)
    {a b : ℝ} {n : ℕ} {u : ℕ → ℝ} (hu_strict : StrictMonoOn u (Set.Iic n))
    (hu_mem : ∀ i ∈ Set.Iic n, u i ∈ Set.Icc a b) {S : Finset ℕ} (hS : S ⊆ Finset.range n)
    (hgap : ∀ i ∈ S, ∀ j ∈ S, i < j → i + 1 < j) :
    ∑ i ∈ S, edist (f (u (i + 1))) (f (u i)) ^ p ≤ eDisjointIntervalPVar p f a b := by
  classical
  let g : ℕ → Set ℝ := fun i ↦ Set.Icc (u i) (u (i + 1))
  let ℐ : Finset (Set ℝ) := S.image g
  have hdisj_of_lt : ∀ i ∈ S, ∀ j ∈ S, i < j → Disjoint (g i) (g j) := by
    intro i hi j hj hij
    have hi1 : i + 1 ∈ Set.Iic n := Set.mem_Iic.mpr (Finset.mem_range.mp (hS hi))
    have hj0 : j ∈ Set.Iic n := Set.mem_Iic.mpr (Finset.mem_range.mp (hS hj)).le
    have hlt : u (i + 1) < u j := hu_strict hi1 hj0 (hgap i hi j hj hij)
    exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ not_le_of_gt hlt (hx₂.1.trans hx₁.2)
  have hinj : Set.InjOn g (S : Set ℕ) := by
    intro i hi j hj hij
    by_contra hne
    have hi_mem := Finset.mem_range.mp (hS hi)
    have hle : u i ≤ u (i + 1) :=
      (hu_strict (Set.mem_Iic.mpr hi_mem.le) (Set.mem_Iic.mpr hi_mem) (Nat.lt_succ_self i)).le
    have hmem : u i ∈ g i := Set.left_mem_Icc.mpr hle
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Set.disjoint_left.mp (hdisj_of_lt i hi j hj hlt) hmem (hij ▸ hmem)
    · exact Set.disjoint_left.mp (hdisj_of_lt j hj i hi hlt) (hij ▸ hmem) hmem
  have hℐ : IsDisjointIntervalFamily a b ℐ := by
    refine ⟨?_, ?_⟩
    · intro I hI
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hI
      have hi_mem := Finset.mem_range.mp (hS hi)
      exact ⟨Set.Icc_subset_Icc (hu_mem i (Set.mem_Iic.mpr hi_mem.le)).1
        (hu_mem (i + 1) (Set.mem_Iic.mpr hi_mem)).2, Set.ordConnected_Icc⟩
    · intro I₁ h₁ I₂ h₂ hne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h₂
      have hij : i ≠ j := fun h ↦ hne (congrArg g h)
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact hdisj_of_lt i hi j hj hlt
      · exact (hdisj_of_lt j hj i hi hlt).symm
  calc ∑ i ∈ S, edist (f (u (i + 1))) (f (u i)) ^ p
      ≤ ∑ i ∈ S, eOscOn f (g i) ^ p := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_mem := Finset.mem_range.mp (hS hi)
        have hle : u i ≤ u (i + 1) :=
          (hu_strict (Set.mem_Iic.mpr hi_mem.le) (Set.mem_Iic.mpr hi_mem) (Nat.lt_succ_self i)).le
        exact ENNReal.rpow_le_rpow (edist_le_eOscOn (Set.right_mem_Icc.mpr hle)
          (Set.left_mem_Icc.mpr hle)) hp.le
    _ = ∑ I ∈ ℐ, eOscOn f I ^ p :=
        (Finset.sum_image (f := fun I : Set ℝ ↦ eOscOn f I ^ p) hinj).symm
    _ ≤ eDisjointIntervalPVar p f a b :=
        le_iSup₂ (f := fun (ℐ : Finset (Set ℝ)) (_ : IsDisjointIntervalFamily a b ℐ) ↦
          ∑ I ∈ ℐ, eOscOn f I ^ p) ℐ hℐ

/-- Universal factor-`2` upper bound of `ePVariationOn` by `eDisjointIntervalPVar` (`0 < p`),
obtained by splitting monotone chains into even and odd steps. -/
theorem ePVariationOn_le_two_mul_eDisjointIntervalPVar {p : ℝ} (hp : 0 < p) (f : ℝ → E)
    (a b : ℝ) : ePVariationOn p f (Set.Icc a b) ≤ 2 * eDisjointIntervalPVar p f a b := by
  rw [ePVariationOn_eq_strictMonoOn hp f (Set.Icc a b)]
  refine iSup_le fun ⟨n, u, hu_strict, hu_mem⟩ ↦ ?_
  let E_idx : Finset ℕ := (Finset.range n).filter fun i ↦ i % 2 = 0
  let O_idx : Finset ℕ := (Finset.range n).filter fun i ↦ i % 2 = 1
  have hpart : Finset.range n = E_idx ∪ O_idx := by
    ext i
    simp only [E_idx, O_idx, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    omega
  have hdisj : Disjoint E_idx O_idx := by
    rw [Finset.disjoint_left]
    intro i hi ho
    simp only [E_idx, O_idx, Finset.mem_filter] at hi ho
    omega
  have hE : ∑ i ∈ E_idx, edist (f (u (i + 1))) (f (u i)) ^ p ≤ eDisjointIntervalPVar p f a b :=
    sum_strictMono_subset_le_eDisjointIntervalPVar hp f hu_strict hu_mem
      (Finset.filter_subset _ _) fun i hi j hj hij ↦ by
        simp only [E_idx, Finset.mem_filter] at hi hj
        omega
  have hO : ∑ i ∈ O_idx, edist (f (u (i + 1))) (f (u i)) ^ p ≤ eDisjointIntervalPVar p f a b :=
    sum_strictMono_subset_le_eDisjointIntervalPVar hp f hu_strict hu_mem
      (Finset.filter_subset _ _) fun i hi j hj hij ↦ by
        simp only [O_idx, Finset.mem_filter] at hi hj
        omega
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ p
      = ∑ i ∈ E_idx, edist (f (u (i + 1))) (f (u i)) ^ p +
          ∑ i ∈ O_idx, edist (f (u (i + 1))) (f (u i)) ^ p := by
        rw [hpart, Finset.sum_union hdisj]
    _ ≤ eDisjointIntervalPVar p f a b + eDisjointIntervalPVar p f a b := add_le_add hE hO
    _ = 2 * eDisjointIntervalPVar p f a b := (two_mul _).symm

/-- For all `f : ℝ → E` and `0 < p`, finiteness of `eDisjointIntervalPVar` is equivalent to
`HasFinitePVariationOn p f (Set.Icc a b)`. -/
theorem eDisjointIntervalPVar_ne_top_iff_hasFinitePVariationOn {p : ℝ} (hp : 0 < p) (f : ℝ → E)
    (a b : ℝ) : eDisjointIntervalPVar p f a b ≠ ⊤ ↔ HasFinitePVariationOn p f (Set.Icc a b) := by
  rw [hasFinitePVariationOn_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top h)
      (ePVariationOn_le_two_mul_eDisjointIntervalPVar hp f a b)
  · exact ne_top_of_le_ne_top h (eDisjointIntervalPVar_le_ePVariationOn hp f a b)

/-- For continuous functions on `[a, b]` and `0 < p`, `eDisjointIntervalPVar` coincides exactly
with `ePVariationOn`. -/
theorem eDisjointIntervalPVar_eq_ePVariationOn_of_continuousOn {p : ℝ} (hp : 0 < p) {f : ℝ → E}
    {a b : ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    eDisjointIntervalPVar p f a b = ePVariationOn p f (Set.Icc a b) := by
  classical
  refine le_antisymm (eDisjointIntervalPVar_le_ePVariationOn hp f a b) ?_
  rw [ePVariationOn_eq_strictMonoOn hp f (Set.Icc a b)]
  refine iSup_le fun ⟨n, u, hu_strict, hu_mem⟩ ↦ ?_
  let g : ℕ → Set ℝ := fun i ↦ Set.Ico (u i) (u (i + 1))
  let ℐ : Finset (Set ℝ) := (Finset.range n).image g
  have hdisj_lt : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, i < j → Disjoint (g i) (g j) := by
    intro i hi j hj hij
    rw [Finset.mem_range] at hi hj
    have hle : u (i + 1) ≤ u j := by
      rcases eq_or_lt_of_le (Nat.add_one_le_iff.mpr hij) with heq | hlt'
      · rw [heq]
      · exact (hu_strict (Set.mem_Iic.mpr hi) (Set.mem_Iic.mpr hj.le) hlt').le
    exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ not_le_of_gt (hx₁.2.trans_le hle) hx₂.1
  have hinj : Set.InjOn g (Finset.range n : Set ℕ) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    by_contra hne
    have hlt_u : u i < u (i + 1) :=
      hu_strict (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr hi) (Nat.lt_succ_self i)
    have hmem : u i ∈ g i := Set.left_mem_Ico.mpr hlt_u
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Set.disjoint_left.mp
        (hdisj_lt i (Finset.mem_range.mpr hi) j (Finset.mem_range.mpr hj) hlt) hmem (hij ▸ hmem)
    · exact Set.disjoint_left.mp
        (hdisj_lt j (Finset.mem_range.mpr hj) i (Finset.mem_range.mpr hi) hlt) (hij ▸ hmem) hmem
  have hℐ : IsDisjointIntervalFamily a b ℐ := by
    refine ⟨?_, ?_⟩
    · intro I hI
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hI
      rw [Finset.mem_range] at hi
      exact ⟨Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc
        (hu_mem i (Set.mem_Iic.mpr hi.le)).1 (hu_mem (i + 1) (Set.mem_Iic.mpr hi)).2),
        Set.ordConnected_Ico⟩
    · intro I₁ h₁ I₂ h₂ hne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h₂
      have hij : i ≠ j := fun h ↦ hne (congrArg g h)
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact hdisj_lt i hi j hj hlt
      · exact (hdisj_lt j hj i hi hlt).symm
  have hterm : ∀ i ∈ Finset.range n,
      edist (f (u (i + 1))) (f (u i)) ^ p ≤ eOscOn f (g i) ^ p := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hlt_u : u i < u (i + 1) :=
      hu_strict (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr hi) (Nat.lt_succ_self i)
    have hgi_mem : g i ∈ 𝓝[<] (u (i + 1)) := Ico_mem_nhdsLT hlt_u
    have hgi_sub : g i ⊆ Set.Icc a b :=
      Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc
        (hu_mem i (Set.mem_Iic.mpr hi.le)).1 (hu_mem (i + 1) (Set.mem_Iic.mpr hi)).2)
    have hle_nhds : 𝓝[<] (u (i + 1)) ≤ 𝓝[Set.Icc a b] (u (i + 1)) :=
      le_inf nhdsWithin_le_nhds
        (Filter.le_principal_iff.mpr (Filter.mem_of_superset hgi_mem hgi_sub))
    have htend_f : Tendsto f (𝓝[<] (u (i + 1))) (𝓝 (f (u (i + 1)))) :=
      (hf (u (i + 1)) (hu_mem (i + 1) (Set.mem_Iic.mpr hi))).mono_left hle_nhds
    have htend_pow : Tendsto (fun y ↦ edist (f y) (f (u i)) ^ p) (𝓝[<] (u (i + 1)))
        (𝓝 (edist (f (u (i + 1))) (f (u i)) ^ p)) :=
      (htend_f.edist tendsto_const_nhds).ennrpow_const p
    have hev : ∀ᶠ y in 𝓝[<] (u (i + 1)), edist (f y) (f (u i)) ^ p ≤ eOscOn f (g i) ^ p := by
      filter_upwards [hgi_mem] with y hy
      exact ENNReal.rpow_le_rpow (edist_le_eOscOn hy (Set.left_mem_Ico.mpr hlt_u)) hp.le
    exact le_of_tendsto htend_pow hev
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ p
      ≤ ∑ i ∈ Finset.range n, eOscOn f (g i) ^ p := Finset.sum_le_sum hterm
    _ = ∑ I ∈ ℐ, eOscOn f I ^ p :=
        (Finset.sum_image (f := fun I : Set ℝ ↦ eOscOn f I ^ p) hinj).symm
    _ ≤ eDisjointIntervalPVar p f a b :=
        le_iSup₂ (f := fun (ℐ : Finset (Set ℝ)) (_ : IsDisjointIntervalFamily a b ℐ) ↦
          ∑ I ∈ ℐ, eOscOn f I ^ p) ℐ hℐ

/-- For continuous functions on `[a, b]` and `0 < p`, `disjointIntervalPVar` coincides with
`pVariationSeminorm`. -/
theorem disjointIntervalPVar_eq_pVariationSeminorm_of_continuousOn {p : ℝ} (hp : 0 < p)
    {f : ℝ → E} {a b : ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    disjointIntervalPVar p f a b = pVariationSeminorm p f (Set.Icc a b) := by
  rw [disjointIntervalPVar_def, pVariationSeminorm_def,
    eDisjointIntervalPVar_eq_ePVariationOn_of_continuousOn hp hf]

/-- Exponent embedding for Wiener $p$-variation: for `1 ≤ p < q`, `HasFinitePVariationOn p`
implies `HasFinitePVariationOn q` on `[0, P]`. -/
theorem hasFinitePVariationOn_of_lt {p q : ℝ} (hp : 1 ≤ p) (hpq : p < q) {f : ℝ → E} {P : ℝ}
    (hf : HasFinitePVariationOn p f (Set.Icc 0 P)) :
    HasFinitePVariationOn q f (Set.Icc 0 P) :=
  hf.of_le (zero_lt_one.trans_le hp) hpq.le

end IntervalVariation

/-! ### Riemann's function $R$, conjugate series $\widetilde{R}$, and complex companion $\Phi$ -/

section RiemannFunctions

/-- Riemann's "nondifferentiable" function $R(x) = \sum_{n=1}^{\infty} \frac{\sin(\pi n^2 x)}{n^2}$.
-/
noncomputable def riemannR (x : ℝ) : ℝ :=
  ∑' n : ℕ, Real.sin (Real.pi * ((n + 1 : ℝ) ^ 2) * x) / ((n + 1 : ℝ) ^ 2)

/-- Explicit unfolding of `riemannR`. -/
theorem riemannR_def (x : ℝ) :
    riemannR x =
      ∑' n : ℕ, Real.sin (Real.pi * ((n + 1 : ℝ) ^ 2) * x) / ((n + 1 : ℝ) ^ 2) := by rfl

/-- Conjugate Fourier series $\widetilde{R}(x) = -\sum_{n=1}^{\infty} \frac{\cos(\pi n^2 x)}{n^2}$
of Riemann's function. -/
noncomputable def riemannRConj (x : ℝ) : ℝ :=
  -∑' n : ℕ, Real.cos (Real.pi * ((n + 1 : ℝ) ^ 2) * x) / ((n + 1 : ℝ) ^ 2)

/-- Explicit unfolding of `riemannRConj`. -/
theorem riemannRConj_def (x : ℝ) :
    riemannRConj x =
      -∑' n : ℕ, Real.cos (Real.pi * ((n + 1 : ℝ) ^ 2) * x) / ((n + 1 : ℝ) ^ 2) := by rfl

/-- Complex companion series
$\Phi(x) = \sum_{n=1}^{\infty} \frac{e^{\pi i n^2 x}}{\pi i n^2}$ of Riemann's function. -/
noncomputable def riemannPhi (x : ℝ) : ℂ :=
  ∑' n : ℕ, Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) * x) /
    (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2))

/-- Explicit unfolding of `riemannPhi`. -/
theorem riemannPhi_def (x : ℝ) :
    riemannPhi x = ∑' n : ℕ, Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) * x) /
      (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2)) := by rfl

private lemma summable_one_div_succ_sq : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ 2) := by
  have h : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ :=
    Real.summable_nat_pow_inv.mpr one_lt_two
  simpa only [Nat.cast_add, Nat.cast_one, one_div] using (summable_nat_add_iff 1).mpr h

private lemma sum_one_div_add_sq_le (N M : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range M, (1 : ℝ) / ((N + k + 1 : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
  have hterm : ∀ k ∈ Finset.range M,
      (1 : ℝ) / ((N + k + 1 : ℝ) ^ 2) ≤
        1 / ((N + k : ℝ)) - 1 / ((N + k + 1 : ℝ)) := by
    intro k _
    have hNk_pos : (0 : ℝ) < (N + k : ℝ) := by positivity
    have hNk1_pos : (0 : ℝ) < (N + k + 1 : ℝ) := by positivity
    rw [div_sub_div _ _ hNk_pos.ne' hNk1_pos.ne', one_mul, mul_one, add_sub_cancel_left,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc ∑ k ∈ Finset.range M, (1 : ℝ) / ((N + k + 1 : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.range M, (1 / ((N + k : ℝ)) - 1 / ((N + k + 1 : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = 1 / (N : ℝ) - 1 / ((N + M : ℝ)) := by
        have h := Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((N + k : ℝ))) M
        simpa [Nat.cast_add, add_assoc] using h
    _ ≤ 1 / (N : ℝ) := sub_le_self _ (by positivity)

private lemma tsum_one_div_add_sq_le (N : ℕ) (hN : 1 ≤ N) :
    ∑' k : ℕ, (1 : ℝ) / ((N + k + 1 : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
  have hs : Summable fun k : ℕ ↦ (1 : ℝ) / ((N + k + 1 : ℝ) ^ 2) :=
    ((summable_nat_add_iff N).mpr summable_one_div_succ_sq).congr fun k ↦ by
      push_cast; ring_nf
  refine hs.tsum_le_of_sum_le fun s ↦ ?_
  obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range s
  exact (Finset.sum_le_sum_of_subset_of_nonneg hM fun _ _ _ ↦ by positivity).trans
    (sum_one_div_add_sq_le N M hN)

private lemma tsum_one_div_succ_sq_le_two :
    ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ 2) ≤ 2 := by
  have hsplit := summable_one_div_succ_sq.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at hsplit
  simp only [Nat.cast_zero, zero_add, one_pow, div_one, Nat.cast_add, Nat.cast_one] at hsplit
  have htail : ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1 + 1) ^ 2 ≤ 1 := by
    have h := tsum_one_div_add_sq_le 1 le_rfl
    norm_num only [Nat.cast_one, div_one] at h
    convert h using 3 with k
    ring
  linarith

private noncomputable def riemannPhiTerm (n : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) * x) /
    (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2))

private lemma riemannPhiTerm_def (n : ℕ) (x : ℝ) :
    riemannPhiTerm n x =
      Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) * x) /
        (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2)) := rfl

private lemma norm_riemannPhiTerm_eq (n : ℕ) (x : ℝ) :
    ‖riemannPhiTerm n x‖ = 1 / (Real.pi * ((n + 1 : ℝ) ^ 2)) := by
  rw [riemannPhiTerm_def]
  have harg : (Real.pi : ℂ) * Complex.I * ((n + 1 : ℝ) : ℂ) ^ 2 * (x : ℂ) =
      (((Real.pi * ((n + 1 : ℝ) ^ 2) * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [norm_div, harg, Complex.norm_exp_ofReal_mul_I, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_I, norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), mul_one]

/-- Summability of the terms defining `riemannR x`. -/
theorem summable_riemannR_term (x : ℝ) :
    Summable fun n : ℕ ↦ Real.sin (Real.pi * ((n + 1 : ℝ) ^ 2) * x) / ((n + 1 : ℝ) ^ 2) := by
  refine summable_one_div_succ_sq.of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ((n : ℝ) + 1))]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (sq_nonneg _)

/-- Summability of the terms defining `riemannRConj x`. -/
theorem summable_riemannRConj_term (x : ℝ) :
    Summable fun n : ℕ ↦ Real.cos (Real.pi * ((n + 1 : ℝ) ^ 2) * x) / ((n + 1 : ℝ) ^ 2) := by
  refine summable_one_div_succ_sq.of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ((n : ℝ) + 1))]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (sq_nonneg _)

/-- Summability of the terms defining `riemannPhi x`. -/
theorem summable_riemannPhi_term (x : ℝ) :
    Summable fun n : ℕ ↦
      Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) * x) /
        (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2)) := by
  refine (summable_one_div_succ_sq.div_const Real.pi).of_norm_bounded fun n ↦ ?_
  change ‖riemannPhiTerm n x‖ ≤ 1 / ((n + 1 : ℝ) ^ 2) / Real.pi
  rw [norm_riemannPhiTerm_eq, div_div, mul_comm Real.pi]

/-- Continuity of Riemann's function `riemannR`. -/
theorem continuous_riemannR : Continuous riemannR := by
  refine continuous_tsum (fun n ↦ by fun_prop) summable_one_div_succ_sq fun n x ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ((n : ℝ) + 1))]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (sq_nonneg _)

/-- Continuity of the conjugate series `riemannRConj`. -/
theorem continuous_riemannRConj : Continuous riemannRConj := by
  refine Continuous.neg ?_
  refine continuous_tsum (fun n ↦ by fun_prop) summable_one_div_succ_sq fun n x ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ((n : ℝ) + 1))]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (sq_nonneg _)

/-- Continuity of the complex companion series `riemannPhi`. -/
theorem continuous_riemannPhi : Continuous riemannPhi := by
  refine continuous_tsum (fun n ↦ by fun_prop)
    (summable_one_div_succ_sq.div_const Real.pi) fun n x ↦ ?_
  change ‖riemannPhiTerm n x‖ ≤ 1 / ((n + 1 : ℝ) ^ 2) / Real.pi
  rw [norm_riemannPhiTerm_eq, div_div, mul_comm Real.pi]

/-- `riemannR` is `2`-periodic on `ℝ`. -/
theorem periodic_riemannR : Function.Periodic riemannR 2 := by
  intro x
  simp only [riemannR_def]
  refine tsum_congr fun n ↦ ?_
  have harg : Real.pi * ((n + 1 : ℝ) ^ 2) * (x + 2) =
      Real.pi * ((n + 1 : ℝ) ^ 2) * x + (((n + 1) ^ 2 : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [harg, Real.sin_periodic.nat_mul ((n + 1) ^ 2) _]

/-- `riemannRConj` is `2`-periodic on `ℝ`. -/
theorem periodic_riemannRConj : Function.Periodic riemannRConj 2 := by
  intro x
  simp only [riemannRConj_def]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have harg : Real.pi * ((n + 1 : ℝ) ^ 2) * (x + 2) =
      Real.pi * ((n + 1 : ℝ) ^ 2) * x + (((n + 1) ^ 2 : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [harg, Real.cos_periodic.nat_mul ((n + 1) ^ 2) _]

/-- `riemannPhi` is `2`-periodic on `ℝ`. -/
theorem periodic_riemannPhi : Function.Periodic riemannPhi 2 := by
  intro x
  simp only [riemannPhi_def]
  refine tsum_congr fun n ↦ ?_
  have harg : (Real.pi : ℂ) * Complex.I * ((n + 1 : ℝ) : ℂ) ^ 2 * ((x + 2 : ℝ) : ℂ) =
      (Real.pi : ℂ) * Complex.I * ((n + 1 : ℝ) : ℂ) ^ 2 * (x : ℂ) +
        (((n + 1) ^ 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_periodic.nat_mul ((n + 1) ^ 2) _]

/-- Value of `riemannR` at `0`. -/
@[simp] theorem riemannR_zero : riemannR 0 = 0 := by
  simp [riemannR_def]

/-- Oddness of `riemannR`: `riemannR (-x) = -riemannR x`. -/
theorem riemannR_neg (x : ℝ) : riemannR (-x) = -riemannR x := by
  simp only [riemannR_def, mul_neg, Real.sin_neg, neg_div, tsum_neg]

/-- Evenness of `riemannRConj`: `riemannRConj (-x) = riemannRConj x`. -/
theorem riemannRConj_neg (x : ℝ) : riemannRConj (-x) = riemannRConj x := by
  simp only [riemannRConj_def, mul_neg, Real.cos_neg]

/-- Uniform bound on `|riemannR x|`. -/
theorem abs_riemannR_le (x : ℝ) : |riemannR x| ≤ 2 := by
  rw [riemannR_def, ← Real.norm_eq_abs]
  have hle : ∀ n : ℕ, ‖Real.sin (Real.pi * ((n + 1 : ℝ) ^ 2) * x) / ((n + 1 : ℝ) ^ 2)‖ ≤
      (1 : ℝ) / ((n + 1 : ℝ) ^ 2) := fun n ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ((n : ℝ) + 1))]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (sq_nonneg _)
  have hs_norm : Summable fun n : ℕ ↦
      ‖Real.sin (Real.pi * ((n + 1 : ℝ) ^ 2) * x) / ((n + 1 : ℝ) ^ 2)‖ :=
    summable_one_div_succ_sq.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hs_norm).trans
    ((hs_norm.tsum_le_tsum hle summable_one_div_succ_sq).trans tsum_one_div_succ_sq_le_two)

/-- Uniform bound on `‖riemannPhi x‖`. -/
theorem norm_riemannPhi_le (x : ℝ) : ‖riemannPhi x‖ ≤ 2 / Real.pi := by
  rw [riemannPhi_def]
  have hs_norm : Summable fun n : ℕ ↦ ‖riemannPhiTerm n x‖ := by
    refine (summable_one_div_succ_sq.div_const Real.pi).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_riemannPhiTerm_eq, div_div, mul_comm Real.pi]
  have hle : ∑' n : ℕ, ‖riemannPhiTerm n x‖ ≤ 2 / Real.pi := by
    calc ∑' n : ℕ, ‖riemannPhiTerm n x‖
        = ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ 2) / Real.pi :=
          tsum_congr fun n ↦ by rw [norm_riemannPhiTerm_eq, div_div, mul_comm Real.pi]
      _ = (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ 2)) / Real.pi := tsum_div_const
      _ ≤ 2 / Real.pi := div_le_div_of_nonneg_right tsum_one_div_succ_sq_le_two Real.pi_nonneg
  exact (norm_tsum_le_tsum_norm hs_norm).trans hle

private lemma pi_mul_riemannPhiTerm (n : ℕ) (x : ℝ) :
    (Real.pi : ℂ) * riemannPhiTerm n x =
      ((Real.sin (Real.pi * ((n + 1 : ℝ) ^ 2) * x) / ((n + 1 : ℝ) ^ 2) : ℝ) : ℂ) +
        Complex.I *
          ((- (Real.cos (Real.pi * ((n + 1 : ℝ) ^ 2) * x) / ((n + 1 : ℝ) ^ 2)) : ℝ) : ℂ) := by
  rw [riemannPhiTerm_def]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hm : (((n + 1 : ℝ) : ℂ) ^ 2) ≠ 0 := by norm_cast; positivity
  have harg : (Real.pi : ℂ) * Complex.I * ((n + 1 : ℝ) : ℂ) ^ 2 * (x : ℂ) =
      (((Real.pi * ((n + 1 : ℝ) ^ 2) * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I]
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one]
  field_simp [hpi, Complex.I_ne_zero, hm]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Real part of `π * riemannPhi x` equals `riemannR x`. -/
theorem re_pi_mul_riemannPhi (x : ℝ) : ((Real.pi : ℂ) * riemannPhi x).re = riemannR x := by
  have hs : Summable fun n : ℕ ↦ (Real.pi : ℂ) * riemannPhiTerm n x :=
    (summable_riemannPhi_term x).mul_left _
  rw [riemannPhi_def]
  change ((Real.pi : ℂ) * ∑' n : ℕ, riemannPhiTerm n x).re = riemannR x
  rw [← tsum_mul_left, Complex.re_tsum hs, riemannR_def]
  refine tsum_congr fun n ↦ ?_
  rw [pi_mul_riemannPhiTerm]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, sub_zero, Complex.ofReal_im, mul_zero, add_zero]

/-- Imaginary part of `π * riemannPhi x` equals `riemannRConj x`. -/
theorem im_pi_mul_riemannPhi (x : ℝ) : ((Real.pi : ℂ) * riemannPhi x).im = riemannRConj x := by
  have hs : Summable fun n : ℕ ↦ (Real.pi : ℂ) * riemannPhiTerm n x :=
    (summable_riemannPhi_term x).mul_left _
  rw [riemannPhi_def]
  change ((Real.pi : ℂ) * ∑' n : ℕ, riemannPhiTerm n x).im = riemannRConj x
  rw [← tsum_mul_left, Complex.im_tsum hs, riemannRConj_def, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rw [pi_mul_riemannPhiTerm]
  simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, one_mul, mul_zero, zero_add]

/-- Identity $\pi \Phi(x) = R(x) + i \widetilde{R}(x)$. -/
theorem pi_mul_riemannPhi (x : ℝ) :
    (Real.pi : ℂ) * riemannPhi x = (riemannR x : ℂ) + Complex.I * (riemannRConj x : ℂ) := by
  apply Complex.ext
  · rw [re_pi_mul_riemannPhi]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, sub_zero, Complex.ofReal_im, mul_zero, add_zero]
  · rw [im_pi_mul_riemannPhi]
    simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, one_mul, mul_zero, zero_add]

end RiemannFunctions

/-! ### Duistermaat's $1/2$-Hölder bound, $\mathcal{BV}_2(0, 2)$, and the critical conjecture -/

section HolderAndConjecture

private lemma norm_riemannPhiTerm_sub_eq (n : ℕ) (x y : ℝ) :
    ‖riemannPhiTerm n x - riemannPhiTerm n y‖ =
      ‖Complex.exp (Complex.I * ((Real.pi * ((n + 1 : ℝ) ^ 2) * (x - y) : ℝ) : ℂ)) - 1‖ /
        (Real.pi * ((n + 1 : ℝ) ^ 2)) := by
  rw [riemannPhiTerm_def, riemannPhiTerm_def, ← sub_div, norm_div]
  have hden : ‖(Real.pi : ℂ) * Complex.I * ((n + 1 : ℝ) : ℂ) ^ 2‖ =
      Real.pi * ((n + 1 : ℝ) ^ 2) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_nonneg,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), mul_one]
  rw [hden]
  congr 1
  have hfac : Complex.exp ((Real.pi : ℂ) * Complex.I * ((n + 1 : ℝ) : ℂ) ^ 2 * (x : ℂ)) -
      Complex.exp ((Real.pi : ℂ) * Complex.I * ((n + 1 : ℝ) : ℂ) ^ 2 * (y : ℂ)) =
      Complex.exp (((Real.pi * ((n + 1 : ℝ) ^ 2) * y : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((Real.pi * ((n + 1 : ℝ) ^ 2) * (x - y) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub_one, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma norm_riemannPhiTerm_sub_le_abs (n : ℕ) (x y : ℝ) :
    ‖riemannPhiTerm n x - riemannPhiTerm n y‖ ≤ |x - y| := by
  rw [norm_riemannPhiTerm_sub_eq]
  have hle : ‖Complex.exp (Complex.I * ((Real.pi * ((n + 1 : ℝ) ^ 2) * (x - y) : ℝ) : ℂ)) - 1‖ ≤
      Real.pi * ((n + 1 : ℝ) ^ 2) * |x - y| := by
    calc ‖Complex.exp (Complex.I * ((Real.pi * ((n + 1 : ℝ) ^ 2) * (x - y) : ℝ) : ℂ)) - 1‖
        ≤ ‖Real.pi * ((n + 1 : ℝ) ^ 2) * (x - y)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = |Real.pi * ((n + 1 : ℝ) ^ 2) * (x - y)| := Real.norm_eq_abs _
      _ = Real.pi * ((n + 1 : ℝ) ^ 2) * |x - y| := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg Real.pi_nonneg (sq_nonneg _))]
  have hden_pos : 0 < Real.pi * ((n + 1 : ℝ) ^ 2) := mul_pos Real.pi_pos (by positivity)
  calc ‖Complex.exp (Complex.I * ((Real.pi * ((n + 1 : ℝ) ^ 2) * (x - y) : ℝ) : ℂ)) - 1‖ /
          (Real.pi * ((n + 1 : ℝ) ^ 2))
      ≤ (Real.pi * ((n + 1 : ℝ) ^ 2) * |x - y|) / (Real.pi * ((n + 1 : ℝ) ^ 2)) :=
        div_le_div_of_nonneg_right hle hden_pos.le
    _ = |x - y| := mul_div_cancel_left₀ _ hden_pos.ne'

private lemma norm_riemannPhiTerm_sub_le_tail (n : ℕ) (x y : ℝ) :
    ‖riemannPhiTerm n x - riemannPhiTerm n y‖ ≤ (2 / Real.pi) * (1 / ((n + 1 : ℝ) ^ 2)) := by
  rw [norm_riemannPhiTerm_sub_eq]
  have harg : Complex.I * ((Real.pi * ((n + 1 : ℝ) ^ 2) * (x - y) : ℝ) : ℂ) =
      (((Real.pi * ((n + 1 : ℝ) ^ 2) * (x - y) : ℝ) : ℂ) * Complex.I) := by ring
  have h2 :
      ‖Complex.exp (Complex.I * ((Real.pi * ((n + 1 : ℝ) ^ 2) * (x - y) : ℝ) : ℂ)) - 1‖ ≤
        2 := by
    calc ‖Complex.exp (Complex.I * ((Real.pi * ((n + 1 : ℝ) ^ 2) * (x - y) : ℝ) : ℂ)) - 1‖
        ≤ ‖Complex.exp (((Real.pi * ((n + 1 : ℝ) ^ 2) * (x - y) : ℝ) : ℂ) * Complex.I)‖ +
            ‖(1 : ℂ)‖ := by
          simpa only [harg] using
            norm_sub_le (Complex.exp (((Real.pi * ((n + 1 : ℝ) ^ 2) * (x - y) : ℝ) : ℂ) *
              Complex.I)) 1
      _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]
      _ = 2 := one_add_one_eq_two
  calc ‖Complex.exp (Complex.I * ((Real.pi * ((n + 1 : ℝ) ^ 2) * (x - y) : ℝ) : ℂ)) - 1‖ /
          (Real.pi * ((n + 1 : ℝ) ^ 2))
      ≤ 2 / (Real.pi * ((n + 1 : ℝ) ^ 2)) :=
        div_le_div_of_nonneg_right h2 (mul_nonneg Real.pi_nonneg (sq_nonneg _))
    _ = (2 / Real.pi) * (1 / ((n + 1 : ℝ) ^ 2)) := by
        rw [div_eq_mul_inv, mul_inv]; ring

/-- Duistermaat's global $1/2$-Hölder bound for `riemannPhi`. -/
theorem norm_riemannPhi_sub_le (x y : ℝ) :
    ‖riemannPhi x - riemannPhi y‖ ≤ 4 * Real.sqrt |x - y| := by
  by_cases hxy : x = y
  · simp [hxy]
  have hh_pos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  rcases le_or_gt |x - y| 1 with hh_le | hh_gt
  · let s : ℝ := Real.sqrt |x - y|
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hh_pos
    have hs_le : s ≤ 1 := Real.sqrt_le_one.mpr hh_le
    have hs_sq : s ^ 2 = |x - y| := Real.sq_sqrt hh_pos.le
    let N : ℕ := Nat.floor (1 / s)
    have hN_ge1 : 1 ≤ N := (Nat.one_le_floor_iff (1 / s)).mpr ((one_le_div hs_pos).mpr hs_le)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN_le : (N : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
    have hN_lt : 1 / s < (N : ℝ) + 1 := Nat.lt_floor_add_one (1 / s)
    have hN_inv : 1 / (N : ℝ) ≤ 2 * s := by
      have h1 : 1 / s ≤ 2 * (N : ℝ) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
        linarith
      rw [div_le_iff₀ hN_pos]
      have := mul_le_mul_of_nonneg_right h1 hs_pos.le
      rw [div_mul_cancel₀ _ hs_pos.ne'] at this
      linarith
    have hsx : Summable (fun n ↦ riemannPhiTerm n x) := summable_riemannPhi_term x
    have hsy : Summable (fun n ↦ riemannPhiTerm n y) := summable_riemannPhi_term y
    have hdiff_norm : Summable fun n : ℕ ↦ ‖riemannPhiTerm n x - riemannPhiTerm n y‖ :=
      (summable_one_div_succ_sq.mul_left (2 / Real.pi)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun n ↦ norm_riemannPhiTerm_sub_le_tail n x y
    have hhead : ∑ n ∈ Finset.range N, ‖riemannPhiTerm n x - riemannPhiTerm n y‖ ≤ s := by
      calc ∑ n ∈ Finset.range N, ‖riemannPhiTerm n x - riemannPhiTerm n y‖
          ≤ ∑ _n ∈ Finset.range N, |x - y| :=
            Finset.sum_le_sum fun n _ ↦ norm_riemannPhiTerm_sub_le_abs n x y
        _ = (N : ℝ) * |x - y| := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (1 / s) * s ^ 2 := by
            rw [← hs_sq]
            exact mul_le_mul_of_nonneg_right hN_le (sq_nonneg s)
        _ = s := by field_simp [hs_pos.ne']
    have htail_norm : Summable fun k : ℕ ↦ ‖riemannPhiTerm (N + k) x - riemannPhiTerm (N + k) y‖ :=
      ((summable_nat_add_iff N).mpr hdiff_norm).congr fun k ↦ by simp only [add_comm k N]
    have htail_bound :
        Summable fun k : ℕ ↦ (2 / Real.pi) * (1 / ((N + k + 1 : ℝ) ^ 2)) :=
      (((summable_nat_add_iff N).mpr summable_one_div_succ_sq).congr fun k ↦ by
        push_cast; ring_nf).mul_left (2 / Real.pi)
    have htail : ∑' k : ℕ, ‖riemannPhiTerm (N + k) x - riemannPhiTerm (N + k) y‖ ≤
        (4 / Real.pi) * s := by
      calc ∑' k : ℕ, ‖riemannPhiTerm (N + k) x - riemannPhiTerm (N + k) y‖
          ≤ ∑' k : ℕ, (2 / Real.pi) * (1 / ((N + k + 1 : ℝ) ^ 2)) :=
            htail_norm.tsum_le_tsum (fun k ↦ by
              simpa only [Nat.cast_add] using norm_riemannPhiTerm_sub_le_tail (N + k) x y)
              htail_bound
        _ = (2 / Real.pi) * ∑' k : ℕ, (1 : ℝ) / ((N + k + 1 : ℝ) ^ 2) := tsum_mul_left
        _ ≤ (2 / Real.pi) * (1 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (tsum_one_div_add_sq_le N hN_ge1) (by positivity)
        _ ≤ (2 / Real.pi) * (2 * s) :=
            mul_le_mul_of_nonneg_left hN_inv (by positivity)
        _ = (4 / Real.pi) * s := by ring
    have hsplit : ∑' n : ℕ, ‖riemannPhiTerm n x - riemannPhiTerm n y‖ =
        (∑ n ∈ Finset.range N, ‖riemannPhiTerm n x - riemannPhiTerm n y‖) +
          ∑' k : ℕ, ‖riemannPhiTerm (N + k) x - riemannPhiTerm (N + k) y‖ := by
      simpa only [add_comm] using (hdiff_norm.sum_add_tsum_nat_add N).symm
    have h4pi : 4 / Real.pi ≤ 2 := by
      rw [div_le_iff₀ Real.pi_pos]
      linarith [Real.two_le_pi]
    rw [riemannPhi_def, riemannPhi_def]
    change ‖(∑' n : ℕ, riemannPhiTerm n x) - ∑' n : ℕ, riemannPhiTerm n y‖ ≤ 4 * s
    rw [← hsx.tsum_sub hsy]
    calc ‖∑' n : ℕ, (riemannPhiTerm n x - riemannPhiTerm n y)‖
        ≤ ∑' n : ℕ, ‖riemannPhiTerm n x - riemannPhiTerm n y‖ :=
          norm_tsum_le_tsum_norm hdiff_norm
      _ ≤ s + (4 / Real.pi) * s := hsplit ▸ add_le_add hhead htail
      _ ≤ s + 2 * s := by
          have := mul_le_mul_of_nonneg_right h4pi hs_pos.le
          linarith
      _ ≤ 4 * s := by linarith
  · have hsqrt : 1 ≤ Real.sqrt |x - y| := Real.one_le_sqrt.mpr hh_gt.le
    have h4pi : 4 / Real.pi ≤ 4 :=
      div_le_self (by positivity) (by linarith [Real.two_le_pi])
    calc ‖riemannPhi x - riemannPhi y‖
        ≤ ‖riemannPhi x‖ + ‖riemannPhi y‖ := norm_sub_le _ _
      _ ≤ 2 / Real.pi + 2 / Real.pi := add_le_add (norm_riemannPhi_le x) (norm_riemannPhi_le y)
      _ = 4 / Real.pi := by ring
      _ ≤ 4 := h4pi
      _ ≤ 4 * Real.sqrt |x - y| := by linarith

/-- Global `1/2`-Hölder continuity of `riemannPhi` with constant `4`. -/
theorem holderWith_riemannPhi : HolderWith 4 (2⁻¹ : ℝ≥0) riemannPhi := by
  intro x y
  have h4 : ((4 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  rw [edist_dist, edist_dist, Real.dist_eq, Complex.dist_eq, h4,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [NNReal.coe_inv, NNReal.coe_ofNat, ← one_div, ← Real.sqrt_eq_rpow]
  exact norm_riemannPhi_sub_le x y

/-- Oscillation bound on `[a, b]` (`a ≤ b`) for `riemannPhi`. -/
theorem oscOn_riemannPhi_Icc_le {a b : ℝ} (hab : a ≤ b) :
    oscOn riemannPhi (Set.Icc a b) ≤ 4 * Real.sqrt (b - a) := by
  refine oscOn_le_of_forall_dist_le (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) ?_
  intro x hx y hy
  rw [Complex.dist_eq]
  have habs : |x - y| ≤ b - a := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
    exact abs_sub_le_of_uIcc_subset_uIcc (by
      rw [Set.uIcc_of_le hab]
      exact Set.uIcc_subset_Icc hy hx)
  exact (norm_riemannPhi_sub_le x y).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt habs) (by positivity))

/-- `riemannPhi` has finite $2$-variation on `[0, 2]`. -/
theorem hasFinitePVariationOn_two_riemannPhi :
    HasFinitePVariationOn 2 riemannPhi (Set.Icc 0 2) := by
  have h := (holderWith_riemannPhi.holderOnWith (Set.Icc (0 : ℝ) 2)).hasFinitePVariationOn_Icc
    (by positivity)
  norm_num at h
  rw [hasFinitePVariationOn_iff]
  exact h

/-- The $2$-variation seminorm of `riemannPhi` on `[0, 2]` is at most `4 * Real.sqrt 2`. -/
theorem pVariationSeminorm_two_riemannPhi_le :
    pVariationSeminorm 2 riemannPhi (Set.Icc 0 2) ≤ 4 * Real.sqrt 2 := by
  have h := (holderWith_riemannPhi.holderOnWith (Set.Icc (0 : ℝ) 2)).pVariationSeminorm_Icc_le
    (by positivity) (by norm_num)
  norm_num at h
  simpa only [← one_div, ← Real.sqrt_eq_rpow] using h

/-- Open critical-value conjecture for Riemann's complex companion function:
$\Phi \in \mathcal{BV}_{4/3}(0, 2)$. -/
def CriticalPVariationConjecture : Prop :=
  HasFinitePVariationOn (4 / 3) riemannPhi (Set.Icc 0 2)

/-- Explicit unfolding of `CriticalPVariationConjecture`. -/
theorem criticalPVariationConjecture_def :
    CriticalPVariationConjecture = HasFinitePVariationOn (4 / 3) riemannPhi (Set.Icc 0 2) := by
  rfl

/-- Characterization of `CriticalPVariationConjecture`. -/
@[simp, grind =] theorem criticalPVariationConjecture_iff :
    CriticalPVariationConjecture ↔ HasFinitePVariationOn (4 / 3) riemannPhi (Set.Icc 0 2) :=
  Iff.rfl

end HolderAndConjecture

end Papers.arxiv_2608_21146
