module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas van der Jagt, Geurt Jongbloed,
   Martina Vittorietti, "Inverting Poisson-Laguerre tessellations", arXiv:2606.02065 (v1),
   https://arxiv.org/abs/2606.02065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02065.Defs
public import PaperLib.Probability.PointProcess.DifferenceCalculus
public import PaperLib.Probability.Ergodic.PoissonMixing
public import TauCeti.Probability.PointProcess.Poisson.Independence
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic

/-! # Stabilization Radius and Poisson Poincaré Inequality

Constructive cone-covering stabilization radius `stabRadius` for Laguerre cells of Poisson point
processes with bounded positive weights (`Theorem 5`, Propositions 3.1–3.2 of Flimmel et al.,
2020) and the Poisson `L²`-Poincaré variance inequality (`Lemma 10`, Last–Penrose Theorem 18.7),
proved under standard Lean axioms.

## Main declarations
- `stabConeAnnulus`, `stabRadiusBasePred`, `stabRadiusENN`, `stabRadius`,
  `measurable_stabRadius_prod`, `measurable_stabRadius`
- `laguerreCell_subset_ball_of_stabRadiusENN_ne_top`, `laguerreCell_add_dirac_eq_of_lt`
- `ae_stabRadiusENN_ne_top`, `ae_stabRadius_pos`, `stabilization_cell_invariant`,
  `stabilization_cell_subset_ball`, `stabilization_cell_subset_closedBall`,
  `stabilization_tail_bound`, `stabilization_moments_finite`, `stabilization_identDistrib`,
  `stabilization_add_dirac_self`, `stabilization_add_dirac_le`, `stabilization_theorem`
- `poincare_inequality_ennreal`, `poincare_inequality_ofReal`,
  `poincare_inequality_le_of_lintegral_le`, `poincare_inequality_addOneDiff`,
  `poincare_inequality_lemma`, `poincare_inequality_lemma_of_memLp`

## Source correspondence
`main.tex` (`arXiv:2606.02065v1`): Section 5
(`\label{stabilization_theorem}`, `\label{poincare_inequality_lemma}`).

## Formalization notes
None. -/

public section
noncomputable section

open scoped Pointwise ENNReal NNReal Topology ProbabilityTheory
open Filter MeasureTheory Set ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2606_02065

section StabilizationFunctional

/-- Open cone-annulus exclusion cell around `x` of outer spatial radius `k`, inner spatial
radius `2 * √M`, cone index `j`, and mark interval `(0, M)`. -/
def stabConeAnnulus (d : ℕ) (M : ℝ) (x : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (j : Metric.StdConeIdx d) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  ((Metric.ball x (k : ℝ) \ Metric.closedBall x (2 * Real.sqrt M)) ∩
    (x +ᵥ interior (Metric.stdConeFamily d j))) ×ˢ Set.Ioo 0 M

/-- Definitional equality for `stabConeAnnulus`. -/
lemma stabConeAnnulus_def (d : ℕ) (M : ℝ) (x : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (j : Metric.StdConeIdx d) :
    stabConeAnnulus d M x k j =
      ((Metric.ball x (k : ℝ) \ Metric.closedBall x (2 * Real.sqrt M)) ∩
        (x +ᵥ interior (Metric.stdConeFamily d j))) ×ˢ Set.Ioo 0 M := by rfl

/-- Membership characterization for `stabConeAnnulus`. -/
@[simp] lemma mem_stabConeAnnulus_iff {d : ℕ} {M : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {j : Metric.StdConeIdx d} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ stabConeAnnulus d M x k j ↔
      ‖p.1 - x‖ < (k : ℝ) ∧ 2 * Real.sqrt M < ‖p.1 - x‖ ∧
        p.1 - x ∈ interior (Metric.stdConeFamily d j) ∧ 0 < p.2 ∧ p.2 < M := by
  simp only [stabConeAnnulus_def, mem_prod, mem_inter_iff, Set.mem_sdiff, Metric.mem_ball,
    Metric.mem_closedBall, dist_eq_norm, not_le, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    neg_add_eq_sub, mem_Ioo]
  tauto

/-- Each `stabConeAnnulus d M x k j` is open in `ℝ^d × ℝ`. -/
lemma isOpen_stabConeAnnulus (d : ℕ) (M : ℝ) (x : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (j : Metric.StdConeIdx d) : IsOpen (stabConeAnnulus d M x k j) := by
  rw [stabConeAnnulus_def]
  exact ((Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).inter
    (isOpen_interior.vadd x)).prod isOpen_Ioo

/-- Each `stabConeAnnulus d M x k j` is Borel measurable in `ℝ^d × ℝ`. -/
lemma measurableSet_stabConeAnnulus (d : ℕ) (M : ℝ) (x : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (j : Metric.StdConeIdx d) : MeasurableSet (stabConeAnnulus d M x k j) :=
  (isOpen_stabConeAnnulus d M x k j).measurableSet

/-- For fixed `x` and `k`, the cone-annulus regions `stabConeAnnulus d M x k j` are pairwise
disjoint across `j : Metric.StdConeIdx d`. -/
lemma pairwise_disjoint_stabConeAnnulus (d : ℕ) (M : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (k : ℕ) :
    Pairwise (Function.onFun Disjoint (stabConeAnnulus d M x k)) := by
  intro j₁ j₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_stabConeAnnulus_iff] at hp₁ hp₂
  exact Set.disjoint_left.mp (Metric.pairwise_disjoint_interior_stdConeFamily d hne)
    hp₁.2.2.1 hp₂.2.2.1

/-- `stabConeAnnulus d M x k j` is monotone in the outer radius `k`. -/
lemma stabConeAnnulus_mono_nat (d : ℕ) (M : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (j : Metric.StdConeIdx d) : Monotone fun k ↦ stabConeAnnulus d M x k j := by
  intro k₁ k₂ hk p hp
  rw [mem_stabConeAnnulus_iff] at hp ⊢
  exact ⟨hp.1.trans_le (Nat.cast_le.mpr hk), hp.2⟩

/-- Translation preimage identity for `stabConeAnnulus`. -/
lemma stabConeAnnulus_eq_preimage_sub (d : ℕ) (M : ℝ) (x : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (j : Metric.StdConeIdx d) :
    stabConeAnnulus d M x k j =
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1 - x, p.2)) ⁻¹'
        stabConeAnnulus d M 0 k j := by
  ext p
  simp [mem_stabConeAnnulus_iff]

/-- Marked shift equivariance of the measure of `stabConeAnnulus`. -/
lemma markedShift_stabConeAnnulus (d : ℕ) (M : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (x : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (j : Metric.StdConeIdx d) :
    (μ.markedShift x) (stabConeAnnulus d M 0 k j) = μ (stabConeAnnulus d M x k j) := by
  rw [Measure.markedShift_apply, ← stabConeAnnulus_eq_preimage_sub]

/-- Base cone-covering predicate at integer scale `k`: `2 * √M < k` and every open cone
annulus around `x` has positive `μ`-measure. -/
def stabRadiusBasePred (d : ℕ) (M : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) : Prop :=
  2 * Real.sqrt M < (k : ℝ) ∧ ∀ j : Metric.StdConeIdx d, 0 < μ (stabConeAnnulus d M x k j)

/-- Definitional equality for `stabRadiusBasePred`. -/
lemma stabRadiusBasePred_def (d : ℕ) (M : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    stabRadiusBasePred d M μ x k =
      (2 * Real.sqrt M < (k : ℝ) ∧
        ∀ j : Metric.StdConeIdx d, 0 < μ (stabConeAnnulus d M x k j)) := by rfl

/-- Equivalence characterization for `stabRadiusBasePred`. -/
@[simp] lemma stabRadiusBasePred_iff {d : ℕ} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {x : EuclideanSpace ℝ (Fin d)} {k : ℕ} :
    stabRadiusBasePred d M μ x k ↔
      2 * Real.sqrt M < (k : ℝ) ∧
        ∀ j : Metric.StdConeIdx d, 0 < μ (stabConeAnnulus d M x k j) := Iff.rfl

/-- Upward monotonicity of `stabRadiusBasePred` in the scale `k`. -/
lemma stabRadiusBasePred_mono_nat {d : ℕ} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {x : EuclideanSpace ℝ (Fin d)}
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : stabRadiusBasePred d M μ x k₁) :
    stabRadiusBasePred d M μ x k₂ :=
  ⟨h.1.trans_le (Nat.cast_le.mpr hk), fun j ↦
    (h.2 j).trans_le (measure_mono (stabConeAnnulus_mono_nat d M x j hk))⟩

/-- Shift invariance of `stabRadiusBasePred`. -/
lemma stabRadiusBasePred_markedShift (d : ℕ) (M : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    stabRadiusBasePred d M (μ.markedShift x) 0 k ↔ stabRadiusBasePred d M μ x k := by
  simp only [stabRadiusBasePred_iff, markedShift_stabConeAnnulus]

/-- Adding a point at spatial location `x` preserves `stabRadiusBasePred` at `x`. -/
lemma stabRadiusBasePred_add_dirac_self (d : ℕ) (M : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (x : EuclideanSpace ℝ (Fin d))
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (hp : p.1 = x) (k : ℕ) :
    stabRadiusBasePred d M (μ + Measure.dirac p) x k ↔ stabRadiusBasePred d M μ x k := by
  have hzero (j : Metric.StdConeIdx d) :
      Measure.dirac p (stabConeAnnulus d M x k j) = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_stabConeAnnulus d M x k j)]
    have hnot : p ∉ stabConeAnnulus d M x k j := by
      intro hmem
      rw [mem_stabConeAnnulus_iff, hp, sub_self, norm_zero] at hmem
      linarith [Real.sqrt_nonneg M]
    simp [hnot]
  simp only [stabRadiusBasePred_iff, FunLike.coe_add, Pi.add_apply, hzero, add_zero]

/-- Adding an arbitrary point preserves `stabRadiusBasePred`. -/
lemma stabRadiusBasePred_add_dirac {d : ℕ} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {x : EuclideanSpace ℝ (Fin d)}
    (p : EuclideanSpace ℝ (Fin d) × ℝ) {k : ℕ} (h : stabRadiusBasePred d M μ x k) :
    stabRadiusBasePred d M (μ + Measure.dirac p) x k :=
  ⟨h.1, fun j ↦ (h.2 j).trans_le le_self_add⟩

/-- Extended-natural stabilization radius `3 * inf {k : ℕ | stabRadiusBasePred d M μ x k}`. -/
def stabRadiusENN (d : ℕ) (M : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (x : EuclideanSpace ℝ (Fin d)) : ℕ∞ :=
  3 * (⨅ k ∈ {k : ℕ | stabRadiusBasePred d M μ x k}, (k : ℕ∞))

/-- Definitional equality for `stabRadiusENN`. -/
lemma stabRadiusENN_def (d : ℕ) (M : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    stabRadiusENN d M μ x =
      3 * (⨅ k ∈ {k : ℕ | stabRadiusBasePred d M μ x k}, (k : ℕ∞)) := by rfl

private lemma biInf_natCast_ne_top_iff {s : Set ℕ} :
    (⨅ k ∈ s, (k : ℕ∞)) ≠ ⊤ ↔ s.Nonempty := by
  simp only [ne_eq, iInf_eq_top, ENat.natCast_ne_top, imp_false, not_forall, not_not]
  rfl

private lemma biInf_natCast_eq_top_iff {s : Set ℕ} :
    (⨅ k ∈ s, (k : ℕ∞)) = ⊤ ↔ ∀ k, k ∉ s := by
  rw [← not_iff_not, not_forall]
  simp

private lemma biInf_natCast_eq_sInf {s : Set ℕ} (hs : s.Nonempty) :
    (⨅ k ∈ s, (k : ℕ∞)) = ((sInf s : ℕ) : ℕ∞) := by
  apply le_antisymm
  · exact iInf₂_le (sInf s) (Nat.sInf_mem hs)
  · refine le_iInf₂ fun k hk ↦ ?_
    exact_mod_cast Nat.sInf_le hk

private lemma biInf_natCast_eq_natCast_iff {s : Set ℕ} {m : ℕ} :
    (⨅ k ∈ s, (k : ℕ∞)) = (m : ℕ∞) ↔ m ∈ s ∧ ∀ k < m, k ∉ s := by
  constructor
  · intro hm
    have hne : s.Nonempty := by
      rw [← biInf_natCast_ne_top_iff, hm]
      exact ENat.natCast_ne_top m
    rw [biInf_natCast_eq_sInf hne, Nat.cast_inj] at hm
    refine ⟨hm ▸ Nat.sInf_mem hne, fun k hk hks ↦ ?_⟩
    have hle : sInf s ≤ k := Nat.sInf_le hks
    omega
  · rintro ⟨hm, hlt⟩
    have hne : s.Nonempty := ⟨m, hm⟩
    rw [biInf_natCast_eq_sInf hne, Nat.cast_inj]
    apply le_antisymm (Nat.sInf_le hm)
    by_contra! hlt_sInf
    exact hlt _ hlt_sInf (Nat.sInf_mem hne)

private lemma three_mul_ne_top_iff {a : ℕ∞} : 3 * a ≠ ⊤ ↔ a ≠ ⊤ := by
  constructor
  · intro h ha
    apply h
    rw [ha, ENat.mul_top (by decide)]
  · intro ha htop
    rw [← ENat.natCast_toNat ha] at htop
    have hnat : ((3 * a.toNat : ℕ) : ℕ∞) = ⊤ := by simpa using htop
    exact ENat.natCast_ne_top _ hnat

/-- `stabRadiusENN d M μ x ≠ ⊤` iff `stabRadiusBasePred d M μ x k` holds for some `k : ℕ`. -/
lemma stabRadiusENN_ne_top_iff {d : ℕ} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {x : EuclideanSpace ℝ (Fin d)} :
    stabRadiusENN d M μ x ≠ ⊤ ↔ ∃ k : ℕ, stabRadiusBasePred d M μ x k := by
  rw [stabRadiusENN_def, three_mul_ne_top_iff, biInf_natCast_ne_top_iff]
  rfl

/-- Extracting an integer radius witness when `stabRadiusENN d M μ x ≠ ⊤`. -/
lemma exists_stabRadiusBasePred_of_ne_top {d : ℕ} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {x : EuclideanSpace ℝ (Fin d)}
    (h : stabRadiusENN d M μ x ≠ ⊤) :
    ∃ k : ℕ, stabRadiusBasePred d M μ x k :=
  stabRadiusENN_ne_top_iff.mp h

/-- Formula for `stabRadiusENN` in terms of `sInf` whenever finite. -/
lemma stabRadiusENN_eq_three_mul_sInf {d : ℕ} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {x : EuclideanSpace ℝ (Fin d)}
    (h : stabRadiusENN d M μ x ≠ ⊤) :
    stabRadiusENN d M μ x =
      ((3 * sInf {k : ℕ | stabRadiusBasePred d M μ x k} : ℕ) : ℕ∞) := by
  obtain ⟨k, hk⟩ := exists_stabRadiusBasePred_of_ne_top h
  rw [stabRadiusENN_def, biInf_natCast_eq_sInf ⟨k, hk⟩]
  push_cast
  rfl

/-- Adding a point at spatial coordinate `x` preserves `stabRadiusENN d M · x`. -/
lemma stabRadiusENN_add_dirac_self (d : ℕ) (M : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) {x : EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (hp : p.1 = x) :
    stabRadiusENN d M (μ + Measure.dirac p) x = stabRadiusENN d M μ x := by
  simp only [stabRadiusENN_def, stabRadiusBasePred_add_dirac_self d M μ x hp]

/-- Adding an arbitrary point does not increase `stabRadiusENN`. -/
lemma stabRadiusENN_add_dirac_le (d : ℕ) (M : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (x : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    stabRadiusENN d M (μ + Measure.dirac p) x ≤ stabRadiusENN d M μ x := by
  rw [stabRadiusENN_def, stabRadiusENN_def]
  refine mul_le_mul_right (le_iInf₂ fun k hk ↦ ?_) 3
  exact iInf₂_le k (stabRadiusBasePred_add_dirac p hk)

/-- Shift equivariance of `stabRadiusENN`:
`stabRadiusENN d M (μ.markedShift x) 0 = stabRadiusENN d M μ x`. -/
lemma stabRadiusENN_markedShift (d : ℕ) (M : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    stabRadiusENN d M (μ.markedShift x) 0 = stabRadiusENN d M μ x := by
  simp only [stabRadiusENN_def, stabRadiusBasePred_markedShift]

/-- Real-valued stabilization radius `R_x(μ)` (`0` when `stabRadiusENN = ⊤`). -/
def stabRadius (d : ℕ) (M : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if stabRadiusENN d M μ x = ⊤ then 0 else ((stabRadiusENN d M μ x).toNat : ℝ)

/-- Definitional equality for `stabRadius`. -/
lemma stabRadius_def (d : ℕ) (M : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    stabRadius d M μ x =
      if stabRadiusENN d M μ x = ⊤ then 0 else ((stabRadiusENN d M μ x).toNat : ℝ) := by rfl

/-- Nonnegativity of `stabRadius`. -/
lemma stabRadius_nonneg (d : ℕ) (M : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ stabRadius d M μ x := by
  rw [stabRadius_def]
  split_ifs <;> positivity

/-- Expression `stabRadius d M μ x = 3 * sInf {k : ℕ | stabRadiusBasePred d M μ x k}`
whenever `stabRadiusENN d M μ x ≠ ⊤`. -/
lemma stabRadius_eq_three_mul_sInf {d : ℕ} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {x : EuclideanSpace ℝ (Fin d)}
    (h : stabRadiusENN d M μ x ≠ ⊤) :
    stabRadius d M μ x = 3 * ((sInf {k : ℕ | stabRadiusBasePred d M μ x k} : ℕ) : ℝ) := by
  rw [stabRadius_def, ite_eq_right_iff.mpr (fun htop ↦ absurd htop h),
    stabRadiusENN_eq_three_mul_sInf h, ENat.toNat_natCast]
  push_cast
  rfl

/-- Strict positivity of `stabRadius d M μ x` whenever `stabRadiusENN d M μ x ≠ ⊤`. -/
lemma stabRadius_pos_of_ne_top {d : ℕ} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {x : EuclideanSpace ℝ (Fin d)}
    (h : stabRadiusENN d M μ x ≠ ⊤) : 0 < stabRadius d M μ x := by
  rw [stabRadius_eq_three_mul_sInf h]
  obtain ⟨k, hk⟩ := exists_stabRadiusBasePred_of_ne_top h
  have hs := Nat.sInf_mem (s := {k : ℕ | stabRadiusBasePred d M μ x k}) ⟨k, hk⟩
  have hkpos : (0 : ℝ) < ((sInf {k : ℕ | stabRadiusBasePred d M μ x k} : ℕ) : ℝ) :=
    lt_of_le_of_lt (mul_nonneg zero_le_two (Real.sqrt_nonneg M)) hs.1
  linarith

/-- Adding a point at spatial coordinate `x` preserves `stabRadius d M · x`. -/
lemma stabRadius_add_dirac_self (d : ℕ) (M : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) {x : EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (hp : p.1 = x) :
    stabRadius d M (μ + Measure.dirac p) x = stabRadius d M μ x := by
  simp only [stabRadius_def, stabRadiusENN_add_dirac_self d M μ hp]

/-- Adding an arbitrary point does not increase `stabRadius` whenever `stabRadiusENN ≠ ⊤`. -/
lemma stabRadius_add_dirac_le_of_ne_top {d : ℕ} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {x : EuclideanSpace ℝ (Fin d)}
    (p : EuclideanSpace ℝ (Fin d) × ℝ) (h : stabRadiusENN d M μ x ≠ ⊤) :
    stabRadius d M (μ + Measure.dirac p) x ≤ stabRadius d M μ x := by
  have hle := stabRadiusENN_add_dirac_le d M μ x p
  have hne : stabRadiusENN d M (μ + Measure.dirac p) x ≠ ⊤ :=
    ne_top_of_le_ne_top h hle
  rw [stabRadius_def, ite_eq_right_iff.mpr (fun ht ↦ absurd ht hne),
    stabRadius_def, ite_eq_right_iff.mpr (fun ht ↦ absurd ht h)]
  exact_mod_cast ENat.toNat_le_toNat hle h

/-- Shift equivariance of `stabRadius`:
`stabRadius d M (μ.markedShift x) 0 = stabRadius d M μ x`. -/
lemma stabRadius_markedShift (d : ℕ) (M : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    stabRadius d M (μ.markedShift x) 0 = stabRadius d M μ x := by
  simp only [stabRadius_def, stabRadiusENN_markedShift]

end StabilizationFunctional

section JointMeasurability

private lemma isOpen_mem_stabConeAnnulus_prod (d : ℕ) (M : ℝ) (k : ℕ)
    (j : Metric.StdConeIdx d) :
    IsOpen {q : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) |
      q.2 ∈ stabConeAnnulus d M q.1 k j} := by
  have heq : {q : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) |
        q.2 ∈ stabConeAnnulus d M q.1 k j} =
      {q | ‖q.2.1 - q.1‖ < (k : ℝ)} ∩ {q | 2 * Real.sqrt M < ‖q.2.1 - q.1‖} ∩
        ((fun q : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
            q.2.1 - q.1) ⁻¹' interior (Metric.stdConeFamily d j)) ∩
        {q | 0 < q.2.2} ∩ {q | q.2.2 < M} := by
    ext q
    simp only [mem_ofPred_eq, mem_stabConeAnnulus_iff, mem_inter_iff, mem_preimage]
    tauto
  rw [heq]
  exact ((((isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt continuous_const (by fun_prop))).inter
    (isOpen_interior.preimage (by fun_prop))).inter
    (isOpen_lt continuous_const (by fun_prop))).inter
    (isOpen_lt (by fun_prop) continuous_const)

private lemma measurable_measure_union_of_open_cover {E X : Type*}
    [MeasurableSpace E] [MeasurableSpace X]
    {O : E → Set X} {K : ℕ → Set X} {U : ℕ → Set E}
    (hK : ∀ m, MeasurableSet (K m)) (hU : ∀ m, MeasurableSet (U m))
    (hO : ∀ x, O x = ⋃ (m : ℕ) (_ : x ∈ U m), K m) :
    Measurable fun p : E × Measure X ↦ p.2 (O p.1) := by
  classical
  let T (N : ℕ) (x : E) : Set X := ⋃ i : Fin N, if x ∈ U i.1 then K i.1 else ∅
  have hT_mono (x : E) : Monotone (fun N ↦ T N x) := by
    intro N₁ N₂ hN z hz
    simp only [T, mem_iUnion] at hz ⊢
    obtain ⟨i, hi⟩ := hz
    exact ⟨⟨i.1, i.2.trans_le hN⟩, hi⟩
  have hT_iUnion (x : E) : (⋃ N : ℕ, T N x) = O x := by
    rw [hO x]
    ext z
    simp only [T, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨N, i, hi⟩
      split_ifs at hi with hmem
      · exact ⟨i.1, hmem, hi⟩
      · exact False.elim hi
    · rintro ⟨m, hmem, hm⟩
      refine ⟨m + 1, ⟨m, Nat.lt_succ_self m⟩, ?_⟩
      simp [hmem, hm]
  have hmeas_T (N : ℕ) : Measurable fun p : E × Measure X ↦ p.2 (T N p.1) := by
    let W (b : Fin N → Bool) : Set E :=
      ⋂ i : Fin N, if b i then U i.1 else (U i.1)ᶜ
    let C (b : Fin N → Bool) : Set X :=
      ⋃ i : Fin N, if b i then K i.1 else ∅
    have hW_meas (b : Fin N → Bool) : MeasurableSet (W b) :=
      MeasurableSet.iInter fun i ↦ by cases b i <;> simp [hU i.1]
    have hC_meas (b : Fin N → Bool) : MeasurableSet (C b) :=
      MeasurableSet.iUnion fun i ↦ by cases b i <;> simp [hK i.1]
    have hsum_eq (p : E × Measure X) :
        p.2 (T N p.1) = ∑ b : Fin N → Bool, if p.1 ∈ W b then p.2 (C b) else 0 := by
      let b₀ : Fin N → Bool := fun i ↦ decide (p.1 ∈ U i.1)
      have hb₀_mem : p.1 ∈ W b₀ := by
        simp only [W, mem_iInter, b₀]
        intro i
        by_cases h : p.1 ∈ U i.1 <;> simp [h]
      have hT_eq : T N p.1 = C b₀ := by
        ext z
        simp only [T, C, mem_iUnion, b₀]
        refine exists_congr fun i ↦ ?_
        by_cases h : p.1 ∈ U i.1 <;> simp [h]
      have huniq : ∀ b : Fin N → Bool, p.1 ∈ W b → b = b₀ := by
        intro b hb
        ext i
        have hbi := mem_iInter.mp hb i
        dsimp only [b₀]
        cases hbi_val : b i <;> simp [hbi_val] at hbi <;> simp [hbi]
      rw [hT_eq, Finset.sum_eq_single b₀]
      · simp only [hb₀_mem, ↓reduceIte]
      · intro b _ hne
        simp only [ite_eq_right_iff]
        intro hmem
        exact absurd (huniq b hmem) hne
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ b₀))
    simp_rw [hsum_eq]
    refine Finset.measurable_sum Finset.univ fun b _ ↦ ?_
    exact Measurable.ite ((hW_meas b).preimage measurable_fst)
      ((Measure.measurable_coe (hC_meas b)).comp measurable_snd) measurable_const
  have hsup_eq : (fun p : E × Measure X ↦ p.2 (O p.1)) =
      fun p ↦ ⨆ N : ℕ, p.2 (T N p.1) := by
    ext1 p
    rw [← hT_iUnion p.1, (hT_mono p.1).measure_iUnion]
  rw [hsup_eq]
  exact Measurable.iSup hmeas_T

private lemma isOpen_subset_stabConeAnnulus (d : ℕ) (M : ℝ) (k : ℕ)
    (j : Metric.StdConeIdx d) (K : Set (EuclideanSpace ℝ (Fin d) × ℝ)) (hK : IsCompact K) :
    IsOpen {x : EuclideanSpace ℝ (Fin d) | K ⊆ stabConeAnnulus d M x k j} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hprod : ({x} : Set (EuclideanSpace ℝ (Fin d))) ×ˢ K ⊆
      {q : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) |
        q.2 ∈ stabConeAnnulus d M q.1 k j} := by
    rintro ⟨x', p⟩ ⟨hx', hp⟩
    rw [mem_singleton_iff] at hx'
    subst hx'
    exact hx hp
  obtain ⟨u, _v, hu, _hv, hxu, hKv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hK
      (isOpen_mem_stabConeAnnulus_prod d M k j) hprod
  refine ⟨u, fun x' hx' p hp ↦ ?_, hu, hxu (mem_singleton x)⟩
  have hsub := huv (mk_mem_prod hx' (hKv hp))
  simpa only [mem_ofPred_eq] using hsub

private lemma measurable_measure_stabConeAnnulus_prod (d : ℕ) (M : ℝ) (k : ℕ)
    (j : Metric.StdConeIdx d) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      p.2 (stabConeAnnulus d M p.1 k j) := by
  let D : ℕ → EuclideanSpace ℝ (Fin d) × ℝ :=
    TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d) × ℝ)
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq _
  have : Nonempty (ℕ × {q : ℚ // 0 < q}) := ⟨(0, ⟨1, one_pos⟩)⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × {q : ℚ // 0 < q})
  let K : ℕ → Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    fun m ↦ Metric.closedBall (D (e m).1) ((e m).2.1 : ℝ)
  let U : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun m ↦ {x | K m ⊆ stabConeAnnulus d M x k j}
  have hK_meas (m : ℕ) : MeasurableSet (K m) := measurableSet_closedBall
  have hU_open (m : ℕ) : IsOpen (U m) :=
    isOpen_subset_stabConeAnnulus d M k j (K m) (isCompact_closedBall _ _)
  have hU_meas (m : ℕ) : MeasurableSet (U m) := (hU_open m).measurableSet
  have hO_eq (x : EuclideanSpace ℝ (Fin d)) :
      stabConeAnnulus d M x k j = ⋃ (m : ℕ) (_ : x ∈ U m), K m := by
    ext p
    simp only [mem_iUnion, exists_prop]
    constructor
    · intro hp
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_stabConeAnnulus d M x k j) p hp
      obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (half_pos hε)
      have hq_rat : (0 : ℚ) < q := by exact_mod_cast hq_pos
      obtain ⟨n, hn⟩ := hD.exists_mem_open Metric.isOpen_ball ⟨p, Metric.mem_ball_self hq_pos⟩
      obtain ⟨m, hm⟩ := he (n, ⟨q, hq_rat⟩)
      refine ⟨m, ?_, ?_⟩
      · intro z hz
        simp only [K, hm, Metric.mem_closedBall] at hz
        have hdist : dist z p < ε := by
          have hdn : dist (D n) p < (q : ℝ) := Metric.mem_ball.mp hn
          calc dist z p ≤ dist z (D n) + dist (D n) p := dist_triangle _ _ _
            _ < (q : ℝ) + (q : ℝ) := add_lt_add_of_le_of_lt hz hdn
            _ < ε := by linarith
        exact hball (Metric.mem_ball.mpr hdist)
      · simp only [K, hm, Metric.mem_closedBall, dist_comm p]
        exact (Metric.mem_ball.mp hn).le
    · rintro ⟨m, hx, hm⟩
      exact hx hm
  exact measurable_measure_union_of_open_cover hK_meas hU_meas hO_eq

private lemma measurable_biInf_natCast {α : Type*} [MeasurableSpace α]
    (P : ℕ → α → Prop) (hP : ∀ k, MeasurableSet {a | P k a}) :
    Measurable fun a ↦ ⨅ k ∈ {k : ℕ | P k a}, (k : ℕ∞) := by
  let g : α → ℕ∞ := fun a ↦ ⨅ k ∈ {k : ℕ | P k a}, (k : ℕ∞)
  have hg_single (n : ℕ∞) : MeasurableSet (g ⁻¹' {n}) := by
    rcases eq_or_ne n ⊤ with rfl | hn
    · have heq : g ⁻¹' {⊤} = ⋂ k : ℕ, {a : α | P k a}ᶜ := by
        ext a
        simp only [g, mem_preimage, mem_singleton_iff]
        rw [biInf_natCast_eq_top_iff]
        simp only [mem_iInter, mem_compl_iff, mem_ofPred_eq]
      rw [heq]
      exact MeasurableSet.iInter fun k ↦ (hP k).compl
    · rw [← ENat.natCast_toNat hn]
      set m := n.toNat
      have heq : g ⁻¹' {(m : ℕ∞)} =
          {a : α | P m a} ∩ ⋂ k ∈ Finset.range m, {a : α | P k a}ᶜ := by
        ext a
        simp only [g, mem_preimage, mem_singleton_iff]
        rw [biInf_natCast_eq_natCast_iff]
        simp only [mem_inter_iff, mem_iInter, Finset.mem_range, mem_compl_iff, mem_ofPred_eq]
      rw [heq]
      exact (hP m).inter
        (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ (hP k).compl)
  intro s _
  have hs : g ⁻¹' s = ⋃ n ∈ s, g ⁻¹' {n} := by ext a; simp
  rw [hs]
  exact MeasurableSet.biUnion (Set.to_countable s) fun n _ ↦ hg_single n

/-- Joint Borel measurability of `(x, μ) ↦ stabRadiusENN d M μ x`. -/
lemma measurable_stabRadiusENN_prod (d : ℕ) (M : ℝ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      stabRadiusENN d M p.2 p.1 := by
  let α := EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d) × ℝ)
  have hpred_meas (k : ℕ) : MeasurableSet {p : α | stabRadiusBasePred d M p.2 p.1 k} := by
    have heq : {p : α | stabRadiusBasePred d M p.2 p.1 k} =
        {p : α | 2 * Real.sqrt M < (k : ℝ)} ∩
          ⋂ j : Metric.StdConeIdx d, {p : α | 0 < p.2 (stabConeAnnulus d M p.1 k j)} := by
      ext p
      simp only [mem_ofPred_eq, stabRadiusBasePred_iff, mem_inter_iff, mem_iInter]
    rw [heq]
    refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun j ↦ ?_)
    · by_cases hk : 2 * Real.sqrt M < (k : ℝ)
      · simp [hk]
      · simp [hk]
    · exact measurableSet_lt measurable_const (measurable_measure_stabConeAnnulus_prod d M k j)
  have hg_meas := measurable_biInf_natCast (fun k (p : α) ↦ stabRadiusBasePred d M p.2 p.1 k)
    hpred_meas
  have hcomp : (fun p : α ↦ stabRadiusENN d M p.2 p.1) =
      (fun n : ℕ∞ ↦ 3 * n) ∘ fun p ↦ ⨅ k ∈ {k : ℕ | stabRadiusBasePred d M p.2 p.1 k},
        (k : ℕ∞) := by
    ext1 p; exact stabRadiusENN_def d M p.2 p.1
  rw [hcomp]
  exact Measurable.of_discrete.comp hg_meas

/-- Joint Borel measurability of `(x, μ) ↦ stabRadius d M μ x`. -/
lemma measurable_stabRadius_prod (d : ℕ) (M : ℝ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      stabRadius d M p.2 p.1 := by
  have hcomp : (fun p : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      stabRadius d M p.2 p.1) =
      (fun n : ℕ∞ ↦ if n = ⊤ then (0 : ℝ) else (n.toNat : ℝ)) ∘
        fun p ↦ stabRadiusENN d M p.2 p.1 := by
    ext1 p; exact stabRadius_def d M p.2 p.1
  rw [hcomp]
  exact Measurable.of_discrete.comp (measurable_stabRadiusENN_prod d M)

/-- Borel measurability of `μ ↦ stabRadius d M μ x` for fixed `x`. -/
@[fun_prop] lemma measurable_stabRadius (d : ℕ) (M : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable fun μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦ stabRadius d M μ x := by
  have h1 : Measurable ((fun p : EuclideanSpace ℝ (Fin d) ×
      Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦ stabRadius d M p.2 p.1) ∘
      fun μ ↦ (x, μ)) :=
    (measurable_stabRadius_prod d M).comp (measurable_const.prodMk measurable_id)
  exact h1

end JointMeasurability

section DeterministicGeometry

private lemma exists_mem_support_of_isOpen_measure_pos {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {U : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hU_pos : 0 < μ U) :
    ∃ q ∈ μ.support, q ∈ U := by
  by_contra! h
  have hsub : U ⊆ μ.supportᶜ := fun q hqU hqsupp ↦ h q hqsupp hqU
  have h0 : μ U = 0 := measure_mono_null hsub μ.measure_compl_support
  exact hU_pos.ne' h0

private lemma laguerreCell_subset_sInf_ball_of_ne_top {d : ℕ} (hd : 1 ≤ d)
    {M : ℝ} (hM : 0 ≤ M) {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {x : EuclideanSpace ℝ (Fin d)} {h : ℝ} (hh : 0 ≤ h)
    (hne : stabRadiusENN d M μ x ≠ ⊤) :
    Metric.laguerreCell μ.support (x, h) ⊆
      Metric.ball x ((sInf {k : ℕ | stabRadiusBasePred d M μ x k} : ℕ) : ℝ) := by
  obtain ⟨k₀, hk₀⟩ := exists_stabRadiusBasePred_of_ne_top hne
  let k_inf : ℕ := sInf {k : ℕ | stabRadiusBasePred d M μ x k}
  have hk_inf : stabRadiusBasePred d M μ x k_inf := Nat.sInf_mem (s := {k : ℕ |
    stabRadiusBasePred d M μ x k}) ⟨k₀, hk₀⟩
  refine Metric.laguerreCell_subset_ball_of_stdConeFamily hd (z := M) hM hh fun j ↦ ?_
  obtain ⟨q, hq_supp, hq_mem⟩ := exists_mem_support_of_isOpen_measure_pos (hk_inf.2 j)
  rw [mem_stabConeAnnulus_iff] at hq_mem
  exact ⟨q, hq_supp, hq_mem.2.2.2.2.le, hq_mem.2.1, hq_mem.1,
    interior_subset hq_mem.2.2.1⟩

/-- Whenever `stabRadiusENN d M μ x ≠ ⊤` and `0 ≤ M, 0 ≤ h`, the Laguerre cell
`C((x, h), μ.support)` is contained in the open ball `B(x, stabRadius d M μ x)`. -/
theorem laguerreCell_subset_ball_of_stabRadiusENN_ne_top {d : ℕ} (hd : 1 ≤ d)
    {M : ℝ} (hM : 0 ≤ M) {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {x : EuclideanSpace ℝ (Fin d)} {h : ℝ} (hh : 0 ≤ h)
    (hne : stabRadiusENN d M μ x ≠ ⊤) :
    Metric.laguerreCell μ.support (x, h) ⊆ Metric.ball x (stabRadius d M μ x) := by
  refine (laguerreCell_subset_sInf_ball_of_ne_top hd hM hh hne).trans
    (Metric.ball_subset_ball ?_)
  rw [stabRadius_eq_three_mul_sInf hne]
  have hnonneg : (0 : ℝ) ≤ ((sInf {k : ℕ | stabRadiusBasePred d M μ x k} : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  linarith

/-- Closed-ball containment `C((x, h), μ.support) ⊆ closedBall x (stabRadius d M μ x)`. -/
theorem laguerreCell_subset_closedBall_of_stabRadiusENN_ne_top {d : ℕ} (hd : 1 ≤ d)
    {M : ℝ} (hM : 0 ≤ M) {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {x : EuclideanSpace ℝ (Fin d)} {h : ℝ} (hh : 0 ≤ h)
    (hne : stabRadiusENN d M μ x ≠ ⊤) :
    Metric.laguerreCell μ.support (x, h) ⊆ Metric.closedBall x (stabRadius d M μ x) :=
  (laguerreCell_subset_ball_of_stabRadiusENN_ne_top hd hM hh hne).trans
    Metric.ball_subset_closedBall

/-- Deterministic local stabilization property: adding a site `(x', h')` with `0 ≤ h'` and
`stabRadius d M μ x < ‖x - x'‖` leaves `C((x, h), μ.support)` unchanged (`0 ≤ h ≤ M`). -/
theorem laguerreCell_add_dirac_eq_of_lt {d : ℕ} (hd : 1 ≤ d) {M : ℝ} (hM : 0 ≤ M)
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {x x' : EuclideanSpace ℝ (Fin d)}
    {h h' : ℝ} (hh0 : 0 ≤ h) (hhM : h ≤ M) (hh' : 0 ≤ h')
    (hne : stabRadiusENN d M μ x ≠ ⊤)
    (hdist : stabRadius d M μ x < ‖x - x'‖) :
    Metric.laguerreCell μ.support (x, h) =
      Metric.laguerreCell (μ + Measure.dirac (x', h')).support (x, h) := by
  rw [support_add_dirac]
  refine Set.Subset.antisymm ?_ (Metric.laguerreCell_antitone (x, h) (Set.subset_insert _ _))
  intro y hy q hq
  rcases hq with rfl | hq_supp
  · obtain ⟨k₀, hk₀⟩ := exists_stabRadiusBasePred_of_ne_top hne
    let k_inf : ℕ := sInf {k : ℕ | stabRadiusBasePred d M μ x k}
    have hk_inf : stabRadiusBasePred d M μ x k_inf := Nat.sInf_mem (s := {k : ℕ |
      stabRadiusBasePred d M μ x k}) ⟨k₀, hk₀⟩
    have hy_ball : y ∈ Metric.ball x (k_inf : ℝ) :=
      laguerreCell_subset_sInf_ball_of_ne_top hd hM hh0 hne hy
    have hy_norm : ‖y - x‖ < (k_inf : ℝ) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
    have hk_pos : 0 < (k_inf : ℝ) :=
      lt_of_le_of_lt (mul_nonneg zero_le_two (Real.sqrt_nonneg M)) hk_inf.1
    have h4M_lt : 4 * M < (k_inf : ℝ) ^ 2 := by
      have hsq : (2 * Real.sqrt M) ^ 2 < (k_inf : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hk_inf.1 (mul_nonneg zero_le_two (Real.sqrt_nonneg M)) two_ne_zero
      rwa [mul_pow, Real.sq_sqrt hM, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
    have hlhs : Metric.laguerreWeightPower y (x, h) < (5 / 4 : ℝ) * (k_inf : ℝ) ^ 2 := by
      rw [Metric.laguerreWeightPower_apply]
      have hy_sq : ‖y - x‖ ^ 2 < (k_inf : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hy_norm (norm_nonneg _) two_ne_zero
      linarith
    have htri : ‖x - x'‖ ≤ ‖y - x‖ + ‖y - x'‖ := by
      have ht := dist_triangle x y x'
      simpa [dist_eq_norm, norm_sub_rev x y] using ht
    rw [stabRadius_eq_three_mul_sInf hne] at hdist
    have hdist' : 3 * (k_inf : ℝ) < ‖x - x'‖ := hdist
    have hy'_norm : 2 * (k_inf : ℝ) < ‖y - x'‖ := by linarith
    have hrhs : 4 * (k_inf : ℝ) ^ 2 < Metric.laguerreWeightPower y (x', h') := by
      rw [Metric.laguerreWeightPower_apply]
      have hsq : (2 * (k_inf : ℝ)) ^ 2 < ‖y - x'‖ ^ 2 :=
        pow_lt_pow_left₀ hy'_norm (by linarith) two_ne_zero
      linarith [show (2 * (k_inf : ℝ)) ^ 2 = 4 * (k_inf : ℝ) ^ 2 by ring]
    have hpow_pos : 0 < (k_inf : ℝ) ^ 2 := sq_pos_of_pos hk_pos
    linarith
  · exact hy q hq_supp

end DeterministicGeometry

section StabilizationTheorem

private lemma exists_stdConeIdx_nonempty {d : ℕ} (hd : 1 ≤ d) :
    Nonempty (Metric.StdConeIdx d) :=
  ⟨⟨⟨0, hd⟩, true, fun _ ↦ 0⟩⟩

private lemma exists_cone_volume_pos {d : ℕ} (hd : 1 ≤ d) :
    ∃ Vmin : ℝ, 0 < Vmin ∧ ∀ j : Metric.StdConeIdx d,
      ENNReal.ofReal Vmin ≤
        volume ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \
          Metric.closedBall 0 (1 / 2)) ∩ interior (Metric.stdConeFamily d j)) := by
  have : Nonempty (Metric.StdConeIdx d) := exists_stdConeIdx_nonempty hd
  let : Fintype (Metric.StdConeIdx d) := Fintype.ofFinite (Metric.StdConeIdx d)
  let S₀ (j : Metric.StdConeIdx d) : Set (EuclideanSpace ℝ (Fin d)) :=
    (Metric.ball 0 1 \ Metric.closedBall 0 (1 / 2)) ∩ interior (Metric.stdConeFamily d j)
  let v₀ (j : Metric.StdConeIdx d) : ℝ := (volume (S₀ j)).toReal
  have hv₀_lt_top (j : Metric.StdConeIdx d) : volume (S₀ j) < ∞ :=
    (measure_mono (Set.inter_subset_left.trans Set.sdiff_subset)).trans_lt
      MeasureTheory.measure_ball_lt_top
  have hv₀_pos (j : Metric.StdConeIdx d) : 0 < v₀ j :=
    ENNReal.toReal_pos
      (Metric.volume_annulus_inter_interior_stdConeFamily_pos hd j
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).ne'
      (hv₀_lt_top j).ne
  let Vmin := Finset.univ.inf' Finset.univ_nonempty v₀
  have hVmin_pos : 0 < Vmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hv₀_pos j
  refine ⟨Vmin, hVmin_pos, fun j ↦ ?_⟩
  rw [← ENNReal.ofReal_toReal (hv₀_lt_top j).ne]
  exact ENNReal.ofReal_le_ofReal (Finset.inf'_le v₀ (Finset.mem_univ j))

private lemma fmeas_Ioo_pos_and_lt_top {Fmeas : Measure ℝ}
    [IsFiniteMeasureOnCompacts Fmeas] (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    {M : ℝ} (hFM : Fmeas (Set.Ici M) = 0) :
    0 < Fmeas.real (Set.Ioo 0 M) ∧
      ENNReal.ofReal (Fmeas.real (Set.Ioo 0 M)) = Fmeas (Set.Ioo 0 M) := by
  have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ioo 0 M ∪ Set.Ici M := by
    intro t ht
    rcases lt_or_ge t M with hlt | hge
    · exact Or.inl ⟨ht, hlt⟩
    · exact Or.inr hge
  have hne : Fmeas (Set.Ioo 0 M) ≠ 0 := by
    intro h0
    apply hFpos
    exact measure_mono_null hsub (measure_union_null h0 hFM)
  have hlt : Fmeas (Set.Ioo 0 M) < ∞ :=
    (measure_mono Set.Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  exact ⟨ENNReal.toReal_pos hne hlt.ne, ENNReal.ofReal_toReal hlt.ne⟩

private lemma stabConeAnnulus_measure_ge {d : ℕ} (hd : 1 ≤ d) {M : ℝ}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas] {Vmin : ℝ} (hVmin0 : 0 ≤ Vmin)
    (hVmin : ∀ j : Metric.StdConeIdx d,
      ENNReal.ofReal Vmin ≤
        volume ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \
          Metric.closedBall 0 (1 / 2)) ∩ interior (Metric.stdConeFamily d j)))
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : 4 * Real.sqrt M ≤ (k : ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (j : Metric.StdConeIdx d) :
    ENNReal.ofReal ((k : ℝ) * (Vmin * Fmeas.real (Set.Ioo 0 M))) ≤
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas)
        (stabConeAnnulus d M x k j) := by
  have : SigmaFinite Fmeas := MeasureTheory.sigmaFinite_of_locallyFinite
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  let S₀ : Set (EuclideanSpace ℝ (Fin d)) :=
    (Metric.ball 0 1 \ Metric.closedBall 0 (1 / 2)) ∩ interior (Metric.stdConeFamily d j)
  let A_x : Set (EuclideanSpace ℝ (Fin d)) :=
    (Metric.ball x (k : ℝ) \ Metric.closedBall x (2 * Real.sqrt M)) ∩
      (x +ᵥ interior (Metric.stdConeFamily d j))
  let A_0 : Set (EuclideanSpace ℝ (Fin d)) :=
    (Metric.ball 0 (k : ℝ) \ Metric.closedBall 0 (2 * Real.sqrt M)) ∩
      interior (Metric.stdConeFamily d j)
  have hAx_eq : A_x = x +ᵥ A_0 := by
    ext y
    simp only [A_x, A_0, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
      mem_inter_iff, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall,
      dist_eq_norm, sub_zero]
  have hsmul_sub : (k : ℝ) • S₀ ⊆ A_0 := by
    intro y hy
    rcases Set.mem_smul_set.mp hy with ⟨z, hz, rfl⟩
    simp only [S₀, mem_inter_iff, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall,
      dist_zero_right, not_le] at hz
    have hnorm : ‖(k : ℝ) • z‖ = (k : ℝ) * ‖z‖ := by
      rw [norm_smul, Real.norm_of_nonneg hk_pos.le]
    refine ⟨⟨?_, ?_⟩, Metric.smul_mem_interior_stdConeFamily hk_pos hz.2⟩
    · simp only [Metric.mem_ball, dist_zero_right, hnorm]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hz.1.1 hk_pos
    · simp only [Metric.mem_closedBall, dist_zero_right, not_le, hnorm]
      have h1 : (k : ℝ) * (1 / 2 : ℝ) < (k : ℝ) * ‖z‖ :=
        mul_lt_mul_of_pos_left hz.1.2 hk_pos
      linarith
  have hvol_smul : volume ((k : ℝ) • S₀) = ENNReal.ofReal ((k : ℝ) ^ d) * volume S₀ := by
    rw [Measure.addHaar_smul, finrank_euclideanSpace_fin,
      abs_of_nonneg (pow_nonneg hk_pos.le d)]
  have hvol_ge : ENNReal.ofReal ((k : ℝ) * Vmin) ≤ volume A_x := by
    rw [hAx_eq, measure_vadd]
    have hkd : (k : ℝ) ≤ (k : ℝ) ^ d := le_self_pow₀ hk_ge_one (by omega)
    have h1 : ENNReal.ofReal ((k : ℝ) * Vmin) ≤ ENNReal.ofReal ((k : ℝ) ^ d * Vmin) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hkd hVmin0)
    calc ENNReal.ofReal ((k : ℝ) * Vmin)
        ≤ ENNReal.ofReal ((k : ℝ) ^ d * Vmin) := h1
      _ = ENNReal.ofReal ((k : ℝ) ^ d) * ENNReal.ofReal Vmin :=
          ENNReal.ofReal_mul (pow_nonneg hk_pos.le d)
      _ ≤ ENNReal.ofReal ((k : ℝ) ^ d) * volume S₀ :=
          mul_le_mul_of_nonneg_left (hVmin j) (by positivity)
      _ = volume ((k : ℝ) • S₀) := hvol_smul.symm
      _ ≤ volume A_0 := measure_mono hsmul_sub
  rw [stabConeAnnulus_def, Measure.prod_prod]
  have hF_le : ENNReal.ofReal (Fmeas.real (Set.Ioo 0 M)) ≤ Fmeas (Set.Ioo 0 M) := by
    rw [Measure.real]; exact ENNReal.ofReal_toReal_le
  calc ENNReal.ofReal ((k : ℝ) * (Vmin * Fmeas.real (Set.Ioo 0 M)))
      = ENNReal.ofReal ((k : ℝ) * Vmin) * ENNReal.ofReal (Fmeas.real (Set.Ioo 0 M)) := by
        rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hk_pos.le hVmin0)]
    _ ≤ volume A_x * Fmeas (Set.Ioo 0 M) := mul_le_mul' hvol_ge hF_le

private lemma expNeg_ofReal_eq {r : ℝ} (hr : 0 ≤ r) :
    (ENNReal.expNeg (ENNReal.ofReal r) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-r)) := by
  rw [ENNReal.ofReal_eq_coe_nnreal hr, ENNReal.expNeg_coe,
    ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos (-r)).le]
  congr 1
  ext
  exact Real.coe_toNNReal _ (Real.exp_pos (-r)).le

private lemma prob_not_stabRadiusBasePred_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 1 ≤ d) {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    {M : ℝ} {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {Vmin : ℝ} (hVmin0 : 0 ≤ Vmin)
    (hVmin : ∀ j : Metric.StdConeIdx d,
      ENNReal.ofReal Vmin ≤
        volume ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \
          Metric.closedBall 0 (1 / 2)) ∩ interior (Metric.stdConeFamily d j)))
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : 4 * Real.sqrt M ≤ (k : ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    let _ := Fintype.ofFinite (Metric.StdConeIdx d)
    P {ω | ¬ stabRadiusBasePred d M (N ω) x k} ≤
      ENNReal.ofReal ((Fintype.card (Metric.StdConeIdx d) : ℝ) *
        Real.exp (-((k : ℝ) * (Vmin * Fmeas.real (Set.Ioo 0 M))))) := by
  let : Fintype (Metric.StdConeIdx d) := Fintype.ofFinite (Metric.StdConeIdx d)
  have hk2 : 2 * Real.sqrt M < (k : ℝ) := by
    have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    rcases eq_or_lt_of_le (Real.sqrt_nonneg M) with h0 | hpos
    · rw [← h0, mul_zero]; linarith
    · linarith
  have hsub : {ω | ¬ stabRadiusBasePred d M (N ω) x k} ⊆
      ⋃ j : Metric.StdConeIdx d, {ω | N ω (stabConeAnnulus d M x k j) = 0} := by
    intro ω hω
    simp only [mem_ofPred_eq, stabRadiusBasePred_iff, not_and, not_forall, not_lt,
      nonpos_iff_eq_zero] at hω
    exact mem_iUnion.mpr (hω hk2)
  have hvoid (j : Metric.StdConeIdx d) :
      P {ω | N ω (stabConeAnnulus d M x k j) = 0} ≤
        ENNReal.ofReal (Real.exp (-((k : ℝ) * (Vmin * Fmeas.real (Set.Ioo 0 M))))) := by
    rw [← Measure.voidProb_def, hN.voidProb_eq (measurableSet_stabConeAnnulus d M x k j)]
    have hle := ENNReal.antitone_expNeg
      (stabConeAnnulus_measure_ge (Fmeas := Fmeas) hd hVmin0 hVmin hk1 hkM x j)
    have hle' : (ENNReal.expNeg (((volume : Measure _).prod Fmeas)
        (stabConeAnnulus d M x k j)) : ℝ≥0∞) ≤
        (ENNReal.expNeg (ENNReal.ofReal
          ((k : ℝ) * (Vmin * Fmeas.real (Set.Ioo 0 M)))) : ℝ≥0∞) := by
      exact_mod_cast hle
    refine hle'.trans_eq (expNeg_ofReal_eq ?_)
    exact mul_nonneg (Nat.cast_nonneg k) (mul_nonneg hVmin0 measureReal_nonneg)
  calc P {ω | ¬ stabRadiusBasePred d M (N ω) x k}
      ≤ P (⋃ j : Metric.StdConeIdx d, {ω | N ω (stabConeAnnulus d M x k j) = 0}) :=
        measure_mono hsub
    _ ≤ ∑' j : Metric.StdConeIdx d, P {ω | N ω (stabConeAnnulus d M x k j) = 0} :=
        measure_iUnion_le _
    _ = ∑ j : Metric.StdConeIdx d, P {ω | N ω (stabConeAnnulus d M x k j) = 0} :=
        tsum_fintype _
    _ ≤ ∑ _j : Metric.StdConeIdx d,
        ENNReal.ofReal (Real.exp (-((k : ℝ) * (Vmin * Fmeas.real (Set.Ioo 0 M))))) :=
        Finset.sum_le_sum fun j _ ↦ hvoid j
    _ = ENNReal.ofReal ((Fintype.card (Metric.StdConeIdx d) : ℝ) *
          Real.exp (-((k : ℝ) * (Vmin * Fmeas.real (Set.Ioo 0 M))))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]

/-- Measurability of `ω ↦ stabRadius d M (N ω) x` for any Poisson random measure `N`. -/
@[fun_prop] lemma measurable_stabRadius_prm {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {M : ℝ} {Λ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable fun ω ↦ stabRadius d M (N ω) x :=
  (measurable_stabRadius d M x).comp hN.measurable

/-- Almost-sure finiteness of `stabRadiusENN d M (N ω) x`. -/
theorem ae_stabRadiusENN_ne_top {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hFpos : Fmeas (Set.Ioi 0) ≠ 0) {M : ℝ} (hFM : Fmeas (Set.Ici M) = 0)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, stabRadiusENN d M (N ω) x ≠ ⊤ := by
  let : Fintype (Metric.StdConeIdx d) := Fintype.ofFinite (Metric.StdConeIdx d)
  obtain ⟨Vmin, hVmin_pos, hVmin⟩ := exists_cone_volume_pos hd
  obtain ⟨hw_pos, _⟩ := fmeas_Ioo_pos_and_lt_top hFpos hFM
  let α : ℝ := Vmin * Fmeas.real (Set.Ioo 0 M)
  have hα_pos : 0 < α := mul_pos hVmin_pos hw_pos
  let k : ℕ → ℕ := fun n ↦ n + ⌈4 * Real.sqrt M⌉₊ + 1
  have htop_le (n : ℕ) :
      P {ω | stabRadiusENN d M (N ω) x = ⊤} ≤
        ENNReal.ofReal ((Fintype.card (Metric.StdConeIdx d) : ℝ) *
          Real.exp (-((k n : ℝ) * α))) := by
    have hsub : {ω | stabRadiusENN d M (N ω) x = ⊤} ⊆
        {ω | ¬ stabRadiusBasePred d M (N ω) x (k n)} := by
      intro ω hω hpred
      rw [mem_ofPred_eq] at hω
      exact (stabRadiusENN_ne_top_iff.mpr ⟨k n, hpred⟩) hω
    have hk1 : 1 ≤ k n := by dsimp [k]; omega
    have hkM : 4 * Real.sqrt M ≤ (k n : ℝ) := by
      have hceil : 4 * Real.sqrt M ≤ (⌈4 * Real.sqrt M⌉₊ : ℝ) := Nat.le_ceil _
      have hle : ⌈4 * Real.sqrt M⌉₊ ≤ k n := by dsimp [k]; omega
      exact hceil.trans (Nat.cast_le.mpr hle)
    exact (measure_mono hsub).trans
      (prob_not_stabRadiusBasePred_le hd hN hVmin_pos.le hVmin hk1 hkM x)
  have htend_arg : Tendsto (fun n : ℕ ↦ -((k n : ℝ) * α)) atTop atBot := by
    have hk_tend : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b ↦ ⟨⌈max b 0⌉₊, fun n hn ↦ ?_⟩
      have hbn : b ≤ (n : ℝ) := (le_max_left b 0).trans
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
      have hnk : (n : ℝ) ≤ (k n : ℝ) := Nat.cast_le.mpr (by dsimp [k]; omega)
      exact hbn.trans hnk
    exact Filter.tendsto_neg_atTop_atBot.comp (hk_tend.atTop_mul_const hα_pos)
  have htend_real :
      Tendsto (fun n : ℕ ↦ (Fintype.card (Metric.StdConeIdx d) : ℝ) *
        Real.exp (-((k n : ℝ) * α))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp htend_arg)
  have htend_enn :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((Fintype.card (Metric.StdConeIdx d) : ℝ) *
        Real.exp (-((k n : ℝ) * α)))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal htend_real
  have hzero : P {ω | stabRadiusENN d M (N ω) x = ⊤} = 0 :=
    le_antisymm (ge_of_tendsto htend_enn (Eventually.of_forall htop_le)) (by positivity)
  exact ae_iff.mpr (by simpa only [not_not] using hzero)

/-- Almost-sure positivity of `stabRadius d M (N ω) x` (Theorem 5 positivity). -/
theorem ae_stabRadius_pos {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hFpos : Fmeas (Set.Ioi 0) ≠ 0) {M : ℝ} (hFM : Fmeas (Set.Ici M) = 0)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, 0 < stabRadius d M (N ω) x := by
  filter_upwards [ae_stabRadiusENN_ne_top hd hFpos hFM hN x] with ω hω
  exact stabRadius_pos_of_ne_top hω

/-- Theorem 5, Property 1: almost surely, for all `h ∈ (0, M)`, `x' : ℝ^d`, and `h' ≥ 0` with
`‖x - x'‖ > stabRadius d M (N ω) x`, inserting `(x', h')` leaves `C((x, h), (N ω).support)`
unchanged. -/
theorem stabilization_cell_invariant {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hFpos : Fmeas (Set.Ioi 0) ≠ 0) {M : ℝ} (hM : 0 < M) (hFM : Fmeas (Set.Ici M) = 0)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, ∀ (h : ℝ), h ∈ Set.Ioo 0 M → ∀ (x' : EuclideanSpace ℝ (Fin d)) (h' : ℝ),
      0 ≤ h' → stabRadius d M (N ω) x < ‖x - x'‖ →
        Metric.laguerreCell (N ω).support (x, h) =
          Metric.laguerreCell (N ω + Measure.dirac (x', h')).support (x, h) := by
  filter_upwards [ae_stabRadiusENN_ne_top hd hFpos hFM hN x] with ω hω
  intro h hh x' h' hh' hdist
  exact laguerreCell_add_dirac_eq_of_lt hd hM.le hh.1.le hh.2.le hh' hω hdist

/-- Theorem 5, Property 2 (open-ball form): almost surely, `C((x, h), (N ω).support)` is
contained in `Metric.ball x (stabRadius d M (N ω) x)` for all `h ∈ (0, M)`. -/
theorem stabilization_cell_subset_ball {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hFpos : Fmeas (Set.Ioi 0) ≠ 0) {M : ℝ} (hM : 0 < M) (hFM : Fmeas (Set.Ici M) = 0)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, ∀ (h : ℝ), h ∈ Set.Ioo 0 M →
      Metric.laguerreCell (N ω).support (x, h) ⊆ Metric.ball x (stabRadius d M (N ω) x) := by
  filter_upwards [ae_stabRadiusENN_ne_top hd hFpos hFM hN x] with ω hω
  intro h hh
  exact laguerreCell_subset_ball_of_stabRadiusENN_ne_top hd hM.le hh.1.le hω

/-- Theorem 5, Property 2 (closed-ball form): almost surely, `C((x, h), (N ω).support)` is
contained in `Metric.closedBall x (stabRadius d M (N ω) x)` for all `h ∈ (0, M)`. -/
theorem stabilization_cell_subset_closedBall {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 1 ≤ d) {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hFpos : Fmeas (Set.Ioi 0) ≠ 0) {M : ℝ} (hM : 0 < M) (hFM : Fmeas (Set.Ici M) = 0)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, ∀ (h : ℝ), h ∈ Set.Ioo 0 M →
      Metric.laguerreCell (N ω).support (x, h) ⊆
        Metric.closedBall x (stabRadius d M (N ω) x) := by
  filter_upwards [stabilization_cell_subset_ball hd hFpos hM hFM hN x] with ω hω
  intro h hh
  exact (hω h hh).trans Metric.ball_subset_closedBall

/-- Theorem 5, Property 3 (exponential tail bound): there exist `c₁, c₂ > 0` independent of `x`
such that `P.real {ω | r < stabRadius d M (N ω) x} < c₁ * Real.exp (-c₂ * r)` for all
`r ≥ 0`. -/
theorem stabilization_tail_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hFpos : Fmeas (Set.Ioi 0) ≠ 0) {M : ℝ} (hFM : Fmeas (Set.Ici M) = 0)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 ≤ r →
        P.real {ω | r < stabRadius d M (N ω) x} < c₁ * Real.exp (-c₂ * r) := by
  have := hN.isProbabilityMeasure
  let : Fintype (Metric.StdConeIdx d) := Fintype.ofFinite (Metric.StdConeIdx d)
  have : Nonempty (Metric.StdConeIdx d) := exists_stdConeIdx_nonempty hd
  obtain ⟨Vmin, hVmin_pos, hVmin⟩ := exists_cone_volume_pos hd
  obtain ⟨hw_pos, _⟩ := fmeas_Ioo_pos_and_lt_top hFpos hFM
  let α : ℝ := Vmin * Fmeas.real (Set.Ioo 0 M)
  have hα_pos : 0 < α := mul_pos hVmin_pos hw_pos
  let k₀ : ℕ := ⌈4 * Real.sqrt M⌉₊ + 1
  let Rmin : ℝ := 3 * (k₀ : ℝ)
  let c₂ : ℝ := α / 3
  let Ccard : ℝ := (Fintype.card (Metric.StdConeIdx d) : ℝ)
  let c₁ : ℝ := Ccard * Real.exp α + Real.exp (c₂ * Rmin) + 1
  have hCcard_pos : 0 < Ccard := Nat.cast_pos.mpr Fintype.card_pos
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨c₁, c₂, hc₁_pos, hc₂_pos, fun x r hr ↦ ?_⟩
  rcases lt_or_ge r Rmin with hlt | hge
  · have hprob_le : P.real {ω | r < stabRadius d M (N ω) x} ≤ 1 := measureReal_le_one
    have h1 : 1 = Real.exp (c₂ * r) * Real.exp (-c₂ * r) := by
      rw [← Real.exp_add]; simp
    have h2 : Real.exp (c₂ * r) < c₁ := by
      have hle : Real.exp (c₂ * r) ≤ Real.exp (c₂ * Rmin) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt.le hc₂_pos.le)
      have hexp_pos : 0 < Ccard * Real.exp α := mul_pos hCcard_pos (Real.exp_pos α)
      dsimp [c₁]; linarith
    have h3 : 1 < c₁ * Real.exp (-c₂ * r) := by
      rw [h1]
      exact mul_lt_mul_of_pos_right h2 (Real.exp_pos _)
    exact hprob_le.trans_lt h3
  · let k : ℕ := ⌊r / 3⌋₊
    have hk_ge_k₀ : k₀ ≤ k := by
      apply Nat.le_floor
      have : (k₀ : ℝ) = Rmin / 3 := by dsimp [Rmin]; ring
      rw [this]
      linarith
    have hk1 : 1 ≤ k := (by dsimp [k₀]; omega : 1 ≤ k₀).trans hk_ge_k₀
    have hkM : 4 * Real.sqrt M ≤ (k : ℝ) := by
      have hceil : 4 * Real.sqrt M ≤ (⌈4 * Real.sqrt M⌉₊ : ℝ) := Nat.le_ceil _
      have hle : (⌈4 * Real.sqrt M⌉₊ : ℝ) ≤ (k : ℝ) :=
        Nat.cast_le.mpr (le_trans (by dsimp [k₀]; omega) hk_ge_k₀)
      exact hceil.trans hle
    have hsub : {ω | r < stabRadius d M (N ω) x} ⊆
        {ω | ¬ stabRadiusBasePred d M (N ω) x k} := by
      intro ω hω hpred
      rw [mem_ofPred_eq] at hω
      have hne : stabRadiusENN d M (N ω) x ≠ ⊤ := by
        intro htop
        simp only [stabRadius_def, htop, ↓reduceIte] at hω
        linarith
      rw [stabRadius_eq_three_mul_sInf hne] at hω
      have hk_le_r3 : (k : ℝ) ≤ r / 3 := Nat.floor_le (div_nonneg hr (by norm_num))
      have hk_lt_sInf :
          (k : ℝ) < ((sInf {m : ℕ | stabRadiusBasePred d M (N ω) x m} : ℕ) : ℝ) := by
        linarith
      have hle_sInf : sInf {m : ℕ | stabRadiusBasePred d M (N ω) x m} ≤ k := Nat.sInf_le hpred
      have : ((sInf {m : ℕ | stabRadiusBasePred d M (N ω) x m} : ℕ) : ℝ) ≤ (k : ℝ) :=
        Nat.cast_le.mpr hle_sInf
      linarith
    have hbound := (measure_mono hsub).trans
      (prob_not_stabRadiusBasePred_le hd hN hVmin_pos.le hVmin hk1 hkM x)
    have hreal_le : P.real {ω | r < stabRadius d M (N ω) x} ≤
        Ccard * Real.exp (-((k : ℝ) * α)) := by
      rw [Measure.real]
      have hne : ENNReal.ofReal (Ccard * Real.exp (-((k : ℝ) * α))) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hto : (P {ω | r < stabRadius d M (N ω) x}).toReal ≤
          (ENNReal.ofReal (Ccard * Real.exp (-((k : ℝ) * α)))).toReal :=
        ENNReal.toReal_mono hne hbound
      rwa [ENNReal.toReal_ofReal (mul_nonneg hCcard_pos.le (Real.exp_pos _).le)] at hto
    have hrk : r / 3 - 1 < (k : ℝ) := by
      have := Nat.lt_floor_add_one (r / 3)
      dsimp [k]; linarith
    have hexp_lt : Real.exp (-((k : ℝ) * α)) < Real.exp (α - c₂ * r) := by
      apply Real.exp_lt_exp.mpr
      have : -((k : ℝ) * α) < -(r / 3 - 1) * α := by nlinarith
      have heq : -(r / 3 - 1) * α = α - c₂ * r := by dsimp [c₂]; ring
      linarith
    have hexp_split : Ccard * Real.exp (α - c₂ * r) = (Ccard * Real.exp α) * Real.exp (-c₂ * r) :=
      by rw [sub_eq_add_neg, Real.exp_add, neg_mul, mul_assoc]
    have hc₁_lt : (Ccard * Real.exp α) * Real.exp (-c₂ * r) < c₁ * Real.exp (-c₂ * r) := by
      refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
      have : 0 < Real.exp (c₂ * Rmin) := Real.exp_pos _
      dsimp [c₁]; linarith
    exact hreal_le.trans_lt ((mul_lt_mul_of_pos_left hexp_lt hCcard_pos).trans
      (by rw [hexp_split]; exact hc₁_lt))

/-- All polynomial moments of `stabRadius d M (N ω) x` are `P`-integrable. -/
theorem stabilization_moments_finite {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hFpos : Fmeas (Set.Ioi 0) ≠ 0) {M : ℝ} (hFM : Fmeas (Set.Ici M) = 0)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    (x : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    Integrable (fun ω ↦ stabRadius d M (N ω) x ^ m) P := by
  have := hN.isProbabilityMeasure
  obtain ⟨c₁, c₂, hc₁, hc₂, htail⟩ := stabilization_tail_bound hd hFpos hFM hN
  let R : Ω → ℝ := fun ω ↦ stabRadius d M (N ω) x
  have hR_meas : Measurable R := measurable_stabRadius_prm hN x
  have hR_nonneg (ω : Ω) : 0 ≤ R ω := stabRadius_nonneg d M (N ω) x
  have hf_meas : Measurable fun ω ↦ R ω ^ m := hR_meas.pow_const m
  let E (n : ℕ) : Set Ω := {ω | (n : ℝ) ≤ R ω ∧ R ω < (n : ℝ) + 1}
  have hE_meas (n : ℕ) : MeasurableSet (E n) :=
    (measurableSet_le measurable_const hR_meas).inter
      (measurableSet_lt hR_meas measurable_const)
  let C : ℝ := max 1 (c₁ * Real.exp c₂)
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hPE_le (n : ℕ) : P (E n) ≤ ENNReal.ofReal (C * (Real.exp (-c₂)) ^ n) := by
    cases n with
    | zero =>
      calc P (E 0) ≤ 1 := prob_le_one
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (C * (Real.exp (-c₂)) ^ 0) := by
          rw [pow_zero, mul_one]
          exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    | succ k =>
      have hsub : E (k + 1) ⊆ {ω | (k : ℝ) < R ω} := by
        intro ω hω
        dsimp only [E, mem_ofPred_eq] at hω ⊢
        have h1 : ((k + 1 : ℕ) : ℝ) ≤ R ω := hω.1
        push_cast at h1
        linarith
      have htail_k := htail x (k : ℝ) (Nat.cast_nonneg k)
      have hP_real : P.real (E (k + 1)) ≤ C * (Real.exp (-c₂)) ^ (k + 1) := by
        refine le_of_lt ?_
        calc P.real (E (k + 1))
            ≤ P.real {ω | (k : ℝ) < R ω} := measureReal_mono hsub
          _ < c₁ * Real.exp (-c₂ * (k : ℝ)) := htail_k
          _ = (c₁ * Real.exp c₂) * (Real.exp (-c₂)) ^ (k + 1) := by
            rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]
            have hexp : Real.exp c₂ * Real.exp (-((k : ℝ) + 1) * c₂) =
                Real.exp (-c₂ * (k : ℝ)) := by
              rw [← Real.exp_add]
              congr 1; ring
            calc c₁ * Real.exp (-c₂ * (k : ℝ))
                = c₁ * (Real.exp c₂ * Real.exp (-((k : ℝ) + 1) * c₂)) := by rw [hexp]
              _ = (c₁ * Real.exp c₂) * Real.exp (-((k : ℝ) + 1) * c₂) := by ring
              _ = (c₁ * Real.exp c₂) * Real.exp (((k : ℝ) + 1) * (-c₂)) := by
                congr 2; ring
          _ ≤ C * (Real.exp (-c₂)) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (Real.exp_pos _).le _)
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def]
      exact ENNReal.ofReal_le_ofReal hP_real
  have hbound_pt (ω : Ω) :
      ‖R ω ^ m‖ₑ ≤ ∑' n : ℕ, (E n).indicator (fun _ ↦ ENNReal.ofReal (((n : ℝ) + 1) ^ m)) ω := by
    let n₀ := ⌊R ω⌋₊
    have hn₀ : ω ∈ E n₀ := ⟨Nat.floor_le (hR_nonneg ω), Nat.lt_floor_add_one (R ω)⟩
    have hpow_le : ‖R ω ^ m‖ₑ ≤ ENNReal.ofReal (((n₀ : ℝ) + 1) ^ m) := by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pow_nonneg (hR_nonneg ω) m)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hR_nonneg ω) hn₀.2.le m)
    refine hpow_le.trans ?_
    rw [← Set.indicator_of_mem hn₀ (fun _ ↦ ENNReal.ofReal (((n₀ : ℝ) + 1) ^ m))]
    exact le_tsum
      (fun n ↦ (E n).indicator (fun _ ↦ ENNReal.ofReal (((n : ℝ) + 1) ^ m)) ω) n₀
  let a (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ m * (C * (Real.exp (-c₂)) ^ n)
  have ha_nonneg (n : ℕ) : 0 ≤ a n := by positivity
  have ha_sum : Summable a := by
    have hnorm : ‖Real.exp (-c₂)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
      linarith
    have hgeom : Summable fun j : ℕ ↦ (j : ℝ) ^ m * (Real.exp (-c₂)) ^ j :=
      summable_pow_mul_geometric_of_norm_lt_one m hnorm
    have hshift : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ m * (Real.exp (-c₂)) ^ (n + 1) :=
      (summable_nat_add_iff 1).mpr hgeom
    have heq : a = fun n ↦ (C * Real.exp c₂) *
        (((n + 1 : ℕ) : ℝ) ^ m * (Real.exp (-c₂)) ^ (n + 1)) := by
      ext n
      dsimp [a]
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have hexp : Real.exp c₂ * Real.exp (-c₂) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc ((n : ℝ) + 1) ^ m * (C * Real.exp (-c₂) ^ n)
          = ((n : ℝ) + 1) ^ m * (C * (Real.exp c₂ * Real.exp (-c₂)) * Real.exp (-c₂) ^ n) := by
            rw [hexp, mul_one]
        _ = (C * Real.exp c₂) * (((n : ℝ) + 1) ^ m * (Real.exp (-c₂) ^ n * Real.exp (-c₂))) := by
            ring
    rw [heq]
    exact hshift.mul_left _
  have hfin : ∫⁻ ω, ‖R ω ^ m‖ₑ ∂P < ∞ := by
    calc ∫⁻ ω, ‖R ω ^ m‖ₑ ∂P
        ≤ ∫⁻ ω, ∑' n : ℕ, (E n).indicator (fun _ ↦ ENNReal.ofReal (((n : ℝ) + 1) ^ m)) ω ∂P :=
          lintegral_mono hbound_pt
      _ = ∑' n : ℕ, ∫⁻ ω, (E n).indicator (fun _ ↦ ENNReal.ofReal (((n : ℝ) + 1) ^ m)) ω ∂P :=
          lintegral_tsum fun n ↦ (measurable_const.indicator (hE_meas n)).aemeasurable
      _ = ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ m) * P (E n) := by
          congr 1 with n
          rw [lintegral_indicator (hE_meas n), lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (a n) := by
          refine tsum_le_tsum fun n ↦ ?_
          calc ENNReal.ofReal (((n : ℝ) + 1) ^ m) * P (E n)
              ≤ ENNReal.ofReal (((n : ℝ) + 1) ^ m) * ENNReal.ofReal (C * (Real.exp (-c₂)) ^ n) :=
                mul_le_mul_of_nonneg_left (hPE_le n) (by positivity)
            _ = ENNReal.ofReal (a n) := (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (∑' n : ℕ, a n) := (ENNReal.ofReal_tsum_of_nonneg ha_nonneg ha_sum).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  exact ⟨hf_meas.aestronglyMeasurable, hfin⟩

/-- Theorem 5, Property 4 (stationarity): the distribution of `stabRadius d M (N ω) x` does
not depend on `x`. -/
theorem stabilization_identDistrib {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {M : ℝ}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    (x : EuclideanSpace ℝ (Fin d)) :
    IdentDistrib (fun ω ↦ stabRadius d M (N ω) x)
      (fun ω ↦ stabRadius d M (N ω) 0) P P := by
  have : SigmaFinite Fmeas := MeasureTheory.sigmaFinite_of_locallyFinite
  have hstat := hN.isStationaryMarkedRandomMeasure_prod
  have hid := (hstat.identDistrib_markedShift x).comp (measurable_stabRadius d M 0)
  simpa only [Function.comp_def, stabRadius_markedShift] using hid

/-- Theorem 5, Property 4 (adding a point at `x`): `stabRadius d M (μ + δ_{(x, h')}) x =
stabRadius d M μ x`. -/
theorem stabilization_add_dirac_self {d : ℕ} {M : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (x : EuclideanSpace ℝ (Fin d)) (h' : ℝ) :
    stabRadius d M (μ + Measure.dirac (x, h')) x = stabRadius d M μ x :=
  stabRadius_add_dirac_self d M μ rfl

/-- Theorem 5, Property 4 (monotonicity under inserting a point): almost surely,
`stabRadius d M (N ω + δ_p) x ≤ stabRadius d M (N ω) x` for all `p`. -/
theorem stabilization_add_dirac_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hFpos : Fmeas (Set.Ioi 0) ≠ 0) {M : ℝ} (hFM : Fmeas (Set.Ici M) = 0)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
      stabRadius d M (N ω + Measure.dirac p) x ≤ stabRadius d M (N ω) x := by
  filter_upwards [ae_stabRadiusENN_ne_top hd hFpos hFM hN x] with ω hω p
  exact stabRadius_add_dirac_le_of_ne_top p hω

/-- **Theorem 5** (`main.tex:751–762`, Propositions 3.1–3.2 of Flimmel et al., 2020):
For a Poisson point process `N` with intensity `volume × Fmeas` where `Fmeas` is concentrated on
`(0, M)`, `stabRadius d M` provides a measurable, a.s. positive stabilization radius satisfying
Properties 1–4. -/
theorem stabilization_theorem {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    {M : ℝ} (hM : 0 < M) (hFM : Fmeas (Set.Ici M) = 0)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) :
    (∀ x : EuclideanSpace ℝ (Fin d), Measurable fun ω ↦ stabRadius d M (N ω) x) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P, 0 < stabRadius d M (N ω) x) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P,
      ∀ (h : ℝ), h ∈ Set.Ioo 0 M → ∀ (x' : EuclideanSpace ℝ (Fin d)) (h' : ℝ),
        0 ≤ h' → stabRadius d M (N ω) x < ‖x - x'‖ →
          Metric.laguerreCell (N ω).support (x, h) =
            Metric.laguerreCell (N ω + Measure.dirac (x', h')).support (x, h)) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P,
      ∀ (h : ℝ), h ∈ Set.Ioo 0 M →
        Metric.laguerreCell (N ω).support (x, h) ⊆
          Metric.closedBall x (stabRadius d M (N ω) x)) ∧
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 ≤ r →
        P.real {ω | r < stabRadius d M (N ω) x} < c₁ * Real.exp (-c₂ * r)) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      IdentDistrib (fun ω ↦ stabRadius d M (N ω) x) (fun ω ↦ stabRadius d M (N ω) 0) P P) ∧
    (∀ (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (x : EuclideanSpace ℝ (Fin d)) (h' : ℝ),
      stabRadius d M (μ + Measure.dirac (x, h')) x = stabRadius d M μ x) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P, ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
      stabRadius d M (N ω + Measure.dirac p) x ≤ stabRadius d M (N ω) x) ∧
    (∀ᵐ ω ∂P, N ω (Set.univ ×ˢ Set.Iic (0 : ℝ)) = 0) :=
  ⟨fun x ↦ measurable_stabRadius_prm hN x,
   fun x ↦ ae_stabRadius_pos hd hFpos hFM hN x,
   fun x ↦ stabilization_cell_invariant hd hFpos hM hFM hN x,
   fun x ↦ stabilization_cell_subset_closedBall hd hFpos hM hFM hN x,
   stabilization_tail_bound hd hFpos hFM hN,
   fun x ↦ stabilization_identDistrib hN x,
   fun μ x h' ↦ stabilization_add_dirac_self μ x h',
   fun x ↦ stabilization_add_dirac_le hd hFpos hFM hN x,
   ae_measure_upperHalf_compl_eq_zero hF0 hN⟩

end StabilizationTheorem

section PoincareInequality

private lemma enorm_sq_eq_ofReal_sq (r : ℝ) : ‖r‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg r), sq_abs]

/-- Extended-nonnegative **Poisson Poincaré inequality** (`Lemma 10`, Theorem 18.7 of
Last–Penrose) without requiring `Λ.prod P`-integrability of the squared add-one difference. -/
theorem poincare_inequality_ennreal {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {F : Measure X → ℝ} (hF : Measurable F)
    (hL : Integrable (fun ω ↦ F (N ω) ^ 2) P) :
    evariance (fun ω ↦ F (N ω)) P ≤
      ∫⁻ x, ∫⁻ ω, ENNReal.ofReal ((F (N ω + Measure.dirac x) - F (N ω)) ^ 2) ∂P ∂Λ := by
  have hmem : MemLp (fun ω ↦ F (N ω)) 2 P :=
    (memLp_two_iff_integrable_sq (hF.comp hp.measurable).aestronglyMeasurable).mpr hL
  simpa only [MeasureTheory.addOneDiff_apply, enorm_sq_eq_ofReal_sq] using
    hp.evariance_le_lintegral_addOneDiff_sq hF hmem

/-- `ENNReal.ofReal`-valued **Poisson Poincaré inequality** without requiring
`Λ.prod P`-integrability of the squared add-one difference. -/
theorem poincare_inequality_ofReal {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {F : Measure X → ℝ} (hF : Measurable F)
    (hL : Integrable (fun ω ↦ F (N ω) ^ 2) P) :
    ENNReal.ofReal (Var[fun ω ↦ F (N ω); P]) ≤
      ∫⁻ x, ∫⁻ ω, ENNReal.ofReal ((F (N ω + Measure.dirac x) - F (N ω)) ^ 2) ∂P ∂Λ := by
  have := hp.isProbabilityMeasure
  have hmem : MemLp (fun ω ↦ F (N ω)) 2 P :=
    (memLp_two_iff_integrable_sq (hF.comp hp.measurable).aestronglyMeasurable).mpr hL
  rw [hmem.ofReal_variance_eq]
  exact poincare_inequality_ennreal hp hF hL

/-- Real variance bound deduced from an `ℝ≥0∞`-lintegral upper bound on the squared
add-one difference. -/
theorem poincare_inequality_le_of_lintegral_le {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {F : Measure X → ℝ} (hF : Measurable F)
    (hL : Integrable (fun ω ↦ F (N ω) ^ 2) P) {C : ℝ} (hC : 0 ≤ C)
    (hbound : (∫⁻ x, ∫⁻ ω, ENNReal.ofReal ((F (N ω + Measure.dirac x) - F (N ω)) ^ 2) ∂P ∂Λ)
      ≤ ENNReal.ofReal C) :
    Var[fun ω ↦ F (N ω); P] ≤ C :=
  (ENNReal.ofReal_le_ofReal_iff hC).mp ((poincare_inequality_ofReal hp hF hL).trans hbound)

/-- **Lemma 10** (`poincare_inequality_lemma`, `addOneDiff` form): Poisson `L²`-Poincaré
inequality (`Theorem 18.7` in Last–Penrose 2018). -/
theorem poincare_inequality_addOneDiff {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {F : Measure X → ℝ} (hF : Measurable F)
    (hL : Integrable (fun ω ↦ F (N ω) ^ 2) P)
    (hint : Integrable (fun p : X × Ω ↦ MeasureTheory.addOneDiff F p.1 (N p.2) ^ 2)
      (Λ.prod P)) :
    Var[fun ω ↦ F (N ω); P] ≤ ∫ x, ∫ ω, MeasureTheory.addOneDiff F x (N ω) ^ 2 ∂P ∂Λ :=
  hp.variance_le_integral_addOneDiff_sq hF
    ((memLp_two_iff_integrable_sq (hF.comp hp.measurable).aestronglyMeasurable).mpr hL) hint

/-- **Lemma 10** (`main.tex:766–770`, Poisson Poincaré inequality, Theorem 18.7 in
Last–Penrose 2018): for a Poisson process `N` with `σ`-finite intensity `Λ` and measurable
`F` with `F ∘ N ∈ L²(P)` and `(x, ω) ↦ (F (N ω + δ_x) - F (N ω)) ^ 2` integrable on `Λ × P`,
`Var(F(N)) ≤ ∫_X E[(F(N + δ_x) - F(N))^2] Λ(dx)`. -/
theorem poincare_inequality_lemma {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {F : Measure X → ℝ} (hF : Measurable F)
    (hL : Integrable (fun ω ↦ F (N ω) ^ 2) P)
    (hint : Integrable (fun p : X × Ω ↦ (F (N p.2 + Measure.dirac p.1) - F (N p.2)) ^ 2)
      (Λ.prod P)) :
    Var[fun ω ↦ F (N ω); P] ≤
      ∫ x, ∫ ω, (F (N ω + Measure.dirac x) - F (N ω)) ^ 2 ∂P ∂Λ := by
  simpa only [MeasureTheory.addOneDiff_apply] using
    poincare_inequality_addOneDiff hp hF hL
      (by simpa only [MeasureTheory.addOneDiff_apply] using hint)

/-- `MemLp · 2 P` variant of `poincare_inequality_lemma`. -/
theorem poincare_inequality_lemma_of_memLp {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {F : Measure X → ℝ} (hF : Measurable F)
    (hL : MemLp (fun ω ↦ F (N ω)) 2 P)
    (hint : Integrable (fun p : X × Ω ↦ (F (N p.2 + Measure.dirac p.1) - F (N p.2)) ^ 2)
      (Λ.prod P)) :
    Var[fun ω ↦ F (N ω); P] ≤
      ∫ x, ∫ ω, (F (N ω + Measure.dirac x) - F (N ω)) ^ 2 ∂P ∂Λ := by
  simpa only [MeasureTheory.addOneDiff_apply] using
    hp.variance_le_integral_addOneDiff_sq hF hL
      (by simpa only [MeasureTheory.addOneDiff_apply] using hint)

end PoincareInequality

end Papers.arxiv_2606_02065
end
