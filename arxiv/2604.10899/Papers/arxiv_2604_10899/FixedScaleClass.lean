module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hien Duy Nguyen, "Characterisations of
   Kullback--Leibler approximation by finite Gaussian mixtures", arXiv:2604.10899,
   https://arxiv.org/abs/2604.10899. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10899.CompactApprox

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fixed-Scale Support-Aware Density Class

This module formalizes the fixed-scale support-aware density class $\mathcal{F}_{\mathrm{FSSA}}$ on
Euclidean space $\mathbb{R}^d$, establishing its positive-entropy bound and the second-moment
characterization of vanishing Kullback–Leibler infimum over finite Gaussian mixtures, in Lean with
standard axioms.

## Main declarations

- **Local logarithmic oscillation**: `logOscillation`, `logOscillation_def`,
  `logOscillation_of_pos`, and `logOscillation_of_not_pos`.
- **Fixed-scale support-aware class**: `IsFssaWitness`, `isFssaWitness_def`, `fssaClass`,
  `fssaClass_def`, `mem_fssaClass_iff`, and `unitIntervalIndicator_mem_fssaClass`.
- **Almost-everywhere comparison-cube lower bound and positive-entropy bound**:
  `ae_pos_sInf_of_isFssaWitness`, `integrable_mul_posLog_of_isFssaWitness`, and
  `integral_mul_posLog_le_of_isFssaWitness`.
- **Second-moment characterization**: `iInf_densityKL_eq_zero_iff_of_mem_fssaClass`.

## Source correspondence

- Fixed-scale support-aware class (`\label{def:Sfix}` in `arXiv:2604.10899v1`):
  `logOscillation`, `IsFssaWitness`, `fssaClass`, `unitIntervalIndicator_mem_fssaClass`,
  `ae_pos_sInf_of_isFssaWitness`.
- Fixed-scale entropy bound (`\label{lem:Sfix-entropy}` in `arXiv:2604.10899v1`):
  `integrable_mul_posLog_of_isFssaWitness`, `integral_mul_posLog_le_of_isFssaWitness`.
- Equivalence on the fixed-scale class (`\label{thm:Sfixiff}` in `arXiv:2604.10899v1`):
  `iInf_densityKL_eq_zero_iff_of_mem_fssaClass`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2604_10899

/-! ### Local log-oscillation and the fixed-scale support-aware class -/

/-- Local logarithmic oscillation $\log(f(y) / \inf_{z \in C} f(z)) \in [0, \infty]$ of a
real-valued function $f$ relative to a comparison set $C$, taking value $\infty$ when
$\inf_{z \in C} f(z) \le 0$. -/
noncomputable def logOscillation {α : Type*} (f : α → ℝ) (C : Set α) (y : α) : ℝ≥0∞ :=
  if 0 < sInf (f '' C) then ENNReal.ofReal (Real.log (f y / sInf (f '' C))) else ⊤

/-- Unfolding equation for `logOscillation`. -/
theorem logOscillation_def {α : Type*} (f : α → ℝ) (C : Set α) (y : α) :
    logOscillation f C y =
      if 0 < sInf (f '' C) then ENNReal.ofReal (Real.log (f y / sInf (f '' C))) else ⊤ := by
  rfl

/-- Evaluation of `logOscillation` when the infimum over the comparison set is strictly positive. -/
@[simp, grind =]
theorem logOscillation_of_pos {α : Type*} {f : α → ℝ} {C : Set α} {y : α}
    (h : 0 < sInf (f '' C)) :
    logOscillation f C y = ENNReal.ofReal (Real.log (f y / sInf (f '' C))) := by
  rw [logOscillation_def, ite_eq_left h]

/-- Evaluation of `logOscillation` when the infimum over the comparison set is nonpositive. -/
@[simp, grind =]
theorem logOscillation_of_not_pos {α : Type*} {f : α → ℝ} {C : Set α} {y : α}
    (h : ¬ 0 < sInf (f '' C)) :
    logOscillation f C y = ⊤ := by
  rw [logOscillation_def, ite_eq_right h]

/-- Witness predicate for membership of a density $f$ on $\mathbb{R}^d$ in the fixed-scale
support-aware class $\mathcal{F}_{\mathrm{FSSA}}$, packaging the cubical partitions of
$\mathrm{supp}(f)$, almost-everywhere continuity on $\mathrm{supp}(f)$, integrable comparison-cube
log-oscillation at scale $r > 0$, and local anchored-cube thickness of scale $r / 2$. -/
def IsFssaWitness {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ)
    (C : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (h : ℕ → ℝ) (A0 : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (A : (m : ℕ) → Fin m → Set (EuclideanSpace ℝ (Fin d))) (M : ℕ) : Prop :=
  (∀ m ≥ 1, Disjoint (A0 m) (⋃ j : Fin m, A m j) ∧
    Pairwise (fun i j : Fin m ↦ Disjoint (A m i) (A m j)) ∧
    A0 m ∪ (⋃ j : Fin m, A m j) = posSupport f ∧
    IsAdjacentCubeFamily (h m) (A m)) ∧
  (∀ᵐ y ∂densityMeasure f, y ∈ posSupport f → ContinuousWithinAt f (posSupport f) y) ∧
  (0 < r ∧ (∀ y ∈ posSupport f, y ∈ C y ∧ IsClosedCube r (C y)) ∧
    Measurable (fun y : posSupport f ↦ logOscillation f (C y) y) ∧
    ∫⁻ y in posSupport f, logOscillation f (C y) y ∂densityMeasure f < ⊤) ∧
  (∀ m, 1 ≤ m → M ≤ m →
    (∀ y ∈ A0 m, ∃ Q, IsAnchoredCube (r / 2) y Q ∧ Q ⊆ C y ∩ A0 m) ∧
    (∀ y ∈ posSupport f \ A0 m,
      ∃ Q, IsAnchoredCube (r / 2) y Q ∧ Q ⊆ C y ∩ (posSupport f \ A0 m)))

/-- Unfolding characterization for `IsFssaWitness`. -/
theorem isFssaWitness_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ)
    (C : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (h : ℕ → ℝ) (A0 : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (A : (m : ℕ) → Fin m → Set (EuclideanSpace ℝ (Fin d))) (M : ℕ) :
    IsFssaWitness f r C h A0 A M ↔
      (∀ m ≥ 1, Disjoint (A0 m) (⋃ j : Fin m, A m j) ∧
        Pairwise (fun i j : Fin m ↦ Disjoint (A m i) (A m j)) ∧
        A0 m ∪ (⋃ j : Fin m, A m j) = posSupport f ∧
        IsAdjacentCubeFamily (h m) (A m)) ∧
      (∀ᵐ y ∂densityMeasure f, y ∈ posSupport f → ContinuousWithinAt f (posSupport f) y) ∧
      (0 < r ∧ (∀ y ∈ posSupport f, y ∈ C y ∧ IsClosedCube r (C y)) ∧
        Measurable (fun y : posSupport f ↦ logOscillation f (C y) y) ∧
        ∫⁻ y in posSupport f, logOscillation f (C y) y ∂densityMeasure f < ⊤) ∧
      (∀ m, 1 ≤ m → M ≤ m →
        (∀ y ∈ A0 m, ∃ Q, IsAnchoredCube (r / 2) y Q ∧ Q ⊆ C y ∩ A0 m) ∧
        (∀ y ∈ posSupport f \ A0 m,
          ∃ Q, IsAnchoredCube (r / 2) y Q ∧ Q ⊆ C y ∩ (posSupport f \ A0 m))) := by
  rfl

/-- The fixed-scale support-aware class $\mathcal{F}_{\mathrm{FSSA}}$ of probability densities on
$\mathbb{R}^d$. -/
def fssaClass (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | IsProbDensity f ∧ ∃ r C h A0 A M, IsFssaWitness f r C h A0 A M}

/-- Unfolding equation for `fssaClass`. -/
theorem fssaClass_def (d : ℕ) :
    fssaClass d = {f | IsProbDensity f ∧ ∃ r C h A0 A M, IsFssaWitness f r C h A0 A M} := by
  rfl

/-- Membership characterization for `fssaClass`. -/
@[simp, grind =]
theorem mem_fssaClass_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ fssaClass d ↔ IsProbDensity f ∧ ∃ r C h A0 A M, IsFssaWitness f r C h A0 A M := by
  rfl

/-! ### Non-vacuity witness for the fixed-scale support-aware class -/

private def unitSubinterval (m : ℕ) (j : Fin m) : Set (EuclideanSpace ℝ (Fin 1)) :=
  if j.val + 1 < m then {x | x 0 ∈ Set.Ico ((j.val : ℝ) / m) (((j.val : ℝ) + 1) / m)}
  else {x | x 0 ∈ Set.Icc ((j.val : ℝ) / m) 1}

private lemma isPartitionCube_unitSubinterval {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    IsPartitionCube (1 / (m : ℝ)) (unitSubinterval m j) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hsum : (j.val : ℝ) / m + 1 / (m : ℝ) = ((j.val : ℝ) + 1) / m := by ring
  rw [isPartitionCube_def]
  refine ⟨div_pos one_pos hm_pos, fun _ ↦ (j.val : ℝ) / m, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx0 := hsum ▸ hx 0; dsimp [unitSubinterval]; split_ifs with hj
    · exact ⟨hx0.1.le, hx0.2⟩
    · have hcast : (j.val : ℝ) + 1 = (m : ℝ) := by
        exact_mod_cast Nat.le_antisymm j.isLt (not_lt.1 hj)
      exact ⟨hx0.1.le, (hx0.2.trans_eq (by rw [hcast, div_self hm_pos.ne'])).le⟩
  · rw [mem_closedCube_iff]; intro i; fin_cases i; rw [hsum]
    dsimp [unitSubinterval] at hx; split_ifs at hx with hj; · exact ⟨hx.1, hx.2.le⟩
    · have hcast : (j.val : ℝ) + 1 = (m : ℝ) := by
        exact_mod_cast Nat.le_antisymm j.isLt (not_lt.1 hj)
      rwa [hcast, div_self hm_pos.ne']

private lemma pairwise_disjoint_unitSubinterval {m : ℕ} (hm : 1 ≤ m) :
    Pairwise (fun i j : Fin m ↦ Disjoint (unitSubinterval m i) (unitSubinterval m j)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  intro i j hij; wlog hlt : i.val < j.val generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) (Fin.val_ne_of_ne hij.symm))).symm
  rw [Set.disjoint_left]; intro x hxi hxj
  dsimp [unitSubinterval] at hxi hxj; rw [ite_eq_left (by omega : i.val + 1 < m)] at hxi
  have hij_le : ((i.val : ℝ) + 1) / m ≤ (j.val : ℝ) / m :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hm_pos.le
  split_ifs at hxj <;> linarith [hxi.2, hxj.1]

private lemma iUnion_unitSubinterval_eq_closedCube {m : ℕ} (hm : 1 ≤ m) :
    (⋃ j : Fin m, unitSubinterval m j) = closedCube (fun _ : Fin 1 ↦ (0 : ℝ)) 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  ext x; simp only [mem_iUnion, mem_closedCube_iff, zero_add]; constructor
  · rintro ⟨j, hj⟩ i; fin_cases i; have hj0 : 0 ≤ (j.val : ℝ) / m := by positivity
    dsimp [unitSubinterval] at hj; split_ifs at hj with hlt
    · exact ⟨hj0.trans hj.1, hj.2.le.trans ((div_le_one hm_pos).2 (by exact_mod_cast hlt.le))⟩
    · exact ⟨hj0.trans hj.1, hj.2⟩
  · intro hx; rcases hx 0 with ⟨hx0, hx1⟩; rcases hx1.eq_or_lt with hx_eq | hx_lt
    · refine ⟨⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, ?_⟩
      dsimp [unitSubinterval]; rw [ite_eq_right (by omega)]
      exact ⟨hx_eq ▸ (div_le_one hm_pos).2 (by exact_mod_cast Nat.sub_le m 1), hx_eq.le⟩
    · refine ⟨⟨⌊x 0 * m⌋₊, (Nat.floor_lt (mul_nonneg hx0 hm_pos.le)).2 (by nlinarith)⟩, ?_⟩
      have hle1 := (div_le_iff₀ hm_pos).2 (Nat.floor_le (mul_nonneg hx0 hm_pos.le))
      have hlt2 := (lt_div_iff₀ hm_pos).2 (Nat.lt_floor_add_one (x 0 * m))
      dsimp [unitSubinterval]; split_ifs; exacts [⟨hle1, hlt2⟩, ⟨hle1, hx1⟩]

/-- The indicator function of the unit interval $[0, 1]$ on $\mathbb{R}^1$ belongs to the
fixed-scale support-aware class $\mathcal{F}_{\mathrm{FSSA}}$. -/
theorem unitIntervalIndicator_mem_fssaClass :
    (closedCube (fun _ : Fin 1 ↦ (0 : ℝ)) 1).indicator (fun _ ↦ (1 : ℝ)) ∈ fssaClass 1 := by
  set Q₀ : Set (EuclideanSpace ℝ (Fin 1)) := closedCube (fun _ : Fin 1 ↦ (0 : ℝ)) 1 with hQ₀_def
  set f : EuclideanSpace ℝ (Fin 1) → ℝ := Q₀.indicator (fun _ ↦ (1 : ℝ))
  have hQ₀_meas : MeasurableSet Q₀ := measurableSet_closedCube _ 1
  have hprob : IsProbDensity f := by
    rw [isProbDensity_def]; refine ⟨measurable_const.indicator hQ₀_meas,
      fun x ↦ by by_cases hx : x ∈ Q₀ <;> simp [f, hx], ?_⟩
    rw [integral_indicator hQ₀_meas, setIntegral_const, Measure.real_def,
      volume_closedCube _ zero_le_one]; simp
  have hsupp : posSupport f = Q₀ := by ext x; by_cases hx : x ∈ Q₀ <;> simp [f, hx]
  refine mem_fssaClass_iff.2 ⟨hprob, 1, fun _ ↦ Q₀, fun m ↦ 1 / (m : ℝ), fun _ ↦ ∅,
    unitSubinterval, 1, (isFssaWitness_def ..).2 ⟨fun m hm ↦ ?_, ?_, ?_, fun m _ _ ↦ ?_⟩⟩
  · refine ⟨by simp, pairwise_disjoint_unitSubinterval hm,
      by rw [empty_union, hsupp, hQ₀_def, iUnion_unitSubinterval_eq_closedCube hm], ?_⟩
    refine (isAdjacentCubeFamily_def ..).2 ⟨isPartitionCube_unitSubinterval hm,
      fun i j hij ↦ (pairwise_disjoint_unitSubinterval hm hij).mono interior_subset interior_subset,
      fun _ ↦ ?_⟩
    have hcl : (⋃ j : Fin m, closure (unitSubinterval m j)) = Q₀ := Subset.antisymm
      (iUnion_subset fun j ↦ (isClosed_closedCube _ 1).closure_subset_iff.2
        (iUnion_unitSubinterval_eq_closedCube hm ▸ subset_iUnion (unitSubinterval m) j))
      (by
        rw [hQ₀_def, ← iUnion_unitSubinterval_eq_closedCube hm]
        exact iUnion_mono fun _ ↦ subset_closure)
    exact hcl ▸ (convex_closedCube _ 1).isConnected (nonempty_closedCube _ zero_le_one)
  · exact ae_of_all _ fun y hy ↦ (continuousWithinAt_const (b := (1 : ℝ))).congr
      (fun z hz ↦ by rw [hsupp] at hz; simp [f, hz]) (by simp [f, hsupp ▸ hy])
  · have himg : f '' Q₀ = {1} := by
      ext v; simp only [mem_image, mem_singleton_iff]
      refine ⟨by rintro ⟨z, hz, rfl⟩; simp [f, hz], fun h ↦ ?_⟩
      obtain ⟨z, hz⟩ := nonempty_closedCube (fun _ : Fin 1 ↦ (0 : ℝ)) zero_le_one
      exact ⟨z, hQ₀_def ▸ hz, by simp [f, hQ₀_def ▸ hz, h]⟩
    have hosc_zero : ∀ y ∈ posSupport f, logOscillation f Q₀ y = 0 := fun y hy ↦ by
      have hinf : sInf (f '' Q₀) = 1 := by rw [himg, csInf_singleton]
      rw [logOscillation_of_pos (by linarith), show f y = 1 by simp [f, hsupp ▸ hy], hinf,
        div_one, Real.log_one, ENNReal.ofReal_zero]
    refine ⟨one_pos, fun y hy ↦ ⟨hsupp ▸ hy, (isClosedCube_def 1 Q₀).2 ⟨one_pos, _, rfl⟩⟩,
      (funext fun y : posSupport f ↦ hosc_zero y.1 y.2) ▸ measurable_const, ?_⟩
    rw [setLIntegral_congr_fun hprob.measurableSet_posSupport fun y hy ↦ hosc_zero y hy,
      lintegral_zero]
    exact ENNReal.zero_lt_top
  · refine ⟨fun _ hy ↦ hy.elim, fun y hy ↦ ?_⟩
    rcases mem_closedCube_iff.1 (by rwa [sdiff_empty, hsupp] at hy : y ∈ Q₀) 0 with ⟨hy0, hy1⟩
    rw [zero_add] at hy1; by_cases hhalf : y 0 ≤ 1 / 2
    · refine ⟨closedCube (fun i ↦ y i) (1 / 2),
        (isAnchoredCube_def (1 / 2) y _).2 ⟨by norm_num, fun _ ↦ true, by simp⟩, fun z hz ↦ ?_⟩
      rw [sdiff_empty, hsupp, inter_self, hQ₀_def, mem_closedCube_iff]; intro i
      rw [Subsingleton.elim i 0]; rcases mem_closedCube_iff.1 hz 0 with ⟨_, _⟩
      exact ⟨by linarith, by linarith⟩
    · refine ⟨closedCube (fun i ↦ y i - 1 / 2) (1 / 2),
        (isAnchoredCube_def (1 / 2) y _).2 ⟨by norm_num, fun _ ↦ false, by simp⟩, fun z hz ↦ ?_⟩
      rw [sdiff_empty, hsupp, inter_self, hQ₀_def, mem_closedCube_iff]; intro i
      rw [Subsingleton.elim i 0]; rcases mem_closedCube_iff.1 hz 0 with ⟨_, _⟩
      exact ⟨by linarith, by linarith⟩

/-! ### Fixed-scale positive-entropy bound -/

private lemma measurable_indicator_of_measurable_subtype {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [Zero β] {s : Set α} (hs : MeasurableSet s)
    {g : α → β} (hg : Measurable (fun y : s ↦ g y)) : Measurable (s.indicator g) := by
  classical
  intro t ht
  have hpre : s.indicator g ⁻¹' t =
      Subtype.val '' ((fun y : s ↦ g y) ⁻¹' t) ∪ (if (0 : β) ∈ t then sᶜ else ∅) := by
    ext x; by_cases hxs : x ∈ s; · simp [hxs]
    · by_cases h0 : (0 : β) ∈ t <;> simp [hxs, h0]
  rw [hpre]; refine ((MeasurableEmbedding.subtype_coe hs).measurableSet_image.2 (hg ht)).union ?_
  split_ifs; exacts [hs.compl, .empty]

/-- Under `densityMeasure q`, almost every point $y$ of a probability density $q$ admitting a
fixed-scale support-aware witness lies in $\mathrm{supp}(q)$, has strictly positive comparison-cube
infimum $\inf_{z \in C(y)} q(z) > 0$, and satisfies
`logOscillation q (C y) y = ENNReal.ofReal (Real.log (q y / sInf (q '' C y)))`. -/
theorem ae_pos_sInf_of_isFssaWitness {d : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsProbDensity q) {r : ℝ}
    {C : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {h : ℕ → ℝ} {A0 : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {A : (m : ℕ) → Fin m → Set (EuclideanSpace ℝ (Fin d))} {M : ℕ}
    (hw : IsFssaWitness q r C h A0 A M) :
    ∀ᵐ y ∂densityMeasure q, y ∈ posSupport q ∧ 0 < sInf (q '' C y) ∧
      logOscillation q (C y) y = ENNReal.ofReal (Real.log (q y / sInf (q '' C y))) := by
  rcases (isFssaWitness_def q r C h A0 A M).1 hw with ⟨_, _, ⟨_, _, hmeas_sub, hlint_lt⟩, _⟩
  let D_ind := (posSupport q).indicator (fun y ↦ logOscillation q (C y) y)
  have hD_meas : Measurable D_ind :=
    measurable_indicator_of_measurable_subtype hq.measurableSet_posSupport hmeas_sub
  have hD_lt_ae : ∀ᵐ y ∂(densityMeasure q).restrict (posSupport q), D_ind y < ⊤ := by
    refine ae_lt_top hD_meas ?_
    have heq : ∫⁻ y in posSupport q, D_ind y ∂densityMeasure q =
        ∫⁻ y in posSupport q, logOscillation q (C y) y ∂densityMeasure q :=
      setLIntegral_congr_fun hq.measurableSet_posSupport fun y hy ↦ by simp [D_ind, hy]
    exact (heq.trans_lt hlint_lt).ne
  filter_upwards [hq.ae_mem_posSupport,
    (ae_restrict_iff' hq.measurableSet_posSupport).1 hD_lt_ae] with y hy hlt
  have hosc_lt : logOscillation q (C y) y < ⊤ := by simpa [D_ind, hy] using hlt hy
  have hinf_pos : 0 < sInf (q '' C y) := by
    by_contra hnot; exact hosc_lt.ne (logOscillation_of_not_pos hnot)
  exact ⟨hy, hinf_pos, logOscillation_of_pos hinf_pos⟩

private lemma sInf_le_two_div_pow_of_isFssaWitness {d : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsProbDensity q) {r : ℝ}
    {C : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {h : ℕ → ℝ} {A0 : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {A : (m : ℕ) → Fin m → Set (EuclideanSpace ℝ (Fin d))} {M : ℕ}
    (hw : IsFssaWitness q r C h A0 A M) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ posSupport q) :
    sInf (q '' C y) ≤ (2 / r) ^ d := by
  rcases (isFssaWitness_def q r C h A0 A M).1 hw with ⟨_, _, ⟨hr, _, _, _⟩, hthick⟩
  obtain ⟨hA0_thick, hcompl_thick⟩ := hthick (max M 1) (le_max_right M 1) (le_max_left M 1)
  have hexQ : ∃ Q, IsAnchoredCube (r / 2) y Q ∧ Q ⊆ C y := by
    by_cases hyA : y ∈ A0 (max M 1)
    · obtain ⟨Q, hQ, hQsub⟩ := hA0_thick y hyA; exact ⟨Q, hQ, hQsub.trans inter_subset_left⟩
    · obtain ⟨Q, hQ, hQsub⟩ := hcompl_thick y ⟨hy, hyA⟩
      exact ⟨Q, hQ, hQsub.trans inter_subset_left⟩
  obtain ⟨Q, hQ, hQ_sub⟩ := hexQ
  set μ_inf : ℝ := sInf (q '' C y)
  have hbdd : BddBelow (q '' C y) := ⟨0, by rintro _ ⟨z, -, rfl⟩; exact hq.nonneg z⟩
  have hint_le : μ_inf * (r / 2) ^ d ≤ 1 := by
    calc
      μ_inf * (r / 2) ^ d = ∫ _z in Q, μ_inf := by
          rw [setIntegral_const, Measure.real_def, hQ.volume_eq,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
      _ ≤ ∫ z in Q, q z := setIntegral_mono_on
          (integrableOn_const (hs := hQ.isClosedCube.isCompact.measure_lt_top.ne))
          hq.integrable.integrableOn hQ.isClosedCube.measurableSet
          fun z hz ↦ csInf_le hbdd ⟨z, hQ_sub hz, rfl⟩
      _ ≤ 1 := (setIntegral_le_integral hq.integrable (ae_of_all _ hq.nonneg)).trans_eq
          hq.integral_eq_one
  have hr2_pos : 0 < (r / 2) ^ d := pow_pos (half_pos hr) d
  exact (mul_div_cancel_right₀ μ_inf hr2_pos.ne').symm.trans_le
    ((div_le_div_of_nonneg_right hint_le hr2_pos.le).trans_eq (by rw [one_div, ← inv_pow, inv_div]))

private lemma mul_posLog_ae_bound_of_isFssaWitness {d : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsProbDensity q) {r : ℝ}
    {C : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {h : ℕ → ℝ} {A0 : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {A : (m : ℕ) → Fin m → Set (EuclideanSpace ℝ (Fin d))} {M : ℕ}
    (hw : IsFssaWitness q r C h A0 A M) :
    let D_ind := (posSupport q).indicator (fun y ↦ logOscillation q (C y) y)
    Measurable D_ind ∧
      (∫⁻ y, ENNReal.ofReal (q y * (D_ind y).toReal) =
        ∫⁻ y in posSupport q, logOscillation q (C y) y ∂densityMeasure q) ∧
      (∀ᵐ y ∂volume,
        q y * Real.posLog (q y) ≤
          q y * (D_ind y).toReal + q y * ((d : ℝ) * Real.posLog (2 / r))) := by
  intro D_ind
  rcases (isFssaWitness_def q r C h A0 A M).1 hw with ⟨_, _, ⟨_, hCy, hmeas_sub, _⟩, _⟩
  have hD_meas : Measurable D_ind :=
    measurable_indicator_of_measurable_subtype hq.measurableSet_posSupport hmeas_sub
  have hae_vol := (ae_densityMeasure_iff hq.measurable hq.nonneg).1
    (ae_pos_sInf_of_isFssaWitness hq hw)
  refine ⟨hD_meas, ?_, ?_⟩
  · rw [setLIntegral_densityMeasure hq.measurable _ hq.measurableSet_posSupport,
      ← lintegral_indicator hq.measurableSet_posSupport]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_vol] with y hy
    rcases (hq.nonneg y).eq_or_lt with hqy0 | hqy_pos
    · have hnot : y ∉ posSupport q := by simp [← hqy0]
      simp [← hqy0, hnot]
    · obtain ⟨hysupp, _, hosc_eq⟩ := hy hqy_pos
      simp only [D_ind, hysupp, indicator_of_mem, hosc_eq, ENNReal.ofReal_mul hqy_pos.le,
        ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
  · filter_upwards [hae_vol] with y hy
    rcases (hq.nonneg y).eq_or_lt with hqy0 | hqy_pos
    · simp [← hqy0]
    · obtain ⟨hysupp, hμ_pos, hosc_eq⟩ := hy hqy_pos
      set μ_inf : ℝ := sInf (q '' C y)
      have hμ_le_qy : μ_inf ≤ q y :=
        csInf_le ⟨0, by rintro _ ⟨z, -, rfl⟩; exact hq.nonneg z⟩ ⟨y, (hCy y hysupp).1, rfl⟩
      have hone_le : 1 ≤ q y / μ_inf := (one_le_div hμ_pos).2 hμ_le_qy
      have hDtoReal : (D_ind y).toReal = Real.log (q y / μ_inf) := by
        simp only [D_ind, hysupp, indicator_of_mem, hosc_eq]
        exact ENNReal.toReal_ofReal (Real.log_nonneg hone_le)
      have hqy_le : q y ≤ (q y / μ_inf) * (2 / r) ^ d :=
        (div_mul_cancel₀ (q y) hμ_pos.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left (sInf_le_two_div_pow_of_isFssaWitness hq hw hysupp)
            (div_nonneg hqy_pos.le hμ_pos.le))
      have hposLog_le :
          Real.posLog (q y) ≤ (D_ind y).toReal + (d : ℝ) * Real.posLog (2 / r) :=
        (Real.posLog_le_posLog (by linarith) hqy_le).trans
          (Real.posLog_mul.trans_eq (by
            rw [Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact hone_le),
              Real.posLog_pow, hDtoReal]))
      linarith [mul_le_mul_of_nonneg_left hposLog_le hqy_pos.le]

/-- Every probability density $q$ admitting a fixed-scale support-aware witness has Lebesgue
integrable positive entropy $y \mapsto q(y) \log_+ q(y)$. -/
theorem integrable_mul_posLog_of_isFssaWitness {d : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsProbDensity q) {r : ℝ}
    {C : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {h : ℕ → ℝ} {A0 : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {A : (m : ℕ) → Fin m → Set (EuclideanSpace ℝ (Fin d))} {M : ℕ}
    (hw : IsFssaWitness q r C h A0 A M) :
    Integrable (fun y ↦ q y * Real.posLog (q y)) volume := by
  obtain ⟨hD_meas, hlint_eq, hae_le⟩ := mul_posLog_ae_bound_of_isFssaWitness hq hw
  let D_ind := (posSupport q).indicator (fun y ↦ logOscillation q (C y) y)
  have hint_D : Integrable (fun y ↦ q y * (D_ind y).toReal) volume :=
    (lintegral_ofReal_ne_top_iff_integrable
      (hq.measurable.mul hD_meas.ennreal_toReal).aestronglyMeasurable
      (ae_of_all _ fun y ↦ mul_nonneg (hq.nonneg y) ENNReal.toReal_nonneg)).1
      (hlint_eq.trans_lt ((isFssaWitness_def q r C h A0 A M).1 hw).2.2.1.2.2.2).ne
  refine (hint_D.fun_add (hq.integrable.mul_const ((d : ℝ) * Real.posLog (2 / r)))).mono'
    (hq.measurable.mul (Real.continuous_posLog.measurable.comp hq.measurable)).aestronglyMeasurable
    (hae_le.mono fun y hy ↦ ?_)
  rwa [Real.norm_of_nonneg (mul_nonneg (hq.nonneg y) Real.posLog_nonneg)]

/-- Quantitative positive-entropy bound for any probability density $q$ admitting a fixed-scale
support-aware witness at scale $r > 0$:
$\int_{\mathbb{R}^d} q(y) \log_+ q(y)\,\mathrm{d}y \le
\int_{\mathrm{supp}(q)} D_r(y)\,\mathrm{d}Q(y) + d \log_+(2 / r)$. -/
theorem integral_mul_posLog_le_of_isFssaWitness {d : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsProbDensity q) {r : ℝ}
    {C : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {h : ℕ → ℝ} {A0 : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {A : (m : ℕ) → Fin m → Set (EuclideanSpace ℝ (Fin d))} {M : ℕ}
    (hw : IsFssaWitness q r C h A0 A M) :
    ∫ y, q y * Real.posLog (q y) ≤
      (∫⁻ y in posSupport q, logOscillation q (C y) y ∂densityMeasure q).toReal +
        (d : ℝ) * Real.posLog (2 / r) := by
  obtain ⟨hD_meas, hlint_eq, hae_le⟩ := mul_posLog_ae_bound_of_isFssaWitness hq hw
  let D_ind := (posSupport q).indicator (fun y ↦ logOscillation q (C y) y)
  have hnn_qD : ∀ y, 0 ≤ q y * (D_ind y).toReal :=
    fun y ↦ mul_nonneg (hq.nonneg y) ENNReal.toReal_nonneg
  have hint_D : Integrable (fun y ↦ q y * (D_ind y).toReal) volume :=
    (lintegral_ofReal_ne_top_iff_integrable
      (hq.measurable.mul hD_meas.ennreal_toReal).aestronglyMeasurable (ae_of_all _ hnn_qD)).1
      (hlint_eq.trans_lt ((isFssaWitness_def q r C h A0 A M).1 hw).2.2.1.2.2.2).ne
  have hto := congrArg ENNReal.toReal
    ((ofReal_integral_eq_lintegral_ofReal hint_D (ae_of_all _ hnn_qD)).trans hlint_eq)
  rw [ENNReal.toReal_ofReal (integral_nonneg hnn_qD)] at hto
  exact (integral_mono_ae (integrable_mul_posLog_of_isFssaWitness hq hw)
    (hint_D.fun_add (hq.integrable.mul_const _)) hae_le).trans_eq
    ((integral_add hint_D (hq.integrable.mul_const _)).trans
      (by rw [hto, integral_mul_const, hq.integral_eq_one, one_mul]))

/-! ### Fixed-scale equivalence theorem -/

private lemma iInf_densityKL_eq_zero_dim_zero {f : EuclideanSpace ℝ (Fin 0) → ℝ}
    (hf : IsProbDensity f) : (⨅ g ∈ gmmClass 0, densityKL f g) = 0 := by
  have huniv : (univ : Set (EuclideanSpace ℝ (Fin 0))) = closedCube (fun _ ↦ (0 : ℝ)) 1 := by
    ext x; simp [mem_closedCube_iff]
  have hvol : volume (univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
    rw [huniv, volume_closedCube _ zero_le_one]; simp
  have hf_const : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
  have hf0 : f 0 = 1 := by
    have hint := hf.integral_eq_one
    rwa [hf_const, integral_const, Measure.real_def, hvol, ENNReal.toReal_one, one_smul] at hint
  have hf_eq : f = isotropicGaussianPDF 1 := by
    ext x; rw [hf_const, hf0, isotropicGaussianPDF_eq one_pos x, Subsingleton.elim x 0]; simp
  exact le_antisymm ((biInf_le (fun g ↦ densityKL f g)
    (isotropicGaussianPDF_mem_gmmClass one_pos)).trans_eq (by rw [← hf_eq, densityKL_self])) zero_le

private lemma volume_interior_closedCube {d : ℕ} (a : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (interior (closedCube a r)) = ENNReal.ofReal (r ^ d) := by
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' interior (closedCube a r) =
      Set.univ.pi fun i : Fin d ↦ Set.Ioo (a i) (a i + r) := by
    ext x; simp only [interior_closedCube, mem_preimage, mem_univ_pi, mem_ofPred_eq]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).map_eq,
    Measure.map_apply (PiLp.volume_preserving_toLp (Fin d)).measurable
      isOpen_interior.measurableSet, hpre, volume_pi_pi]
  simp [ENNReal.ofReal_pow hr]

private lemma volume_sdiff_interior_biUnion_cubes_eq_zero {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r)
    {E : Set (EuclideanSpace ℝ (Fin d))}
    {C : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    (hC : ∀ y ∈ E, IsClosedCube r (C y)) :
    volume ((⋃ y ∈ E, C y) \ interior (⋃ y ∈ E, C y)) = 0 := by
  set U : Set (EuclideanSpace ℝ (Fin d)) := ⋃ y ∈ E, C y
  set V : Set (EuclideanSpace ℝ (Fin d)) := interior U
  set c₀ : ℝ≥0∞ := ENNReal.ofReal (((4 * Real.sqrt d)⁻¹) ^ d) with hc₀_def
  have hsqrt_ge : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast hd)
  have hc₀_pos : 0 < c₀ := ENNReal.ofReal_pos.2 (by positivity)
  have hratio_ge : ∀ x ∈ U, ∀ ρ ∈ Set.Ioc (0 : ℝ) r,
      c₀ ≤ volume (V ∩ Metric.closedBall x ρ) / volume (Metric.closedBall x ρ) := by
    intro x hxU ρ ⟨hρ_pos, hρ_le⟩
    rcases mem_iUnion₂.1 hxU with ⟨y, hyE, hxCy⟩
    obtain ⟨_, a, hCy_eq⟩ := (isClosedCube_def r (C y)).1 (hC y hyE)
    rw [hCy_eq] at hxCy
    set s : ℝ := ρ / (2 * Real.sqrt d)
    have hs_pos : 0 < s := by positivity
    have h2s_le_r : 2 * s ≤ r := (show 2 * s = ρ / Real.sqrt d by dsimp [s]; ring) ▸
      (div_le_self hρ_pos.le hsqrt_ge).trans hρ_le
    let b : Fin d → ℝ := fun i ↦ if x i + s ≤ a i + r then x i else x i - s
    have hW_sub : interior (closedCube b s) ⊆ V ∩ Metric.closedBall x ρ := fun z hz ↦ by
      rw [interior_closedCube] at hz; refine ⟨?_, ?_⟩
      · refine interior_mono (subset_biUnion_of_mem hyE) ?_
        rw [hCy_eq, interior_closedCube]; intro i
        rcases mem_closedCube_iff.1 hxCy i with ⟨hxi1, hxi2⟩
        rcases hz i with ⟨hzi1, hzi2⟩
        dsimp [b] at hzi1 hzi2; split_ifs at hzi1 hzi2 <;> exact ⟨by linarith, by linarith⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have habs : ∀ i : Fin d, |(z - x) i| ≤ s := fun i ↦ by
          rcases hz i with ⟨hzi1, hzi2⟩; rw [PiLp.sub_apply, abs_le]
          dsimp [b] at hzi1 hzi2; split_ifs at hzi1 hzi2 <;> exact ⟨by linarith, by linarith⟩
        have hsum : ∑ i : Fin d, ‖(z - x) i‖ ^ 2 ≤ (d : ℝ) * s ^ 2 := (Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (Real.norm_eq_abs _ ▸ habs i) 2).trans_eq (by simp)
        have hnorm : ‖z - x‖ ≤ Real.sqrt d * s := EuclideanSpace.norm_eq (z - x) ▸
          (Real.sqrt_le_sqrt hsum).trans_eq
            (by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hs_pos.le])
        have hprod : Real.sqrt d * s = ρ / 2 := by
          dsimp [s]; have hne : Real.sqrt d ≠ 0 := by positivity
          field_simp
        linarith
    have hball_sub : Metric.closedBall x ρ ⊆ closedCube (fun i ↦ x i - ρ) (2 * ρ) := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz; rw [mem_closedCube_iff]; intro i
      have hi : |z i - x i| ≤ ρ :=
        by simpa [PiLp.sub_apply, Real.norm_eq_abs] using (PiLp.norm_apply_le (z - x) i).trans hz
      rcases abs_le.1 hi with ⟨hi1, hi2⟩; exact ⟨by linarith, by linarith⟩
    have hsd_eq : s ^ d / (2 * ρ) ^ d = ((4 * Real.sqrt d)⁻¹) ^ d := by
      rw [← div_pow]; congr 1; dsimp [s]
      have hne1 : ρ ≠ 0 := hρ_pos.ne'; have hne2 : Real.sqrt d ≠ 0 := by positivity
      field_simp; ring
    calc
      c₀ = ENNReal.ofReal (s ^ d) / ENNReal.ofReal ((2 * ρ) ^ d) := by
            rw [hc₀_def, ← hsd_eq, ENNReal.ofReal_div_of_pos (by positivity)]
      _ ≤ volume (V ∩ Metric.closedBall x ρ) / ENNReal.ofReal ((2 * ρ) ^ d) := by
            gcongr; rw [← volume_interior_closedCube b hs_pos.le]; exact measure_mono hW_sub
      _ ≤ volume (V ∩ Metric.closedBall x ρ) / volume (Metric.closedBall x ρ) :=
            ENNReal.div_le_div_left
              ((measure_mono hball_sub).trans_eq (volume_closedCube _ (by positivity))) _
  have hae := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume
    (s := V) isOpen_interior.measurableSet
  refine measure_mono_null (fun x ⟨hxU, hxnotV⟩ ↦ ?_) (ae_iff.1 hae); intro hlim
  simp only [hxnotV, not_false_eq_true, indicator_of_notMem] at hlim
  obtain ⟨ρ, hρ_lt, hρ_Ioc⟩ := ((hlim.eventually (Iio_mem_nhds hc₀_pos)).and
    (Ioc_mem_nhdsGT hr)).exists
  exact (hratio_ge x hxU ρ hρ_Ioc).not_gt hρ_lt

private lemma gaussianMollify_ge_of_mem_closedCube {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsProbDensity f)
    {r σ : ℝ} (hσ_pos : 0 < σ) (hσ_le : σ ≤ r)
    {a : Fin d → ℝ} {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ closedCube a r) :
    (1 / 2 : ℝ) ^ d * (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(d : ℝ) / 8) *
        sInf (f '' closedCube a r) ≤
      gaussianMollify σ f y := by
  set μ_inf : ℝ := sInf (f '' closedCube a r)
  have hbdd : BddBelow (f '' closedCube a r) := ⟨0, by rintro _ ⟨z, -, rfl⟩; exact hf.nonneg z⟩
  let b : Fin d → ℝ := fun i ↦ if y i + σ / 2 ≤ a i + r then y i else y i - σ / 2
  set B : Set (EuclideanSpace ℝ (Fin d)) := closedCube b (σ / 2)
  have hB_sub : B ⊆ closedCube a r := fun z hz ↦ by
    rw [mem_closedCube_iff] at hz hy ⊢; intro i
    rcases hy i with ⟨hy1, hy2⟩; rcases hz i with ⟨hz1, hz2⟩
    dsimp [b] at hz1 hz2; split_ifs at hz1 hz2 <;> exact ⟨by linarith, by linarith⟩
  have hnorm_sq : ∀ z ∈ B, ‖y - z‖ ^ 2 ≤ (d : ℝ) * (σ / 2) ^ 2 := fun z hz ↦ by
    rw [mem_closedCube_iff] at hz
    have habs : ∀ i : Fin d, |(y - z) i| ≤ σ / 2 := fun i ↦ by
      rcases hz i with ⟨hz1, hz2⟩; rw [PiLp.sub_apply, abs_le]
      dsimp [b] at hz1 hz2; split_ifs at hz1 hz2 <;> exact ⟨by linarith, by linarith⟩
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    exact (Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (Real.norm_eq_abs _ ▸ habs i) 2).trans_eq (by simp)
  set K_low : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-(d : ℝ) / 8)
  have hpt_ge : ∀ z ∈ B, μ_inf * K_low ≤ f z * isotropicGaussianPDF σ (y - z) := fun z hz ↦ by
    refine mul_le_mul (csInf_le hbdd ⟨z, hB_sub hz, rfl⟩) ?_ (by positivity) (hf.nonneg z)
    rw [isotropicGaussianPDF_eq hσ_pos (y - z)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have hsq := hnorm_sq z hz; have hne : σ ≠ 0 := hσ_pos.ne'
    exact (show -(d : ℝ) / 8 = -((d : ℝ) * (σ / 2) ^ 2) / (2 * σ ^ 2) by field_simp; ring).trans_le
      (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity))
  have hint_moll : Integrable (fun z ↦ f z * isotropicGaussianPDF σ (y - z)) volume := by
    have hK_prob := isProbDensity_of_mem_gmmClass
      (translate_isotropicGaussianPDF_mem_gmmClass hσ_pos y)
    have heq : (fun z ↦ isotropicGaussianPDF σ (y - z)) =
        fun z ↦ isotropicGaussianPDF σ (z - y) :=
      funext fun z ↦ by rw [← neg_sub z y, isotropicGaussianPDF_neg]
    refine (hf.integrable.const_mul ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2))).mono'
      (hf.measurable.mul (heq ▸ hK_prob.measurable)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    have hk_pos := pos_of_mem_gmmClass (isotropicGaussianPDF_mem_gmmClass hσ_pos) (y - z)
    rw [Real.norm_of_nonneg (mul_nonneg (hf.nonneg z) hk_pos.le), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hf.nonneg z); rw [isotropicGaussianPDF_eq hσ_pos (y - z)]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)))
  have hint_ge : (σ / 2) ^ d * (μ_inf * K_low) ≤ gaussianMollify σ f y := by
    rw [gaussianMollify_def]
    refine (show (σ / 2) ^ d * (μ_inf * K_low) = ∫ _z in B, μ_inf * K_low by
      rw [setIntegral_const, Measure.real_def, volume_closedCube b (by positivity),
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]).trans_le
      ((setIntegral_mono_on
        (integrableOn_const (hs := (isCompact_closedCube b (σ / 2)).measure_lt_top.ne))
        hint_moll.integrableOn (measurableSet_closedCube b (σ / 2)) hpt_ge).trans
        (setIntegral_le_integral hint_moll (ae_of_all _ fun z ↦ mul_nonneg (hf.nonneg z)
          (pos_of_mem_gmmClass (isotropicGaussianPDF_mem_gmmClass hσ_pos) (y - z)).le)))
  have hcancel : (σ / 2) ^ d * K_low =
      (1 / 2 : ℝ) ^ d * (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(d : ℝ) / 8) := by
    dsimp [K_low]; rw [Real.mul_rpow (by positivity) (sq_nonneg σ)]
    have hσ_rpow : (σ ^ 2) ^ (-(d : ℝ) / 2) = (σ ^ d)⁻¹ := by
      rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ_pos.le,
        show ((2 : ℕ) : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by push_cast; ring,
        Real.rpow_neg hσ_pos.le, Real.rpow_natCast]
    rw [hσ_rpow, show (σ / 2) ^ d = (1 / 2 : ℝ) ^ d * σ ^ d by rw [← mul_pow]; congr 1; ring]
    have hσd_ne : σ ^ d ≠ 0 := pow_ne_zero d hσ_pos.ne'
    exact (by ring : (1 / 2 : ℝ) ^ d * σ ^ d *
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (σ ^ d)⁻¹ * Real.exp (-(d : ℝ) / 8)) =
      (1 / 2 : ℝ) ^ d * (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(d : ℝ) / 8) *
        (σ ^ d * (σ ^ d)⁻¹)).trans (by rw [mul_inv_cancel₀ hσd_ne, mul_one])
  rwa [show (σ / 2) ^ d * (μ_inf * K_low) = ((σ / 2) ^ d * K_low) * μ_inf by ring, hcancel]
    at hint_ge

private lemma tendsto_densityKL_gaussianMollify_of_isFssaWitness {d : ℕ} (hd : 0 < d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsProbDensity f) {r : ℝ}
    {C : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {h : ℕ → ℝ} {A0 : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {A : (m : ℕ) → Fin m → Set (EuclideanSpace ℝ (Fin d))} {M : ℕ}
    (hw : IsFssaWitness f r C h A0 A M) :
    Tendsto (fun n : ℕ ↦ densityKL f (gaussianMollify (r / (n + 1 : ℝ)) f)) atTop (nhds 0) := by
  have hprob : IsProbabilityMeasure (densityMeasure f) := hf.isProbabilityMeasure_densityMeasure
  rcases (isFssaWitness_def f r C h A0 A M).1 hw with
    ⟨_, hae_cont, ⟨hr, hCy, hmeas_sub, hlint_lt⟩, _⟩
  set D_ind := (posSupport f).indicator (fun y ↦ logOscillation f (C y) y)
  have hD_meas : Measurable D_ind :=
    measurable_indicator_of_measurable_subtype hf.measurableSet_posSupport hmeas_sub
  set E : Set (EuclideanSpace ℝ (Fin d)) := {y ∈ posSupport f | 0 < sInf (f '' C y)}
  have hae_E : ∀ᵐ y ∂densityMeasure f, y ∈ E :=
    (ae_pos_sInf_of_isFssaWitness hf hw).mono fun _ ⟨hy, hinf, _⟩ ↦ ⟨hy, hinf⟩
  set U : Set (EuclideanSpace ℝ (Fin d)) := ⋃ y ∈ E, C y
  set V : Set (EuclideanSpace ℝ (Fin d)) := interior U
  have hU_sub_supp : U ⊆ posSupport f := iUnion₂_subset fun y ⟨_, hinf_pos⟩ z hzC ↦
    mem_posSupport_iff.2 (hinf_pos.trans_le
      (csInf_le ⟨0, by rintro _ ⟨w, -, rfl⟩; exact hf.nonneg w⟩ ⟨z, hzC, rfl⟩))
  have hF_UV : densityMeasure f (U \ V) = 0 :=
    densityMeasure_def f ▸ withDensity_absolutelyContinuous volume _
      (volume_sdiff_interior_biUnion_cubes_eq_zero hd hr fun y hyE ↦ (hCy y hyE.1).2)
  have hae_V : ∀ᵐ y ∂densityMeasure f, y ∈ V := by
    have hc : {x | x ∉ U \ V}ᶜ = U \ V := compl_compl (U \ V)
    filter_upwards [hae_E, mem_ae_iff.2 (by rw [hc]; exact hF_UV)] with y hyE hynot
    by_contra hyV; exact hynot ⟨mem_iUnion₂.2 ⟨y, hyE, (hCy y hyE.1).1⟩, hyV⟩
  have hσ_pos : ∀ n : ℕ, 0 < r / (n + 1 : ℝ) := fun n ↦ div_pos hr (by positivity)
  have hσ_le : ∀ n : ℕ, r / (n + 1 : ℝ) ≤ r := fun n ↦
    div_le_self hr.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hσ_tend : Tendsto (fun n : ℕ ↦ r / (n + 1 : ℝ)) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hσ_pos⟩
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat r)
  have hratio : ∀ᵐ y ∂densityMeasure f,
      Tendsto (fun n : ℕ ↦ f y / gaussianMollify (r / (n + 1 : ℝ)) f y) atTop (nhds 1) := by
    filter_upwards [hae_E, hae_V, hae_cont] with y hyE hyV hcont_within
    have hfy_pos : 0 < f y := mem_posSupport_iff.1 hyE.1
    have hcont_at := (hcont_within hyE.1).continuousAt
      (Filter.mem_of_superset (isOpen_interior.mem_nhds hyV) (interior_subset.trans hU_sub_supp))
    have hmoll_lim :
        Tendsto (fun n : ℕ ↦ gaussianMollify (r / (n + 1 : ℝ)) f y) atTop (nhds (f y)) :=
      (tendsto_gaussianMollify_of_continuousAt hf hcont_at).comp hσ_tend
    have hdiv := Filter.Tendsto.div (tendsto_const_nhds (x := f y)) hmoll_lim hfy_pos.ne'
    rwa [div_self hfy_pos.ne'] at hdiv
  set κ : ℝ := (1 / 2 : ℝ) ^ d * (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(d : ℝ) / 8)
  have hκ_pos : 0 < κ := by positivity
  obtain ⟨_, hlint_eq, _⟩ := mul_posLog_ae_bound_of_isFssaWitness hf hw
  have hint_DtoReal : Integrable (fun y ↦ (D_ind y).toReal) (densityMeasure f) := by
    rw [integrable_densityMeasure_iff hf.measurable hf.nonneg]
    refine (lintegral_ofReal_ne_top_iff_integrable
      (hD_meas.ennreal_toReal.mul hf.measurable).aestronglyMeasurable
      (ae_of_all _ fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hf.nonneg y))).1 ?_
    have hcomm : (∫⁻ y, ENNReal.ofReal ((D_ind y).toReal * f y)) =
        ∫⁻ y, ENNReal.ofReal (f y * (D_ind y).toReal) :=
      lintegral_congr fun y ↦ by rw [mul_comm]
    exact ((hcomm.trans hlint_eq).trans_lt hlint_lt).ne
  have hUI : IsUniformlyIntegrableNonneg (densityMeasure f)
      (fun n y ↦ Real.posLog (f y / gaussianMollify (r / (n + 1 : ℝ)) f y)) := by
    refine isUniformlyIntegrableNonneg_of_dominated
      (fun n ↦ Real.continuous_posLog.measurable.comp
        (hf.measurable.div (continuous_gaussianMollify (hσ_pos n) hf).measurable))
      (fun _ _ ↦ Real.posLog_nonneg)
      (hint_DtoReal.fun_add (integrable_const (Real.posLog (1 / κ)))) (fun n ↦ ?_)
    filter_upwards [hae_E] with y ⟨hy_supp, hinf_pos⟩
    obtain ⟨hyC, hC_cube⟩ := hCy y hy_supp
    obtain ⟨_, a, hC_eq⟩ := (isClosedCube_def r (C y)).1 hC_cube
    have hmoll_ge : κ * sInf (f '' C y) ≤ gaussianMollify (r / (n + 1 : ℝ)) f y := by
      rw [hC_eq] at hyC ⊢; exact gaussianMollify_ge_of_mem_closedCube hf (hσ_pos n) (hσ_le n) hyC
    have hfy_pos : 0 < f y := mem_posSupport_iff.1 hy_supp
    have hone_le : 1 ≤ f y / sInf (f '' C y) := (one_le_div hinf_pos).2
      (csInf_le ⟨0, by rintro _ ⟨w, -, rfl⟩; exact hf.nonneg w⟩ ⟨y, hyC, rfl⟩)
    have hdiv_le :
        f y / gaussianMollify (r / (n + 1 : ℝ)) f y ≤ (f y / sInf (f '' C y)) * (1 / κ) :=
      (div_le_div_of_nonneg_left hfy_pos.le (mul_pos hκ_pos hinf_pos) hmoll_ge).trans_eq (by ring)
    have hDtoReal : (D_ind y).toReal = Real.log (f y / sInf (f '' C y)) := by
      simp only [D_ind, hy_supp, indicator_of_mem, logOscillation_of_pos hinf_pos]
      exact ENNReal.toReal_ofReal (Real.log_nonneg hone_le)
    exact (Real.posLog_le_posLog
      (neg_one_lt_zero.le.trans (div_pos hfy_pos (pos_gaussianMollify (hσ_pos n) hf y)).le)
      hdiv_le).trans (Real.posLog_mul.trans_eq (by
        rw [Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact hone_le), hDtoReal]))
  exact tendsto_densityKL_zero_of_ui hf (fun n ↦ isProbDensity_gaussianMollify (hσ_pos n) hf)
    (fun n ↦ ae_of_all _ (pos_gaussianMollify (hσ_pos n) hf)) hratio hUI

private lemma integrable_log_div_of_densityKL_lt_top {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hpos : ∀ᵐ x ∂densityMeasure f, 0 < g x) (hkl : densityKL f g < ⊤) :
    Integrable (fun x ↦ Real.log (f x / g x)) (densityMeasure f) ∧
      densityKL f g = ENNReal.ofReal (∫ x, Real.log (f x / g x) ∂densityMeasure f) := by
  have hprob_f := hf.isProbabilityMeasure_densityMeasure
  have hprob_g := hg.isProbabilityMeasure_densityMeasure
  obtain ⟨_, hllr_int⟩ := klDiv_ne_top_iff.1 ((densityKL_def f g) ▸ hkl.ne)
  have hlog_int := hllr_int.congr (llr_densityMeasure_ae hf hg hpos)
  exact ⟨hlog_int, densityKL_eq_ofReal_integral hf hg hpos hlog_int⟩

private lemma exists_mem_gmmClass_densityKL_lt {d : ℕ} (hd : 0 < d)
    {f h : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsProbDensity f) (hmom : HasFiniteSecondMoment f)
    (hf_ent : Integrable (fun x ↦ f x * Real.posLog (f x)) volume)
    (hh_prob : IsProbDensity h) (hh_cont : Continuous h) (hh_pos : ∀ x, 0 < h x)
    {ε : ℝ} (hε : 0 < ε) (hkl_fh : densityKL f h < ENNReal.ofReal (ε / 2)) :
    ∃ g ∈ gmmClass d, densityKL f g < ENNReal.ofReal ε := by
  have hprob_f := hf.isProbabilityMeasure_densityMeasure
  obtain ⟨hlog_fh_int, hkl_fh_eq⟩ := integrable_log_div_of_densityKL_lt_top hf hh_prob
    (ae_of_all _ hh_pos) (hkl_fh.trans ENNReal.ofReal_lt_top)
  have hint_fh_lt : ∫ x, Real.log (f x / h x) ∂densityMeasure f < ε / 2 :=
    (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).1 (hkl_fh_eq ▸ hkl_fh)
  have hsq_int : Integrable (fun x ↦ ‖x‖ ^ 2) (densityMeasure f) :=
    (hasFiniteSecondMoment_iff_integrable_densityMeasure hf.measurable hf.nonneg).1 hmom
  have hposLog_int : Integrable (fun x ↦ Real.posLog (f x)) (densityMeasure f) :=
    (integrable_densityMeasure_iff hf.measurable hf.nonneg).2
      (hf_ent.congr (ae_of_all _ fun x ↦ mul_comm (f x) (Real.posLog (f x))))
  let R : ℕ → ℝ := fun k ↦ (k : ℝ) + 2
  have hR_ge : ∀ k, 2 ≤ R k := fun k ↦ by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hR_pos : ∀ k, 0 < R k := fun k ↦ by linarith [hR_ge k]
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦ Metric.closedBall 0 (R k)
  have hB_meas : ∀ k, MeasurableSet (B k) := fun _ ↦ Metric.isClosed_closedBall.measurableSet
  have hanti : Antitone (fun k ↦ (B k)ᶜ) := fun j k hjk _ hx hxj ↦
    hx (Metric.closedBall_subset_closedBall
      (by dsimp [R]; exact_mod_cast Nat.add_le_add_right hjk 2) hxj)
  have hinter_empty : (⋂ k, (B k)ᶜ) = ∅ := by
    ext x; simp only [B, R, mem_iInter, mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
      mem_empty_iff_false, iff_false, not_forall, not_not]
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖; exact ⟨k, by linarith⟩
  let p_tail : ℕ → ℝ := fun k ↦ (densityMeasure f (B k)ᶜ).toReal
  set M₂ : ℝ := max 0 (∫ x, ‖x‖ ^ 2 ∂densityMeasure f)
  have hM₂_nn : 0 ≤ M₂ := le_max_left _ _
  have hp_nn : ∀ k, 0 ≤ p_tail k := fun _ ↦ ENNReal.toReal_nonneg
  have hp_markov : ∀ k, p_tail k ≤ M₂ / (R k) ^ 2 := fun k ↦ by
    have h1 : p_tail k = ∫ _x in (B k)ᶜ, (1 : ℝ) ∂densityMeasure f := by
      rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
    have h2 := setIntegral_mono_on
      (integrableOn_const (hs := measure_ne_top _ _) :
        IntegrableOn (fun _ ↦ (1 : ℝ)) (B k)ᶜ (densityMeasure f))
      (hsq_int.div_const ((R k) ^ 2)).integrableOn (hB_meas k).compl fun x hx ↦
        (one_le_div (sq_pos_of_pos (hR_pos k))).2 (pow_le_pow_left₀ (hR_pos k).le
          (not_le.1 (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hx)).le 2)
    have h3 : ∫ x in (B k)ᶜ, ‖x‖ ^ 2 / (R k) ^ 2 ∂densityMeasure f ≤ M₂ / (R k) ^ 2 :=
      (setIntegral_le_integral (hsq_int.div_const _)
        (ae_of_all _ fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))).trans
        ((integral_div _ _).trans_le (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
    linarith
  let γ : ℕ → ℝ := fun k ↦ min ((p_tail k + ((R k) ^ 2)⁻¹) / 2) (1 / 4)
  have hγ_ge : ∀ k, (2 * (R k) ^ 2)⁻¹ ≤ γ k := fun k ↦ by
    have hR2 : (4 : ℝ) ≤ 2 * (R k) ^ 2 := by nlinarith [hR_ge k]
    refine le_min ?_ ((inv_anti₀ (by norm_num : (0 : ℝ) < 4) hR2).trans_eq (by norm_num))
    have hinv : (2 * (R k) ^ 2)⁻¹ = ((R k) ^ 2)⁻¹ / 2 := by
      rw [mul_inv_rev, div_eq_mul_inv, mul_comm]
    linarith [hp_nn k]
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ lt_of_lt_of_le (by positivity) (hγ_ge k)
  have hγ_le_quarter : ∀ k, γ k ≤ 1 / 4 := fun _ ↦ min_le_right _ _
  have hγ_le_R : ∀ k, γ k ≤ ((M₂ + 1) / 2) / (R k) ^ 2 := fun k ↦ by
    refine (min_le_left _ _).trans ?_; have hmk := hp_markov k
    have heq : (M₂ / (R k) ^ 2 + ((R k) ^ 2)⁻¹) / 2 = ((M₂ + 1) / 2) / (R k) ^ 2 := by
      have hne : (R k) ^ 2 ≠ 0 := pow_ne_zero 2 (hR_pos k).ne'; field_simp
    linarith
  have hm_pos : ∀ k, 0 < sInf (h '' B k) := fun k ↦ by
    obtain ⟨x₀, hx₀B, hx₀_min⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R k)).exists_isMinOn
        ⟨0, Metric.mem_closedBall_self (hR_pos k).le⟩ hh_cont.continuousOn
    exact lt_of_lt_of_le (hh_pos x₀)
      (le_csInf ⟨h x₀, x₀, hx₀B, rfl⟩ (by rintro _ ⟨x, hxB, rfl⟩; exact hx₀_min hxB))
  have happrox : ∀ k, ∃ htil : EuclideanSpace ℝ (Fin d) → ℝ, htil ∈ gmmClass d ∧
      ∀ x ∈ B k, |htil x - h x| < sInf (h '' B k) / (R k + 2) := fun k ↦ by
    have hη : 0 < sInf (h '' B k) / (R k + 2) := div_pos (hm_pos k) (by linarith [hR_pos k])
    obtain ⟨htil, hhtil_mem, -, hhtil_pt⟩ :=
      exists_mem_gmmClass_abs_sub_lt_on_closedBall hh_prob hh_cont (hR_pos k) hη
    exact ⟨htil, hhtil_mem, hhtil_pt⟩
  choose htil hhtil_mem hhtil_err using happrox
  let g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun k x ↦ (1 - γ k) * htil k x + γ k * isotropicGaussianPDF (R k) x
  have hg_mem : ∀ k, g k ∈ gmmClass d := fun k ↦
    convex_comb_mem_gmmClass (hhtil_mem k) (isotropicGaussianPDF_mem_gmmClass (hR_pos k))
      (by linarith [hγ_le_quarter k]) (hγ_pos k).le (by ring)
  have htail_pt : ∀ k x, 0 < f x →
      Real.log (f x / g k x) ≤ Real.posLog (f x) + Real.log (1 / γ k) +
        ((d : ℝ) / 2) * Real.log (2 * Real.pi * (R k) ^ 2) + ‖x‖ ^ 2 := fun k x hfx ↦ by
    have hiso_pos := pos_of_mem_gmmClass (isotropicGaussianPDF_mem_gmmClass (hR_pos k)) x
    have hg_ge : γ k * isotropicGaussianPDF (R k) x ≤ g k x := by
      dsimp [g]; linarith [mul_nonneg (by linarith [hγ_le_quarter k] : 0 ≤ 1 - γ k)
        (pos_of_mem_gmmClass (hhtil_mem k) x).le]
    have hlog1 := Real.log_le_log (div_pos hfx (pos_of_mem_gmmClass (hg_mem k) x))
      (div_le_div_of_nonneg_left hfx.le (mul_pos (hγ_pos k) hiso_pos) hg_ge)
    have hlog_iso : -Real.log (isotropicGaussianPDF (R k) x) =
        ((d : ℝ) / 2) * Real.log (2 * Real.pi * (R k) ^ 2) + ‖x‖ ^ 2 / (2 * (R k) ^ 2) := by
      rw [isotropicGaussianPDF_eq (hR_pos k) x, Real.log_mul (by positivity) (by positivity),
        Real.log_rpow (by positivity), Real.log_exp]; ring
    have hlog2 : Real.log (f x / (γ k * isotropicGaussianPDF (R k) x)) =
        Real.log (f x) + Real.log (1 / γ k) - Real.log (isotropicGaussianPDF (R k) x) := by
      rw [Real.log_div hfx.ne' (mul_pos (hγ_pos k) hiso_pos).ne',
        Real.log_mul (hγ_pos k).ne' hiso_pos.ne', one_div, Real.log_inv]; ring
    have hsq_div : ‖x‖ ^ 2 / (2 * (R k) ^ 2) ≤ ‖x‖ ^ 2 :=
      div_le_self (sq_nonneg _) (by nlinarith [hR_ge k])
    have hlogf : Real.log (f x) ≤ Real.posLog (f x) := le_max_right 0 _
    linarith
  have hg_kl : ∀ k, Integrable (fun x ↦ Real.log (f x / g k x)) (densityMeasure f) ∧
      densityKL f (g k) = ENNReal.ofReal (∫ x, Real.log (f x / g k x) ∂densityMeasure f) :=
      fun k ↦ by
    have hg_prob := isProbDensity_of_mem_gmmClass (hg_mem k)
    have hg_pos := pos_of_mem_gmmClass (hg_mem k)
    set Ck : ℝ := |Real.log (1 / γ k) + ((d : ℝ) / 2) * Real.log (2 * Real.pi * (R k) ^ 2)|
    have hposLog_fg : Integrable (fun x ↦ Real.posLog (f x / g k x)) (densityMeasure f) := by
      refine ((hposLog_int.fun_add (integrable_const Ck)).fun_add hsq_int).mono'
        (Real.continuous_posLog.measurable.comp
          (hf.measurable.div hg_prob.measurable)).aestronglyMeasurable ?_
      filter_upwards [hf.ae_mem_posSupport] with x hx
      rw [Real.norm_of_nonneg Real.posLog_nonneg, Real.posLog_apply]
      refine max_le (add_nonneg (add_nonneg Real.posLog_nonneg (abs_nonneg _)) (sq_nonneg _)) ?_
      have habs : Real.log (1 / γ k) + ((d : ℝ) / 2) * Real.log (2 * Real.pi * (R k) ^ 2) ≤ Ck :=
        le_abs_self _
      linarith [htail_pt k x (mem_posSupport_iff.1 hx)]
    exact integrable_log_div_of_densityKL_lt_top hf hg_prob (ae_of_all _ hg_pos)
      (densityKL_le_ofReal_integral_posLog hf hg_prob (ae_of_all _ hg_pos) hposLog_fg).1
  have hball_bound : ∀ k, ∫ x in B k, Real.log (f x / g k x) ∂densityMeasure f ≤
      (∫ x in B k, Real.log (f x / h x) ∂densityMeasure f) +
        Real.log ((R k + 2) / (R k + 1)) + Real.log (1 / (1 - γ k)) := fun k ↦ by
    set c_err : ℝ := Real.log ((R k + 2) / (R k + 1)) + Real.log (1 / (1 - γ k))
    have hc_err_nn : 0 ≤ c_err := add_nonneg
      (Real.log_nonneg ((one_le_div (by linarith [hR_pos k])).2 (by linarith)))
      (Real.log_nonneg ((one_le_div (by linarith [hγ_le_quarter k])).2 (by linarith [hγ_pos k])))
    have hae_B : ∀ᵐ x ∂(densityMeasure f).restrict (B k),
        Real.log (f x / g k x) ≤ Real.log (f x / h x) + c_err := by
      filter_upwards [ae_restrict_of_ae hf.ae_mem_posSupport, ae_restrict_mem (hB_meas k)] with
        x hfx_supp hxB
      have hfx : 0 < f x := mem_posSupport_iff.1 hfx_supp
      have hmin_le : sInf (h '' B k) ≤ h x :=
        csInf_le ⟨0, by rintro _ ⟨z, -, rfl⟩; exact (hh_pos z).le⟩ ⟨x, hxB, rfl⟩
      have hhtil_ge : h x * ((R k + 1) / (R k + 2)) ≤ htil k x := by
        have h1 : h x - sInf (h '' B k) / (R k + 2) ≤ htil k x := by
          linarith [(abs_sub_le_iff.1 (hhtil_err k x hxB).le).2]
        have h2 := div_le_div_of_nonneg_right hmin_le (by linarith [hR_pos k] : 0 ≤ R k + 2)
        have h3 : h x - h x / (R k + 2) = h x * ((R k + 1) / (R k + 2)) := by
          have hne : R k + 2 ≠ 0 := by linarith [hR_pos k]
          field_simp; ring
        linarith
      have hhtil_pos : 0 < htil k x := pos_of_mem_gmmClass (hhtil_mem k) x
      have h_over_htil : h x / htil k x ≤ (R k + 2) / (R k + 1) := by
        rw [div_le_iff₀ hhtil_pos, mul_comm]
        refine le_trans ?_
          (mul_le_mul_of_nonneg_right hhtil_ge (by positivity : 0 ≤ (R k + 2) / (R k + 1)))
        have hne1 : R k + 1 ≠ 0 := by linarith [hR_pos k]
        have hne2 : R k + 2 ≠ 0 := by linarith [hR_pos k]
        field_simp; exact le_rfl
      have h1γ_pos : 0 < 1 - γ k := by linarith [hγ_le_quarter k]
      have hg_ge : (1 - γ k) * htil k x ≤ g k x := by
        dsimp [g]; linarith [mul_nonneg (hγ_pos k).le
          (pos_of_mem_gmmClass (isotropicGaussianPDF_mem_gmmClass (hR_pos k)) x).le]
      have hlog_step1 := Real.log_le_log (div_pos hfx (pos_of_mem_gmmClass (hg_mem k) x))
        (div_le_div_of_nonneg_left hfx.le (mul_pos h1γ_pos hhtil_pos) hg_ge)
      have hsplit :
          f x / ((1 - γ k) * htil k x) = (f x / h x) * (h x / htil k x) * (1 / (1 - γ k)) := by
        have h1 := (hh_pos x).ne'; have h2 := hhtil_pos.ne'; have h3 := h1γ_pos.ne'; field_simp
      rw [hsplit, Real.log_mul (mul_pos (div_pos hfx (hh_pos x)) (div_pos (hh_pos x) hhtil_pos)).ne'
        (div_pos one_pos h1γ_pos).ne',
        Real.log_mul (div_pos hfx (hh_pos x)).ne' (div_pos (hh_pos x) hhtil_pos).ne'] at hlog_step1
      dsimp [c_err]; linarith [Real.log_le_log (div_pos (hh_pos x) hhtil_pos) h_over_htil]
    have hmono := integral_mono_ae (hg_kl k).1.integrableOn
      (hlog_fh_int.fun_add (integrable_const c_err)).integrableOn hae_B
    rw [integral_add hlog_fh_int.integrableOn (integrableOn_const (hs := measure_ne_top _ _)),
      setIntegral_const, smul_eq_mul] at hmono
    have hprob_le : (densityMeasure f).real (B k) ≤ 1 :=
      Measure.real_def _ _ ▸ ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    linarith [mul_le_mul_of_nonneg_right hprob_le hc_err_nn,
      show c_err = Real.log ((R k + 2) / (R k + 1)) + Real.log (1 / (1 - γ k)) from rfl]
  have htail_bound : ∀ k, ∫ x in (B k)ᶜ, Real.log (f x / g k x) ∂densityMeasure f ≤
      (∫ x in (B k)ᶜ, Real.posLog (f x) ∂densityMeasure f) +
        (∫ x in (B k)ᶜ, ‖x‖ ^ 2 ∂densityMeasure f) +
        (M₂ * (3 + (d : ℝ) * (Real.pi + 1))) / R k := fun k ↦ by
    set C_tail : ℝ := Real.log (1 / γ k) + ((d : ℝ) / 2) * Real.log (2 * Real.pi * (R k) ^ 2)
    have hae_compl : ∀ᵐ x ∂(densityMeasure f).restrict (B k)ᶜ,
        Real.log (f x / g k x) ≤ Real.posLog (f x) + ‖x‖ ^ 2 + C_tail := by
      filter_upwards [ae_restrict_of_ae hf.ae_mem_posSupport] with x hfx
      dsimp [C_tail]; linarith [htail_pt k x (mem_posSupport_iff.1 hfx)]
    have hlog_Rk : Real.log (R k) ≤ R k :=
      (Real.log_le_sub_one_of_pos (hR_pos k)).trans (by linarith)
    have hlog_γ : Real.log (1 / γ k) ≤ 3 * R k := by
      have h1 := Real.log_le_log (by positivity)
        (one_div (γ k) ▸ (inv_anti₀ (by positivity) (hγ_ge k)).trans_eq (inv_inv _))
      rw [Real.log_mul two_ne_zero (pow_ne_zero 2 (hR_pos k).ne'), Real.log_pow,
        Nat.cast_ofNat] at h1
      linarith [hR_ge k,
        (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num : (2 : ℝ) - 1 ≤ 2)]
    have hlog_pi : ((d : ℝ) / 2) * Real.log (2 * Real.pi * (R k) ^ 2) ≤
        (d : ℝ) * (Real.pi + 1) * R k := by
      have h1 :
          Real.log (2 * Real.pi * (R k) ^ 2) = Real.log (2 * Real.pi) + 2 * Real.log (R k) := by
        rw [Real.log_mul (by positivity) (pow_ne_zero 2 (hR_pos k).ne'), Real.log_pow,
          Nat.cast_ofNat]
      have h2 : Real.log (2 * Real.pi) ≤ 2 * Real.pi :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      exact (mul_le_mul_of_nonneg_left
        (by nlinarith [hR_ge k, Real.pi_pos] :
          Real.log (2 * Real.pi * (R k) ^ 2) ≤ 2 * (Real.pi + 1) * R k)
        (by positivity)).trans_eq (by ring)
    have hC_nn : 0 ≤ C_tail := add_nonneg
      (Real.log_nonneg ((one_le_div (hγ_pos k)).2 (by linarith [hγ_le_quarter k])))
      (mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith [hR_ge k, Real.two_le_pi])))
    have hC_le : C_tail ≤ (3 + (d : ℝ) * (Real.pi + 1)) * R k := by
      dsimp [C_tail]; nlinarith [hd]
    have hpC : p_tail k * C_tail ≤ (M₂ * (3 + (d : ℝ) * (Real.pi + 1))) / R k := by
      refine (mul_le_mul (hp_markov k) hC_le hC_nn (div_nonneg hM₂_nn (sq_nonneg _))).trans_eq ?_
      have hne : R k ≠ 0 := (hR_pos k).ne'; field_simp
    have hmono := integral_mono_ae (hg_kl k).1.integrableOn
      ((hposLog_int.fun_add hsq_int).fun_add (integrable_const C_tail)).integrableOn hae_compl
    rw [integral_add (hposLog_int.fun_add hsq_int).integrableOn
        (integrableOn_const (hs := measure_ne_top _ _)),
      integral_add hposLog_int.integrableOn hsq_int.integrableOn,
      setIntegral_const, Measure.real_def, smul_eq_mul] at hmono
    linarith
  have hlim_fh_B : Tendsto (fun k ↦ ∫ x in B k, Real.log (f x / h x) ∂densityMeasure f) atTop
      (nhds (∫ x, Real.log (f x / h x) ∂densityMeasure f)) := by
    have hc : Tendsto (fun k ↦ ∫ x in (B k)ᶜ, Real.log (f x / h x) ∂densityMeasure f)
        atTop (nhds 0) := by
      simpa [hinter_empty] using
        hanti.tendsto_setIntegral (fun k ↦ (hB_meas k).compl) hlog_fh_int.integrableOn
    rw [show (fun k ↦ ∫ x in B k, Real.log (f x / h x) ∂densityMeasure f) =
        fun k ↦ (∫ x, Real.log (f x / h x) ∂densityMeasure f) -
          ∫ x in (B k)ᶜ, Real.log (f x / h x) ∂densityMeasure f from
      funext fun k ↦ eq_sub_of_add_eq (integral_add_compl (hB_meas k) hlog_fh_int)]
    simpa using tendsto_const_nhds.sub hc
  have hlim_posLog_compl :
      Tendsto (fun k ↦ ∫ x in (B k)ᶜ, Real.posLog (f x) ∂densityMeasure f) atTop (nhds 0) := by
    simpa [hinter_empty] using
      hanti.tendsto_setIntegral (fun k ↦ (hB_meas k).compl) hposLog_int.integrableOn
  have hlim_sq_compl :
      Tendsto (fun k ↦ ∫ x in (B k)ᶜ, ‖x‖ ^ 2 ∂densityMeasure f) atTop (nhds 0) := by
    simpa [hinter_empty] using
      hanti.tendsto_setIntegral (fun k ↦ (hB_meas k).compl) hsq_int.integrableOn
  have hinv_R : Tendsto (fun k ↦ (R k)⁻¹) atTop (nhds 0) := by
    simpa [R, one_div, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_add_atTop_iff_nat 2).2 (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hlim_γ : Tendsto γ atTop (nhds 0) := by
    have hsq0 : Tendsto (fun k ↦ ((M₂ + 1) / 2) * ((R k)⁻¹ * (R k)⁻¹)) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (hinv_R.mul hinv_R)
    refine squeeze_zero (fun k ↦ (hγ_pos k).le) hγ_le_R (hsq0.congr fun k ↦ ?_)
    have hne : R k ≠ 0 := (hR_pos k).ne'; field_simp
  have hlim_log_ratio : Tendsto (fun k ↦ Real.log ((R k + 2) / (R k + 1))) atTop (nhds 0) := by
    have hshift := (tendsto_add_atTop_iff_nat 3).2 (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    have h1 : Tendsto (fun k ↦ 1 + (R k + 1)⁻¹) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (hshift.congr fun k ↦ by dsimp [R]; push_cast; ring)
    have hrat : Tendsto (fun k ↦ (R k + 2) / (R k + 1)) atTop (nhds 1) := h1.congr fun k ↦ by
      have hne : R k + 1 ≠ 0 := by linarith [hR_pos k]
      field_simp; ring
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
  have hlim_log_γ : Tendsto (fun k ↦ Real.log (1 / (1 - γ k))) atTop (nhds 0) := by
    have h1 : Tendsto (fun k ↦ 1 / (1 - γ k)) atTop (nhds 1) := by
      simpa [one_div] using
        (Filter.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ))) hlim_γ).inv₀ (by norm_num)
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  have hlim_tail_rate :
      Tendsto (fun k ↦ (M₂ * (3 + (d : ℝ) * (Real.pi + 1))) / R k) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv_R
  let U_bound : ℕ → ℝ := fun k ↦
    ((∫ x in B k, Real.log (f x / h x) ∂densityMeasure f) +
      Real.log ((R k + 2) / (R k + 1)) + Real.log (1 / (1 - γ k))) +
    ((∫ x in (B k)ᶜ, Real.posLog (f x) ∂densityMeasure f) +
      (∫ x in (B k)ᶜ, ‖x‖ ^ 2 ∂densityMeasure f) +
      (M₂ * (3 + (d : ℝ) * (Real.pi + 1))) / R k)
  have hU_lim : Tendsto U_bound atTop (nhds (∫ x, Real.log (f x / h x) ∂densityMeasure f)) := by
    simpa [U_bound] using ((hlim_fh_B.add hlim_log_ratio).add hlim_log_γ).add
      ((hlim_posLog_compl.add hlim_sq_compl).add hlim_tail_rate)
  have hlt_ε : ∫ x, Real.log (f x / h x) ∂densityMeasure f < ε := by linarith
  obtain ⟨k₀, hk₀⟩ := (hU_lim.eventually (Iio_mem_nhds hlt_ε)).exists
  refine ⟨g k₀, hg_mem k₀, (hg_kl k₀).2 ▸ (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_⟩
  have hsplit := (integral_add_compl (hB_meas k₀) (hg_kl k₀).1).symm
  have hk₀_lt : U_bound k₀ < ε := hk₀; dsimp [U_bound] at hk₀_lt
  linarith [hball_bound k₀, htail_bound k₀]

private lemma eq_zero_of_forall_pos_le_ofReal {x : ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ENNReal.ofReal ε) : x = 0 := by
  have hshift := (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hreal : Tendsto (fun k : ℕ ↦ 1 / (k + 1 : ℝ)) atTop (nhds 0) := by
    simpa [Nat.cast_add, Nat.cast_one] using hshift
  have htend0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / (k + 1 : ℝ))) atTop (nhds 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' htend0 fun k ↦ h (1 / (k + 1 : ℝ)) (by positivity))

/-- Second-moment characterization of Kullback–Leibler approximation by finite Gaussian mixtures on
the fixed-scale support-aware class $\mathcal{F}_{\mathrm{FSSA}}$: for every
$f \in \mathcal{F}_{\mathrm{FSSA}}$, $\inf_{g \in \mathcal{M}} \mathrm{KL}(f \Vert g) = 0$ if and
only if $f$ has finite second moment. -/
theorem iInf_densityKL_eq_zero_iff_of_mem_fssaClass {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ fssaClass d) :
    (⨅ g ∈ gmmClass d, densityKL f g) = 0 ↔ HasFiniteSecondMoment f := by
  obtain ⟨hf_prob, r, C, h, A0, A, M, hw⟩ := mem_fssaClass_iff.1 hf
  refine ⟨hasFiniteSecondMoment_of_iInf_densityKL_eq_zero hf_prob, fun hmom ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact iInf_densityKL_eq_zero_dim_zero hf_prob
  · have hmoll_lim := tendsto_densityKL_gaussianMollify_of_isFssaWitness hd hf_prob hw
    have hf_ent := integrable_mul_posLog_of_isFssaWitness hf_prob hw
    refine eq_zero_of_forall_pos_le_ofReal fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := (hmoll_lim.eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hε)))).exists
    have hσ_pos : 0 < r / (n + 1 : ℝ) :=
      div_pos ((isFssaWitness_def f r C h A0 A M).1 hw).2.2.1.1 (by positivity)
    obtain ⟨g, hg_mem, hg_lt⟩ := exists_mem_gmmClass_densityKL_lt hd hf_prob hmom hf_ent
      (isProbDensity_gaussianMollify hσ_pos hf_prob)
      (continuous_gaussianMollify hσ_pos hf_prob)
      (pos_gaussianMollify hσ_pos hf_prob) hε hn
    exact (biInf_le (fun g' ↦ densityKL f g') hg_mem).trans hg_lt.le

end Papers.arxiv_2604_10899
