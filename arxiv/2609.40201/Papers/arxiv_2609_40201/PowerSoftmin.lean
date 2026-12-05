module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minsen Yuan, Amanuel Adane, James Humann,
   Yue Yu, "Nonlinear Trajectory Optimization Models for Uncrewed Aerial Vehicles with Mobile
   Charging Support", arXiv:2609.40201 (v1), https://arxiv.org/abs/2609.40201v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Smooth Power-Softmin Approximation: Definitions, Clarke Subgradient, and Fréchet Gradient

Smooth $\ell_{-p}$ minimum approximation $\phi_p(z) = (\sum_{i=1}^n z_i^{-p})^{-1/p}$ on the
positive orthant of $\mathbb{R}^n$, active minimum geometry, Clarke generalized gradient
membership of the uniform active-set vector $v^\star$, and exact Euclidean Fréchet gradient formula
from Section III-B of Yuan, Adane, Humann, and Yu (`arXiv:2609.40201v1`).

## Main declarations

* `Papers.arxiv_2609_40201.IsPositiveOrthant`,
  `Papers.arxiv_2609_40201.isOpen_positiveOrthant`:
  positive orthant predicate `z ∈ ℝ_{>0}^n` and openness.
* `Papers.arxiv_2609_40201.powerSoftmin`, `Papers.arxiv_2609_40201.powerSoftmin_pos`,
  `Papers.arxiv_2609_40201.powerSoftmin_smul_of_pos`,
  `Papers.arxiv_2609_40201.powerSoftmin_fin_one`:
  smooth $\ell_{-p}$ minimum function $\phi_p(z)$ and elementary properties.
* `Papers.arxiv_2609_40201.coordMin`,
  `Papers.arxiv_2609_40201.lipschitzWith_one_coordMin`,
  `Papers.arxiv_2609_40201.activeMinSet`, `Papers.arxiv_2609_40201.minGap`:
  coordinatewise minimum, active index set $A_{\min}(z)$, and minimum-to-second-minimum gap
  $\Delta$.
* `Papers.arxiv_2609_40201.nominalMinGrad`, `Papers.arxiv_2609_40201.norm_nominalMinGrad`,
  `Papers.arxiv_2609_40201.coordMin_le_add_inner_nominalMinGrad`,
  `Papers.arxiv_2609_40201.nominalMinGrad_mem_clarkeGradSubdiff`:
  nominal active-set vector $v^\star$, Euclidean norm $1/\sqrt{m}$, global concave supergradient
  inequality, and Clarke generalized gradient membership.
* `Papers.arxiv_2609_40201.contDiffOn_powerSoftmin`,
  `Papers.arxiv_2609_40201.contDiffAt_powerSoftmin`,
  `Papers.arxiv_2609_40201.differentiableAt_powerSoftmin`,
  `Papers.arxiv_2609_40201.hasGradientAt_powerSoftmin`,
  `Papers.arxiv_2609_40201.gradient_powerSoftmin_apply`,
  `Papers.arxiv_2609_40201.norm_gradient_powerSoftmin_pos`:
  $C^\infty$ smoothness and exact Hilbert-space Fréchet gradient $(\nabla \phi_p(z))_i =
  (\phi_p(z)/z_i)^{p+1}$ on the positive orthant.

## Source correspondence

Anchored to `method/method.tex` (lines 110–139):

* `\label{eqn: proposed_min}`: `powerSoftmin`, `powerSoftmin_def`, `powerSoftmin_pos`,
  `powerSoftmin_smul_of_pos`, `powerSoftmin_fin_one`, `contDiffOn_powerSoftmin`,
  `hasGradientAt_powerSoftmin`, `gradient_powerSoftmin_apply`.
* `\label{eqn: nominal gradient}` and line 138: `coordMin`, `activeMinSet`, `minGap`,
  `nominalMinGrad`, `norm_nominalMinGrad`, `coordMin_le_add_inner_nominalMinGrad`,
  `nominalMinGrad_mem_clarkeGradSubdiff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2609_40201

/-! ### Private analytic helpers -/

private noncomputable def coordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)

@[simp]
private lemma coordCLM_apply {n : ℕ} (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    coordCLM i z = z i := by
  rw [coordCLM, innerSL_apply_apply]
  exact EuclideanSpace.basisFun_inner (Fin n) ℝ z i

private lemma sum_univ_eq_add_sum_sdiff {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = ∑ i ∈ s, f i + ∑ j ∈ Finset.univ \ s, f j := by
  have huniv : (Finset.univ : Finset (Fin n)) = s ∪ (Finset.univ \ s) :=
    (Finset.union_sdiff_of_subset (Finset.subset_univ s)).symm
  conv_lhs => rw [huniv]
  exact Finset.sum_union Finset.disjoint_sdiff

/-! ### Positive orthant and smooth power-softmin -/

/-- Coordinatewise strict positivity `z ∈ ℝ_{>0}^n` on `EuclideanSpace ℝ (Fin n)`. -/
def IsPositiveOrthant {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin n, 0 < z i

/-- Definitional unfolding of `IsPositiveOrthant`. -/
theorem isPositiveOrthant_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    IsPositiveOrthant z ↔ ∀ i : Fin n, 0 < z i := Iff.rfl

@[simp, grind =]
theorem isPositiveOrthant_iff {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} :
    IsPositiveOrthant z ↔ ∀ i : Fin n, 0 < z i := Iff.rfl

/-- The positive orthant `{z : EuclideanSpace ℝ (Fin n) | IsPositiveOrthant z}` is open. -/
theorem isOpen_positiveOrthant {n : ℕ} :
    IsOpen {z : EuclideanSpace ℝ (Fin n) | IsPositiveOrthant z} := by
  have heq : {z : EuclideanSpace ℝ (Fin n) | IsPositiveOrthant z} =
      ⋂ i : Fin n, {z : EuclideanSpace ℝ (Fin n) | 0 < coordCLM i z} := by
    ext z
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (coordCLM i).continuous

/-- Smooth `ℓ_{-p}` minimum approximation `φ_p(z) = (∑_{i=1}^n z_i^{-p})^{-1/p}` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def powerSoftmin {n : ℕ} (p : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin n, (z i) ^ (-p)) ^ (-1 / p)

/-- Definitional unfolding of `powerSoftmin`. -/
theorem powerSoftmin_def {n : ℕ} (p : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    powerSoftmin p z = (∑ i : Fin n, (z i) ^ (-p)) ^ (-1 / p) := rfl

private lemma sum_rpow_neg_pos {n : ℕ} [NeZero n] (p : ℝ) {z : EuclideanSpace ℝ (Fin n)}
    (hz : IsPositiveOrthant z) : 0 < ∑ i : Fin n, (z i) ^ (-p) :=
  Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hz i) (-p)) Finset.univ_nonempty

/-- Strict positivity of `powerSoftmin p z` on the positive orthant when `n ≠ 0`. -/
theorem powerSoftmin_pos {n : ℕ} [NeZero n] {p : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hz : IsPositiveOrthant z) :
    0 < powerSoftmin p z :=
  Real.rpow_pos_of_pos (sum_rpow_neg_pos p hz) (-1 / p)

/-- Positive homogeneity `φ_p(c • z) = c * φ_p(z)` for `0 < p`, `0 < c`, and `z` in the positive
orthant. -/
theorem powerSoftmin_smul_of_pos {n : ℕ} {p c : ℝ} (hp : 0 < p) (hc : 0 < c)
    {z : EuclideanSpace ℝ (Fin n)} (hz : IsPositiveOrthant z) :
    powerSoftmin p (c • z) = c * powerSoftmin p z := by
  rw [powerSoftmin_def, powerSoftmin_def]
  have hsum : ∑ i : Fin n, ((c • z) i) ^ (-p) = c ^ (-p) * ∑ i : Fin n, (z i) ^ (-p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (c * z i) ^ (-p) = c ^ (-p) * (z i) ^ (-p)
    exact Real.mul_rpow hc.le (hz i).le
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, (z i) ^ (-p) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hz i).le (-p)
  have hc_pow : (c ^ (-p)) ^ (-1 / p) = c := by
    rw [← Real.rpow_mul hc.le, show (-p) * (-1 / p) = 1 by field_simp [hp.ne'], Real.rpow_one]
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg hc.le (-p)) hsum_nonneg, hc_pow]

/-- In dimension `1`, `powerSoftmin p z = z 0` for `0 < p` and `0 < z 0`. -/
theorem powerSoftmin_fin_one {p : ℝ} (hp : 0 < p) (z : EuclideanSpace ℝ (Fin 1))
    (hz : 0 < z 0) : powerSoftmin p z = z 0 := by
  rw [powerSoftmin_def, Fin.sum_univ_one, ← Real.rpow_mul hz.le,
    show (-p) * (-1 / p) = 1 by field_simp [hp.ne'], Real.rpow_one]

/-! ### Coordinatewise minimum, active index set, minimum gap, and Clarke subgradient -/

/-- Nonsmooth coordinatewise minimum `z_min = min_{i ∈ [n]} z_i` on `EuclideanSpace ℝ (Fin n)` for
`n ≠ 0`. -/
noncomputable def coordMin {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ z i)

/-- Definitional unfolding of `coordMin`. -/
theorem coordMin_def {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) :
    coordMin z = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ z i) := rfl

/-- Every coordinate of `z` is bounded below by `coordMin z`. -/
theorem coordMin_le {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordMin z ≤ z i :=
  Finset.inf'_le (fun j ↦ z j) (Finset.mem_univ i)

/-- At least one coordinate of `z` attains `coordMin z`. -/
theorem exists_eq_coordMin {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) :
    ∃ i : Fin n, z i = coordMin z := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ z j)
  exact ⟨i, hi.symm⟩

@[simp, grind =]
theorem le_coordMin_iff {n : ℕ} [NeZero n] {c : ℝ} {z : EuclideanSpace ℝ (Fin n)} :
    c ≤ coordMin z ↔ ∀ i : Fin n, c ≤ z i := by
  simp [coordMin_def]

/-- Strict positivity of `coordMin z` on the positive orthant. -/
theorem coordMin_pos {n : ℕ} [NeZero n] {z : EuclideanSpace ℝ (Fin n)}
    (hz : IsPositiveOrthant z) : 0 < coordMin z := by
  obtain ⟨i, hi⟩ := exists_eq_coordMin z
  exact hi ▸ hz i

/-- `coordMin` is `1`-Lipschitz with respect to the Euclidean `ℓ_2` norm. -/
theorem lipschitzWith_one_coordMin {n : ℕ} [NeZero n] :
    LipschitzWith 1 (coordMin (n := n)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  have hsub : ∀ u v : EuclideanSpace ℝ (Fin n), coordMin u - coordMin v ≤ ‖u - v‖ := fun u v ↦ by
    obtain ⟨i, hi⟩ := exists_eq_coordMin v
    calc
      coordMin u - coordMin v ≤ u i - v i := sub_le_sub (coordMin_le u i) hi.le
      _ ≤ |u i - v i| := le_abs_self _
      _ = ‖(u - v) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖u - v‖ := PiLp.norm_apply_le (u - v) i
  exact ⟨hsub x y, norm_sub_rev x y ▸ hsub y x⟩

/-- Active minimum index set `A_min(z) = {j ∈ [n] | z_j = z_min}`. -/
noncomputable def activeMinSet {n : ℕ} [NeZero n]
    (z : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ z j = coordMin z)

/-- Definitional unfolding of `activeMinSet`. -/
theorem activeMinSet_def {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) :
    activeMinSet z = Finset.univ.filter (fun j ↦ z j = coordMin z) := rfl

@[simp, grind =]
theorem mem_activeMinSet_iff {n : ℕ} [NeZero n] {z : EuclideanSpace ℝ (Fin n)} {j : Fin n} :
    j ∈ activeMinSet z ↔ z j = coordMin z := by
  simp [activeMinSet_def]

/-- The active minimum index set `activeMinSet z` is nonempty whenever `n ≠ 0`. -/
theorem activeMinSet_nonempty {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) :
    (activeMinSet z).Nonempty := by
  obtain ⟨i, hi⟩ := exists_eq_coordMin z
  exact ⟨i, mem_activeMinSet_iff.2 hi⟩

/-- The cardinality of `activeMinSet z` is at least `1` whenever `n ≠ 0`. -/
theorem one_le_card_activeMinSet {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) :
    1 ≤ (activeMinSet z).card :=
  Finset.one_le_card.2 (activeMinSet_nonempty z)

/-- The cardinality of `activeMinSet z` is strictly positive whenever `n ≠ 0`. -/
theorem card_activeMinSet_pos {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) :
    0 < (activeMinSet z).card :=
  (activeMinSet_nonempty z).card_pos

/-- The cardinality of `activeMinSet z` is at most the ambient dimension `n`. -/
theorem card_activeMinSet_le {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) :
    (activeMinSet z).card ≤ n :=
  (Finset.card_le_univ (activeMinSet z)).trans_eq (Fintype.card_fin n)

/-- Every inactive coordinate strictly exceeds `coordMin z`. -/
theorem coordMin_lt_of_notMem_activeMinSet {n : ℕ} [NeZero n]
    {z : EuclideanSpace ℝ (Fin n)} {j : Fin n} (hj : j ∉ activeMinSet z) :
    coordMin z < z j :=
  (coordMin_le z j).lt_of_ne (Ne.symm (mt mem_activeMinSet_iff.2 hj))

/-- Gap `Δ` between the smallest and second-smallest coordinates of `z`, equal to `0` when all
coordinates equal `coordMin z`. -/
noncomputable def minGap {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : (Finset.univ \ activeMinSet z).Nonempty then
    (Finset.univ \ activeMinSet z).inf' h (fun j ↦ z j) - coordMin z
  else 0

/-- Definitional unfolding of `minGap`. -/
theorem minGap_def {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) :
    minGap z =
      if h : (Finset.univ \ activeMinSet z).Nonempty then
        (Finset.univ \ activeMinSet z).inf' h (fun j ↦ z j) - coordMin z
      else 0 := rfl

/-- When inactive coordinates exist, `minGap z` equals `min_{j ∉ A_min(z)} z_j - coordMin z`. -/
theorem minGap_of_nonempty {n : ℕ} [NeZero n] {z : EuclideanSpace ℝ (Fin n)}
    (h : (Finset.univ \ activeMinSet z).Nonempty) :
    minGap z = (Finset.univ \ activeMinSet z).inf' h (fun j ↦ z j) - coordMin z :=
  dite_eq_left h

/-- When all coordinates attain the minimum (`activeMinSet z = Finset.univ`), `minGap z = 0`. -/
theorem minGap_of_activeMinSet_eq_univ {n : ℕ} [NeZero n] {z : EuclideanSpace ℝ (Fin n)}
    (h : activeMinSet z = Finset.univ) : minGap z = 0 := by
  rw [minGap_def, h, Finset.sdiff_self]
  simp

/-- The coordinate gap `minGap z` is always nonnegative. -/
theorem minGap_nonneg {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ minGap z := by
  by_cases h : (Finset.univ \ activeMinSet z).Nonempty
  · rw [minGap_of_nonempty h, sub_nonneg, Finset.le_inf'_iff]
    exact fun j _ ↦ coordMin_le z j
  · rw [minGap_def, dite_eq_right h]

/-- Whenever `(activeMinSet z).card < n`, the gap `minGap z` is strictly positive. -/
theorem minGap_pos_of_card_lt {n : ℕ} [NeZero n] {z : EuclideanSpace ℝ (Fin n)}
    (hcard : (activeMinSet z).card < n) : 0 < minGap z := by
  have hne : (Finset.univ \ activeMinSet z).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 hemp)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    exact hcard.not_ge hle
  rw [minGap_of_nonempty hne, sub_pos, Finset.lt_inf'_iff]
  exact fun j hj ↦ coordMin_lt_of_notMem_activeMinSet (Finset.mem_sdiff.1 hj).2

/-- Every inactive coordinate `j ∉ activeMinSet z` satisfies `coordMin z + minGap z ≤ z j`. -/
theorem coordMin_add_minGap_le_of_notMem {n : ℕ} [NeZero n]
    {z : EuclideanSpace ℝ (Fin n)} {j : Fin n} (hj : j ∉ activeMinSet z) :
    coordMin z + minGap z ≤ z j := by
  have hmem : j ∈ Finset.univ \ activeMinSet z := Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩
  rw [minGap_of_nonempty ⟨j, hmem⟩, add_sub_cancel]
  exact Finset.inf'_le (fun k ↦ z k) hmem

/-- Nominal uniform active-set vector `v^⋆` with entries `1 / |A_min(z)|` on `A_min(z)` and `0`
elsewhere. -/
noncomputable def nominalMinGrad {n : ℕ} [NeZero n]
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦
    if i ∈ activeMinSet z then (1 : ℝ) / ((activeMinSet z).card : ℝ) else 0)

/-- Definitional unfolding of `nominalMinGrad`. -/
theorem nominalMinGrad_def {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) :
    nominalMinGrad z =
      WithLp.toLp 2 (fun i : Fin n ↦
        if i ∈ activeMinSet z then (1 : ℝ) / ((activeMinSet z).card : ℝ) else 0) := rfl

@[simp, grind =]
theorem nominalMinGrad_apply {n : ℕ} [NeZero n]
    (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    nominalMinGrad z i =
      if i ∈ activeMinSet z then (1 : ℝ) / ((activeMinSet z).card : ℝ) else 0 := rfl

/-- The Euclidean norm of `nominalMinGrad z` equals `1 / √|A_min(z)|`. -/
theorem norm_nominalMinGrad {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) :
    ‖nominalMinGrad z‖ = 1 / √((activeMinSet z).card : ℝ) := by
  have hm_pos : (0 : ℝ) < (activeMinSet z).card := Nat.cast_pos.2 (card_activeMinSet_pos z)
  have hsq : ‖nominalMinGrad z‖ ^ 2 = (1 / √((activeMinSet z).card : ℝ)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ i : Fin n, (nominalMinGrad z i) ^ 2 =
        ∑ i ∈ activeMinSet z, ((1 : ℝ) / ((activeMinSet z).card : ℝ)) ^ 2 := by
      rw [sum_univ_eq_add_sum_sdiff (activeMinSet z)]
      have hinact : ∑ j ∈ Finset.univ \ activeMinSet z, (nominalMinGrad z j) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [nominalMinGrad_apply, ite_eq_right (Finset.mem_sdiff.1 hj).2, zero_pow two_ne_zero]
      rw [hinact, add_zero]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [nominalMinGrad_apply, ite_eq_left hi]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, div_pow, one_pow, div_pow, one_pow,
      Real.sq_sqrt hm_pos.le]
    field_simp [hm_pos.ne']
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- Strict positivity of `‖nominalMinGrad z‖`. -/
theorem norm_nominalMinGrad_pos {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) :
    0 < ‖nominalMinGrad z‖ := by
  rw [norm_nominalMinGrad]
  have hm_pos : (0 : ℝ) < (activeMinSet z).card := Nat.cast_pos.2 (card_activeMinSet_pos z)
  positivity

/-- Global concave supergradient inequality `coordMin w ≤ coordMin z + ⟪nominalMinGrad z, w - z⟫`
for `coordMin`. -/
theorem coordMin_le_add_inner_nominalMinGrad {n : ℕ} [NeZero n]
    (z w : EuclideanSpace ℝ (Fin n)) :
    coordMin w ≤ coordMin z + ⟪nominalMinGrad z, w - z⟫_ℝ := by
  have hm_pos : (0 : ℝ) < (activeMinSet z).card := Nat.cast_pos.2 (card_activeMinSet_pos z)
  have hinner : ⟪nominalMinGrad z, w - z⟫_ℝ =
      ∑ i ∈ activeMinSet z, ((1 : ℝ) / ((activeMinSet z).card : ℝ)) * (w i - z i) := by
    rw [PiLp.inner_apply, sum_univ_eq_add_sum_sdiff (activeMinSet z)]
    have hinact : ∑ j ∈ Finset.univ \ activeMinSet z,
        ⟪nominalMinGrad z j, (w - z) j⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [nominalMinGrad_apply, ite_eq_right (Finset.mem_sdiff.1 hj).2, inner_zero_left]
    rw [hinact, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, nominalMinGrad_apply,
      ite_eq_left hi, mul_comm]
  have hle : coordMin w - coordMin z ≤ ⟪nominalMinGrad z, w - z⟫_ℝ := by
    rw [hinner]
    calc
      coordMin w - coordMin z =
          ((activeMinSet z).card : ℝ) *
            (((1 : ℝ) / ((activeMinSet z).card : ℝ)) * (coordMin w - coordMin z)) := by
        field_simp [hm_pos.ne']
      _ = ∑ _i ∈ activeMinSet z,
            ((1 : ℝ) / ((activeMinSet z).card : ℝ)) * (coordMin w - coordMin z) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ activeMinSet z, ((1 : ℝ) / ((activeMinSet z).card : ℝ)) * (w i - z i) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mem_activeMinSet_iff.1 hi]
        exact sub_le_sub_right (coordMin_le w i) (coordMin z)
  linarith

private lemma convexOn_neg_coordMin {n : ℕ} [NeZero n] :
    ConvexOn ℝ Set.univ (-coordMin : EuclideanSpace ℝ (Fin n) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [Pi.neg_apply, smul_eq_mul]
  suffices h : a * coordMin x + b * coordMin y ≤ coordMin (a • x + b • y) by linarith
  rw [le_coordMin_iff]
  intro i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (coordMin_le x i) ha)
    (mul_le_mul_of_nonneg_left (coordMin_le y i) hb)

/-- `nominalMinGrad z` belongs to the Hilbert-space Clarke generalized gradient
`VariationalAnalysis.clarkeGradSubdiff coordMin z`. -/
theorem nominalMinGrad_mem_clarkeGradSubdiff {n : ℕ} [NeZero n]
    (z : EuclideanSpace ℝ (Fin n)) :
    nominalMinGrad z ∈ VariationalAnalysis.clarkeGradSubdiff coordMin z := by
  have hcont : ContinuousAt (-coordMin : EuclideanSpace ℝ (Fin n) → ℝ) z :=
    lipschitzWith_one_coordMin.continuous.neg.continuousAt
  rw [← Set.neg_mem_neg, ← VariationalAnalysis.clarkeGradSubdiff_neg,
    VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn convexOn_neg_coordMin
      hcont]
  intro w
  simp only [Pi.neg_apply, inner_neg_left]
  linarith [coordMin_le_add_inner_nominalMinGrad z w]

/-! ### Smoothness and Fréchet gradient on `EuclideanSpace ℝ (Fin n)` -/

/-- Smoothness (`C^∞`) of `powerSoftmin p` at any point of the positive orthant. -/
theorem contDiffAt_powerSoftmin {n : ℕ} [NeZero n] {p : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hz : IsPositiveOrthant z) :
    ContDiffAt ℝ ⊤ (powerSoftmin p) z := by
  have hcoord : ∀ i : Fin n,
      ContDiffAt ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin n) ↦ (w i) ^ (-p)) z := fun i ↦ by
    have hfun : (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) = coordCLM i :=
      funext fun w ↦ (coordCLM_apply i w).symm
    have hproj : ContDiffAt ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) z := by
      rw [hfun]
      exact (coordCLM i).contDiff.contDiffAt
    exact hproj.rpow_const_of_ne (hz i).ne'
  have hsum : ContDiffAt ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (w i) ^ (-p)) z :=
    ContDiffAt.sum fun i _ ↦ hcoord i
  exact hsum.rpow_const_of_ne (sum_rpow_neg_pos p hz).ne'

/-- Smoothness (`C^∞`) of `powerSoftmin p` on the positive orthant. -/
theorem contDiffOn_powerSoftmin {n : ℕ} [NeZero n] {p : ℝ} :
    ContDiffOn ℝ ⊤ (powerSoftmin p) {z : EuclideanSpace ℝ (Fin n) | IsPositiveOrthant z} :=
  fun _ hz ↦ (contDiffAt_powerSoftmin hz).contDiffWithinAt

/-- Fréchet differentiability of `powerSoftmin p` at any point of the positive orthant. -/
theorem differentiableAt_powerSoftmin {n : ℕ} [NeZero n] {p : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hz : IsPositiveOrthant z) :
    DifferentiableAt ℝ (powerSoftmin p) z :=
  (contDiffAt_powerSoftmin hz).differentiableAt (by simp)

/-- Exact Hilbert-space gradient of `powerSoftmin p` at `z` in the positive orthant, with
coordinates `(φ_p(z) / z_i)^{p + 1}`. -/
theorem hasGradientAt_powerSoftmin {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    {z : EuclideanSpace ℝ (Fin n)} (hz : IsPositiveOrthant z) :
    HasGradientAt (powerSoftmin p)
      (WithLp.toLp 2 fun i : Fin n ↦ (powerSoftmin p z / z i) ^ (p + 1)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ i : Fin n, HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ (w i) ^ (-p))
      (((-p) * (z i) ^ (-p - 1)) • coordCLM i) z := fun i ↦ by
    have hfun : (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) = coordCLM i :=
      funext fun w ↦ (coordCLM_apply i w).symm
    have hproj : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) (coordCLM i) z := by
      rw [hfun]
      exact (coordCLM i).hasFDerivAt
    exact hproj.rpow_const (Or.inl (hz i).ne')
  have hsum : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (w i) ^ (-p))
      (∑ i : Fin n, ((-p) * (z i) ^ (-p - 1)) • coordCLM i) z := by
    simpa only [Finset.sum_fn] using
      (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i)
  have hS_pos : 0 < ∑ i : Fin n, (z i) ^ (-p) := sum_rpow_neg_pos p hz
  have hfderiv : HasFDerivAt (powerSoftmin p)
      (((-1 / p) * (∑ i : Fin n, (z i) ^ (-p)) ^ (-1 / p - 1)) •
        ∑ i : Fin n, ((-p) * (z i) ^ (-p - 1)) • coordCLM i) z :=
    hsum.rpow_const (Or.inl hS_pos.ne')
  convert hfderiv using 1
  ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  simp only [smul_apply, sum_apply, coordCLM_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hphi : (∑ j : Fin n, (z j) ^ (-p)) ^ (-1 / p - 1) = (powerSoftmin p z) ^ (p + 1) := by
    rw [powerSoftmin_def, ← Real.rpow_mul hS_pos.le]
    congr 1
    field_simp [hp.ne']
    ring
  have hzi : (z i) ^ (-p - 1) = ((z i) ^ (p + 1))⁻¹ := by
    rw [show -p - 1 = -(p + 1) by ring, Real.rpow_neg (hz i).le]
  have hdiv : (powerSoftmin p z / z i) ^ (p + 1) =
      (powerSoftmin p z) ^ (p + 1) * ((z i) ^ (p + 1))⁻¹ := by
    rw [Real.div_rpow (powerSoftmin_pos hz).le (hz i).le, div_eq_mul_inv]
  rw [hphi, hzi, hdiv]
  have hcancel : (-1 / p) * (-p) = 1 := by field_simp [hp.ne']
  calc
    v i * ((powerSoftmin p z) ^ (p + 1) * ((z i) ^ (p + 1))⁻¹)
      = ((-1 / p) * (-p)) * (powerSoftmin p z) ^ (p + 1) * ((z i) ^ (p + 1))⁻¹ * v i := by
          rw [hcancel]; ring
    _ = -1 / p * (powerSoftmin p z) ^ (p + 1) * (-p * ((z i) ^ (p + 1))⁻¹ * v i) := by ring

/-- Coordinate formula `(∇ (powerSoftmin p) z)_i = (φ_p(z) / z_i)^{p + 1}` on the positive
orthant. -/
theorem gradient_powerSoftmin_apply {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    {z : EuclideanSpace ℝ (Fin n)} (hz : IsPositiveOrthant z) (i : Fin n) :
    (∇ (powerSoftmin p) z) i = (powerSoftmin p z / z i) ^ (p + 1) := by
  rw [(hasGradientAt_powerSoftmin hp hz).gradient]

/-- Strict positivity of the Euclidean gradient norm `‖∇ (powerSoftmin p) z‖` on the positive
orthant. -/
theorem norm_gradient_powerSoftmin_pos {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    {z : EuclideanSpace ℝ (Fin n)} (hz : IsPositiveOrthant z) :
    0 < ‖∇ (powerSoftmin p) z‖ := by
  rw [norm_pos_iff]
  intro hzero
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  have hval : (∇ (powerSoftmin p) z) i₀ = 0 := by rw [hzero]; rfl
  rw [gradient_powerSoftmin_apply hp hz i₀] at hval
  exact (Real.rpow_pos_of_pos (div_pos (powerSoftmin_pos hz) (hz i₀)) (p + 1)).ne' hval

end Papers.arxiv_2609_40201
