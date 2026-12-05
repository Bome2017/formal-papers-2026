module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongmeng Xi, "A very short unified proof of
   Dar's conjecture and Log-Brunn--Minkowski in the plane", arXiv:2609.08495,
   https://arxiv.org/abs/2609.08495. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_08495/README.md.
-/

public import Papers.arxiv_2609_08495.Defs
public import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchelBase

import Mathlib.Data.Fintype.BigOperators

/-!
# Generalized Radii, 3D Conjecture, and 2D Motivation for `arXiv:2609.08495`

This module formalizes Section 3 of `arXiv:2609.08495` under standard Lean axioms:

- `generalizedRadii2` ($\mathcal{B}_2(K, L)$) and the inclusion
  `Icc_relativeRadii_subset_generalizedRadii2` ($[r, R] \subseteq \mathcal{B}_2(K, L)$).
- Three-dimensional mixed volumes `mixedVol3KLL`, `mixedVol3KKL`, the family
  `generalizedRadii3` ($\mathcal{B}_3(K, L)$), the Minkowski-sum volume expansion
  `volumeReal_add_fin_three`, the Bonnesen-type lower bound
  `volumeReal_add_ge_of_mem_generalizedRadii3`, the three-dimensional Aleksandrov--Fenchel
  inequalities `af_ineq_fin_three_kkl`, `af_ineq_fin_three_kll`, and nonemptiness
  `generalizedRadii3_nonempty`.
- The transformed-radius map `lambdaFromRadius`, midpoint body `midpointBody`, the
  three-dimensional conjecture `XiGeneralizedRadiiConjecture`, its implication for the
  equal-volume three-dimensional midpoint log-Brunn--Minkowski inequality
  `log_brunn_minkowski_half_fin_three_of_conjecture`, and the unit-ball equality witness
  `xiGeneralizedRadiiConjecture_unitBall_witness`.
- The planar motivation `motivation_fin_two_m1_ge` and `motivation_fin_two_mixedArea_chain`.
-/

public section

noncomputable section

open ConvexBody MeasureTheory Set
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_08495

/-! ### Private Euclidean volume and tuple helpers -/

private lemma volumeReal_pos_of_nonempty_interior {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    0 < volume.real (K : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [← ConvexBody.mixedVolume_const hn K]
  exact ConvexBody.mixedVolume_pos_of_nonempty_interior fun _ ↦ hK

private lemma volumeReal_smul_convexBody {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    volume.real ((c • K : ConvexBody _) : Set (EuclideanSpace ℝ (Fin n))) =
      c ^ n * volume.real (K : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [← ConvexBody.mixedVolume_const hn (c • K), ← ConvexBody.mixedVolume_const hn K,
    ConvexBody.mixedVolume_smul (fun _ : Fin n ↦ K) (c := fun _ ↦ c) (fun _ ↦ hc)]
  simp

private lemma afTuple_fin_two_eq_vec (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    ConvexBody.afTuple K L Fin.elim0 = ![K, L] := by
  funext i
  fin_cases i
  · exact ConvexBody.afTuple_zero (le_refl 2) K L Fin.elim0
  · exact ConvexBody.afTuple_one (le_refl 2) K L Fin.elim0

private lemma nonempty_interior_midpointBody {n : ℕ}
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    (interior (((1 / 2 : ℝ) • (K + L) : ConvexBody _) :
      Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
  obtain ⟨x, hx⟩ := hK
  obtain ⟨y, hy⟩ := hL
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨(1 / 2 : ℝ) • (x + y), mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ?_)⟩
  refine ⟨ε / 2, half_pos hε, fun z hz ↦ ?_⟩
  rw [ConvexBody.coe_smul, ConvexBody.coe_add]
  have hyL : y ∈ (L : Set _) := interior_subset hy
  have hz' : (2 : ℝ) • z - y ∈ (K : Set _) := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have hEq : (2 : ℝ) • z - y - x = (2 : ℝ) • (z - (1 / 2 : ℝ) • (x + y)) := by
      rw [smul_sub, smul_smul]; norm_num; abel
    rw [hEq, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  refine ⟨(2 : ℝ) • z - y + y, ⟨(2 : ℝ) • z - y, hz', y, hyL, rfl⟩, ?_⟩
  dsimp only
  rw [sub_add_cancel, smul_smul]; norm_num

private lemma lpMeanBody_zero_self {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K) :
    lpMeanBody 0 le_rfl K K h0K h0K = K := by
  apply ConvexBody.ext
  rw [coe_lpMeanBody, lpMeanSet_def, ← Convex.wulffShape_innerSupportFun_eq K]
  congr 1
  ext v
  exact lpMeanVal_self le_rfl (by simpa using K.inner_le_innerSupportFun v.1 h0K)

/-! ### Generalized radii in $\mathbb{R}^2$ -/

/-- The family $\mathcal{B}_2(K, L)$ of positive generalized radii for planar convex bodies
$K, L \subset \mathbb{R}^2$: positive reals $t$ satisfying
$|K| / t + t |L| \le 2 V(K, L)$. -/
def generalizedRadii2 (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set ℝ :=
  {t : ℝ | 0 < t ∧
    volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) / t +
      t * volume.real (L : Set (EuclideanSpace ℝ (Fin 2))) ≤
      2 * ConvexBody.mixedVolume (ConvexBody.afTuple K L Fin.elim0)}

/-- Definitional unfolding of `generalizedRadii2`. -/
theorem generalizedRadii2_def (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    generalizedRadii2 K L =
      {t : ℝ | 0 < t ∧
        volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) / t +
          t * volume.real (L : Set (EuclideanSpace ℝ (Fin 2))) ≤
          2 * ConvexBody.mixedVolume (ConvexBody.afTuple K L Fin.elim0)} := by
  unfold generalizedRadii2; rfl

@[simp]
theorem mem_generalizedRadii2_iff {K L : ConvexBody (EuclideanSpace ℝ (Fin 2))} {t : ℝ} :
    t ∈ generalizedRadii2 K L ↔
      0 < t ∧
        volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) / t +
          t * volume.real (L : Set (EuclideanSpace ℝ (Fin 2))) ≤
          2 * ConvexBody.mixedVolume (ConvexBody.afTuple K L Fin.elim0) := by
  rw [generalizedRadii2_def]; rfl

/-- For planar convex bodies $K, L \subset \mathbb{R}^2$ with nonempty interiors, the relative
radii interval $[r(K, L), R(K, L)]$ is contained in $\mathcal{B}_2(K, L)$. -/
theorem Icc_relativeRadii_subset_generalizedRadii2
    (K L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    Set.Icc (ConvexBody.relativeInradius K L) (ConvexBody.relativeOutradius K L) ⊆
      generalizedRadii2 K L := by
  intro t ⟨htr, htR⟩
  rw [mem_generalizedRadii2_iff, afTuple_fin_two_eq_vec]
  exact ⟨lt_of_lt_of_le (ConvexBody.relativeInradius_pos hK hL) htr,
    ConvexBody.relative_bonnesen_fin_two K L hK hL htr htR⟩

/-! ### Generalized radii in $\mathbb{R}^3$ -/

/-- The three-dimensional mixed volume $V(K, L, L)$. -/
def mixedVol3KLL (K L : ConvexBody (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  ConvexBody.mixedVolume (ConvexBody.afTuple K L (fun _ : Fin 1 ↦ L))

/-- Definitional unfolding of `mixedVol3KLL`. -/
theorem mixedVol3KLL_def (K L : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVol3KLL K L = ConvexBody.mixedVolume (ConvexBody.afTuple K L (fun _ : Fin 1 ↦ L)) := by
  unfold mixedVol3KLL; rfl

/-- The three-dimensional mixed volume $V(K, K, L)$. -/
def mixedVol3KKL (K L : ConvexBody (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  ConvexBody.mixedVolume (ConvexBody.afTuple K K (fun _ : Fin 1 ↦ L))

/-- Definitional unfolding of `mixedVol3KKL`. -/
theorem mixedVol3KKL_def (K L : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVol3KKL K L = ConvexBody.mixedVolume (ConvexBody.afTuple K K (fun _ : Fin 1 ↦ L)) := by
  unfold mixedVol3KKL; rfl

theorem mixedVol3KLL_eq_vec (K L : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVol3KLL K L = ConvexBody.mixedVolume ![K, L, L] := by
  rw [mixedVol3KLL_def]
  congr 1; funext i; fin_cases i
  · exact ConvexBody.afTuple_zero (by omega) K L (fun _ : Fin 1 ↦ L)
  · exact ConvexBody.afTuple_one (by omega) K L (fun _ : Fin 1 ↦ L)
  · exact ConvexBody.afTuple_add_two K L (fun _ : Fin 1 ↦ L) ⟨0, by omega⟩

theorem mixedVol3KKL_eq_vec (K L : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVol3KKL K L = ConvexBody.mixedVolume ![K, K, L] := by
  rw [mixedVol3KKL_def]
  congr 1; funext i; fin_cases i
  · exact ConvexBody.afTuple_zero (by omega) K K (fun _ : Fin 1 ↦ L)
  · exact ConvexBody.afTuple_one (by omega) K K (fun _ : Fin 1 ↦ L)
  · exact ConvexBody.afTuple_add_two K K (fun _ : Fin 1 ↦ L) ⟨0, by omega⟩

theorem mixedVol3KLL_eq_mixedVol3KKL_swap (K L : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVol3KLL K L = mixedVol3KKL L K := by
  rw [mixedVol3KLL_eq_vec, mixedVol3KKL_eq_vec,
    ← ConvexBody.mixedVolume_comp_perm (n := 3) ![L, L, K] (Equiv.swap (0 : Fin 3) 2)]
  congr 1; funext i; fin_cases i <;> rfl

theorem mixedVol3KLL_self (K : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVol3KLL K K = volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [mixedVol3KLL_eq_vec, ← ConvexBody.mixedVolume_const (n := 3) (by omega) K]
  congr 1; funext i; fin_cases i <;> rfl

theorem mixedVol3KKL_self (K : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVol3KKL K K = volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [mixedVol3KKL_eq_vec, ← ConvexBody.mixedVolume_const (n := 3) (by omega) K]
  congr 1; funext i; fin_cases i <;> rfl

theorem mixedVol3KLL_nonneg (K L : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    0 ≤ mixedVol3KLL K L := by
  rw [mixedVol3KLL_def]; exact ConvexBody.mixedVolume_nonneg _

theorem mixedVol3KKL_nonneg (K L : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    0 ≤ mixedVol3KKL K L := by
  rw [mixedVol3KKL_def]; exact ConvexBody.mixedVolume_nonneg _

theorem mixedVol3KLL_pos {K L : ConvexBody (EuclideanSpace ℝ (Fin 3))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) :
    0 < mixedVol3KLL K L := by
  rw [mixedVol3KLL_eq_vec]
  exact ConvexBody.mixedVolume_pos_of_nonempty_interior fun i ↦ by
    fin_cases i
    · exact hK
    · exact hL
    · exact hL

theorem mixedVol3KKL_pos {K L : ConvexBody (EuclideanSpace ℝ (Fin 3))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) :
    0 < mixedVol3KKL K L := by
  rw [mixedVol3KKL_eq_vec]
  exact ConvexBody.mixedVolume_pos_of_nonempty_interior fun i ↦ by
    fin_cases i
    · exact hK
    · exact hK
    · exact hL

/-- The family $\mathcal{B}_3(K, L)$ of pairs of generalized radii $(t_1, t_2) \in (0, \infty)^2$
for convex bodies $K, L \subset \mathbb{R}^3$. -/
def generalizedRadii3 (K L : ConvexBody (EuclideanSpace ℝ (Fin 3))) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧
    volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) / (p.1 * p.2) +
      (p.1 + p.2) * volume.real (L : Set (EuclideanSpace ℝ (Fin 3))) ≤
      3 * mixedVol3KLL K L ∧
    (1 / p.1 + 1 / p.2) * volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) +
      (p.1 * p.2) * volume.real (L : Set (EuclideanSpace ℝ (Fin 3))) ≤
      3 * mixedVol3KKL K L}

/-- Definitional unfolding of `generalizedRadii3`. -/
theorem generalizedRadii3_def (K L : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    generalizedRadii3 K L =
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧
        volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) / (p.1 * p.2) +
          (p.1 + p.2) * volume.real (L : Set (EuclideanSpace ℝ (Fin 3))) ≤
          3 * mixedVol3KLL K L ∧
        (1 / p.1 + 1 / p.2) * volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) +
          (p.1 * p.2) * volume.real (L : Set (EuclideanSpace ℝ (Fin 3))) ≤
          3 * mixedVol3KKL K L} := by
  unfold generalizedRadii3; rfl

@[simp]
theorem mem_generalizedRadii3_iff {K L : ConvexBody (EuclideanSpace ℝ (Fin 3))} {p : ℝ × ℝ} :
    p ∈ generalizedRadii3 K L ↔
      0 < p.1 ∧ 0 < p.2 ∧
        volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) / (p.1 * p.2) +
          (p.1 + p.2) * volume.real (L : Set (EuclideanSpace ℝ (Fin 3))) ≤
          3 * mixedVol3KLL K L ∧
        (1 / p.1 + 1 / p.2) * volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) +
          (p.1 * p.2) * volume.real (L : Set (EuclideanSpace ℝ (Fin 3))) ≤
          3 * mixedVol3KKL K L := by
  rw [generalizedRadii3_def]; rfl

/-- Minkowski-sum volume expansion in $\mathbb{R}^3$:
$|K + L| = |K| + 3 V(K, K, L) + 3 V(K, L, L) + |L|$. -/
theorem volumeReal_add_fin_three (K L : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    volume.real ((K + L : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 3))) =
      volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) + 3 * mixedVol3KKL K L +
        3 * mixedVol3KLL K L + volume.real (L : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hpoly := ConvexBody.volume_sum_smul_eq_sum_mixedVolume (n := 3) (m := 2) (by omega)
    ![K, L] ![1, 1] (fun r ↦ by fin_cases r <;> norm_num)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul] at hpoly
  have hprod : ∀ j : Fin 3 → Fin 2, ∏ i : Fin 3, (![1, 1] : Fin 2 → ℝ) (j i) = 1 := fun j ↦
    Finset.prod_eq_one fun i _ ↦ by cases h : j i using Fin.cases <;> simp
  have hsimp : ∑ j : Fin 3 → Fin 2,
      ConvexBody.mixedVolume (![K, L] ∘ j) * ∏ i : Fin 3, (![1, 1] : Fin 2 → ℝ) (j i) =
      ∑ j : Fin 3 → Fin 2, ConvexBody.mixedVolume (![K, L] ∘ j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hprod j, mul_one]
  rw [hsimp] at hpoly
  let e : (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 :=
    { toFun := fun j ↦ (j 0, j 1, j 2)
      invFun := fun t ↦ ![t.1, t.2.1, t.2.2]
      left_inv := fun j ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hexpand : ∑ j : Fin 3 → Fin 2, ConvexBody.mixedVolume (![K, L] ∘ j) =
      ConvexBody.mixedVolume ![K, K, K] + ConvexBody.mixedVolume ![K, K, L] +
      ConvexBody.mixedVolume ![K, L, K] + ConvexBody.mixedVolume ![K, L, L] +
      ConvexBody.mixedVolume ![L, K, K] + ConvexBody.mixedVolume ![L, K, L] +
      ConvexBody.mixedVolume ![L, L, K] + ConvexBody.mixedVolume ![L, L, L] := by
    rw [Fintype.sum_equiv e _
      (fun t : Fin 2 × Fin 2 × Fin 2 ↦ ConvexBody.mixedVolume (![K, L] ∘ ![t.1, t.2.1, t.2.2]))
      (fun j ↦ by congr 1; funext i; fin_cases i <;> rfl)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    have hcomp : ∀ a b c : Fin 2,
        ![K, L] ∘ ![a, b, c] = ![![K, L] a, ![K, L] b, ![K, L] c] := fun a b c ↦ by
      funext i; fin_cases i <;> rfl
    simp only [hcomp, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hKKK : ConvexBody.mixedVolume ![K, K, K] =
      volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [← ConvexBody.mixedVolume_const (n := 3) (by omega) K]
    congr 1; funext i; fin_cases i <;> rfl
  have hLLL : ConvexBody.mixedVolume ![L, L, L] =
      volume.real (L : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [← ConvexBody.mixedVolume_const (n := 3) (by omega) L]
    congr 1; funext i; fin_cases i <;> rfl
  have hKLK : ConvexBody.mixedVolume ![K, L, K] = mixedVol3KKL K L := by
    rw [mixedVol3KKL_eq_vec,
      ← ConvexBody.mixedVolume_comp_perm (n := 3) ![K, K, L] (Equiv.swap (1 : Fin 3) 2)]
    congr 1; funext i; fin_cases i <;> rfl
  have hLKK : ConvexBody.mixedVolume ![L, K, K] = mixedVol3KKL K L := by
    rw [mixedVol3KKL_eq_vec,
      ← ConvexBody.mixedVolume_comp_perm (n := 3) ![K, K, L] (Equiv.swap (0 : Fin 3) 2)]
    congr 1; funext i; fin_cases i <;> rfl
  have hLKL : ConvexBody.mixedVolume ![L, K, L] = mixedVol3KLL K L := by
    rw [mixedVol3KLL_eq_vec,
      ← ConvexBody.mixedVolume_comp_perm (n := 3) ![K, L, L] (Equiv.swap (0 : Fin 3) 1)]
    congr 1; funext i; fin_cases i <;> rfl
  have hLLK : ConvexBody.mixedVolume ![L, L, K] = mixedVol3KLL K L := by
    rw [mixedVol3KLL_eq_vec,
      ← ConvexBody.mixedVolume_comp_perm (n := 3) ![K, L, L] (Equiv.swap (0 : Fin 3) 2)]
    congr 1; funext i; fin_cases i <;> rfl
  rw [hpoly, hexpand, hKKK, hLLL, ← mixedVol3KKL_eq_vec, ← mixedVol3KLL_eq_vec,
    hKLK, hLKK, hLKL, hLLK]
  ring

/-- Three-dimensional Bonnesen-type Minkowski-sum lower bound for generalized radii:
for $(t_1, t_2) \in \mathcal{B}_3(K, L)$,
$$(1 + t_1)(1 + t_2)\left(\frac{|K|}{t_1 t_2} + |L|\right) \le |K + L|.$$ -/
theorem volumeReal_add_ge_of_mem_generalizedRadii3
    (K L : ConvexBody (EuclideanSpace ℝ (Fin 3))) {t₁ t₂ : ℝ}
    (hmem : (t₁, t₂) ∈ generalizedRadii3 K L) :
    (1 + t₁) * (1 + t₂) * (volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) / (t₁ * t₂) +
        volume.real (L : Set (EuclideanSpace ℝ (Fin 3)))) ≤
      volume.real ((K + L : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨ht₁, ht₂, hKLL, hKKL⟩ := mem_generalizedRadii3_iff.mp hmem
  rw [volumeReal_add_fin_three]
  have halg : (1 + t₁) * (1 + t₂) *
      (volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) / (t₁ * t₂) +
        volume.real (L : Set (EuclideanSpace ℝ (Fin 3)))) =
      volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) +
        ((1 / t₁ + 1 / t₂) * volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) +
          (t₁ * t₂) * volume.real (L : Set (EuclideanSpace ℝ (Fin 3)))) +
        (volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) / (t₁ * t₂) +
          (t₁ + t₂) * volume.real (L : Set (EuclideanSpace ℝ (Fin 3)))) +
        volume.real (L : Set (EuclideanSpace ℝ (Fin 3))) := by
    field_simp [ht₁.ne', ht₂.ne']
    ring
  linarith

/-- Three-dimensional Aleksandrov--Fenchel inequality $|K| V(K, L, L) \le V(K, K, L)^2$. -/
theorem af_ineq_fin_three_kkl (K L : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) * mixedVol3KLL K L ≤
      (mixedVol3KKL K L) ^ 2 := by
  have haf := ConvexBody.mixedVolume_afTuple_sq_ge_mul (n := 3) (by omega) K L (fun _ : Fin 1 ↦ K)
  have h1 : ConvexBody.mixedVolume (ConvexBody.afTuple K K (fun _ : Fin 1 ↦ K)) =
      volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [← ConvexBody.mixedVolume_const (n := 3) (by omega) K]
    congr 1; funext i; fin_cases i
    · exact ConvexBody.afTuple_zero (by omega) K K (fun _ : Fin 1 ↦ K)
    · exact ConvexBody.afTuple_one (by omega) K K (fun _ : Fin 1 ↦ K)
    · exact ConvexBody.afTuple_add_two K K (fun _ : Fin 1 ↦ K) ⟨0, by omega⟩
  have h2 : ConvexBody.mixedVolume (ConvexBody.afTuple L L (fun _ : Fin 1 ↦ K)) =
      mixedVol3KLL K L := by
    rw [mixedVol3KLL_eq_vec,
      ← ConvexBody.mixedVolume_comp_perm (n := 3) ![K, L, L] (Equiv.swap (0 : Fin 3) 2)]
    congr 1; funext i; fin_cases i
    · exact ConvexBody.afTuple_zero (by omega) L L (fun _ : Fin 1 ↦ K)
    · exact ConvexBody.afTuple_one (by omega) L L (fun _ : Fin 1 ↦ K)
    · exact ConvexBody.afTuple_add_two L L (fun _ : Fin 1 ↦ K) ⟨0, by omega⟩
  have h3 : ConvexBody.mixedVolume (ConvexBody.afTuple K L (fun _ : Fin 1 ↦ K)) =
      mixedVol3KKL K L := by
    rw [mixedVol3KKL_eq_vec,
      ← ConvexBody.mixedVolume_comp_perm (n := 3) ![K, K, L] (Equiv.swap (1 : Fin 3) 2)]
    congr 1; funext i; fin_cases i
    · exact ConvexBody.afTuple_zero (by omega) K L (fun _ : Fin 1 ↦ K)
    · exact ConvexBody.afTuple_one (by omega) K L (fun _ : Fin 1 ↦ K)
    · exact ConvexBody.afTuple_add_two K L (fun _ : Fin 1 ↦ K) ⟨0, by omega⟩
  rw [h1, h2, h3] at haf
  exact haf

/-- Three-dimensional Aleksandrov--Fenchel inequality $V(K, K, L) |L| \le V(K, L, L)^2$. -/
theorem af_ineq_fin_three_kll (K L : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVol3KKL K L * volume.real (L : Set (EuclideanSpace ℝ (Fin 3))) ≤
      (mixedVol3KLL K L) ^ 2 := by
  have haf := ConvexBody.mixedVolume_afTuple_sq_ge_mul (n := 3) (by omega) K L (fun _ : Fin 1 ↦ L)
  rwa [← mixedVol3KKL_def, ← mixedVol3KLL_def, ← mixedVol3KLL_def, mixedVol3KLL_self] at haf

/-- Ratio consequence of the three-dimensional Aleksandrov--Fenchel inequalities:
$(|K| / V(K, K, L)) \cdot |L| \le V(K, L, L)$ for bodies with nonempty interiors. -/
theorem af_ineq_fin_three_div_left (K L : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) :
    volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) / mixedVol3KKL K L *
        volume.real (L : Set (EuclideanSpace ℝ (Fin 3))) ≤ mixedVol3KLL K L := by
  have hKKL_pos : 0 < mixedVol3KKL K L := mixedVol3KKL_pos hK hL
  have hKLL_pos : 0 < mixedVol3KLL K L := mixedVol3KLL_pos hK hL
  have h1 : volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) / mixedVol3KKL K L ≤
      mixedVol3KKL K L / mixedVol3KLL K L := by
    rw [div_le_div_iff₀ hKKL_pos hKLL_pos]
    simpa [sq] using af_ineq_fin_three_kkl K L
  have h2 : mixedVol3KKL K L / mixedVol3KLL K L *
      volume.real (L : Set (EuclideanSpace ℝ (Fin 3))) ≤ mixedVol3KLL K L := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hKLL_pos]
    simpa [sq] using af_ineq_fin_three_kll K L
  exact (mul_le_mul_of_nonneg_right h1 ENNReal.toReal_nonneg).trans h2

/-- Second ratio consequence of the three-dimensional Aleksandrov--Fenchel inequalities:
$(V(K, K, L) / V(K, L, L)) \cdot |L| \le V(K, L, L)$ for bodies with nonempty interiors. -/
theorem af_ineq_fin_three_div_right (K L : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) :
    mixedVol3KKL K L / mixedVol3KLL K L * volume.real (L : Set (EuclideanSpace ℝ (Fin 3))) ≤
      mixedVol3KLL K L := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (mixedVol3KLL_pos hK hL)]
  simpa [sq] using af_ineq_fin_three_kll K L

/-- The Aleksandrov--Fenchel ratio pair $(|K| / V(K, K, L),\, V(K, K, L) / V(K, L, L))$ belongs
to $\mathcal{B}_3(K, L)$ for convex bodies $K, L \subset \mathbb{R}^3$ with nonempty interiors. -/
theorem mem_generalizedRadii3_of_af (K L : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) :
    (volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) / mixedVol3KKL K L,
      mixedVol3KKL K L / mixedVol3KLL K L) ∈ generalizedRadii3 K L := by
  have hK_pos : 0 < volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) :=
    volumeReal_pos_of_nonempty_interior (by omega) hK
  have hL_pos : 0 < volume.real (L : Set (EuclideanSpace ℝ (Fin 3))) :=
    volumeReal_pos_of_nonempty_interior (by omega) hL
  have hKKL_pos : 0 < mixedVol3KKL K L := mixedVol3KKL_pos hK hL
  have hKLL_pos : 0 < mixedVol3KLL K L := mixedVol3KLL_pos hK hL
  rw [mem_generalizedRadii3_iff]
  refine ⟨div_pos hK_pos hKKL_pos, div_pos hKKL_pos hKLL_pos, ?_, ?_⟩
  · have hprod : volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) /
        (volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) / mixedVol3KKL K L *
          (mixedVol3KKL K L / mixedVol3KLL K L)) = mixedVol3KLL K L := by
      field_simp [hK_pos.ne', hKKL_pos.ne', hKLL_pos.ne']
    rw [hprod, add_mul]
    linarith [af_ineq_fin_three_div_left K L hK hL, af_ineq_fin_three_div_right K L hK hL]
  · have hterm1 : (1 / (volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) / mixedVol3KKL K L) +
          1 / (mixedVol3KKL K L / mixedVol3KLL K L)) *
          volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) =
        mixedVol3KKL K L +
          volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) * mixedVol3KLL K L /
            mixedVol3KKL K L := by
      field_simp [hK_pos.ne', hKKL_pos.ne', hKLL_pos.ne']
    have hterm2 : volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) / mixedVol3KKL K L *
          (mixedVol3KKL K L / mixedVol3KLL K L) *
          volume.real (L : Set (EuclideanSpace ℝ (Fin 3))) =
        volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) *
          volume.real (L : Set (EuclideanSpace ℝ (Fin 3))) / mixedVol3KLL K L := by
      field_simp [hKKL_pos.ne', hKLL_pos.ne']
    have hbound1 : volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) * mixedVol3KLL K L /
          mixedVol3KKL K L ≤ mixedVol3KKL K L := by
      rw [div_le_iff₀ hKKL_pos]; simpa [sq] using af_ineq_fin_three_kkl K L
    have hbound2 : volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) *
          volume.real (L : Set (EuclideanSpace ℝ (Fin 3))) / mixedVol3KLL K L ≤
        mixedVol3KKL K L := by
      rw [div_le_iff₀ hKLL_pos]
      have hmul : (volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) * mixedVol3KLL K L) *
            (mixedVol3KKL K L * volume.real (L : Set (EuclideanSpace ℝ (Fin 3)))) ≤
          (mixedVol3KKL K L) ^ 2 * (mixedVol3KLL K L) ^ 2 :=
        mul_le_mul (af_ineq_fin_three_kkl K L) (af_ineq_fin_three_kll K L)
          (mul_nonneg hKKL_pos.le hL_pos.le) (sq_nonneg _)
      have hpos : 0 < mixedVol3KKL K L * mixedVol3KLL K L := mul_pos hKKL_pos hKLL_pos
      nlinarith
    rw [hterm1, hterm2]
    linarith

/-- The family $\mathcal{B}_3(K, L)$ is nonempty for any convex bodies $K, L \subset \mathbb{R}^3$
with nonempty interiors. -/
theorem generalizedRadii3_nonempty (K L : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) :
    (generalizedRadii3 K L).Nonempty :=
  ⟨_, mem_generalizedRadii3_of_af K L hK hL⟩

/-! ### Transformed radii, midpoint body, and the three-dimensional conjecture -/

/-- The transformed radius $\lambda(t) = \frac{1}{2}(\sqrt{t} + 1/\sqrt{t})$. -/
def lambdaFromRadius (t : ℝ) : ℝ :=
  (Real.sqrt t + 1 / Real.sqrt t) / 2

/-- Definitional unfolding of `lambdaFromRadius`. -/
theorem lambdaFromRadius_def (t : ℝ) :
    lambdaFromRadius t = (Real.sqrt t + 1 / Real.sqrt t) / 2 := by
  unfold lambdaFromRadius; rfl

@[simp]
theorem lambdaFromRadius_one : lambdaFromRadius 1 = 1 := by
  rw [lambdaFromRadius_def]; norm_num

theorem lambdaFromRadius_pos {t : ℝ} (ht : 0 < t) : 0 < lambdaFromRadius t := by
  rw [lambdaFromRadius_def]
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  positivity

theorem one_le_lambdaFromRadius {t : ℝ} (ht : 0 < t) : 1 ≤ lambdaFromRadius t := by
  rw [lambdaFromRadius_def, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hmul := div_nonneg (sq_nonneg (Real.sqrt t - 1)) hsq.le
  have halg : (Real.sqrt t - 1) ^ 2 / Real.sqrt t = Real.sqrt t + 1 / Real.sqrt t - 2 := by
    field_simp [hsq.ne']; ring
  linarith

theorem lambdaFromRadius_inv {t : ℝ} (ht : 0 < t) :
    lambdaFromRadius t⁻¹ = lambdaFromRadius t := by
  rw [lambdaFromRadius_def, lambdaFromRadius_def, Real.sqrt_inv]
  have hsq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  field_simp [hsq]; ring

theorem lambdaFromRadius_mono_of_one_le {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    lambdaFromRadius s ≤ lambdaFromRadius t := by
  rw [lambdaFromRadius_def, lambdaFromRadius_def]
  have hs_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hs)
  have ht_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (hs.trans hst))
  have h1s : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs
  have hst' : Real.sqrt s ≤ Real.sqrt t := Real.sqrt_le_sqrt hst
  have hprod : 1 ≤ Real.sqrt s * Real.sqrt t :=
    one_le_mul_of_one_le_of_one_le h1s (h1s.trans hst')
  have hdiff : (Real.sqrt t + 1 / Real.sqrt t) - (Real.sqrt s + 1 / Real.sqrt s) =
      (Real.sqrt t - Real.sqrt s) * (Real.sqrt s * Real.sqrt t - 1) /
        (Real.sqrt s * Real.sqrt t) := by
    field_simp [hs_pos.ne', ht_pos.ne']; ring
  have hnn : 0 ≤ (Real.sqrt t + 1 / Real.sqrt t) - (Real.sqrt s + 1 / Real.sqrt s) := by
    rw [hdiff]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hst') (sub_nonneg.mpr hprod)) (by positivity)
  linarith

/-- The Minkowski midpoint body $M_1 = \frac{1}{2}(K + L)$. -/
def midpointBody {n : ℕ} (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  (1 / 2 : ℝ) • (K + L)

/-- Definitional unfolding of `midpointBody`. -/
theorem midpointBody_def {n : ℕ} (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    midpointBody K L = (1 / 2 : ℝ) • (K + L) := by
  unfold midpointBody; rfl

theorem midpointBody_self {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    midpointBody K K = K := by
  apply ConvexBody.ext
  rw [midpointBody_def, ConvexBody.coe_smul, ConvexBody.coe_add]
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    dsimp only
    rw [smul_add]
    exact K.convex ha hb (by norm_num) (by norm_num) (by norm_num)
  · intro hx
    refine ⟨x + x, ⟨x, hx, x, hx, rfl⟩, ?_⟩
    dsimp only
    rw [smul_add, ← add_smul]; norm_num

/-- Three-dimensional generalized-radii conjecture: for origin-symmetric convex bodies
$K, L \subset \mathbb{R}^3$ with nonempty interiors and $|K| = |L|$, there exists a pair
$(t_1, t_2) \in \mathcal{B}_3(K, L)$ whose transformed radii $\lambda_i = \lambda(t_i)$ sandwich
$3 V(M_0, M_0, M_1)$ between $(\lambda_1 + \lambda_2)|M_0| + |M_1| / (\lambda_1 \lambda_2)$ and
$(\lambda_1 + \lambda_2)|M_0| + |M_0||M_1| / (\lambda_1 \lambda_2 \sqrt{|K||L|})$. -/
def XiGeneralizedRadiiConjecture : Prop :=
  ∀ (K L : ConvexBody (EuclideanSpace ℝ (Fin 3))),
    (interior (K : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty →
    (interior (L : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty →
    ∀ (hKsym : K.IsOriginSymmetric) (hLsym : L.IsOriginSymmetric),
    volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) =
      volume.real (L : Set (EuclideanSpace ℝ (Fin 3))) →
    let M₀ := lpMeanBody 0 le_rfl K L hKsym.zero_mem hLsym.zero_mem
    let M₁ := midpointBody K L
    ∃ p ∈ generalizedRadii3 K L,
      let lam₁ := lambdaFromRadius p.1
      let lam₂ := lambdaFromRadius p.2
      (lam₁ + lam₂) * volume.real (M₀ : Set (EuclideanSpace ℝ (Fin 3))) +
        volume.real (M₁ : Set (EuclideanSpace ℝ (Fin 3))) / (lam₁ * lam₂) ≤
        3 * mixedVol3KKL M₀ M₁ ∧
      3 * mixedVol3KKL M₀ M₁ ≤
        (lam₁ + lam₂) * volume.real (M₀ : Set (EuclideanSpace ℝ (Fin 3))) +
          volume.real (M₀ : Set (EuclideanSpace ℝ (Fin 3))) *
            volume.real (M₁ : Set (EuclideanSpace ℝ (Fin 3))) /
            (lam₁ * lam₂ * Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) *
              volume.real (L : Set (EuclideanSpace ℝ (Fin 3)))))

/-- Definitional unfolding of `XiGeneralizedRadiiConjecture`. -/
theorem xiGeneralizedRadiiConjecture_def :
    XiGeneralizedRadiiConjecture ↔
      ∀ (K L : ConvexBody (EuclideanSpace ℝ (Fin 3))),
        (interior (K : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty →
        (interior (L : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty →
        ∀ (hKsym : K.IsOriginSymmetric) (hLsym : L.IsOriginSymmetric),
        volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) =
          volume.real (L : Set (EuclideanSpace ℝ (Fin 3))) →
        let M₀ := lpMeanBody 0 le_rfl K L hKsym.zero_mem hLsym.zero_mem
        let M₁ := midpointBody K L
        ∃ p ∈ generalizedRadii3 K L,
          let lam₁ := lambdaFromRadius p.1
          let lam₂ := lambdaFromRadius p.2
          (lam₁ + lam₂) * volume.real (M₀ : Set (EuclideanSpace ℝ (Fin 3))) +
            volume.real (M₁ : Set (EuclideanSpace ℝ (Fin 3))) / (lam₁ * lam₂) ≤
            3 * mixedVol3KKL M₀ M₁ ∧
          3 * mixedVol3KKL M₀ M₁ ≤
            (lam₁ + lam₂) * volume.real (M₀ : Set (EuclideanSpace ℝ (Fin 3))) +
              volume.real (M₀ : Set (EuclideanSpace ℝ (Fin 3))) *
                volume.real (M₁ : Set (EuclideanSpace ℝ (Fin 3))) /
                (lam₁ * lam₂ * Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) *
                  volume.real (L : Set (EuclideanSpace ℝ (Fin 3))))) :=
  Iff.rfl

/-- Comparing the two conjectured inequalities for any pair $(t_1, t_2) \in \mathcal{B}_3(K, L)$
immediately yields the midpoint log-Brunn--Minkowski inequality $|M_0| \ge \sqrt{|K||L|}$. -/
theorem log_brunn_minkowski_half_fin_three_of_pair
    (K L : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty)
    (h0K : (0 : EuclideanSpace ℝ (Fin 3)) ∈ K)
    (h0L : (0 : EuclideanSpace ℝ (Fin 3)) ∈ L)
    {t₁ t₂ : ℝ} (hmem : (t₁, t₂) ∈ generalizedRadii3 K L)
    (h1 : (lambdaFromRadius t₁ + lambdaFromRadius t₂) *
        volume.real (lpMeanBody 0 le_rfl K L h0K h0L : Set (EuclideanSpace ℝ (Fin 3))) +
        volume.real (midpointBody K L : Set (EuclideanSpace ℝ (Fin 3))) /
          (lambdaFromRadius t₁ * lambdaFromRadius t₂) ≤
        3 * mixedVol3KKL (lpMeanBody 0 le_rfl K L h0K h0L) (midpointBody K L))
    (h2 : 3 * mixedVol3KKL (lpMeanBody 0 le_rfl K L h0K h0L) (midpointBody K L) ≤
        (lambdaFromRadius t₁ + lambdaFromRadius t₂) *
          volume.real (lpMeanBody 0 le_rfl K L h0K h0L : Set (EuclideanSpace ℝ (Fin 3))) +
        volume.real (lpMeanBody 0 le_rfl K L h0K h0L : Set (EuclideanSpace ℝ (Fin 3))) *
          volume.real (midpointBody K L : Set (EuclideanSpace ℝ (Fin 3))) /
          (lambdaFromRadius t₁ * lambdaFromRadius t₂ *
            Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) *
              volume.real (L : Set (EuclideanSpace ℝ (Fin 3)))))) :
    Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) *
        volume.real (L : Set (EuclideanSpace ℝ (Fin 3)))) ≤
      volume.real (lpMeanBody 0 le_rfl K L h0K h0L : Set (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨ht₁, ht₂, _, _⟩ := mem_generalizedRadii3_iff.mp hmem
  have hlam₁ : 0 < lambdaFromRadius t₁ := lambdaFromRadius_pos ht₁
  have hlam₂ : 0 < lambdaFromRadius t₂ := lambdaFromRadius_pos ht₂
  have hlam_pos : 0 < lambdaFromRadius t₁ * lambdaFromRadius t₂ := mul_pos hlam₁ hlam₂
  have hK_pos : 0 < volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) :=
    volumeReal_pos_of_nonempty_interior (by omega) hK
  have hL_pos : 0 < volume.real (L : Set (EuclideanSpace ℝ (Fin 3))) :=
    volumeReal_pos_of_nonempty_interior (by omega) hL
  have hsqrt_pos : 0 < Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) *
      volume.real (L : Set (EuclideanSpace ℝ (Fin 3)))) :=
    Real.sqrt_pos.mpr (mul_pos hK_pos hL_pos)
  have hM1_int : (interior (midpointBody K L : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty := by
    rw [midpointBody_def]; exact nonempty_interior_midpointBody hK hL
  have hM1_pos : 0 < volume.real (midpointBody K L : Set (EuclideanSpace ℝ (Fin 3))) :=
    volumeReal_pos_of_nonempty_interior (by omega) hM1_int
  have hcmp : volume.real (midpointBody K L : Set (EuclideanSpace ℝ (Fin 3))) /
        (lambdaFromRadius t₁ * lambdaFromRadius t₂) ≤
      volume.real (lpMeanBody 0 le_rfl K L h0K h0L : Set (EuclideanSpace ℝ (Fin 3))) *
        volume.real (midpointBody K L : Set (EuclideanSpace ℝ (Fin 3))) /
        (lambdaFromRadius t₁ * lambdaFromRadius t₂ *
          Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) *
            volume.real (L : Set (EuclideanSpace ℝ (Fin 3))))) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcmp (mul_pos hlam_pos hsqrt_pos).le
  have hL_simp : volume.real (midpointBody K L : Set (EuclideanSpace ℝ (Fin 3))) /
        (lambdaFromRadius t₁ * lambdaFromRadius t₂) *
        (lambdaFromRadius t₁ * lambdaFromRadius t₂ *
          Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) *
            volume.real (L : Set (EuclideanSpace ℝ (Fin 3))))) =
      volume.real (midpointBody K L : Set (EuclideanSpace ℝ (Fin 3))) *
        Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) *
          volume.real (L : Set (EuclideanSpace ℝ (Fin 3)))) := by
    field_simp [hlam₁.ne', hlam₂.ne']
  have hR_simp : volume.real (lpMeanBody 0 le_rfl K L h0K h0L : Set (EuclideanSpace ℝ (Fin 3))) *
        volume.real (midpointBody K L : Set (EuclideanSpace ℝ (Fin 3))) /
        (lambdaFromRadius t₁ * lambdaFromRadius t₂ *
          Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) *
            volume.real (L : Set (EuclideanSpace ℝ (Fin 3))))) *
        (lambdaFromRadius t₁ * lambdaFromRadius t₂ *
          Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) *
            volume.real (L : Set (EuclideanSpace ℝ (Fin 3))))) =
      volume.real (midpointBody K L : Set (EuclideanSpace ℝ (Fin 3))) *
        volume.real (lpMeanBody 0 le_rfl K L h0K h0L : Set (EuclideanSpace ℝ (Fin 3))) := by
    field_simp [hlam₁.ne', hlam₂.ne', hsqrt_pos.ne']
  rw [hL_simp, hR_simp] at hmul
  exact le_of_mul_le_mul_left hmul hM1_pos

/-- `XiGeneralizedRadiiConjecture` implies the equal-volume three-dimensional midpoint
log-Brunn--Minkowski inequality. -/
theorem log_brunn_minkowski_half_fin_three_of_conjecture
    (hconj : XiGeneralizedRadiiConjecture)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty)
    (hKsym : K.IsOriginSymmetric) (hLsym : L.IsOriginSymmetric)
    (hvol : volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) =
      volume.real (L : Set (EuclideanSpace ℝ (Fin 3)))) :
    Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin 3))) *
        volume.real (L : Set (EuclideanSpace ℝ (Fin 3)))) ≤
      volume.real (lpMeanBody 0 le_rfl K L hKsym.zero_mem hLsym.zero_mem :
        Set (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨⟨t₁, t₂⟩, hmem, h1, h2⟩ := hconj K L hK hL hKsym hLsym hvol
  exact log_brunn_minkowski_half_fin_three_of_pair K L hK hL hKsym.zero_mem hLsym.zero_mem
    hmem h1 h2

/-- Non-vacuity and equality witness for `XiGeneralizedRadiiConjecture` on the Euclidean unit
ball $B^3 \subset \mathbb{R}^3$: $(1, 1) \in \mathcal{B}_3(B^3, B^3)$ and both conjectured
inequalities hold with equality. -/
theorem xiGeneralizedRadiiConjecture_unitBall_witness :
    let B := ConvexBody.unitBall 3
    have h0B : (0 : EuclideanSpace ℝ (Fin 3)) ∈ B := by
      rw [← SetLike.mem_coe, ConvexBody.coe_unitBall]; simp
    let M₀ := lpMeanBody 0 le_rfl B B h0B h0B
    let M₁ := midpointBody B B
    (1, 1) ∈ generalizedRadii3 B B ∧
      (lambdaFromRadius 1 + lambdaFromRadius 1) *
          volume.real (M₀ : Set (EuclideanSpace ℝ (Fin 3))) +
        volume.real (M₁ : Set (EuclideanSpace ℝ (Fin 3))) /
          (lambdaFromRadius 1 * lambdaFromRadius 1) =
        3 * mixedVol3KKL M₀ M₁ ∧
      3 * mixedVol3KKL M₀ M₁ =
        (lambdaFromRadius 1 + lambdaFromRadius 1) *
            volume.real (M₀ : Set (EuclideanSpace ℝ (Fin 3))) +
          volume.real (M₀ : Set (EuclideanSpace ℝ (Fin 3))) *
            volume.real (M₁ : Set (EuclideanSpace ℝ (Fin 3))) /
            (lambdaFromRadius 1 * lambdaFromRadius 1 *
              Real.sqrt (volume.real (B : Set (EuclideanSpace ℝ (Fin 3))) *
                volume.real (B : Set (EuclideanSpace ℝ (Fin 3))))) := by
  intro B h0B M₀ M₁
  have hB_int : (interior (B : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨1, zero_lt_one, ?_⟩)⟩
    intro x hx
    rw [ConvexBody.coe_unitBall]
    exact Metric.ball_subset_closedBall hx
  have hB_pos : 0 < volume.real (B : Set (EuclideanSpace ℝ (Fin 3))) :=
    volumeReal_pos_of_nonempty_interior (by omega) hB_int
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_generalizedRadii3_iff, mixedVol3KLL_self, mixedVol3KKL_self]
    refine ⟨zero_lt_one, zero_lt_one, ?_, ?_⟩ <;> linarith
  · dsimp only [M₀, M₁]
    rw [lpMeanBody_zero_self B h0B, midpointBody_self B, mixedVol3KKL_self, lambdaFromRadius_one]
    ring
  · dsimp only [M₀, M₁]
    rw [lpMeanBody_zero_self B h0B, midpointBody_self B, mixedVol3KKL_self, lambdaFromRadius_one,
      Real.sqrt_mul_self hB_pos.le]
    field_simp [hB_pos.ne']
    ring

/-! ### Planar motivation for the upper conjectured inequality -/

/-- Planar Bonnesen lower bound for the midpoint body: for planar convex bodies
$K, L \subset \mathbb{R}^2$ with nonempty interiors and $|K| = |L|$, setting
$t = \max(R(K, L), r(K, L)^{-1})$ and $\lambda = \lambda(t)$, we have
$|M_1| \ge \lambda^2 \sqrt{|K||L|}$. -/
theorem motivation_fin_two_m1_ge
    (K L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hvol : volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) =
      volume.real (L : Set (EuclideanSpace ℝ (Fin 2)))) :
    let t := max (ConvexBody.relativeOutradius K L) (ConvexBody.relativeInradius K L)⁻¹
    let lam := lambdaFromRadius t
    let M₁ := midpointBody K L
    lam ^ 2 * Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) *
        volume.real (L : Set (EuclideanSpace ℝ (Fin 2)))) ≤
      volume.real (M₁ : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro t lam M₁
  have hr_pos : 0 < ConvexBody.relativeInradius K L := ConvexBody.relativeInradius_pos hK hL
  have hrR : ConvexBody.relativeInradius K L ≤ ConvexBody.relativeOutradius K L :=
    ConvexBody.relativeInradius_le_relativeOutradius hK hL
  have hM1_vol : volume.real (M₁ : Set (EuclideanSpace ℝ (Fin 2))) =
      (1 / 4 : ℝ) * volume.real ((K + L : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [show M₁ = (1 / 2 : ℝ) • (K + L) from midpointBody_def K L,
      volumeReal_smul_convexBody (by omega) (by norm_num)]
    ring
  have hsqrt : Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) *
      volume.real (L : Set (EuclideanSpace ℝ (Fin 2)))) =
      volume.real (L : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hL_nn : 0 ≤ volume.real (L : Set (EuclideanSpace ℝ (Fin 2))) := ENNReal.toReal_nonneg
    rw [hvol, Real.sqrt_mul_self hL_nn]
  have hbon : ∀ s : ℝ, ConvexBody.relativeInradius K L ≤ s → s ≤ ConvexBody.relativeOutradius K L →
      (lambdaFromRadius s) ^ 2 * volume.real (L : Set (EuclideanSpace ℝ (Fin 2))) ≤
        volume.real (M₁ : Set (EuclideanSpace ℝ (Fin 2))) := fun s hsr hsR ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le hr_pos hsr
    have hadd := ConvexBody.relative_bonnesen_add_fin_two K L hK hL hsr hsR
    rw [hvol] at hadd
    have hlam_sq : (lambdaFromRadius s) ^ 2 = (1 + 1 / s + (1 + s)) / 4 := by
      rw [lambdaFromRadius_def]
      have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
      have hsq2 : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs_pos.le
      field_simp [hsq.ne', hs_pos.ne']
      rw [hsq2]; ring
    rw [hM1_vol, hlam_sq]
    linarith
  rw [hsqrt]
  by_cases hmax : (ConvexBody.relativeInradius K L)⁻¹ ≤ ConvexBody.relativeOutradius K L
  · have ht : t = ConvexBody.relativeOutradius K L := max_eq_left hmax
    change (lambdaFromRadius t) ^ 2 * _ ≤ _
    rw [ht]
    exact hbon (ConvexBody.relativeOutradius K L) hrR le_rfl
  · push Not at hmax
    have ht : t = (ConvexBody.relativeInradius K L)⁻¹ := max_eq_right hmax.le
    change (lambdaFromRadius t) ^ 2 * _ ≤ _
    rw [ht, lambdaFromRadius_inv hr_pos]
    exact hbon (ConvexBody.relativeInradius K L) le_rfl hrR

/-- Planar motivation for the conjectured upper inequality: for planar convex bodies
$K, L \subset \mathbb{R}^2$ in dilation position with nonempty interiors and $|K| = |L|$,
setting $t = \max(R(K, L), r(K, L)^{-1})$ and $\lambda = \lambda(t)$,
$$2 V(M_0, M_1) \le 2 \lambda |M_0| \le \lambda |M_0| + \frac{|M_0||M_1|}{\lambda \sqrt{|K||L|}}.$$
-/
theorem motivation_fin_two_mixedArea_chain
    (K L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hpos : ConvexBody.InDilationPosition K L)
    (hvol : volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) =
      volume.real (L : Set (EuclideanSpace ℝ (Fin 2)))) :
    let t := max (ConvexBody.relativeOutradius K L) (ConvexBody.relativeInradius K L)⁻¹
    let lam := lambdaFromRadius t
    let M₀ := lpMeanBody 0 le_rfl K L
      (ConvexBody.inDilationPosition_iff.mp hpos).1
      (ConvexBody.inDilationPosition_iff.mp hpos).2.1
    let M₁ := midpointBody K L
    2 * ConvexBody.mixedVolume (ConvexBody.afTuple M₀ M₁ Fin.elim0) ≤
      2 * lam * volume.real (M₀ : Set (EuclideanSpace ℝ (Fin 2))) ∧
    2 * lam * volume.real (M₀ : Set (EuclideanSpace ℝ (Fin 2))) ≤
      lam * volume.real (M₀ : Set (EuclideanSpace ℝ (Fin 2))) +
        volume.real (M₀ : Set (EuclideanSpace ℝ (Fin 2))) *
          volume.real (M₁ : Set (EuclideanSpace ℝ (Fin 2))) /
          (lam * Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) *
            volume.real (L : Set (EuclideanSpace ℝ (Fin 2))))) := by
  intro t lam M₀ M₁
  obtain ⟨h0K, h0L, hrSub, hRSub⟩ := ConvexBody.inDilationPosition_iff.mp hpos
  have hr_pos : 0 < ConvexBody.relativeInradius K L := ConvexBody.relativeInradius_pos hK hL
  have hR_pos : 0 < ConvexBody.relativeOutradius K L := ConvexBody.relativeOutradius_pos hK hL
  have ht_pos : 0 < t := lt_of_lt_of_le hR_pos (le_max_left _ _)
  have hlam_pos : 0 < lam := lambdaFromRadius_pos ht_pos
  have hM1_le : M₁ ≤ lam • M₀ := by
    intro x hx
    rw [← SetLike.mem_coe] at hx ⊢
    change x ∈ ((midpointBody K L : ConvexBody _) : Set _) at hx
    rw [midpointBody_def, ConvexBody.coe_smul, ConvexBody.coe_add] at hx
    obtain ⟨_, ⟨k, hk, l, hl, rfl⟩, rfl⟩ := hx
    dsimp only
    rw [ConvexBody.coe_smul]
    refine ⟨lam⁻¹ • ((1 / 2 : ℝ) • (k + l)), ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_lpMeanBody_iff]
      intro v
      rw [lpMeanVal_zero, real_inner_smul_left, inv_mul_le_iff₀ hlam_pos]
      have hKnn : 0 ≤ K.innerSupportFun v.1 := by
        simpa using K.inner_le_innerSupportFun v.1 h0K
      have hLnn : 0 ≤ L.innerSupportFun v.1 := by
        simpa using L.inner_le_innerSupportFun v.1 h0L
      have hinner : ⟪(1 / 2 : ℝ) • (k + l), v.1⟫ ≤
          (K.innerSupportFun v.1 + L.innerSupportFun v.1) / 2 := by
        rw [real_inner_smul_left, inner_add_left]
        linarith [K.inner_le_innerSupportFun v.1 hk, L.inner_le_innerSupportFun v.1 hl]
      have hr_supp : ConvexBody.relativeInradius K L * L.innerSupportFun v.1 ≤
          K.innerSupportFun v.1 := by
        obtain ⟨y, hy, hyEq⟩ := L.exists_mem_inner_eq_innerSupportFun v.1
        rw [← hyEq]
        have hmem : ConvexBody.relativeInradius K L • y ∈ K := hrSub ⟨y, hy, rfl⟩
        have hle := K.inner_le_innerSupportFun v.1 hmem
        rwa [real_inner_smul_left] at hle
      have hR_supp : K.innerSupportFun v.1 ≤
          ConvexBody.relativeOutradius K L * L.innerSupportFun v.1 := by
        obtain ⟨y, hy, hyEq⟩ := K.exists_mem_inner_eq_innerSupportFun v.1
        rw [← hyEq]
        obtain ⟨z, hz, rfl⟩ := hRSub hy
        rw [real_inner_smul_left]
        exact mul_le_mul_of_nonneg_left (L.inner_le_innerSupportFun v.1 hz) hR_pos.le
      refine hinner.trans ?_
      rcases eq_or_lt_of_le hLnn with hL0 | hLpos
      · have hK0 : K.innerSupportFun v.1 = 0 :=
          le_antisymm (by simpa [← hL0] using hR_supp) hKnn
        rw [← hL0, hK0]; simp
      · let s := K.innerSupportFun v.1 / L.innerSupportFun v.1
        have hsr : ConvexBody.relativeInradius K L ≤ s := (le_div_iff₀ hLpos).mpr hr_supp
        have hsR : s ≤ ConvexBody.relativeOutradius K L := (div_le_iff₀ hLpos).mpr hR_supp
        have hs_pos : 0 < s := lt_of_lt_of_le hr_pos hsr
        have hlam_le : lambdaFromRadius s ≤ lam := by
          by_cases hs1 : 1 ≤ s
          · exact lambdaFromRadius_mono_of_one_le hs1 (hsR.trans (le_max_left _ _))
          · push Not at hs1
            rw [← lambdaFromRadius_inv hs_pos]
            have h1s : 1 ≤ s⁻¹ := (one_le_inv₀ hs_pos).mpr hs1.le
            exact lambdaFromRadius_mono_of_one_le h1s
              ((inv_anti₀ hr_pos hsr).trans (le_max_right _ _))
        have hK_eq : K.innerSupportFun v.1 = s * L.innerSupportFun v.1 :=
          (div_mul_cancel₀ _ hLpos.ne').symm
        have hsq_s : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
        have hlhs : (K.innerSupportFun v.1 + L.innerSupportFun v.1) / 2 =
            lambdaFromRadius s * (Real.sqrt s * L.innerSupportFun v.1) := by
          rw [hK_eq, lambdaFromRadius_def]
          have hsq2 : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs_pos.le
          field_simp [hsq_s.ne']
          rw [hsq2]
        have hrhs : Real.sqrt (K.innerSupportFun v.1 * L.innerSupportFun v.1) =
            Real.sqrt s * L.innerSupportFun v.1 := by
          rw [hK_eq, mul_assoc, Real.sqrt_mul hs_pos.le, Real.sqrt_mul_self hLpos.le]
        rw [hlhs, hrhs]
        exact mul_le_mul_of_nonneg_right hlam_le (by positivity)
    · dsimp only; rw [smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]
  constructor
  · have hmono : ConvexBody.mixedVolume (ConvexBody.afTuple M₀ M₁ Fin.elim0) ≤
        ConvexBody.mixedVolume (ConvexBody.afTuple M₀ (lam • M₀) Fin.elim0) := by
      refine ConvexBody.mixedVolume_mono fun i ↦ ?_
      fin_cases i
      · rw [ConvexBody.afTuple_zero (le_refl 2), ConvexBody.afTuple_zero (le_refl 2)]
      · rw [ConvexBody.afTuple_one (le_refl 2), ConvexBody.afTuple_one (le_refl 2)]
        exact hM1_le
    have hsmul : ConvexBody.mixedVolume (ConvexBody.afTuple M₀ (lam • M₀) Fin.elim0) =
        lam * volume.real (M₀ : Set (EuclideanSpace ℝ (Fin 2))) := by
      have hupd : ConvexBody.afTuple M₀ (lam • M₀) Fin.elim0 =
          Function.update (fun _ : Fin 2 ↦ M₀) 1 (lam • M₀) := by
        funext i; fin_cases i
        · exact ConvexBody.afTuple_zero (le_refl 2) M₀ (lam • M₀) Fin.elim0
        · exact ConvexBody.afTuple_one (le_refl 2) M₀ (lam • M₀) Fin.elim0
      have hupd' : Function.update (fun _ : Fin 2 ↦ M₀) 1 M₀ = fun _ : Fin 2 ↦ M₀ := by
        funext i; fin_cases i <;> rfl
      rw [hupd, ConvexBody.mixedVolume_update_smul _ 1 hlam_pos.le M₀, hupd',
        ConvexBody.mixedVolume_const (by omega) M₀]
    linarith
  · have hm1 := motivation_fin_two_m1_ge K L hK hL hvol
    dsimp only at hm1
    have hK_pos : 0 < volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) :=
      volumeReal_pos_of_nonempty_interior (by omega) hK
    have hL_pos : 0 < volume.real (L : Set (EuclideanSpace ℝ (Fin 2))) :=
      volumeReal_pos_of_nonempty_interior (by omega) hL
    have hsqrt_pos : 0 < Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) *
        volume.real (L : Set (EuclideanSpace ℝ (Fin 2)))) :=
      Real.sqrt_pos.mpr (mul_pos hK_pos hL_pos)
    have hstep : lam ≤ volume.real (M₁ : Set (EuclideanSpace ℝ (Fin 2))) /
        (lam * Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) *
          volume.real (L : Set (EuclideanSpace ℝ (Fin 2))))) := by
      rw [le_div_iff₀ (mul_pos hlam_pos hsqrt_pos)]
      have hEq : lam * (lam * Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) *
          volume.real (L : Set (EuclideanSpace ℝ (Fin 2))))) =
          lam ^ 2 * Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) *
            volume.real (L : Set (EuclideanSpace ℝ (Fin 2)))) := by ring
      rw [hEq]
      exact hm1
    have hM0_nn : 0 ≤ volume.real (M₀ : Set (EuclideanSpace ℝ (Fin 2))) := ENNReal.toReal_nonneg
    have hmul := mul_le_mul_of_nonneg_left hstep hM0_nn
    rw [mul_div_assoc', mul_comm (volume.real (M₀ : Set (EuclideanSpace ℝ (Fin 2)))) lam] at hmul
    linarith

end Papers.arxiv_2609_08495
