module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Roychowdhury, "Discrete
   Quantization on Spherical Geometries: Explicit Models, Computations, and Didactic
   Exposition", arXiv:2605.00006, https://arxiv.org/abs/2605.00006. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00006.Defs
public import Papers.arxiv_2605_00006.BlockEngine

import Papers.arxiv_2605_00006.SigmaProperties
import Papers.arxiv_2605_00006.SmallCircleOptimality

/-!
# Perturbation Stability of Discrete Spherical Quantization

This file formalizes the perturbation stability results (`\label{prop:stability}`,
`Revisioin2.tex`, Section 8.2) under standard Lean axioms.

## Main declarations

- `abs_discreteDistortion_sub_le`, `abs_constrainedQuantError_sub_le`: global `2π`-Lipschitz
  continuity of discrete squared geodesic distortion and constrained `n`-quantization error with
  respect to uniform spherical perturbations of the support points.
- `continuous_constrainedQuantError_perturbed`,
  `continuous_twoCircle_constrainedQuantError_perturbed`: continuity of the constrained
  quantization error under arbitrary longitudinal perturbations of single-circle and two-circle
  samples.
- `perturbed_angles_strictMono`, `perturbed_sphericalVoronoiCell_is_cyclicBlock`,
  `perturbed_smallCircle_voronoi_contiguous`: order preservation and cyclic Voronoi contiguity
  for perturbed circular samples.
- `equator_perturbed_block_unique_min`, `smallCircle_perturbed_block_midpoint_bound`,
  `smallCircle_perturbed_block_minimizer_tendsto`: exact midpoint uniqueness on the equator for
  blocks of span `≤ π`, explicit `O(L²)` proximity of perturbed small-circle block minimizers to
  the arithmetic mean, and `ε-δ` stability of global block minimizers for every proper block
  `1 ≤ s < N`.
-/

namespace Papers.arxiv_2605_00006

open scoped RealInnerProductSpace

noncomputable section

public section

/-! ### 1. Global `2π`-Lipschitz Continuity of Distortion and Quantization Error -/

private lemma abs_sphereSetDist_sub_le {Q : Finset UnitSphere2} (hQ : Q.Nonempty)
    (p q : UnitSphere2) :
    |Metric.sphereSetDist Q p - Metric.sphereSetDist Q q| ≤ Metric.sphericalDist p q := by
  rw [abs_le]
  constructor
  · obtain ⟨c, hc, hEq⟩ := Metric.exists_mem_sphereSetDist_eq hQ p
    have h1 := Metric.sphereSetDist_le hc q
    have h2 := Metric.sphericalDist_triangle q p c
    rw [Metric.sphericalDist_comm q p] at h2
    linarith
  · obtain ⟨c, hc, hEq⟩ := Metric.exists_mem_sphereSetDist_eq hQ q
    have h1 := Metric.sphereSetDist_le hc p
    have h2 := Metric.sphericalDist_triangle p q c
    linarith

private lemma sigma_le_abs_any (φ₀ t : ℝ) : sigma φ₀ t ≤ |t| := by
  have hle : sigma φ₀ t ≤ circleDist t 0 := by
    rw [sigma_def, circleDist_def, sub_zero]
    apply Real.arccos_le_arccos
    nlinarith [Real.sin_sq_add_cos_sq φ₀, Real.cos_le_one t, sq_nonneg (Real.sin φ₀)]
  exact le_trans hle (by simpa using circleDist_le_abs t 0)

/-- Global `2π`-Lipschitz continuity of discrete squared geodesic distortion with respect to
uniform spherical perturbations of the support points. -/
theorem abs_discreteDistortion_sub_le {N : ℕ} (hN : 0 < N)
    (x y : Fin N → UnitSphere2) {Q : Finset UnitSphere2} (hQ : Q.Nonempty)
    {δ : ℝ} (hδ : 0 ≤ δ) (hxy : ∀ k : Fin N, Metric.sphericalDist (x k) (y k) ≤ δ) :
    |discreteDistortion x Q - discreteDistortion y Q| ≤ 2 * Real.pi * δ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [discreteDistortion_def, discreteDistortion_def, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_pos (one_div_pos.mpr hNpos)]
  have hterm : ∀ k : Fin N,
      |Metric.sphereSetDist Q (x k) ^ 2 - Metric.sphereSetDist Q (y k) ^ 2| ≤
        2 * Real.pi * δ := fun k ↦ by
    set d₁ : ℝ := Metric.sphereSetDist Q (x k)
    set d₂ : ℝ := Metric.sphereSetDist Q (y k)
    have hdiff : |d₁ - d₂| ≤ δ := le_trans (abs_sphereSetDist_sub_le hQ (x k) (y k)) (hxy k)
    have h10 : 0 ≤ d₁ := Metric.sphereSetDist_nonneg Q (x k)
    have h20 : 0 ≤ d₂ := Metric.sphereSetDist_nonneg Q (y k)
    have h1π : d₁ ≤ Real.pi := Metric.sphereSetDist_le_pi Q (x k)
    have h2π : d₂ ≤ Real.pi := Metric.sphereSetDist_le_pi Q (y k)
    calc |d₁ ^ 2 - d₂ ^ 2| = |(d₁ - d₂) * (d₁ + d₂)| := by ring_nf
      _ = |d₁ - d₂| * |d₁ + d₂| := abs_mul _ _
      _ = |d₁ - d₂| * (d₁ + d₂) := by rw [abs_of_nonneg (show 0 ≤ d₁ + d₂ by linarith)]
      _ ≤ δ * (2 * Real.pi) := mul_le_mul hdiff (by linarith) (by linarith) hδ
      _ = 2 * Real.pi * δ := by ring
  have hsum :
      |∑ k : Fin N, (Metric.sphereSetDist Q (x k) ^ 2 - Metric.sphereSetDist Q (y k) ^ 2)| ≤
        (N : ℝ) * (2 * Real.pi * δ) := by
    calc |∑ k : Fin N, (Metric.sphereSetDist Q (x k) ^ 2 - Metric.sphereSetDist Q (y k) ^ 2)|
        ≤ ∑ k : Fin N, |Metric.sphereSetDist Q (x k) ^ 2 - Metric.sphereSetDist Q (y k) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin N, (2 * Real.pi * δ) := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (N : ℝ) * (2 * Real.pi * δ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (1 / (N : ℝ)) *
        |∑ k : Fin N, (Metric.sphereSetDist Q (x k) ^ 2 - Metric.sphereSetDist Q (y k) ^ 2)|
      ≤ (1 / (N : ℝ)) * ((N : ℝ) * (2 * Real.pi * δ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * Real.pi * δ := by field_simp [hNpos.ne']

/-- Global `2π`-Lipschitz continuity of constrained `n`-quantization error with respect to
uniform spherical perturbations of the support points. -/
theorem abs_constrainedQuantError_sub_le {N n : ℕ} (hN : 0 < N) (hn : 1 ≤ n)
    {C : Set UnitSphere2} (hC : C.Nonempty) (x y : Fin N → UnitSphere2)
    {δ : ℝ} (hδ : 0 ≤ δ) (hxy : ∀ k : Fin N, Metric.sphericalDist (x k) (y k) ≤ δ) :
    |constrainedQuantError C x n - constrainedQuantError C y n| ≤ 2 * Real.pi * δ := by
  have hone : ∀ u v : Fin N → UnitSphere2,
      (∀ k : Fin N, Metric.sphericalDist (u k) (v k) ≤ δ) →
      constrainedQuantError C u n - constrainedQuantError C v n ≤ 2 * Real.pi * δ := by
    intro u v huv
    have hlb : constrainedQuantError C u n - 2 * Real.pi * δ ≤ constrainedQuantError C v n := by
      apply le_constrainedQuantError hC hn
      intro Q hQ hcard hsub
      have h1 := constrainedQuantError_le (x := u) hQ hcard hsub
      have h2 := abs_discreteDistortion_sub_le hN u v hQ hδ huv
      rw [abs_le] at h2
      linarith
    linarith
  rw [abs_le]
  refine ⟨?_, hone x y hxy⟩
  have hrev := hone y x fun k ↦ by rw [Metric.sphericalDist_comm]; exact hxy k
  linarith

/-- Continuity of the constrained quantization error under arbitrary longitudinal perturbations of
a uniformly spaced sample on any latitude circle `φ₀`. -/
theorem continuous_constrainedQuantError_perturbed (φ₀ : ℝ)
    {C : Set UnitSphere2} (hC : C.Nonempty) {N n : ℕ} (hN : 0 < N) (hn : 1 ≤ n) :
    Continuous (fun ε : Fin N → ℝ ↦
      constrainedQuantError C
        (fun k : Fin N ↦ spherePoint φ₀ (2 * Real.pi * (k : ℝ) / (N : ℝ) + ε k)) n) := by
  rw [Metric.continuous_iff]
  intro ε₀ η hη
  refine ⟨η / (2 * Real.pi), by positivity, fun ε hε ↦ ?_⟩
  have hdist : ∀ k : Fin N,
      Metric.sphericalDist
        (spherePoint φ₀ (2 * Real.pi * (k : ℝ) / (N : ℝ) + ε k))
        (spherePoint φ₀ (2 * Real.pi * (k : ℝ) / (N : ℝ) + ε₀ k)) ≤ dist ε ε₀ := fun k ↦ by
    rw [sphericalDist_spherePoint_same_lat,
      show (2 * Real.pi * (k : ℝ) / (N : ℝ) + ε k) -
          (2 * Real.pi * (k : ℝ) / (N : ℝ) + ε₀ k) = ε k - ε₀ k by ring]
    exact le_trans (sigma_le_abs_any φ₀ (ε k - ε₀ k))
      (by simpa [Real.dist_eq] using dist_le_pi_dist ε ε₀ k)
  have hlip := abs_constrainedQuantError_sub_le hN hn hC _ _ dist_nonneg hdist
  rw [Real.dist_eq]
  have hlt : 2 * Real.pi * dist ε ε₀ < η := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    calc 2 * Real.pi * dist ε ε₀ < 2 * Real.pi * (η / (2 * Real.pi)) :=
          mul_lt_mul_of_pos_left hε h2pi
      _ = η := mul_div_cancel₀ η h2pi.ne'
  exact lt_of_le_of_lt hlip hlt

/-- Continuity of the constrained quantization error under arbitrary longitudinal perturbations of
a uniformly spaced two-circle sample on latitudes `±φ₀`. -/
theorem continuous_twoCircle_constrainedQuantError_perturbed (φ₀ : ℝ)
    {C : Set UnitSphere2} (hC : C.Nonempty) {M n : ℕ} (hM : 0 < M) (hn : 1 ≤ n) :
    Continuous (fun ε : Fin (2 * M) → ℝ ↦
      constrainedQuantError C
        (fun k : Fin (2 * M) ↦
          if (k : ℕ) < M then
            spherePoint φ₀ (2 * Real.pi * (k : ℝ) / (M : ℝ) + ε k)
          else
            spherePoint (-φ₀)
              (2 * Real.pi * (((k : ℕ) - M : ℕ) : ℝ) / (M : ℝ) + ε k)) n) := by
  rw [Metric.continuous_iff]
  intro ε₀ η hη
  refine ⟨η / (2 * Real.pi), by positivity, fun ε hε ↦ ?_⟩
  have hdist : ∀ k : Fin (2 * M),
      Metric.sphericalDist
        (if (k : ℕ) < M then
            spherePoint φ₀ (2 * Real.pi * (k : ℝ) / (M : ℝ) + ε k)
          else
            spherePoint (-φ₀)
              (2 * Real.pi * (((k : ℕ) - M : ℕ) : ℝ) / (M : ℝ) + ε k))
        (if (k : ℕ) < M then
            spherePoint φ₀ (2 * Real.pi * (k : ℝ) / (M : ℝ) + ε₀ k)
          else
            spherePoint (-φ₀)
              (2 * Real.pi * (((k : ℕ) - M : ℕ) : ℝ) / (M : ℝ) + ε₀ k)) ≤
        dist ε ε₀ := fun k ↦ by
    have hk : |ε k - ε₀ k| ≤ dist ε ε₀ := by
      simpa [Real.dist_eq] using dist_le_pi_dist ε ε₀ k
    split_ifs
    · rw [sphericalDist_spherePoint_same_lat,
        show (2 * Real.pi * (k : ℝ) / (M : ℝ) + ε k) -
            (2 * Real.pi * (k : ℝ) / (M : ℝ) + ε₀ k) = ε k - ε₀ k by ring]
      exact le_trans (sigma_le_abs_any φ₀ (ε k - ε₀ k)) hk
    · rw [sphericalDist_spherePoint_same_lat,
        show (2 * Real.pi * (((k : ℕ) - M : ℕ) : ℝ) / (M : ℝ) + ε k) -
            (2 * Real.pi * (((k : ℕ) - M : ℕ) : ℝ) / (M : ℝ) + ε₀ k) = ε k - ε₀ k by ring]
      exact le_trans (sigma_le_abs_any (-φ₀) (ε k - ε₀ k)) hk
  have hlip := abs_constrainedQuantError_sub_le (N := 2 * M) (by omega) hn hC _ _
    dist_nonneg hdist
  rw [Real.dist_eq]
  have hlt : 2 * Real.pi * dist ε ε₀ < η := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    calc 2 * Real.pi * dist ε ε₀ < 2 * Real.pi * (η / (2 * Real.pi)) :=
          mul_lt_mul_of_pos_left hε h2pi
      _ = η := mul_div_cancel₀ η h2pi.ne'
  exact lt_of_le_of_lt hlip hlt

/-! ### 2. Voronoi Contiguity for Order-Preserving Perturbed Samples -/

/-- Whenever every longitudinal perturbation satisfies `|ε r| < π / N`, the perturbed sample
angles are strictly increasing and stay inside a single half-open interval of length `2π`. -/
theorem perturbed_angles_strictMono {N : ℕ} (hN : 0 < N) {ε : Fin N → ℝ}
    (hε : ∀ r : Fin N, |ε r| < Real.pi / (N : ℝ)) :
    StrictMono (fun r : Fin N ↦ 2 * Real.pi * (r : ℝ) / (N : ℝ) + ε r) ∧
      ∀ r : Fin N,
        2 * Real.pi * (r : ℝ) / (N : ℝ) + ε r ∈
          Set.Ico (-(Real.pi / (N : ℝ))) (-(Real.pi / (N : ℝ)) + 2 * Real.pi) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hstep_pos : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hNpos
  constructor
  · intro r₁ r₂ h12
    have hdiff : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast h12
    have hbase : 2 * Real.pi * (r₁ : ℝ) / (N : ℝ) + 2 * (Real.pi / (N : ℝ)) ≤
        2 * Real.pi * (r₂ : ℝ) / (N : ℝ) := by
      have h1 : 2 * Real.pi * ((r₁ : ℝ) + 1) / (N : ℝ) ≤ 2 * Real.pi * (r₂ : ℝ) / (N : ℝ) := by
        gcongr
      linarith [show 2 * Real.pi * ((r₁ : ℝ) + 1) / (N : ℝ) =
        2 * Real.pi * (r₁ : ℝ) / (N : ℝ) + 2 * (Real.pi / (N : ℝ)) by ring]
    have h1 := (abs_lt.mp (hε r₁)).2
    have h2 := (abs_lt.mp (hε r₂)).1
    linarith
  · intro r
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
    have hr1 : (r : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast r.isLt
    have hεr := abs_lt.mp (hε r)
    refine ⟨?_, ?_⟩
    · have hnn : 0 ≤ 2 * Real.pi * (r : ℝ) / (N : ℝ) := by positivity
      linarith
    · have hup : 2 * Real.pi * (r : ℝ) / (N : ℝ) ≤ 2 * Real.pi - 2 * (Real.pi / (N : ℝ)) := by
        have h1 : 2 * Real.pi * (r : ℝ) / (N : ℝ) ≤ 2 * Real.pi * ((N : ℝ) - 1) / (N : ℝ) := by
          gcongr; linarith
        have h2 : 2 * Real.pi * ((N : ℝ) - 1) / (N : ℝ) =
            2 * Real.pi - 2 * (Real.pi / (N : ℝ)) := by
          field_simp [hNpos.ne']
        linarith
      linarith

private lemma exists_shift_mem_Ioc (x a : ℝ) :
    ∃ m : ℤ, a < x + (m : ℝ) * (2 * Real.pi) ∧
      x + (m : ℝ) * (2 * Real.pi) ≤ a + 2 * Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  refine ⟨⌊(a - x) / (2 * Real.pi)⌋ + 1, ?_, ?_⟩
  · push_cast
    linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((a - x) / (2 * Real.pi)))]
  · push_cast
    linarith [(le_div_iff₀ h2pi).mp (Int.floor_le ((a - x) / (2 * Real.pi)))]

private lemma exists_shift_mem_Ico (x a : ℝ) :
    ∃ m : ℤ, a ≤ x + (m : ℝ) * (2 * Real.pi) ∧
      x + (m : ℝ) * (2 * Real.pi) < a + 2 * Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  refine ⟨-⌊(x - a) / (2 * Real.pi)⌋, ?_, ?_⟩
  · push_cast
    linarith [(le_div_iff₀ h2pi).mp (Int.floor_le ((x - a) / (2 * Real.pi)))]
  · push_cast
    linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((x - a) / (2 * Real.pi)))]

private lemma cos_sub_le_cos_iff_mem_Icc {δ t : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2 * Real.pi)
    (ht0 : -Real.pi ≤ t) (ht1 : t ≤ Real.pi) :
    Real.cos (t - δ) ≤ Real.cos t ↔ t ∈ Set.Icc (δ / 2 - Real.pi) (δ / 2) := by
  have htrig : Real.cos t - Real.cos (t - δ) =
      2 * Real.sin (δ / 2) * Real.sin (δ / 2 - t) := by
    have hA : Real.cos t = Real.cos (t - δ / 2) * Real.cos (δ / 2) -
        Real.sin (t - δ / 2) * Real.sin (δ / 2) := by
      conv_lhs => rw [show t = (t - δ / 2) + δ / 2 by ring, Real.cos_add]
    have hB : Real.cos (t - δ) = Real.cos (t - δ / 2) * Real.cos (δ / 2) +
        Real.sin (t - δ / 2) * Real.sin (δ / 2) := by
      conv_lhs => rw [show t - δ = (t - δ / 2) - δ / 2 by ring, Real.cos_sub]
    have hS : Real.sin (δ / 2 - t) = -Real.sin (t - δ / 2) := by
      rw [show δ / 2 - t = -(t - δ / 2) by ring, Real.sin_neg]
    rw [hA, hB, hS]; ring
  have hsin_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  constructor
  · intro hle
    have hsin_nn : 0 ≤ Real.sin (δ / 2 - t) := by nlinarith
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have hsp := Real.sin_pos_of_pos_of_lt_pi (x := (δ / 2 - t) - Real.pi)
        (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at hsp; linarith
    · by_contra hlt; push Not at hlt
      have hsp := Real.sin_pos_of_pos_of_lt_pi (x := t - δ / 2) (by linarith) (by linarith)
      have hneg : Real.sin (δ / 2 - t) = -Real.sin (t - δ / 2) := by
        rw [← Real.sin_neg]; congr 1; ring
      linarith
  · rintro ⟨hlo, hhi⟩
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := δ / 2 - t) (by linarith) (by linarith)
    nlinarith

private lemma mem_sphericalVoronoiCell_iff_exists_shift
    {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {Q : Finset UnitSphere2} (hsub : (↑Q : Set UnitSphere2) ⊆ smallCircle φ₀)
    {q : UnitSphere2} (hq : q ∈ Q) (hQ1 : (Q.erase q).Nonempty) :
    ∃ L R : ℝ, R - L < 2 * Real.pi ∧ ∀ x : ℝ,
      spherePoint φ₀ x ∈ Metric.sphericalVoronoiCell Q q ↔
        ∃ m : ℤ, L ≤ x + (m : ℝ) * (2 * Real.pi) ∧ x + (m : ℝ) * (2 * Real.pi) ≤ R := by
  classical
  have hcos_sq : 0 < Real.cos φ₀ ^ 2 :=
    sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hπ⟩)
  have hq_sc : q ∈ smallCircle φ₀ := hsub (Finset.mem_coe.mpr hq)
  rw [smallCircle_def] at hq_sc
  obtain ⟨α, hq_eq⟩ := hq_sc
  have hδ_ex : ∀ q' : UnitSphere2, q' ∈ Q.erase q →
      ∃ δ ∈ Set.Ioo 0 (2 * Real.pi), spherePoint φ₀ (α + δ) = q' := fun q' hq' ↦ by
    have hq'_sc : q' ∈ smallCircle φ₀ :=
      hsub (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hq'))
    rw [smallCircle_def] at hq'_sc
    obtain ⟨β, hβ⟩ := hq'_sc
    obtain ⟨m, hm0, hm1⟩ := exists_shift_mem_Ico (β - α) 0
    set δ := (β - α) + (m : ℝ) * (2 * Real.pi)
    have hpt : spherePoint φ₀ (α + δ) = q' := by
      rw [show α + δ = β + (m : ℝ) * (2 * Real.pi) by ring,
        spherePoint_add_int_mul_two_pi, hβ]
    have hδpos : 0 < δ := lt_of_le_of_ne hm0 fun hzero ↦
      (Finset.mem_erase.mp hq').1 (by rw [← hpt, ← hzero, add_zero, hq_eq])
    exact ⟨δ, ⟨hδpos, by linarith⟩, hpt⟩
  choose δ hδ_mem hδ_eq using hδ_ex
  set E := (Q.erase q).attach
  have hE : E.Nonempty := hQ1.attach
  set L₀ : ℝ := E.sup' hE (fun y ↦ δ y.1 y.2 / 2 - Real.pi)
  set R₀ : ℝ := E.inf' hE (fun y ↦ δ y.1 y.2 / 2)
  have hL_ge : ∀ (q' : UnitSphere2) (hq' : q' ∈ Q.erase q), δ q' hq' / 2 - Real.pi ≤ L₀ :=
    fun q' hq' ↦ Finset.le_sup' (f := fun y : {x // x ∈ Q.erase q} ↦ δ y.1 y.2 / 2 - Real.pi)
      (Finset.mem_attach _ ⟨q', hq'⟩)
  have hR_le : ∀ (q' : UnitSphere2) (hq' : q' ∈ Q.erase q), R₀ ≤ δ q' hq' / 2 :=
    fun q' hq' ↦ Finset.inf'_le (f := fun y : {x // x ∈ Q.erase q} ↦ δ y.1 y.2 / 2)
      (Finset.mem_attach _ ⟨q', hq'⟩)
  have hL_gt : -Real.pi < L₀ := by
    obtain ⟨q', hq'⟩ := hQ1; linarith [hL_ge q' hq', (hδ_mem q' hq').1]
  have hR_lt : R₀ < Real.pi := by
    obtain ⟨q', hq'⟩ := hQ1; linarith [hR_le q' hq', (hδ_mem q' hq').2]
  refine ⟨α + L₀, α + R₀, by linarith, fun x ↦ ?_⟩
  rw [Metric.mem_sphericalVoronoiCell_iff_forall_inner_le hq, ← hq_eq]
  have hcos_iff :
      (∀ y ∈ Q, ⟪(spherePoint φ₀ x : EuclideanSpace ℝ (Fin 3)),
          (y : EuclideanSpace ℝ (Fin 3))⟫ ≤
        ⟪(spherePoint φ₀ x : EuclideanSpace ℝ (Fin 3)),
          (spherePoint φ₀ α : EuclideanSpace ℝ (Fin 3))⟫) ↔
      ∀ (q' : UnitSphere2) (hq' : q' ∈ Q.erase q),
        Real.cos ((x - α) - δ q' hq') ≤ Real.cos (x - α) := by
    refine ⟨fun hall q' hq' ↦ ?_, fun hall y hy ↦ ?_⟩
    · have hle := hall q' (Finset.mem_of_mem_erase hq')
      rw [← hδ_eq q' hq', inner_spherePoint, inner_spherePoint,
        show x - (α + δ q' hq') = (x - α) - δ q' hq' by ring] at hle
      nlinarith
    · by_cases hyq : y = q
      · rw [hyq, ← hq_eq]
      · have hy' : y ∈ Q.erase q := Finset.mem_erase.mpr ⟨hyq, hy⟩
        rw [← hδ_eq y hy', inner_spherePoint, inner_spherePoint,
          show x - (α + δ y hy') = (x - α) - δ y hy' by ring]
        nlinarith [hall y hy']
  rw [hcos_iff]
  constructor
  · intro hall
    obtain ⟨m, hm0, hm1⟩ := exists_shift_mem_Ioc (x - α) (-Real.pi)
    set t := (x - α) + (m : ℝ) * (2 * Real.pi)
    have hmem : ∀ (q' : UnitSphere2) (hq' : q' ∈ Q.erase q),
        t ∈ Set.Icc (δ q' hq' / 2 - Real.pi) (δ q' hq' / 2) := fun q' hq' ↦ by
      rw [← cos_sub_le_cos_iff_mem_Icc (hδ_mem q' hq').1 (hδ_mem q' hq').2
          (le_of_lt hm0) (by linarith),
        show t - δ q' hq' = ((x - α) - δ q' hq') + (m : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
      exact hall q' hq'
    have hLle : L₀ ≤ t := (Finset.sup'_le_iff hE _).mpr fun y _ ↦ (hmem y.1 y.2).1
    have hRge : t ≤ R₀ := (Finset.le_inf'_iff hE _).mpr fun y _ ↦ (hmem y.1 y.2).2
    exact ⟨m, by linarith, by linarith⟩
  · rintro ⟨m, hlo, hhi⟩ q' hq'
    set t := (x - α) + (m : ℝ) * (2 * Real.pi)
    have hcos := (cos_sub_le_cos_iff_mem_Icc (t := t) (hδ_mem q' hq').1 (hδ_mem q' hq').2
      (by linarith) (by linarith)).mpr ⟨by linarith [hL_ge q' hq'], by linarith [hR_le q' hq']⟩
    rwa [show t - δ q' hq' = ((x - α) - δ q' hq') + (m : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi] at hcos

private lemma strictMono_Icc_shift_is_cyclicBlock {N : ℕ} (hN : 0 < N) {a L R : ℝ}
    (hwidth : R - L < 2 * Real.pi) {θ : Fin N → ℝ} (hmono : StrictMono θ)
    (hrange : ∀ r : Fin N, θ r ∈ Set.Ico a (a + 2 * Real.pi)) :
    ∃ start len : ℕ, len ≤ N ∧ ∀ r : Fin N,
      (∃ m : ℤ, L ≤ θ r + (m : ℝ) * (2 * Real.pi) ∧
        θ r + (m : ℝ) * (2 * Real.pi) ≤ R) ↔ r ∈ cyclicBlock N start len hN := by
  classical
  have h2pi : 0 < 2 * Real.pi := by positivity
  by_cases hLR : R < L
  · refine ⟨0, 0, Nat.zero_le N, fun r ↦ ?_⟩
    simp only [cyclicBlock_zero, Finset.notMem_empty, iff_false, not_exists, not_and]
    intro m hm; linarith
  · push Not at hLR
    obtain ⟨k, hk0, hk1⟩ := exists_shift_mem_Ico L a
    set L' : ℝ := L + (k : ℝ) * (2 * Real.pi)
    set R' : ℝ := R + (k : ℝ) * (2 * Real.pi)
    have hshift_iff : ∀ r : Fin N,
        (∃ m : ℤ, L ≤ θ r + (m : ℝ) * (2 * Real.pi) ∧
          θ r + (m : ℝ) * (2 * Real.pi) ≤ R) ↔
        (∃ m : ℤ, L' ≤ θ r + (m : ℝ) * (2 * Real.pi) ∧
          θ r + (m : ℝ) * (2 * Real.pi) ≤ R') := fun r ↦ by
      constructor
      · rintro ⟨m, h1, h2⟩
        refine ⟨m + k, ?_, ?_⟩ <;> [push_cast; push_cast] <;> linarith
      · rintro ⟨m, h1, h2⟩
        refine ⟨m - k, ?_, ?_⟩ <;> [push_cast; push_cast] <;> linarith
    by_cases hwrap : R' < a + 2 * Real.pi
    · have hiff0 : ∀ r : Fin N,
          (∃ m : ℤ, L' ≤ θ r + (m : ℝ) * (2 * Real.pi) ∧
            θ r + (m : ℝ) * (2 * Real.pi) ≤ R') ↔
          (L' ≤ θ r ∧ θ r ≤ R') := fun r ↦ by
        constructor
        · rintro ⟨m, h1, h2⟩
          have hm1 : (m : ℝ) < 1 := by nlinarith [(hrange r).1, (hrange r).2]
          have hm2 : (-1 : ℝ) < (m : ℝ) := by nlinarith [(hrange r).1, (hrange r).2]
          have hm0 : m = 0 := by
            have h1' : m < 1 := by exact_mod_cast hm1
            have h2' : -1 < m := by exact_mod_cast hm2
            omega
          rw [hm0, Int.cast_zero, zero_mul, add_zero] at h1 h2
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨0, by simpa using h1, by simpa using h2⟩
      set S : Finset (Fin N) := Finset.univ.filter (fun r : Fin N ↦ L' ≤ θ r ∧ θ r ≤ R')
      by_cases hS : S.Nonempty
      · set i₁ : Fin N := S.min' hS
        set i₂ : Fin N := S.max' hS
        have hi12 : i₁ ≤ i₂ := Finset.min'_le S i₂ (Finset.max'_mem S hS)
        have hi1_mem : L' ≤ θ i₁ ∧ θ i₁ ≤ R' :=
          (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
        have hi2_mem : L' ≤ θ i₂ ∧ θ i₂ ≤ R' :=
          (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
        refine ⟨i₁.val, i₂.val - i₁.val + 1, by have := i₂.is_lt; omega, fun r ↦ ?_⟩
        rw [hshift_iff r, hiff0 r, mem_cyclicBlock]
        constructor
        · intro hr
          have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
          have hlo : i₁ ≤ r := Finset.min'_le S r hrS
          have hhi : r ≤ i₂ := Finset.le_max' S r hrS
          refine ⟨r.val - i₁.val, by omega, ?_⟩
          rw [show i₁.val + (r.val - i₁.val) = r.val by omega, Nat.mod_eq_of_lt r.is_lt]
        · rintro ⟨j, hj, hmod⟩
          have hltN : i₁.val + j < N := by have := i₂.is_lt; omega
          rw [Nat.mod_eq_of_lt hltN] at hmod
          have hlo : i₁ ≤ r := show i₁.val ≤ r.val by omega
          have hhi : r ≤ i₂ := show r.val ≤ i₂.val by omega
          exact ⟨le_trans hi1_mem.1 (hmono.monotone hlo), le_trans (hmono.monotone hhi) hi2_mem.2⟩
      · refine ⟨0, 0, Nat.zero_le N, fun r ↦ ?_⟩
        rw [hshift_iff r, hiff0 r, cyclicBlock_zero]
        simp only [Finset.notMem_empty, iff_false]
        intro hr
        exact hS ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
    · push Not at hwrap
      have hR'lt : R' - 2 * Real.pi < L' := by linarith
      have hiffW : ∀ r : Fin N,
          (∃ m : ℤ, L' ≤ θ r + (m : ℝ) * (2 * Real.pi) ∧
            θ r + (m : ℝ) * (2 * Real.pi) ≤ R') ↔
          (L' ≤ θ r ∨ θ r ≤ R' - 2 * Real.pi) := fun r ↦ by
        constructor
        · rintro ⟨m, h1, h2⟩
          have hm1 : (m : ℝ) < 2 := by nlinarith [(hrange r).1, (hrange r).2]
          have hm2 : (-1 : ℝ) < (m : ℝ) := by nlinarith [(hrange r).1, (hrange r).2]
          have hcases : m = 0 ∨ m = 1 := by
            have h1' : m < 2 := by exact_mod_cast hm1
            have h2' : -1 < m := by exact_mod_cast hm2
            omega
          rcases hcases with rfl | rfl
          · left; simpa using h1
          · right; push_cast at h2; linarith
        · rintro (h1 | h2)
          · exact ⟨0, by simpa using h1,
              by simp only [Int.cast_zero, zero_mul, add_zero]; linarith [(hrange r).2]⟩
          · exact ⟨1, by push_cast; linarith [(hrange r).1], by push_cast; linarith⟩
      set S₁ : Finset (Fin N) := Finset.univ.filter (fun r : Fin N ↦ L' ≤ θ r)
      set S₂ : Finset (Fin N) := Finset.univ.filter (fun r : Fin N ↦ θ r ≤ R' - 2 * Real.pi)
      set s₁ : ℕ := if h₁ : S₁.Nonempty then (S₁.min' h₁).val else N
      set s₂ : ℕ := if h₂ : S₂.Nonempty then (S₂.max' h₂).val + 1 else 0
      have hs₁_le : s₁ ≤ N := by
        dsimp only [s₁]; split_ifs with h₁
        · exact (S₁.min' h₁).is_lt.le
        · exact le_rfl
      have hs₂_le : s₂ ≤ s₁ := by
        dsimp only [s₁, s₂]; split_ifs with h₂ h₁
        · have hr₂ := (Finset.mem_filter.mp (Finset.max'_mem S₂ h₂)).2
          have hr₁ := (Finset.mem_filter.mp (Finset.min'_mem S₁ h₁)).2
          have hlt : S₂.max' h₂ < S₁.min' h₁ := hmono.lt_iff_lt.mp (by linarith)
          exact hlt
        · exact (S₂.max' h₂).is_lt
        · exact Nat.zero_le _
        · exact Nat.zero_le _
      have hS₁_iff : ∀ r : Fin N, L' ≤ θ r ↔ s₁ ≤ r.val := fun r ↦ by
        dsimp only [s₁]; split_ifs with h₁
        · constructor
          · intro hr
            exact Finset.min'_le S₁ r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
          · intro hr
            have hmin := (Finset.mem_filter.mp (Finset.min'_mem S₁ h₁)).2
            exact le_trans hmin (hmono.monotone (show S₁.min' h₁ ≤ r from hr))
        · refine ⟨fun hr ↦ absurd ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩ h₁,
            fun hr ↦ absurd hr (not_le_of_gt r.is_lt)⟩
      have hS₂_iff : ∀ r : Fin N, θ r ≤ R' - 2 * Real.pi ↔ r.val < s₂ := fun r ↦ by
        dsimp only [s₂]; split_ifs with h₂
        · constructor
          · intro hr
            have hle : r ≤ S₂.max' h₂ :=
              Finset.le_max' S₂ r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
            exact Nat.lt_succ_of_le hle
          · intro hr
            have hmax := (Finset.mem_filter.mp (Finset.max'_mem S₂ h₂)).2
            exact le_trans (hmono.monotone (show r ≤ S₂.max' h₂ from Nat.lt_succ_iff.mp hr)) hmax
        · refine ⟨fun hr ↦ absurd ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩ h₂,
            fun hr ↦ absurd hr (Nat.not_lt_zero _)⟩
      refine ⟨s₁, (N - s₁) + s₂, by omega, fun r ↦ ?_⟩
      rw [hshift_iff r, hiffW r, hS₁_iff r, hS₂_iff r, mem_cyclicBlock]
      constructor
      · rintro (hr | hr)
        · refine ⟨r.val - s₁, by have := r.is_lt; omega, ?_⟩
          rw [show s₁ + (r.val - s₁) = r.val by omega, Nat.mod_eq_of_lt r.is_lt]
        · refine ⟨(N - s₁) + r.val, by omega, ?_⟩
          rw [show s₁ + ((N - s₁) + r.val) = N + r.val by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt r.is_lt]
      · rintro ⟨j, hj, hmod⟩
        by_cases hj1 : j < N - s₁
        · left
          rw [Nat.mod_eq_of_lt (by omega : s₁ + j < N)] at hmod
          omega
        · right
          have hsub : s₁ + j = N + (j - (N - s₁)) := by omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j - (N - s₁) < N)] at hmod
          omega

/-- Voronoi cell contiguity for any strictly monotone sample on a latitude circle
`φ₀ ∈ [0, π / 2)` whose angles lie in a half-open interval of length `2π`: every spherical Voronoi
cell of a codebook `Q ⊆ smallCircle φ₀` intersects the sample in a single cyclic contiguous block.
-/
theorem perturbed_sphericalVoronoiCell_is_cyclicBlock
    {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N : ℕ} (hN : 0 < N) {a : ℝ} {θ : Fin N → ℝ}
    (hmono : StrictMono θ) (hrange : ∀ r : Fin N, θ r ∈ Set.Ico a (a + 2 * Real.pi))
    {Q : Finset UnitSphere2} (hsub : (↑Q : Set UnitSphere2) ⊆ smallCircle φ₀)
    {q : UnitSphere2} (hq : q ∈ Q) :
    ∃ start len : ℕ, len ≤ N ∧ ∀ r : Fin N,
      spherePoint φ₀ (θ r) ∈ Metric.sphericalVoronoiCell Q q ↔
        r ∈ cyclicBlock N start len hN := by
  classical
  by_cases hQ1 : (Q.erase q).Nonempty
  · obtain ⟨L, R, hwidth, hcell⟩ := mem_sphericalVoronoiCell_iff_exists_shift h0 hπ hsub hq hQ1
    obtain ⟨start, len, hlen, hblk⟩ :=
      strictMono_Icc_shift_is_cyclicBlock hN hwidth hmono hrange
    exact ⟨start, len, hlen, fun r ↦ (hcell (θ r)).trans (hblk r)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hQ1
    refine ⟨0, N, le_refl N, fun r ↦ ?_⟩
    rw [cyclicBlock_full]
    simp only [Finset.mem_univ, iff_true]
    rw [Metric.mem_sphericalVoronoiCell_iff_forall_inner_le hq]
    intro y hy
    by_cases hyq : y = q
    · rw [hyq]
    · exact absurd (hQ1 ▸ Finset.mem_erase.mpr ⟨hyq, hy⟩) (Finset.notMem_empty y)

/-- Voronoi cell contiguity for order-preserving perturbations of the uniform `N`-point sample on
a latitude circle `φ₀ ∈ [0, π / 2)`: whenever `|ε r| < π / N` for all `r`, every spherical Voronoi
cell intersects the perturbed sample in a single cyclic contiguous block. -/
theorem perturbed_smallCircle_voronoi_contiguous
    {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N : ℕ} (hN : 0 < N) {ε : Fin N → ℝ} (hε : ∀ r : Fin N, |ε r| < Real.pi / (N : ℝ))
    {Q : Finset UnitSphere2} (hsub : (↑Q : Set UnitSphere2) ⊆ smallCircle φ₀)
    {q : UnitSphere2} (hq : q ∈ Q) :
    ∃ start len : ℕ, len ≤ N ∧ ∀ r : Fin N,
      spherePoint φ₀ (2 * Real.pi * (r : ℝ) / (N : ℝ) + ε r) ∈ Metric.sphericalVoronoiCell Q q ↔
        r ∈ cyclicBlock N start len hN := by
  obtain ⟨hmono, hrange⟩ := perturbed_angles_strictMono hN hε
  exact perturbed_sphericalVoronoiCell_is_cyclicBlock h0 hπ hN hmono hrange hsub hq

/-! ### 3. Perturbed Block Midpoint Optimality and Stability -/

private lemma mean_mem_Icc {s : ℕ} (hs : 1 ≤ s) {a b : ℝ} {α : Fin s → ℝ}
    (hα : ∀ j : Fin s, α j ∈ Set.Icc a b) :
    (1 / (s : ℝ)) * ∑ j : Fin s, α j ∈ Set.Icc a b := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo : (s : ℝ) * a ≤ ∑ j : Fin s, α j := by
    calc (s : ℝ) * a = ∑ _j : Fin s, a := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin s, α j := Finset.sum_le_sum fun j _ ↦ (hα j).1
  have hhi : ∑ j : Fin s, α j ≤ (s : ℝ) * b := by
    calc ∑ j : Fin s, α j ≤ ∑ _j : Fin s, b := Finset.sum_le_sum fun j _ ↦ (hα j).2
      _ = (s : ℝ) * b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨?_, ?_⟩
  · calc a = (1 / (s : ℝ)) * ((s : ℝ) * a) := by field_simp [hs_pos.ne']
      _ ≤ (1 / (s : ℝ)) * ∑ j : Fin s, α j := mul_le_mul_of_nonneg_left hlo (by positivity)
  · calc (1 / (s : ℝ)) * ∑ j : Fin s, α j ≤ (1 / (s : ℝ)) * ((s : ℝ) * b) :=
          mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = b := by field_simp [hs_pos.ne']

private lemma sum_sq_sub_eq_add_mul_sq {s : ℕ} (hs : 1 ≤ s) (α : Fin s → ℝ) (θ : ℝ) :
    let μ : ℝ := (1 / (s : ℝ)) * ∑ j : Fin s, α j
    ∑ j : Fin s, (α j - θ) ^ 2 =
      ∑ j : Fin s, (α j - μ) ^ 2 + (s : ℝ) * (θ - μ) ^ 2 := by
  intro μ
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzero : ∑ j : Fin s, (α j - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp only [μ]
    field_simp [hs0]
    ring
  have hexp : ∀ j : Fin s, (α j - θ) ^ 2 =
      (α j - μ) ^ 2 + 2 * (μ - θ) * (α j - μ) + (θ - μ) ^ 2 := fun j ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Along the equator (`φ₀ = 0`), for any perturbed block `α : Fin s → ℝ` (`1 ≤ s`) contained in
an interval `[a, b]` of span `b - a ≤ π`, the arithmetic mean `μ = (1 / s) ∑ α_j` lies in `[a, b]`
and is the unique minimizer of `θ ↦ ∑ j, σ(0, α_j - θ)²` on `[a, b]`. -/
theorem equator_perturbed_block_unique_min {s : ℕ} (hs : 1 ≤ s) {a b : ℝ} (hab : b - a ≤ Real.pi)
    {α : Fin s → ℝ} (hα : ∀ j : Fin s, α j ∈ Set.Icc a b) :
    let μ : ℝ := (1 / (s : ℝ)) * ∑ j : Fin s, α j
    μ ∈ Set.Icc a b ∧
      (∀ θ ∈ Set.Icc a b,
        ∑ j : Fin s, sigma 0 (α j - μ) ^ 2 ≤ ∑ j : Fin s, sigma 0 (α j - θ) ^ 2) ∧
      (∀ θ ∈ Set.Icc a b,
        ∑ j : Fin s, sigma 0 (α j - θ) ^ 2 = ∑ j : Fin s, sigma 0 (α j - μ) ^ 2 ↔ θ = μ) := by
  intro μ
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hμ : μ ∈ Set.Icc a b := mean_mem_Icc hs hα
  have hsig : ∀ θ ∈ Set.Icc a b,
      ∑ j : Fin s, sigma 0 (α j - θ) ^ 2 = ∑ j : Fin s, (α j - θ) ^ 2 := fun θ hθ ↦ by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlo : -Real.pi ≤ α j - θ := by linarith [(hα j).1, hθ.2]
    have hhi : α j - θ ≤ Real.pi := by linarith [(hα j).2, hθ.1]
    rw [sigma_zero_left hlo hhi, sq_abs]
  refine ⟨hμ, fun θ hθ ↦ ?_, fun θ hθ ↦ ?_⟩
  · rw [hsig μ hμ, hsig θ hθ, sum_sq_sub_eq_add_mul_sq hs α θ]
    have : 0 ≤ (s : ℝ) * (θ - μ) ^ 2 := by positivity
    linarith
  · rw [hsig θ hθ, hsig μ hμ, sum_sq_sub_eq_add_mul_sq hs α θ]
    constructor
    · intro hEq
      have hsq : (θ - μ) ^ 2 = 0 := by nlinarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · intro hEq
      rw [hEq]; ring

/-- Quantitative proximity to the perturbed midpoint on a small circle: for `φ₀ ∈ [0, π / 2)` and
any block `α : Fin s → ℝ` (`1 ≤ s`) in `[a, b]` with `b - a ≤ L ≤ π`, every minimizer
`θ_star ∈ [a, b]` of `θ ↦ ∑ j, σ(φ₀, α_j - θ)²` on `[a, b]` satisfies
`(θ_star - (1 / s) ∑ α_j)² ≤ L⁴ / 12`. -/
theorem smallCircle_perturbed_block_midpoint_bound
    {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {s : ℕ} (hs : 1 ≤ s) {a b L : ℝ} (hab : b - a ≤ L) (hL : L ≤ Real.pi)
    {α : Fin s → ℝ} (hα : ∀ j : Fin s, α j ∈ Set.Icc a b)
    {θ_star : ℝ} (hθ : θ_star ∈ Set.Icc a b)
    (hmin : ∀ θ ∈ Set.Icc a b,
      ∑ j : Fin s, sigma φ₀ (α j - θ_star) ^ 2 ≤ ∑ j : Fin s, sigma φ₀ (α j - θ) ^ 2) :
    (θ_star - (1 / (s : ℝ)) * ∑ j : Fin s, α j) ^ 2 ≤ L ^ 4 / 12 := by
  set μ : ℝ := (1 / (s : ℝ)) * ∑ j : Fin s, α j
  have hμ : μ ∈ Set.Icc a b := mean_mem_Icc hs hα
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < Real.cos φ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hπ⟩
  have hc2_pos : 0 < Real.cos φ₀ ^ 2 := sq_pos_of_pos hc_pos
  have hlower :
      Real.cos φ₀ ^ 2 * (∑ j : Fin s, (α j - θ_star) ^ 2) -
          (s : ℝ) * ((Real.cos φ₀ ^ 2 / 12) * L ^ 4) ≤
        ∑ j : Fin s, sigma φ₀ (α j - θ_star) ^ 2 := by
    have hterm : ∀ j : Fin s,
        Real.cos φ₀ ^ 2 * (α j - θ_star) ^ 2 - (Real.cos φ₀ ^ 2 / 12) * L ^ 4 ≤
          sigma φ₀ (α j - θ_star) ^ 2 := fun j ↦ by
      have hlo : -Real.pi ≤ α j - θ_star := by linarith [(hα j).1, hθ.2]
      have hhi : α j - θ_star ≤ Real.pi := by linarith [(hα j).2, hθ.1]
      have hb := (cos_sq_mul_sq_sub_sigma_sq_le h0 hπ.le hlo hhi).2
      have habs : |α j - θ_star| ≤ L :=
        abs_le.mpr ⟨by linarith [(hα j).1, hθ.2], by linarith [(hα j).2, hθ.1]⟩
      have hpow4 : (α j - θ_star) ^ 4 ≤ L ^ 4 := by
        calc (α j - θ_star) ^ 4 = |α j - θ_star| ^ 4 := by
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
          _ ≤ L ^ 4 := pow_le_pow_left₀ (abs_nonneg _) habs 4
      have hmul : (Real.cos φ₀ ^ 2 / 12) * (α j - θ_star) ^ 4 ≤
          (Real.cos φ₀ ^ 2 / 12) * L ^ 4 :=
        mul_le_mul_of_nonneg_left hpow4 (by positivity)
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm j
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    exact hsum
  have hupper :
      ∑ j : Fin s, sigma φ₀ (α j - μ) ^ 2 ≤
        Real.cos φ₀ ^ 2 * (∑ j : Fin s, (α j - μ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hlo : -Real.pi ≤ α j - μ := by linarith [(hα j).1, hμ.2]
    have hhi : α j - μ ≤ Real.pi := by linarith [(hα j).2, hμ.1]
    have hb := (cos_sq_mul_sq_sub_sigma_sq_le h0 hπ.le hlo hhi).1
    linarith
  have hopt := hmin μ hμ
  have hquad := sum_sq_sub_eq_add_mul_sq hs α θ_star
  have hcs_pos : 0 < Real.cos φ₀ ^ 2 * (s : ℝ) := mul_pos hc2_pos hs_pos
  have hineq : Real.cos φ₀ ^ 2 * (s : ℝ) * (θ_star - μ) ^ 2 ≤
      Real.cos φ₀ ^ 2 * (s : ℝ) * (L ^ 4 / 12) := by
    nlinarith
  exact le_of_mul_le_mul_left hineq hcs_pos

private lemma abs_sigma_sub_sigma_le (φ₀ u v : ℝ) :
    |sigma φ₀ u - sigma φ₀ v| ≤ |u - v| := by
  have h1 : sigma φ₀ u = Metric.sphericalDist (spherePoint φ₀ u) (spherePoint φ₀ 0) := by
    rw [sphericalDist_spherePoint_same_lat, sub_zero]
  have h2 : sigma φ₀ v = Metric.sphericalDist (spherePoint φ₀ v) (spherePoint φ₀ 0) := by
    rw [sphericalDist_spherePoint_same_lat, sub_zero]
  have htri : |sigma φ₀ u - sigma φ₀ v| ≤
      Metric.sphericalDist (spherePoint φ₀ u) (spherePoint φ₀ v) := by
    rw [h1, h2, abs_le]
    refine ⟨?_, ?_⟩
    · have htri1 :=
        Metric.sphericalDist_triangle (spherePoint φ₀ v) (spherePoint φ₀ u) (spherePoint φ₀ 0)
      rw [Metric.sphericalDist_comm (spherePoint φ₀ v) (spherePoint φ₀ u)] at htri1
      linarith
    · have htri2 :=
        Metric.sphericalDist_triangle (spherePoint φ₀ u) (spherePoint φ₀ v) (spherePoint φ₀ 0)
      linarith
  rw [sphericalDist_spherePoint_same_lat] at htri
  exact le_trans htri (sigma_le_abs_any φ₀ (u - v))

/-- `ε-δ` stability of global small-circle block minimizers: for any `φ₀ ∈ [0, π / 2)`, proper
contiguous block `1 ≤ s < N`, starting longitude `θ₀`, and tolerance `η > 0`, sufficiently small
longitudinal perturbations keep every global minimizer of the perturbed block distortion within
circular distance `η` of the perturbed block midpoint. -/
theorem smallCircle_perturbed_block_minimizer_tendsto
    {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N s : ℕ} (hs1 : 1 ≤ s) (hsN : s < N) (θ₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ε : Fin s → ℝ, (∀ j : Fin s, |ε j| < δ) →
      ∀ θ_star : ℝ,
        (∀ θ : ℝ,
          ∑ j : Fin s, sigma φ₀ (θ₀ + (j : ℝ) * (2 * Real.pi / (N : ℝ)) + ε j - θ_star) ^ 2 ≤
            ∑ j : Fin s, sigma φ₀ (θ₀ + (j : ℝ) * (2 * Real.pi / (N : ℝ)) + ε j - θ) ^ 2) →
        circleDist θ_star
          (θ₀ + ((s : ℝ) - 1) / 2 * (2 * Real.pi / (N : ℝ)) +
            (1 / (s : ℝ)) * ∑ j : Fin s, ε j) < η := by
  by_cases hηπ : Real.pi < η
  · refine ⟨1, zero_lt_one, fun _ _ _ _ ↦ lt_of_le_of_lt (circleDist_le_pi _ _) hηπ⟩
  · push Not at hηπ
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    set Δ : ℝ := 2 * Real.pi / (N : ℝ)
    set μ₀ : ℝ := θ₀ + ((s : ℝ) - 1) / 2 * Δ
    let F₀ : ℝ → ℝ := fun θ ↦ ∑ j : Fin s, sigma φ₀ (θ₀ + (j : ℝ) * Δ - θ) ^ 2
    let K : Set ℝ :=
      Set.Icc (μ₀ - Real.pi) (μ₀ - η / 2) ∪ Set.Icc (μ₀ + η / 2) (μ₀ + Real.pi)
    have hK_compact : IsCompact K := isCompact_Icc.union isCompact_Icc
    have hK_ne : K.Nonempty := ⟨μ₀ + Real.pi, Or.inr ⟨by linarith, le_rfl⟩⟩
    have hF₀_cont : Continuous F₀ := by
      change Continuous fun θ : ℝ ↦ ∑ j ∈ (Finset.univ : Finset (Fin s)),
        sigma φ₀ (θ₀ + (j : ℝ) * Δ - θ) ^ 2
      exact Finset.induction_on (Finset.univ : Finset (Fin s)) (by simp [continuous_const])
        fun a S ha ih ↦ by
          simp_rw [Finset.sum_insert ha]
          exact (((continuous_sigma φ₀).comp (continuous_const.sub continuous_id)).pow 2).add ih
    obtain ⟨θ_min, hθ_min_K, hθ_min_isMin⟩ :=
      hK_compact.exists_isMinOn hK_ne hF₀_cont.continuousOn
    have hF₀_μ₀ : F₀ μ₀ = smallCircleBlockDist φ₀ Δ s :=
      (smallCircle_midpoint_eq_iff h0 hπ hs1 hsN θ₀ μ₀).mpr ⟨0, by simp [μ₀, Δ]⟩
    have hle_min : F₀ μ₀ ≤ F₀ θ_min :=
      hF₀_μ₀.symm ▸ smallCircle_midpoint_le h0 hπ hs1 hsN.le θ₀ θ_min
    have hne_min : F₀ θ_min ≠ F₀ μ₀ := by
      intro hEq
      rw [hF₀_μ₀] at hEq
      obtain ⟨k, hk⟩ := (smallCircle_midpoint_eq_iff h0 hπ hs1 hsN θ₀ θ_min).mp hEq
      have hk' : θ_min - μ₀ = (k : ℝ) * (2 * Real.pi) := hk
      have h2pi : 0 < 2 * Real.pi := by positivity
      rcases hθ_min_K with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · have hk1 : (k : ℝ) < 0 := by nlinarith
        have hk2 : (-1 : ℝ) < (k : ℝ) := by nlinarith
        have hk1' : k < 0 := by exact_mod_cast hk1
        have hk2' : -1 < k := by exact_mod_cast hk2
        omega
      · have hk1 : (0 : ℝ) < (k : ℝ) := by nlinarith
        have hk2 : (k : ℝ) < 1 := by nlinarith
        have hk1' : 0 < k := by exact_mod_cast hk1
        have hk2' : k < 1 := by exact_mod_cast hk2
        omega
    set gap : ℝ := F₀ θ_min - F₀ μ₀
    have hgap : 0 < gap := sub_pos.mpr (lt_of_le_of_ne hle_min hne_min.symm)
    set δ : ℝ := min (η / 2) (gap / (4 * Real.pi * (s : ℝ) + 1))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    refine ⟨δ, hδ_pos, fun ε hε θ_star hmin ↦ ?_⟩
    let Fε : ℝ → ℝ := fun θ ↦ ∑ j : Fin s, sigma φ₀ (θ₀ + (j : ℝ) * Δ + ε j - θ) ^ 2
    have hpert : ∀ θ : ℝ, |Fε θ - F₀ θ| ≤ 2 * Real.pi * (s : ℝ) * δ := fun θ ↦ by
      have hdiff_eq : Fε θ - F₀ θ = ∑ j : Fin s,
          (sigma φ₀ (θ₀ + (j : ℝ) * Δ + ε j - θ) ^ 2 -
            sigma φ₀ (θ₀ + (j : ℝ) * Δ - θ) ^ 2) := by
        simp only [Fε, F₀, Finset.sum_sub_distrib]
      rw [hdiff_eq]
      calc |∑ j : Fin s, (sigma φ₀ (θ₀ + (j : ℝ) * Δ + ε j - θ) ^ 2 -
              sigma φ₀ (θ₀ + (j : ℝ) * Δ - θ) ^ 2)|
          ≤ ∑ j : Fin s, |sigma φ₀ (θ₀ + (j : ℝ) * Δ + ε j - θ) ^ 2 -
              sigma φ₀ (θ₀ + (j : ℝ) * Δ - θ) ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin s, (2 * Real.pi * δ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            set u : ℝ := θ₀ + (j : ℝ) * Δ + ε j - θ
            set v : ℝ := θ₀ + (j : ℝ) * Δ - θ
            have h1 : |sigma φ₀ u - sigma φ₀ v| ≤ δ := by
              have hsub : u - v = ε j := by simp only [u, v]; ring
              exact le_trans (abs_sigma_sub_sigma_le φ₀ u v) (hsub ▸ (hε j).le)
            have hnn : 0 ≤ sigma φ₀ u + sigma φ₀ v :=
              add_nonneg (sigma_nonneg φ₀ u) (sigma_nonneg φ₀ v)
            have hle2π : sigma φ₀ u + sigma φ₀ v ≤ 2 * Real.pi := by
              linarith [sigma_le_pi φ₀ u, sigma_le_pi φ₀ v]
            calc |sigma φ₀ u ^ 2 - sigma φ₀ v ^ 2|
                = |(sigma φ₀ u - sigma φ₀ v) * (sigma φ₀ u + sigma φ₀ v)| := by ring_nf
              _ = |sigma φ₀ u - sigma φ₀ v| * |sigma φ₀ u + sigma φ₀ v| := abs_mul _ _
              _ = |sigma φ₀ u - sigma φ₀ v| * (sigma φ₀ u + sigma φ₀ v) := by
                  rw [abs_of_nonneg hnn]
              _ ≤ δ * (2 * Real.pi) := mul_le_mul h1 hle2π hnn hδ_pos.le
              _ = 2 * Real.pi * δ := by ring
        _ = 2 * Real.pi * (s : ℝ) * δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    obtain ⟨k, hk0, hk1⟩ := exists_shift_mem_Ioc θ_star (μ₀ - Real.pi)
    set θ₁ : ℝ := θ_star + (k : ℝ) * (2 * Real.pi)
    have hθ₁_Fε : Fε θ₁ = Fε θ_star := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have harg : θ₀ + (j : ℝ) * Δ + ε j - θ₁ =
          (θ₀ + (j : ℝ) * Δ + ε j - θ_star) + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
        simp only [θ₁, Int.cast_neg]; ring
      rw [harg, sigma_add_int_mul_two_pi]
    have h4δ_lt : 4 * Real.pi * (s : ℝ) * δ < gap := by
      have hden : 0 < 4 * Real.pi * (s : ℝ) + 1 := by positivity
      have hle_gap : (4 * Real.pi * (s : ℝ) + 1) * δ ≤ gap := by
        calc (4 * Real.pi * (s : ℝ) + 1) * δ
            ≤ (4 * Real.pi * (s : ℝ) + 1) * (gap / (4 * Real.pi * (s : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hden.le
          _ = gap := mul_div_cancel₀ gap hden.ne'
      linarith
    have hF₀_lt : F₀ θ₁ < F₀ θ_min := by
      have hp1 := (abs_le.mp (hpert θ₁)).1
      have hp2 := (abs_le.mp (hpert μ₀)).2
      have hopt : Fε θ_star ≤ Fε μ₀ := hmin μ₀
      linarith
    have hnotK : θ₁ ∉ K := fun hmem ↦ not_le_of_gt hF₀_lt (hθ_min_isMin hmem)
    have hθ₁_close : |θ₁ - μ₀| < η / 2 := by
      rw [abs_lt]
      refine ⟨?_, ?_⟩
      · by_contra hle; push Not at hle
        exact hnotK (Or.inl ⟨by linarith, by linarith⟩)
      · by_contra hle; push Not at hle
        exact hnotK (Or.inr ⟨by linarith, by linarith⟩)
    have havg_close : |(1 / (s : ℝ)) * ∑ j : Fin s, ε j| < η / 2 := by
      have hne_fin : (Finset.univ : Finset (Fin s)).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hsum_lt : |∑ j : Fin s, ε j| < (s : ℝ) * δ := by
        calc |∑ j : Fin s, ε j| ≤ ∑ j : Fin s, |ε j| := Finset.abs_sum_le_sum_abs _ _
          _ < ∑ _j : Fin s, δ := Finset.sum_lt_sum_of_nonempty hne_fin fun j _ ↦ hε j
          _ = (s : ℝ) * δ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hs_pos)]
      have hlt_δ : (1 / (s : ℝ)) * |∑ j : Fin s, ε j| < δ := by
        calc (1 / (s : ℝ)) * |∑ j : Fin s, ε j| < (1 / (s : ℝ)) * ((s : ℝ) * δ) :=
              mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr hs_pos)
          _ = δ := by field_simp [hs_pos.ne']
      exact lt_of_lt_of_le hlt_δ (min_le_left _ _)
    calc circleDist θ_star (μ₀ + (1 / (s : ℝ)) * ∑ j : Fin s, ε j)
        = circleDist θ₁ (μ₀ + (1 / (s : ℝ)) * ∑ j : Fin s, ε j) :=
          (circleDist_add_int_mul_two_pi_left θ_star _ k).symm
      _ ≤ |θ₁ - (μ₀ + (1 / (s : ℝ)) * ∑ j : Fin s, ε j)| := circleDist_le_abs _ _
      _ = |(θ₁ - μ₀) - (1 / (s : ℝ)) * ∑ j : Fin s, ε j| := by congr 1; ring
      _ ≤ |θ₁ - μ₀| + |(1 / (s : ℝ)) * ∑ j : Fin s, ε j| := abs_sub _ _
      _ < η / 2 + η / 2 := add_lt_add hθ₁_close havg_close
      _ = η := by ring

end

end

end Papers.arxiv_2605_00006
