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
public import Mathlib.Analysis.Asymptotics.Defs

import Papers.arxiv_2605_00006.SigmaProperties
import Papers.arxiv_2605_00006.BlockEngine
import Papers.arxiv_2605_00006.SmallCircleOptimality

/-!
# Exact Quantization Errors, Bounds, and Asymptotics for Models II and III

This module establishes the circle-constrained optimal quantization errors, attaining regular
codebooks, geometric symmetry and non-crossing properties, global two-sided bounds, latitude
monotonicity, repaired large-`k` asymptotics, and explicit numerical examples for Models II and
III of `arXiv:2605.00006` (`Revisioin2.tex`), proved under
standard Lean axioms.

## Main declarations

- **Model III (one small circle at latitude `φ₀ ∈ [0, π / 2)`)**:
  - `modelIII_nondivisible_exact`, `modelIII_nondivisible_exists_optimal`: exact circle-constrained
    quantization error and existence of an attaining codebook for general `N, n ≥ 1`.
  - `smallCircleRegularCodebook`, `modelIII_divisible_exact`,
    `modelIII_divisible_optimal_codebook`: exact divisible-case formula and explicit attaining
    regular `n`-gon codebook.
  - `modelIII_zero_lat_eq_modelI`, `modelIII_divisible_global_bounds`,
    `modelIII_divisible_asym_bounds`, `modelIII_strictAnti_latitude`: reduction to the equator at
    `φ₀ = 0`, global curvature bounds, uniform small-angle estimate, and strict decrease in
    latitude.
- **Model II (two small circles at latitudes `±φ₀`)**:
  - `reflectXY`, `twoCircleSample_antipodal_iff`, `twoCircleSample_neg_lat_symm`: equatorial-plane
    reflection symmetry for all `M` and exact characterization of antipodal invariance (`Even M`).
  - `sphericalDist_same_lat_lt_opp_lat`, `sphericalDist_neg_lat_lt_opp_lat`,
    `modelII_no_cross_circle_of_gt_pi_div_four`, `smallCircleBlockDist_full_avg_le`: strict
    same-circle preference and no-cross-circle Voronoi separation for `φ₀ ∈ (π / 4, π / 2)`.
  - `modelII_divisible_exact`, `modelII_nocross_exists_optimal`: exact circle-constrained error
    for `n = 2k` with `k ∣ M` and existence of an optimal non-crossing codebook (antipodally
    symmetric whenever `Even M`).
  - `modelII_divisible_global_bounds`, `modelII_divisible_asym_bounds`,
    `modelII_large_k_asymptotic`: global bounds and uniform `O(k⁻⁴)` large-`k` asymptotic.
  - `modelII_example_24_6`, `smallCircleBlockDist_example_24_6_explicit`: explicit `M = 24, n = 6`
    evaluation.

## Source correspondence

- `\label{thm:onecircle}` (Section 6.3, `Revisioin2.tex:1545-1572`): `modelIII_divisible_exact`,
  `modelIII_nondivisible_exact`, `modelIII_nondivisible_exists_optimal`,
  `modelIII_divisible_optimal_codebook`.
- Reduction to Model I (`Revisioin2.tex:1574-1580`): `modelIII_zero_lat_eq_modelI`.
- `\label{prop:smallcircle-global}` (`Revisioin2.tex:1582-1605`):
  `modelIII_divisible_global_bounds`.
- `\label{prop:smallcircle-asym}` (`Revisioin2.tex:1607-1617`):
  `modelIII_divisible_asym_bounds`.
- Section 6.4 latitude monotonicity (`Revisioin2.tex:1645-1704`): `modelIII_strictAnti_latitude`.
- Section 5.1 antipodal symmetry (`Revisioin2.tex:906`, repaired): `twoCircleSample_antipodal_iff`,
  `twoCircleSample_neg_lat_symm`.
- `\label{prop:nocross1}` (Section 5.3, `Revisioin2.tex:1057-1088`, repaired for
  `φ₀ ∈ (π / 4, π / 2)`): `modelII_no_cross_circle_of_gt_pi_div_four`,
  `modelII_nocross_exists_optimal`.
- `\label{thm:II-divisible}` (Section 5.4, `Revisioin2.tex:1108-1122`, repaired for
  `φ₀ ∈ (π / 4, π / 2)`): `modelII_divisible_exact`.
- `\label{lem:BoundsBlock}`, and Section 5.5 `\label{eq:5.7.8-fixed}`
  (`Revisioin2.tex:1149-1375`, repaired): `modelII_divisible_global_bounds`,
  `modelII_divisible_asym_bounds`, `modelII_large_k_asymptotic`.
- Examples C.2 and C.3 (`Revisioin2.tex:2468-2513`): `modelII_example_24_6`,
  `smallCircleBlockDist_example_24_6_explicit`.
-/

namespace Papers.arxiv_2605_00006

open scoped RealInnerProductSpace

noncomputable section

public section

/-! ### Part A: Model III — One Small Circle at Latitude `φ₀` -/

private lemma smallCircleBlockDist_isStrictlyDiscreteConvexOn {φ₀ : ℝ} (h0 : 0 ≤ φ₀)
    (hπ : φ₀ < Real.pi / 2) (N : ℕ) :
    IsStrictlyDiscreteConvexOn (smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ))) N :=
  (isStrictlyDiscreteConvexOn_iff _ _).mpr fun _ hs1 hsN ↦
    smallCircleBlockDist_strict_discrete_convex h0 hπ hs1 hsN

private lemma smallCircle_nonempty (φ₀ : ℝ) : (smallCircle φ₀).Nonempty :=
  ⟨spherePoint φ₀ 0, spherePoint_mem_smallCircle φ₀ 0⟩

private lemma padBlockSizes_sum {m n : ℕ} (hmn : m ≤ n) (len : Fin m → ℕ)
    (f : ℕ → ℝ) (hf0 : f 0 = 0) :
    ∑ r : Fin n, f (if h : (r : ℕ) < m then len ⟨r, h⟩ else 0) = ∑ i : Fin m, f (len i) := by
  set s : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ (r : ℕ) < m)
  have hsub : ∑ r : Fin n, f (if h : (r : ℕ) < m then len ⟨r, h⟩ else 0) =
      ∑ r ∈ s, f (if h : (r : ℕ) < m then len ⟨r, h⟩ else 0) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp [hr, hf0]
  rw [hsub]
  symm
  exact Finset.sum_nbij (fun i : Fin m ↦ ⟨i, by omega⟩)
    (fun i _ ↦ by simp [s, i.is_lt])
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
    (fun r hr ↦ ⟨⟨r, (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2⟩,
      Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
    (fun i _ ↦ by simp [i.is_lt])

private lemma card_filter_lt_fin {n r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r)).card = r := by
  have hbij : (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r)).card =
      (Finset.univ : Finset (Fin r)).card := by
    symm
    refine Finset.card_bij (fun i _ ↦ ⟨(i : ℕ), by omega⟩)
      (fun i _ ↦ by simp [i.is_lt])
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
      (fun k hk ↦ ⟨⟨(k : ℕ), (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  simpa using hbij

private lemma card_filter_not_lt_fin {n r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < r)).card = n - r := by
  have hbij : (Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < r)).card =
      (Finset.univ : Finset (Fin (n - r))).card := by
    symm
    refine Finset.card_bij (fun i _ ↦ ⟨r + (i : ℕ), by omega⟩)
      (fun i _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨⟨(k : ℕ) - r, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
  simpa using hbij

private lemma balancedBlockSizes_cost_sum {N n : ℕ} (hn : 1 ≤ n) (S : ℕ → ℝ) :
    ∑ i : Fin n, S (if (i : ℕ) < N % n then N / n + 1 else N / n) =
      ((n - N % n : ℕ) : ℝ) * S (N / n) + ((N % n : ℕ) : ℝ) * S (N / n + 1) := by
  have hmod : N % n ≤ n := (Nat.mod_lt N (by omega)).le
  have h1 : (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < N % n)).card = N % n :=
    card_filter_lt_fin hmod
  have h2 : (Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < N % n)).card = n - N % n :=
    card_filter_not_lt_fin hmod
  simp_rw [apply_ite S, Finset.sum_ite, Finset.sum_const, h1, h2, nsmul_eq_mul]
  ring

private lemma balancedBlockSizes_sum {N n : ℕ} (hn : 1 ≤ n) :
    ∑ i : Fin n, (if (i : ℕ) < N % n then N / n + 1 else N / n) = N := by
  have hR := balancedBlockSizes_cost_sum (N := N) hn (fun x : ℕ ↦ (x : ℝ))
  simp only [← Nat.cast_sum] at hR
  have hmod : N % n ≤ n := (Nat.mod_lt N (by omega)).le
  have hdiv := Nat.div_add_mod N n
  have hnat : ((n - N % n : ℕ) : ℝ) * ((N / n : ℕ) : ℝ) +
      ((N % n : ℕ) : ℝ) * ((N / n + 1 : ℕ) : ℝ) = (N : ℝ) := by
    rw [Nat.cast_sub hmod, Nat.cast_add, Nat.cast_one]
    have hdivR : (n : ℝ) * ((N / n : ℕ) : ℝ) + ((N % n : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast hdiv
    linarith
  exact_mod_cast hR.trans hnat

private lemma modelIII_discreteDistortion_ge {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) {Q : Finset UnitSphere2}
    (hQ : Q.Nonempty) (hcard : Q.card ≤ n) (hsub : (↑Q : Set UnitSphere2) ⊆ smallCircle φ₀) :
    (1 / (N : ℝ)) *
      (((n - N % n : ℕ) : ℝ) * smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) (N / n) +
        ((N % n : ℕ) : ℝ) * smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) (N / n + 1)) ≤
      discreteDistortion (smallCircleSample φ₀ N) Q := by
  obtain ⟨m, start, len, θ, _, hm_card, hlen1, hlen_sum, _, _, _, hdist⟩ :=
    exists_cyclicBlock_partition_discreteDistortion h0 hπ (by omega : 0 < N) hQ hsub
  have hmn : m ≤ n := le_trans hm_card hcard
  rw [hdist]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let b : Fin n → ℕ := fun r ↦ if h : (r : ℕ) < m then len ⟨r, h⟩ else 0
  have hb_sum : ∑ r : Fin n, b r = N := by
    have hR := padBlockSizes_sum hmn len (fun x : ℕ ↦ (x : ℝ)) Nat.cast_zero
    simp only [← Nat.cast_sum] at hR
    have hnat : ∑ r : Fin n, b r = ∑ i : Fin m, len i := by exact_mod_cast hR
    rw [hnat, hlen_sum]
  have hsmooth := smoothing_min_sum hn (smallCircleBlockDist_isStrictlyDiscreteConvexOn h0 hπ N)
    b hb_sum
  have hpad := padBlockSizes_sum hmn len
    (smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ))) (smallCircleBlockDist_zero _ _)
  have hmid : ∑ i : Fin m, smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) (len i) ≤
      ∑ i : Fin m, ∑ j : Fin (len i),
        sigma φ₀ (2 * Real.pi * ((start i + (j : ℕ) : ℕ) : ℝ) / (N : ℝ) - θ i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlenN : len i ≤ N := by
      rw [← hlen_sum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hm := smallCircle_midpoint_le h0 hπ (hlen1 i) hlenN
      (2 * Real.pi * (start i : ℝ) / (N : ℝ)) (θ i)
    exact hm.trans_eq (Finset.sum_congr rfl fun j _ ↦ by congr 2; push_cast; ring)
  exact hsmooth.trans (hpad.symm ▸ hmid)

/-- Exact circle-constrained quantization error on a single small circle at latitude
`φ₀ ∈ [0, π / 2)` for arbitrary `N, n ≥ 1` (general non-divisible case). -/
theorem modelIII_nondivisible_exact {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    constrainedQuantError (smallCircle φ₀) (smallCircleSample φ₀ N) n =
      (1 / (N : ℝ)) *
        (((n - N % n : ℕ) : ℝ) * smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) (N / n) +
          ((N % n : ℕ) : ℝ) * smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) (N / n + 1)) := by
  apply le_antisymm
  · let len : Fin n → ℕ := fun i ↦ if (i : ℕ) < N % n then N / n + 1 else N / n
    obtain ⟨Q, hQ, hcard, hsub, hdist⟩ := exists_codebook_le_sum_smallCircleBlockDist φ₀
      (by omega : 0 < N) hn le_rfl len (balancedBlockSizes_sum hn)
    have hcost := balancedBlockSizes_cost_sum (N := N) hn
      (smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)))
    exact (constrainedQuantError_le hQ hcard hsub).trans (hcost ▸ hdist)
  · exact le_constrainedQuantError (smallCircle_nonempty φ₀) hn fun Q hQ hcard hsub ↦
      modelIII_discreteDistortion_ge h0 hπ hN hn hQ hcard hsub

/-- Existence of a circle-constrained optimal codebook on a single small circle at latitude
`φ₀ ∈ [0, π / 2)` for all `N, n ≥ 1`. -/
theorem modelIII_nondivisible_exists_optimal {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    ∃ Q : Finset UnitSphere2,
      Q.Nonempty ∧ Q.card ≤ n ∧ (↑Q : Set UnitSphere2) ⊆ smallCircle φ₀ ∧
      discreteDistortion (smallCircleSample φ₀ N) Q =
        constrainedQuantError (smallCircle φ₀) (smallCircleSample φ₀ N) n := by
  let len : Fin n → ℕ := fun i ↦ if (i : ℕ) < N % n then N / n + 1 else N / n
  obtain ⟨Q, hQ, hcard, hsub, hdist⟩ := exists_codebook_le_sum_smallCircleBlockDist φ₀
    (by omega : 0 < N) hn le_rfl len (balancedBlockSizes_sum hn)
  have hcost := balancedBlockSizes_cost_sum (N := N) hn
    (smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)))
  refine ⟨Q, hQ, hcard, hsub, le_antisymm ?_ (constrainedQuantError_le hQ hcard hsub)⟩
  rw [modelIII_nondivisible_exact h0 hπ hN hn]
  exact hcost ▸ hdist

/-- Exact circle-constrained quantization error on a single small circle in the divisible case
`n ∣ N`. -/
theorem modelIII_divisible_exact {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hdvd : n ∣ N) :
    constrainedQuantError (smallCircle φ₀) (smallCircleSample φ₀ N) n =
      ((n : ℝ) / (N : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) (N / n) := by
  rw [modelIII_nondivisible_exact h0 hπ hN hn, Nat.mod_eq_zero_of_dvd hdvd]
  simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero]
  ring

/-- Regular `n`-point midpoint codebook on the small circle at latitude `φ₀` with longitudinal
phase shift `θ₀` for a uniform `N`-point sample. -/
def smallCircleRegularCodebook (φ₀ : ℝ) (N n : ℕ) (θ₀ : ℝ) : Finset UnitSphere2 :=
  @Finset.image _ _ (Classical.decEq _)
    (fun i : Fin n ↦
      spherePoint φ₀
        (θ₀ + ((i : ℝ) * ((N / n : ℕ) : ℝ) + (((N / n : ℕ) : ℝ) - 1) / 2) *
          (2 * Real.pi / (N : ℝ))))
    Finset.univ

lemma smallCircleRegularCodebook_def (φ₀ : ℝ) (N n : ℕ) (θ₀ : ℝ) :
    smallCircleRegularCodebook φ₀ N n θ₀ =
      @Finset.image _ _ (Classical.decEq _)
        (fun i : Fin n ↦
          spherePoint φ₀
            (θ₀ + ((i : ℝ) * ((N / n : ℕ) : ℝ) + (((N / n : ℕ) : ℝ) - 1) / 2) *
              (2 * Real.pi / (N : ℝ))))
        Finset.univ := by
  rfl

/-- Membership characterization for `smallCircleRegularCodebook`. -/
@[simp]
theorem mem_smallCircleRegularCodebook {φ₀ : ℝ} {N n : ℕ} {θ₀ : ℝ} {p : UnitSphere2} :
    p ∈ smallCircleRegularCodebook φ₀ N n θ₀ ↔
      ∃ i : Fin n,
        spherePoint φ₀
          (θ₀ + ((i : ℝ) * ((N / n : ℕ) : ℝ) + (((N / n : ℕ) : ℝ) - 1) / 2) *
            (2 * Real.pi / (N : ℝ))) = p := by
  rw [smallCircleRegularCodebook_def, @Finset.mem_image _ _ (Classical.decEq _)]
  simp

/-- The regular `n`-point codebook on `smallCircle φ₀` is nonempty whenever `1 ≤ n`. -/
theorem smallCircleRegularCodebook_nonempty (φ₀ : ℝ) (N : ℕ) {n : ℕ} (hn : 1 ≤ n) (θ₀ : ℝ) :
    (smallCircleRegularCodebook φ₀ N n θ₀).Nonempty :=
  ⟨_, mem_smallCircleRegularCodebook.mpr ⟨⟨0, by omega⟩, rfl⟩⟩

/-- Every point of `smallCircleRegularCodebook` lies on `smallCircle φ₀`. -/
theorem smallCircleRegularCodebook_subset (φ₀ : ℝ) (N n : ℕ) (θ₀ : ℝ) :
    (↑(smallCircleRegularCodebook φ₀ N n θ₀) : Set UnitSphere2) ⊆ smallCircle φ₀ := by
  intro p hp
  obtain ⟨i, rfl⟩ := mem_smallCircleRegularCodebook.mp (Finset.mem_coe.mp hp)
  exact spherePoint_mem_smallCircle φ₀ _

/-- In the divisible case `n ∣ N` at non-polar latitude (`cos φ₀ ≠ 0`), `smallCircleRegularCodebook`
has exact cardinality `n`. -/
theorem smallCircleRegularCodebook_card {φ₀ : ℝ} (hcos : Real.cos φ₀ ≠ 0)
    {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hdvd : n ∣ N) (θ₀ : ℝ) :
    (smallCircleRegularCodebook φ₀ N n θ₀).card = n := by
  let f : Fin n → UnitSphere2 := fun i ↦
    spherePoint φ₀
      (θ₀ + ((i : ℝ) * ((N / n : ℕ) : ℝ) + (((N / n : ℕ) : ℝ) - 1) / 2) *
        (2 * Real.pi / (N : ℝ)))
  have hinj : Function.Injective f := by
    intro i₁ i₂ heq
    obtain ⟨q, hq⟩ := (spherePoint_eq_iff hcos).mp heq
    have hmul : (n : ℝ) * ((N / n : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hm_pos : (0 : ℝ) < ((N / n : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h1 : ((i₁ : ℝ) - (i₂ : ℝ)) * ((N / n : ℕ) : ℝ) / (N : ℝ) * (2 * Real.pi) =
        (q : ℝ) * (2 * Real.pi) := by
      calc ((i₁ : ℝ) - (i₂ : ℝ)) * ((N / n : ℕ) : ℝ) / (N : ℝ) * (2 * Real.pi)
          = (θ₀ + ((i₁ : ℝ) * ((N / n : ℕ) : ℝ) + (((N / n : ℕ) : ℝ) - 1) / 2) *
              (2 * Real.pi / (N : ℝ))) -
            (θ₀ + ((i₂ : ℝ) * ((N / n : ℕ) : ℝ) + (((N / n : ℕ) : ℝ) - 1) / 2) *
              (2 * Real.pi / (N : ℝ))) := by ring
        _ = (q : ℝ) * (2 * Real.pi) := hq
    have h2 : ((i₁ : ℝ) - (i₂ : ℝ)) * ((N / n : ℕ) : ℝ) =
        ((q : ℝ) * (n : ℝ)) * ((N / n : ℕ) : ℝ) := by
      have h3 := (div_eq_iff hN_pos.ne').mp (mul_right_cancel₀ hpi.ne' h1)
      rw [h3, ← hmul]; ring
    have hint : (i₁ : ℤ) - (i₂ : ℤ) = q * (n : ℤ) := by
      exact_mod_cast mul_right_cancel₀ hm_pos.ne' h2
    have h1lt := i₁.is_lt
    have h2lt := i₂.is_lt
    have hq0 : q = 0 := by
      by_contra hqne
      rcases lt_or_gt_of_ne hqne with hlt | hgt
      · have : q * (n : ℤ) ≤ -(n : ℤ) := by nlinarith
        omega
      · have : (n : ℤ) ≤ q * (n : ℤ) := by nlinarith
        omega
    rw [hq0, zero_mul] at hint
    exact Fin.ext (by omega)
  have hbij : (smallCircleRegularCodebook φ₀ N n θ₀).card =
      (Finset.univ : Finset (Fin n)).card := by
    symm
    refine Finset.card_bij (fun i _ ↦ f i)
      (fun i _ ↦ mem_smallCircleRegularCodebook.mpr ⟨i, rfl⟩)
      (fun _ _ _ _ h ↦ hinj h)
      (fun p hp ↦ by
        obtain ⟨i, rfl⟩ := mem_smallCircleRegularCodebook.mp hp
        exact ⟨i, Finset.mem_univ i, rfl⟩)
  simpa using hbij

private lemma regularCodebook_discreteDistortion_le (φ₀ : ℝ) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) (hdvd : n ∣ N) (s : ℕ) :
    discreteDistortion (smallCircleSample φ₀ N)
        (smallCircleRegularCodebook φ₀ N n ((s : ℝ) * (2 * Real.pi / (N : ℝ)))) ≤
      ((n : ℝ) / (N : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) (N / n) := by
  classical
  have hN0 : 0 < N := by omega
  set m : ℕ := N / n
  have hnm : n * m = N := Nat.mul_div_cancel' hdvd
  let start : Fin n → ℕ := fun i ↦ s + (i : ℕ) * m
  let len : Fin n → ℕ := fun _ ↦ m
  have hlen_le : ∀ i : Fin n, len i ≤ N := fun _ ↦ Nat.div_le_self N n
  have hdisj : ∀ i j : Fin n, i ≠ j →
      Disjoint (cyclicBlock N (start i) (len i) hN0)
        (cyclicBlock N (start j) (len j) hN0) := fun i j hij ↦ by
    rw [Finset.disjoint_left]
    intro r hri hrj
    obtain ⟨ji, hji, hei⟩ := mem_cyclicBlock.mp hri
    obtain ⟨jj, hjj, hej⟩ := mem_cyclicBlock.mp hrj
    dsimp only [len] at hji hjj
    have hmod : s + ((i : ℕ) * m + ji) ≡ s + ((j : ℕ) * m + jj) [MOD N] := by
      change (s + ((i : ℕ) * m + ji)) % N = (s + ((j : ℕ) * m + jj)) % N
      simpa only [start, Nat.add_assoc] using hei.trans hej.symm
    have hmod' : (i : ℕ) * m + ji ≡ (j : ℕ) * m + jj [MOD N] :=
      Nat.ModEq.add_left_cancel' s hmod
    have hlti : (i : ℕ) * m + ji < N := by
      calc (i : ℕ) * m + ji < (i : ℕ) * m + m := by omega
        _ = ((i : ℕ) + 1) * m := by ring
        _ ≤ n * m := Nat.mul_le_mul_right m i.is_lt
        _ = N := hnm
    have hltj : (j : ℕ) * m + jj < N := by
      calc (j : ℕ) * m + jj < (j : ℕ) * m + m := by omega
        _ = ((j : ℕ) + 1) * m := by ring
        _ ≤ n * m := Nat.mul_le_mul_right m j.is_lt
        _ = N := hnm
    have heq : (i : ℕ) * m + ji = (j : ℕ) * m + jj := by
      change ((i : ℕ) * m + ji) % N = ((j : ℕ) * m + jj) % N at hmod'
      rwa [Nat.mod_eq_of_lt hlti, Nat.mod_eq_of_lt hltj] at hmod'
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hN0 hdvd) (by omega)
    have hdiv_eq : (m * (i : ℕ) + ji) / m = (m * (j : ℕ) + jj) / m := by
      rw [Nat.mul_comm m (i : ℕ), Nat.mul_comm m (j : ℕ), heq]
    rw [Nat.mul_add_div hm_pos, Nat.mul_add_div hm_pos,
      Nat.div_eq_of_lt hji, Nat.div_eq_of_lt hjj, add_zero, add_zero] at hdiv_eq
    exact hij (Fin.ext hdiv_eq)
  have hcover : Finset.univ.biUnion (fun i : Fin n ↦ cyclicBlock N (start i) (len i) hN0) =
      Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion fun i _ j _ hij ↦ hdisj i j hij, Fintype.card_fin,
      Finset.sum_congr rfl fun i _ ↦ card_cyclicBlock hN0 (hlen_le i)]
    simp [len, hnm]
  have hmid := discreteDistortion_midpointCodebook_le φ₀ hN0 hn le_rfl start len hlen_le hdisj
    hcover
  have hQ_eq : (Finset.univ.image fun i : Fin n ↦
      spherePoint φ₀ (((start i : ℝ) + ((len i : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ)))) =
      smallCircleRegularCodebook φ₀ N n ((s : ℝ) * (2 * Real.pi / (N : ℝ))) := by
    ext p
    rw [mem_smallCircleRegularCodebook, Finset.mem_image]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact ⟨i, by congr 1; simp only [start, len, m, Nat.cast_add, Nat.cast_mul]; ring⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, Finset.mem_univ i,
        by congr 1; simp only [start, len, m, Nat.cast_add, Nat.cast_mul]; ring⟩
  have hdist := hmid.2.2.2
  rw [hQ_eq] at hdist
  refine hdist.trans_eq ?_
  simp only [len, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- In the divisible case `n ∣ N`, the regular `n`-point midpoint codebook shifted by any sample
step `s` attains the exact circle-constrained quantization error on `smallCircle φ₀`. -/
theorem modelIII_divisible_optimal_codebook {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hdvd : n ∣ N) (s : ℕ) :
    let Q := smallCircleRegularCodebook φ₀ N n ((s : ℝ) * (2 * Real.pi / (N : ℝ)))
    Q.Nonempty ∧ Q.card = n ∧ (↑Q : Set UnitSphere2) ⊆ smallCircle φ₀ ∧
      discreteDistortion (smallCircleSample φ₀ N) Q =
        constrainedQuantError (smallCircle φ₀) (smallCircleSample φ₀ N) n := by
  intro Q
  have hcos : Real.cos φ₀ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩).ne'
  have hne : Q.Nonempty := smallCircleRegularCodebook_nonempty φ₀ N hn _
  have hcard : Q.card = n := smallCircleRegularCodebook_card hcos hN hn hdvd _
  have hsub : (↑Q : Set UnitSphere2) ⊆ smallCircle φ₀ :=
    smallCircleRegularCodebook_subset φ₀ N n _
  refine ⟨hne, hcard, hsub, le_antisymm ?_ (constrainedQuantError_le hne hcard.le hsub)⟩
  rw [modelIII_divisible_exact h0 hπ hN hn hdvd]
  exact regularCodebook_discreteDistortion_le φ₀ hN hn hdvd s

/-- At zero latitude `φ₀ = 0`, the single-small-circle quantization problem coincides identically
with the equatorial quantization problem. -/
theorem modelIII_zero_lat_eq_modelI (N n : ℕ) :
    constrainedQuantError (smallCircle 0) (smallCircleSample 0 N) n =
      constrainedQuantError equator (equatorSample N) n := by
  have hs : smallCircleSample 0 N = equatorSample N :=
    funext fun k ↦ by rw [smallCircleSample_def, equatorSample_def]
  rw [equator_def, hs]

/-- Global two-sided curvature bounds for the divisible single-small-circle quantization error. -/
theorem modelIII_divisible_global_bounds {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N n : ℕ} (hn : 1 ≤ n) (hdvd : n ∣ N) (hm : 2 ≤ N / n) :
    (4 / Real.pi ^ 2) * Real.cos φ₀ ^ 2 *
        ((Real.pi ^ 2 / (3 * (N : ℝ) ^ 2)) * (((N : ℝ) / (n : ℝ)) ^ 2 - 1)) ≤
      constrainedQuantError (smallCircle φ₀) (smallCircleSample φ₀ N) n ∧
    constrainedQuantError (smallCircle φ₀) (smallCircleSample φ₀ N) n ≤
      Real.cos φ₀ ^ 2 *
        ((Real.pi ^ 2 / (3 * (N : ℝ) ^ 2)) * (((N : ℝ) / (n : ℝ)) ^ 2 - 1)) := by
  have hnm : n * (N / n) = N := Nat.mul_div_cancel' hdvd
  have hN : 1 ≤ N := by nlinarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdiv_cast : ((N / n : ℕ) : ℝ) = (N : ℝ) / (n : ℝ) := Nat.cast_div hdvd hn_pos.ne'
  have hb := smallCircleBlockDist_global_bounds_div h0 hπ hm (Nat.div_le_self N n)
  rw [modelIII_divisible_exact h0 hπ hN hn hdvd]
  have hcoeff : (1 / ((N / n : ℕ) : ℝ)) = (n : ℝ) / (N : ℝ) := by
    rw [hdiv_cast]; field_simp [hN_pos.ne', hn_pos.ne']
  have hlead : (2 * Real.pi / (N : ℝ)) ^ 2 / 12 * (((N / n : ℕ) : ℝ) ^ 2 - 1) =
      (Real.pi ^ 2 / (3 * (N : ℝ) ^ 2)) * (((N : ℝ) / (n : ℝ)) ^ 2 - 1) := by
    rw [hdiv_cast]; ring
  rw [hcoeff, hlead] at hb
  exact ⟨hb.1, hb.2.1⟩

/-- Uniform small-angle remainder bound for the divisible single-small-circle quantization error. -/
theorem modelIII_divisible_asym_bounds {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N n : ℕ} (hn : 1 ≤ n) (hdvd : n ∣ N) (hm : 2 ≤ N / n) :
    0 ≤ Real.cos φ₀ ^ 2 *
          ((Real.pi ^ 2 / (3 * (n : ℝ) ^ 2)) - Real.pi ^ 2 / (3 * (N : ℝ) ^ 2)) -
        constrainedQuantError (smallCircle φ₀) (smallCircleSample φ₀ N) n ∧
    Real.cos φ₀ ^ 2 *
          ((Real.pi ^ 2 / (3 * (n : ℝ) ^ 2)) - Real.pi ^ 2 / (3 * (N : ℝ) ^ 2)) -
        constrainedQuantError (smallCircle φ₀) (smallCircleSample φ₀ N) n ≤
      Real.cos φ₀ ^ 2 * Real.pi ^ 4 / (12 * (n : ℝ) ^ 4) := by
  have hnm : n * (N / n) = N := Nat.mul_div_cancel' hdvd
  have hN : 1 ≤ N := by nlinarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdiv_cast : ((N / n : ℕ) : ℝ) = (N : ℝ) / (n : ℝ) := Nat.cast_div hdvd hn_pos.ne'
  have hΔ_pos : 0 < 2 * Real.pi / (N : ℝ) := by positivity
  have hspan : (((N / n : ℕ) : ℝ) - 1) * |2 * Real.pi / (N : ℝ)| ≤ 2 * Real.pi := by
    rw [abs_of_pos hΔ_pos]
    have hle : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N n
    calc (((N / n : ℕ) : ℝ) - 1) * (2 * Real.pi / (N : ℝ))
        ≤ (N : ℝ) * (2 * Real.pi / (N : ℝ)) := by gcongr; linarith
      _ = 2 * Real.pi := mul_div_cancel₀ _ hN_pos.ne'
  have hb := smallCircleBlockDist_asym_bounds h0 hπ.le hm hspan
  rw [modelIII_divisible_exact h0 hπ hN hn hdvd]
  have hcoeff : (1 / ((N / n : ℕ) : ℝ)) = (n : ℝ) / (N : ℝ) := by
    rw [hdiv_cast]; field_simp [hN_pos.ne', hn_pos.ne']
  have hlead : Real.cos φ₀ ^ 2 * ((2 * Real.pi / (N : ℝ)) ^ 2 / 12 * (((N / n : ℕ) : ℝ) ^ 2 - 1)) =
      Real.cos φ₀ ^ 2 * (Real.pi ^ 2 / (3 * (n : ℝ) ^ 2) - Real.pi ^ 2 / (3 * (N : ℝ) ^ 2)) := by
    rw [hdiv_cast]; field_simp [hN_pos.ne', hn_pos.ne']; ring
  have hrem : (Real.cos φ₀ ^ 2 / 192) * ((2 * Real.pi / (N : ℝ)) ^ 4 * ((N / n : ℕ) : ℝ) ^ 4) =
      Real.cos φ₀ ^ 2 * Real.pi ^ 4 / (12 * (n : ℝ) ^ 4) := by
    rw [hdiv_cast]; field_simp [hN_pos.ne', hn_pos.ne']; ring
  rw [hcoeff, hlead, hrem] at hb
  exact hb

private lemma centered_offset_abs_le_pi {N s : ℕ} (hsN : s ≤ N) (hN : 0 < N) (j : Fin s) :
    |((j : ℝ) - ((s : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ))| ≤ Real.pi := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hj1 : ((j : ℕ) : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast (j.isLt : (j : ℕ) + 1 ≤ s)
  have h1 : |(j : ℝ) - ((s : ℝ) - 1) / 2| ≤ ((s : ℝ) - 1) / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hsN_r : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsN
  have hΔ_nn : 0 ≤ 2 * Real.pi / (N : ℝ) := by positivity
  calc |((j : ℝ) - ((s : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ))|
      = |(j : ℝ) - ((s : ℝ) - 1) / 2| * (2 * Real.pi / (N : ℝ)) := by
          rw [abs_mul, abs_of_nonneg hΔ_nn]
    _ ≤ (((s : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ)) := by gcongr
    _ ≤ ((N : ℝ) / 2) * (2 * Real.pi / (N : ℝ)) := by gcongr; linarith
    _ = Real.pi := by field_simp [hN_pos.ne']

private lemma sigma_eq_sigma_abs (φ t : ℝ) : sigma φ t = sigma φ |t| := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, sigma_neg_right]

private lemma smallCircleBlockDist_strictAnti_lat {φ₁ φ₂ : ℝ} (h0 : 0 ≤ φ₁) (h12 : φ₁ < φ₂)
    (hπ : φ₂ < Real.pi / 2) {N s : ℕ} (hs : 2 ≤ s) (hsN : s ≤ N) :
    smallCircleBlockDist φ₂ (2 * Real.pi / (N : ℝ)) s <
      smallCircleBlockDist φ₁ (2 * Real.pi / (N : ℝ)) s := by
  have hN0 : 0 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  rw [smallCircleBlockDist_def, smallCircleBlockDist_def]
  have hterm_le : ∀ j : Fin s,
      sigma φ₂ (((j : ℝ) - ((s : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ))) ^ 2 ≤
        sigma φ₁ (((j : ℝ) - ((s : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ))) ^ 2 := fun j ↦ by
    rw [sigma_eq_sigma_abs φ₂, sigma_eq_sigma_abs φ₁]
    rcases eq_or_lt_of_le (abs_nonneg (((j : ℝ) - ((s : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ))))
      with ht0 | ht_pos
    · rw [← ht0, sigma_zero_right, sigma_zero_right]
    · have hlt := strictAntiOn_sigma_left ht_pos (centered_offset_abs_le_pi hsN hN0 j)
        ⟨h0, by linarith⟩ ⟨by linarith, hπ.le⟩ h12
      exact (pow_lt_pow_left₀ hlt (sigma_nonneg φ₂ _) two_ne_zero).le
  refine Finset.sum_lt_sum (fun j _ ↦ hterm_le j) ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
  set t₀ : ℝ := (((s : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ))
  have hs_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hsN_r : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsN
  have ht0_pos : 0 < t₀ := by
    have : (0 : ℝ) < ((s : ℝ) - 1) / 2 := by linarith
    positivity
  have ht0_le : t₀ ≤ Real.pi := by
    calc (((s : ℝ) - 1) / 2) * (2 * Real.pi / (N : ℝ))
        ≤ ((N : ℝ) / 2) * (2 * Real.pi / (N : ℝ)) := by gcongr; linarith
      _ = Real.pi := by field_simp [hN_pos.ne']
  have harg : ((((⟨0, by omega⟩ : Fin s) : ℝ) - ((s : ℝ) - 1) / 2) *
      (2 * Real.pi / (N : ℝ))) = -t₀ := by simp [t₀]
  rw [harg, sigma_neg_right, sigma_neg_right]
  exact pow_lt_pow_left₀
    (strictAntiOn_sigma_left ht0_pos ht0_le ⟨h0, by linarith⟩ ⟨by linarith, hπ.le⟩ h12)
    (sigma_nonneg φ₂ t₀) two_ne_zero

private lemma smallCircleBlockDist_anti_lat {φ₁ φ₂ : ℝ} (h0 : 0 ≤ φ₁) (h12 : φ₁ < φ₂)
    (hπ : φ₂ < Real.pi / 2) {N s : ℕ} (hsN : s ≤ N) :
    smallCircleBlockDist φ₂ (2 * Real.pi / (N : ℝ)) s ≤
      smallCircleBlockDist φ₁ (2 * Real.pi / (N : ℝ)) s := by
  by_cases hs : 2 ≤ s
  · exact (smallCircleBlockDist_strictAnti_lat h0 h12 hπ hs hsN).le
  · have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl <;> simp

/-- Strict monotonicity in latitude: for `0 ≤ φ₁ < φ₂ < π / 2` and `1 ≤ n < N`, the
circle-constrained quantization error strictly decreases as the latitude circle moves toward the
pole. -/
theorem modelIII_strictAnti_latitude {φ₁ φ₂ : ℝ} (h0 : 0 ≤ φ₁) (h12 : φ₁ < φ₂)
    (hπ : φ₂ < Real.pi / 2) {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N) :
    constrainedQuantError (smallCircle φ₂) (smallCircleSample φ₂ N) n <
      constrainedQuantError (smallCircle φ₁) (smallCircleSample φ₁ N) n := by
  have hN : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < 1 / (N : ℝ) := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    positivity
  rw [modelIII_nondivisible_exact (by linarith) hπ hN hn,
    modelIII_nondivisible_exact h0 (by linarith) hN hn]
  refine mul_lt_mul_of_pos_left ?_ hN_pos
  have hq_le : N / n ≤ N := Nat.div_le_self N n
  by_cases hr : N % n = 0
  · rw [hr]
    simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero]
    have hq2 : 2 ≤ N / n := by
      have hdiv := Nat.div_add_mod N n
      rw [hr, add_zero] at hdiv
      have := Nat.lt_of_mul_lt_mul_left (show n * 1 < n * (N / n) by omega)
      omega
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact mul_lt_mul_of_pos_left (smallCircleBlockDist_strictAnti_lat h0 h12 hπ hq2 hq_le) hn_r
  · have hr_pos : 0 < N % n := Nat.pos_of_ne_zero hr
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have : n = 1 := by omega
      subst this
      exact hr (Nat.mod_one N)
    have hq1 : 1 ≤ N / n := Nat.div_pos hnN.le (by omega)
    have hq1_le : N / n + 1 ≤ N := by
      have hdiv := Nat.div_add_mod N n
      nlinarith
    have h1 : ((n - N % n : ℕ) : ℝ) * smallCircleBlockDist φ₂ (2 * Real.pi / (N : ℝ)) (N / n) ≤
        ((n - N % n : ℕ) : ℝ) * smallCircleBlockDist φ₁ (2 * Real.pi / (N : ℝ)) (N / n) :=
      mul_le_mul_of_nonneg_left (smallCircleBlockDist_anti_lat h0 h12 hπ hq_le) (Nat.cast_nonneg _)
    have hr_r : (0 : ℝ) < ((N % n : ℕ) : ℝ) := by exact_mod_cast hr_pos
    have h2 : ((N % n : ℕ) : ℝ) * smallCircleBlockDist φ₂ (2 * Real.pi / (N : ℝ)) (N / n + 1) <
        ((N % n : ℕ) : ℝ) * smallCircleBlockDist φ₁ (2 * Real.pi / (N : ℝ)) (N / n + 1) :=
      mul_lt_mul_of_pos_left
        (smallCircleBlockDist_strictAnti_lat h0 h12 hπ (by omega) hq1_le) hr_r
    linarith

/-! ### Part B: Model II — Two Small Circles at Latitudes `±φ₀` -/

/-- Reflection of `S^2` across the equatorial `xy`-plane, negating latitude (`z ↦ -z`). -/
def reflectXY (p : UnitSphere2) : UnitSphere2 :=
  ⟨WithLp.toLp 2 ![
    (p : EuclideanSpace ℝ (Fin 3)) 0,
    (p : EuclideanSpace ℝ (Fin 3)) 1,
    -((p : EuclideanSpace ℝ (Fin 3)) 2)], by
    have hp : ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      have hp' := p.2
      simp only [Metric.mem_sphere, dist_zero_right] at hp'
      exact hp'
    have hsq : (p : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
        (p : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
        (p : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
      have h1 : ‖(p : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by rw [hp, one_pow]
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at h1
      simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h1
      linarith [sq ((p : EuclideanSpace ℝ (Fin 3)) 0),
        sq ((p : EuclideanSpace ℝ (Fin 3)) 1), sq ((p : EuclideanSpace ℝ (Fin 3)) 2)]
    rw [Metric.mem_sphere, dist_zero_right]
    set v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![
      (p : EuclideanSpace ℝ (Fin 3)) 0,
      (p : EuclideanSpace ℝ (Fin 3)) 1,
      -((p : EuclideanSpace ℝ (Fin 3)) 2)]
    have hv : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination hsq
    nlinarith [norm_nonneg v]⟩

lemma reflectXY_def (p : UnitSphere2) :
    ((reflectXY p : UnitSphere2) : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![
        (p : EuclideanSpace ℝ (Fin 3)) 0,
        (p : EuclideanSpace ℝ (Fin 3)) 1,
        -((p : EuclideanSpace ℝ (Fin 3)) 2)] := by
  rfl

/-- Action of `reflectXY` on parametrized spherical coordinates negates latitude. -/
@[simp]
theorem reflectXY_spherePoint (φ θ : ℝ) :
    reflectXY (spherePoint φ θ) = spherePoint (-φ) θ := by
  apply Subtype.ext; ext i
  fin_cases i <;> simp [reflectXY_def, sphereVec_def, Real.cos_neg, Real.sin_neg]

/-- `reflectXY` is an involution on `S^2`. -/
@[simp]
theorem reflectXY_reflectXY (p : UnitSphere2) : reflectXY (reflectXY p) = p := by
  apply Subtype.ext; ext i
  fin_cases i <;> simp [reflectXY_def]

/-- `reflectXY` preserves geodesic distance on `S^2`. -/
theorem sphericalDist_reflectXY (p q : UnitSphere2) :
    Metric.sphericalDist (reflectXY p) (reflectXY q) = Metric.sphericalDist p q := by
  rw [Metric.sphericalDist_def, Metric.sphericalDist_def]
  congr 1
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, reflectXY_def, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma smallCircle_disjoint_neg {φ₀ : ℝ} (h0 : 0 < φ₀) (hπ : φ₀ < Real.pi / 2) :
    Disjoint (smallCircle φ₀) (smallCircle (-φ₀)) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  rw [smallCircle_def] at hp1 hp2
  obtain ⟨θ₁, rfl⟩ := hp1
  obtain ⟨θ₂, hθ₂⟩ := hp2
  have hz := congr_arg (fun q : UnitSphere2 ↦ (q : EuclideanSpace ℝ (Fin 3)) 2) hθ₂
  simp only [coe_spherePoint, sphereVec_two, Real.sin_neg] at hz
  have hsin : 0 < Real.sin φ₀ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  linarith

/-- Equatorial-plane reflection (`z ↦ -z`) always maps the northern sample `X⁺` bijectively onto
the southern sample `X⁻` for every latitude `φ₀` and every sample size `M`. -/
theorem twoCircleSample_neg_lat_symm (φ₀ : ℝ) (M : ℕ) :
    Set.BijOn reflectXY
      (Set.range (smallCircleSample φ₀ M))
      (Set.range (smallCircleSample (-φ₀) M)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨k, by rw [smallCircleSample_def, smallCircleSample_def, reflectXY_spherePoint]⟩
  · intro x _ y _ hxy
    have := congr_arg reflectXY hxy
    simpa only [reflectXY_reflectXY] using this
  · rintro _ ⟨k, rfl⟩
    exact ⟨smallCircleSample φ₀ M k, ⟨k, rfl⟩, by
      rw [smallCircleSample_def, smallCircleSample_def, reflectXY_spherePoint]⟩

private lemma spherePoint_half_turn_mod {φ : ℝ} {M r : ℕ} (hM : 1 ≤ M) (hMr : M = r + r) (a : ℕ) :
    spherePoint φ (2 * Real.pi * (a : ℝ) / (M : ℝ) + Real.pi) =
      spherePoint φ (2 * Real.pi * (((a + r) % M : ℕ) : ℝ) / (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMrR : (M : ℝ) = 2 * (r : ℝ) := by exact_mod_cast (show M = 2 * r by omega)
  set j : ℕ := (a + r) % M
  set q : ℕ := (a + r) / M
  have har : (a : ℝ) + (r : ℝ) = (j : ℝ) + (q : ℝ) * (M : ℝ) := by
    have hnat : a + r = j + q * M := by
      calc a + r = M * q + j := (Nat.div_add_mod (a + r) M).symm
        _ = j + q * M := by ring
    exact_mod_cast hnat
  have hang : 2 * Real.pi * (a : ℝ) / (M : ℝ) + Real.pi =
      2 * Real.pi * (j : ℝ) / (M : ℝ) + ((q : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    have h1 : 2 * Real.pi * (a : ℝ) / (M : ℝ) + Real.pi =
        2 * Real.pi * ((a : ℝ) + (r : ℝ)) / (M : ℝ) := by
      field_simp [hM_pos.ne']
      linarith [hMrR]
    rw [h1, har]
    field_simp [hM_pos.ne']
  rw [hang, spherePoint_add_int_mul_two_pi]

/-- Antipodal invariance characterization for the two-circle sample: the support of
`twoCircleSample φ₀ M` is invariant under `x ↦ -x` if and only if `M` is even. -/
theorem twoCircleSample_antipodal_iff {φ₀ : ℝ} (h0 : 0 < φ₀) (hπ : φ₀ < Real.pi / 2)
    {M : ℕ} (hM : 1 ≤ M) :
    (∀ p ∈ Set.range (twoCircleSample φ₀ M), -p ∈ Set.range (twoCircleSample φ₀ M)) ↔
      Even M := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hcos : Real.cos (-φ₀) ≠ 0 := by
    rw [Real.cos_neg]; exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩).ne'
  constructor
  · intro hant
    have hp0 : spherePoint φ₀ 0 ∈ Set.range (twoCircleSample φ₀ M) := by
      refine ⟨⟨0, by omega⟩, ?_⟩
      rw [twoCircleSample_def]
      simp [show (0 : ℕ) < M by omega]
    obtain ⟨k, hk⟩ := hant _ hp0
    rw [neg_spherePoint, zero_add, twoCircleSample_def] at hk
    by_cases hlt : (k : ℕ) < M
    · simp only [hlt, ↓reduceIte] at hk
      exact absurd (spherePoint_mem_smallCircle (-φ₀) Real.pi)
        (Set.disjoint_left.mp (smallCircle_disjoint_neg h0 hπ)
          (hk ▸ spherePoint_mem_smallCircle φ₀ _))
    · simp only [hlt, ↓reduceIte] at hk
      obtain ⟨m, hm⟩ := (spherePoint_eq_iff hcos).mp hk
      set j : ℕ := (k : ℕ) - M
      have h1 : (2 * Real.pi * (j : ℝ) / (M : ℝ) - Real.pi) * (M : ℝ) =
          ((m : ℝ) * (2 * Real.pi)) * (M : ℝ) := by rw [hm]
      field_simp [hM_pos.ne'] at h1
      have hint : 2 * (j : ℤ) - (M : ℤ) = 2 * m * (M : ℤ) := by
        exact_mod_cast (show 2 * (j : ℝ) - (M : ℝ) = 2 * (m : ℝ) * (M : ℝ) by
          linear_combination h1)
      have hdvd2 : (2 : ℤ) ∣ (M : ℤ) := ⟨(j : ℤ) - m * (M : ℤ), by linarith⟩
      exact even_iff_two_dvd.mpr (by exact_mod_cast hdvd2)
  · rintro ⟨r, hr⟩ _ ⟨k, rfl⟩
    rw [twoCircleSample_def]
    by_cases hlt : (k : ℕ) < M
    · simp only [hlt, ↓reduceIte]
      rw [neg_spherePoint, spherePoint_half_turn_mod hM hr]
      have hlt' := Nat.mod_lt ((k : ℕ) + r) (by omega : 0 < M)
      refine ⟨⟨M + ((k : ℕ) + r) % M, by omega⟩, ?_⟩
      rw [twoCircleSample_def]
      simp only [show ¬ M + ((k : ℕ) + r) % M < M by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    · simp only [hlt, ↓reduceIte]
      rw [neg_spherePoint, neg_neg, spherePoint_half_turn_mod hM hr]
      have hlt' := Nat.mod_lt ((k : ℕ) - M + r) (by omega : 0 < M)
      refine ⟨⟨((k : ℕ) - M + r) % M, by omega⟩, ?_⟩
      rw [twoCircleSample_def]
      simp only [hlt', ↓reduceIte]

/-- Whenever `π / 4 < φ₀ < π / 2`, every point on `smallCircle φ₀` is strictly closer to every
point on `smallCircle φ₀` than to any point on `smallCircle (-φ₀)`. -/
theorem sphericalDist_same_lat_lt_opp_lat {φ₀ : ℝ} (hlo : Real.pi / 4 < φ₀)
    (hhi : φ₀ < Real.pi / 2) (θ₁ θ₂ θ₃ : ℝ) :
    Metric.sphericalDist (spherePoint φ₀ θ₁) (spherePoint φ₀ θ₂) <
      Metric.sphericalDist (spherePoint φ₀ θ₁) (spherePoint (-φ₀) θ₃) := by
  have h0 : 0 ≤ φ₀ := by linarith [Real.pi_pos]
  calc Metric.sphericalDist (spherePoint φ₀ θ₁) (spherePoint φ₀ θ₂)
      = sigma φ₀ (θ₁ - θ₂) := sphericalDist_spherePoint_same_lat φ₀ θ₁ θ₂
    _ = sigma φ₀ (circleDist θ₁ θ₂) := sigma_eq_sigma_circleDist φ₀ θ₁ θ₂
    _ ≤ sigma φ₀ Real.pi :=
        (strictMonoOn_sigma_right h0 hhi).monotoneOn
          ⟨circleDist_nonneg θ₁ θ₂, circleDist_le_pi θ₁ θ₂⟩
          ⟨Real.pi_pos.le, le_rfl⟩ (circleDist_le_pi θ₁ θ₂)
    _ = Real.pi - 2 * φ₀ := sigma_pi_right h0 hhi.le
    _ < 2 * φ₀ := by linarith
    _ ≤ Metric.sphericalDist (spherePoint φ₀ θ₁) (spherePoint (-φ₀) θ₃) :=
        two_mul_le_sphericalDist_opp_lat h0 hhi.le θ₁ θ₃

/-- Symmetric southern-circle preference: whenever `π / 4 < φ₀ < π / 2`, every point on
`smallCircle (-φ₀)` is strictly closer to every point on `smallCircle (-φ₀)` than to any point on
`smallCircle φ₀`. -/
theorem sphericalDist_neg_lat_lt_opp_lat {φ₀ : ℝ} (hlo : Real.pi / 4 < φ₀)
    (hhi : φ₀ < Real.pi / 2) (θ₁ θ₂ θ₃ : ℝ) :
    Metric.sphericalDist (spherePoint (-φ₀) θ₁) (spherePoint (-φ₀) θ₂) <
      Metric.sphericalDist (spherePoint (-φ₀) θ₁) (spherePoint φ₀ θ₃) := by
  have h1 : Metric.sphericalDist (spherePoint (-φ₀) θ₁) (spherePoint (-φ₀) θ₂) =
      Metric.sphericalDist (spherePoint φ₀ θ₁) (spherePoint φ₀ θ₂) := by
    rw [← sphericalDist_reflectXY, reflectXY_spherePoint, reflectXY_spherePoint, neg_neg]
  have h2 : Metric.sphericalDist (spherePoint (-φ₀) θ₁) (spherePoint φ₀ θ₃) =
      Metric.sphericalDist (spherePoint φ₀ θ₁) (spherePoint (-φ₀) θ₃) := by
    rw [← sphericalDist_reflectXY, reflectXY_spherePoint, reflectXY_spherePoint, neg_neg]
  rw [h1, h2]
  exact sphericalDist_same_lat_lt_opp_lat hlo hhi θ₁ θ₂ θ₃

private lemma sphereSetDist_eq_of_strict_sep {Q Q₁ Q₂ : Finset UnitSphere2} {x : UnitSphere2}
    (hQ_mem : ∀ q, q ∈ Q ↔ q ∈ Q₁ ∨ q ∈ Q₂) (hQ₁_ne : Q₁.Nonempty)
    (hlt : ∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Metric.sphericalDist x q₁ < Metric.sphericalDist x q₂) :
    Metric.sphereSetDist Q x = Metric.sphereSetDist Q₁ x ∧
      ∀ q₂ ∈ Q₂, x ∉ Metric.sphericalVoronoiCell Q q₂ := by
  have hQ_ne : Q.Nonempty := by
    obtain ⟨q₀, hq₀⟩ := hQ₁_ne
    exact ⟨q₀, (hQ_mem q₀).mpr (Or.inl hq₀)⟩
  refine ⟨le_antisymm ?_ ?_, fun q₂ hq₂ hmem ↦ ?_⟩
  · obtain ⟨q, hq, hEq⟩ := Metric.exists_mem_sphereSetDist_eq hQ₁_ne x
    rw [← hEq]
    exact Metric.sphereSetDist_le ((hQ_mem q).mpr (Or.inl hq)) x
  · obtain ⟨q, hq, hEq⟩ := Metric.exists_mem_sphereSetDist_eq hQ_ne x
    rw [← hEq]
    rcases (hQ_mem q).mp hq with h1 | h2
    · exact Metric.sphereSetDist_le h1 x
    · obtain ⟨q₀, hq₀⟩ := hQ₁_ne
      linarith [hlt q₀ hq₀ q h2, Metric.sphereSetDist_le ((hQ_mem q₀).mpr (Or.inl hq₀)) x]
  · rw [Metric.mem_sphericalVoronoiCell] at hmem
    obtain ⟨q₀, hq₀⟩ := hQ₁_ne
    linarith [hlt q₀ hq₀ q₂ hq₂, Metric.sphereSetDist_le ((hQ_mem q₀).mpr (Or.inl hq₀)) x]

/-- No-cross-circle Voronoi separation for `φ₀ ∈ (π / 4, π / 2)`: whenever a codebook `Q` on
`twoSmallCircles φ₀` places at least one codepoint `Qp` on `smallCircle φ₀` and at least one
codepoint `Qm` on `smallCircle (-φ₀)`, no Voronoi cell crosses between the two circles and the
two-circle distortion decouples into the average of the two single-circle distortions. -/
theorem modelII_no_cross_circle_of_gt_pi_div_four {φ₀ : ℝ}
    (hlo : Real.pi / 4 < φ₀) (hhi : φ₀ < Real.pi / 2)
    {Q Qp Qm : Finset UnitSphere2}
    (hQp_sub : (↑Qp : Set UnitSphere2) ⊆ smallCircle φ₀)
    (hQm_sub : (↑Qm : Set UnitSphere2) ⊆ smallCircle (-φ₀))
    (hQ_mem : ∀ q, q ∈ Q ↔ q ∈ Qp ∨ q ∈ Qm)
    (hQp_ne : Qp.Nonempty) (hQm_ne : Qm.Nonempty) :
    (∀ x ∈ smallCircle φ₀,
      Metric.sphereSetDist Q x = Metric.sphereSetDist Qp x ∧
        ∀ qm ∈ Qm, x ∉ Metric.sphericalVoronoiCell Q qm) ∧
    (∀ x ∈ smallCircle (-φ₀),
      Metric.sphereSetDist Q x = Metric.sphereSetDist Qm x ∧
        ∀ qp ∈ Qp, x ∉ Metric.sphericalVoronoiCell Q qp) ∧
    ∀ M : ℕ, discreteDistortion (twoCircleSample φ₀ M) Q =
      (1 / 2) * (discreteDistortion (smallCircleSample φ₀ M) Qp +
        discreteDistortion (smallCircleSample (-φ₀) M) Qm) := by
  have hnorth : ∀ x ∈ smallCircle φ₀,
      Metric.sphereSetDist Q x = Metric.sphereSetDist Qp x ∧
        ∀ qm ∈ Qm, x ∉ Metric.sphericalVoronoiCell Q qm := by
    intro x hx
    rw [smallCircle_def] at hx; obtain ⟨θ₁, rfl⟩ := hx
    refine sphereSetDist_eq_of_strict_sep hQ_mem hQp_ne fun qp hqp qm hqm ↦ ?_
    have h1 := hQp_sub (Finset.mem_coe.mpr hqp)
    have h2 := hQm_sub (Finset.mem_coe.mpr hqm)
    rw [smallCircle_def] at h1 h2
    obtain ⟨θ₂, rfl⟩ := h1; obtain ⟨θ₃, rfl⟩ := h2
    exact sphericalDist_same_lat_lt_opp_lat hlo hhi θ₁ θ₂ θ₃
  have hsouth : ∀ x ∈ smallCircle (-φ₀),
      Metric.sphereSetDist Q x = Metric.sphereSetDist Qm x ∧
        ∀ qp ∈ Qp, x ∉ Metric.sphericalVoronoiCell Q qp := by
    intro x hx
    rw [smallCircle_def] at hx; obtain ⟨θ₁, rfl⟩ := hx
    refine sphereSetDist_eq_of_strict_sep (fun q ↦ (hQ_mem q).trans or_comm) hQm_ne
      fun qm hqm qp hqp ↦ ?_
    have h1 := hQm_sub (Finset.mem_coe.mpr hqm)
    have h2 := hQp_sub (Finset.mem_coe.mpr hqp)
    rw [smallCircle_def] at h1 h2
    obtain ⟨θ₂, rfl⟩ := h1; obtain ⟨θ₃, rfl⟩ := h2
    exact sphericalDist_neg_lat_lt_opp_lat hlo hhi θ₁ θ₂ θ₃
  refine ⟨hnorth, hsouth, fun M ↦ ?_⟩
  rw [discreteDistortion_def, discreteDistortion_def, discreteDistortion_def]
  have hsum : ∑ k : Fin (2 * M), Metric.sphereSetDist Q (twoCircleSample φ₀ M k) ^ 2 =
      ∑ j : Fin M, Metric.sphereSetDist Qp (smallCircleSample φ₀ M j) ^ 2 +
        ∑ j : Fin M, Metric.sphereSetDist Qm (smallCircleSample (-φ₀) M j) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (2 * M) ↦ (k : ℕ) < M)]
    congr 1
    · symm
      refine Finset.sum_nbij (fun j : Fin M ↦ ⟨(j : ℕ), by omega⟩)
        (fun j _ ↦ by simp [j.is_lt])
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
        (fun k hk ↦ ⟨⟨(k : ℕ), (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2⟩,
          Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
        (fun j _ ↦ ?_)
      rw [twoCircleSample_def, ite_eq_left_iff.mpr fun h ↦ absurd j.is_lt h,
        smallCircleSample_def, (hnorth _ (spherePoint_mem_smallCircle φ₀ _)).1]
    · symm
      refine Finset.sum_nbij (fun j : Fin M ↦ ⟨M + (j : ℕ), by omega⟩)
        (fun j _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (fun _ _ _ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
        (fun k hk ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨⟨(k : ℕ) - M, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
            Fin.ext (by dsimp; omega)⟩)
        (fun j _ ↦ ?_)
      rw [twoCircleSample_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ M + (j : ℕ) < M)]
      simp only [Nat.add_sub_cancel_left]
      rw [smallCircleSample_def, (hsouth _ (spherePoint_mem_smallCircle (-φ₀) _)).1]
  rw [hsum]
  push_cast
  ring

/-- Universal full-circle average bound for every `M ≥ 1` (even or odd) and `φ₀ ∈ [0, π / 2)`:
`(1 / M) S(M, φ₀) ≤ (1 / 2) (π - 2 φ₀)²`. -/
theorem smallCircleBlockDist_full_avg_le {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {M : ℕ} (hM : 1 ≤ M) :
    (1 / (M : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) M ≤
      (1 / 2) * (Real.pi - 2 * φ₀) ^ 2 := by
  have hM0 : 0 < M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM0
  let α : Fin M → ℝ := fun j ↦ ((j : ℝ) - ((M : ℝ) - 1) / 2) * (2 * Real.pi / (M : ℝ))
  have hshift : smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) M ≤
      ∑ j : Fin M, sigma φ₀ (α j - Real.pi) ^ 2 := by
    have hm := smallCircle_midpoint_le h0 hπ hM le_rfl 0
      (((M : ℝ) - 1) / 2 * (2 * Real.pi / (M : ℝ)) + Real.pi)
    exact hm.trans_eq (Finset.sum_congr rfl fun j _ ↦ by congr 2; simp only [α]; ring)
  have hpair : ∀ j : Fin M,
      sigma φ₀ (α j) ^ 2 + sigma φ₀ (α j - Real.pi) ^ 2 ≤ (Real.pi - 2 * φ₀) ^ 2 := fun j ↦ by
    have hs2 : sigma φ₀ (α j - Real.pi) = sigma φ₀ (Real.pi - |α j|) := by
      rw [sigma_def, sigma_def]
      congr 3
      rw [Real.cos_sub_pi, Real.cos_pi_sub, Real.cos_abs]
    rw [sigma_eq_sigma_abs φ₀ (α j), hs2]
    exact sigma_sq_add_pi_sub_le h0 hπ.le (abs_nonneg _) (centered_offset_abs_le_pi le_rfl hM0 j)
  have hsum_le : 2 * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) M ≤
      (M : ℝ) * (Real.pi - 2 * φ₀) ^ 2 := by
    have h1 : smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) M +
        ∑ j : Fin M, sigma φ₀ (α j - Real.pi) ^ 2 ≤ (M : ℝ) * (Real.pi - 2 * φ₀) ^ 2 := by
      rw [smallCircleBlockDist_def, ← Finset.sum_add_distrib]
      calc ∑ j : Fin M, (sigma φ₀ (α j) ^ 2 + sigma φ₀ (α j - Real.pi) ^ 2)
          ≤ ∑ _j : Fin M, (Real.pi - 2 * φ₀) ^ 2 := Finset.sum_le_sum fun j _ ↦ hpair j
        _ = (M : ℝ) * (Real.pi - 2 * φ₀) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (2 * (M : ℝ)))
  have hlhs : (1 / (2 * (M : ℝ))) * (2 * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) M) =
      (1 / (M : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) M := by
    field_simp [hM_pos.ne']
  have hrhs : (1 / (2 * (M : ℝ))) * ((M : ℝ) * (Real.pi - 2 * φ₀) ^ 2) =
      (1 / 2) * (Real.pi - 2 * φ₀) ^ 2 := by
    field_simp [hM_pos.ne']
  linarith

private lemma sphereSetDist_eq_of_reflectXY {Q Q' : Finset UnitSphere2}
    (hQ' : ∀ q', q' ∈ Q' ↔ ∃ q ∈ Q, reflectXY q = q') (x : UnitSphere2) :
    Metric.sphereSetDist Q' (reflectXY x) = Metric.sphereSetDist Q x := by
  by_cases hQ : Q.Nonempty
  · have hQ'_ne : Q'.Nonempty := by
      obtain ⟨q, hq⟩ := hQ
      exact ⟨reflectXY q, (hQ' _).mpr ⟨q, hq, rfl⟩⟩
    apply le_antisymm
    · obtain ⟨q, hq, hEq⟩ := Metric.exists_mem_sphereSetDist_eq hQ x
      rw [← hEq, ← sphericalDist_reflectXY]
      exact Metric.sphereSetDist_le ((hQ' _).mpr ⟨q, hq, rfl⟩) _
    · obtain ⟨q', hq', hEq⟩ := Metric.exists_mem_sphereSetDist_eq hQ'_ne (reflectXY x)
      obtain ⟨q, hq, rfl⟩ := (hQ' q').mp hq'
      rw [sphericalDist_reflectXY] at hEq
      rw [← hEq]
      exact Metric.sphereSetDist_le hq x
  · have hQ'_empty : ¬ Q'.Nonempty := by
      rintro ⟨q', hq'⟩; obtain ⟨q, hq, _⟩ := (hQ' q').mp hq'; exact hQ ⟨q, hq⟩
    rw [Metric.sphereSetDist_def, Metric.sphereSetDist_def,
      dite_eq_right_iff.mpr fun h ↦ absurd h hQ'_empty,
      dite_eq_right_iff.mpr fun h ↦ absurd h hQ]

private lemma discreteDistortion_neg_lat_eq (φ₀ : ℝ) (M : ℕ) {Q Q' : Finset UnitSphere2}
    (hQ' : ∀ q', q' ∈ Q' ↔ ∃ q ∈ Q, reflectXY q = q') :
    discreteDistortion (smallCircleSample (-φ₀) M) Q =
      discreteDistortion (smallCircleSample φ₀ M) Q' := by
  rw [discreteDistortion_def, discreteDistortion_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsample : smallCircleSample (-φ₀) M k = reflectXY (smallCircleSample φ₀ M k) := by
    rw [smallCircleSample_def, smallCircleSample_def, reflectXY_spherePoint]
  have hQ_rev : ∀ q, q ∈ Q ↔ ∃ q' ∈ Q', reflectXY q' = q := fun q ↦
    ⟨fun hq ↦ ⟨reflectXY q, (hQ' _).mpr ⟨q, hq, rfl⟩, reflectXY_reflectXY q⟩,
      fun ⟨q', hq', hEq⟩ ↦ by
        obtain ⟨q₁, hq₁, rfl⟩ := (hQ' q').mp hq'
        rw [reflectXY_reflectXY] at hEq; rwa [← hEq]⟩
  rw [hsample, sphereSetDist_eq_of_reflectXY hQ_rev]

private lemma single_circle_codebook_lower_bound {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ ≤ Real.pi / 2)
    {M : ℕ} (hM : 1 ≤ M) {Q : Finset UnitSphere2} (hQ : Q.Nonempty)
    (hsingle : (↑Q : Set UnitSphere2) ⊆ smallCircle φ₀ ∨
      (↑Q : Set UnitSphere2) ⊆ smallCircle (-φ₀)) :
    2 * φ₀ ^ 2 ≤ discreteDistortion (twoCircleSample φ₀ M) Q := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  rw [discreteDistortion_def]
  have hsum_ge : (M : ℝ) * (2 * φ₀) ^ 2 ≤
      ∑ k : Fin (2 * M), Metric.sphereSetDist Q (twoCircleSample φ₀ M k) ^ 2 := by
    have hcard_lt : (Finset.univ.filter (fun k : Fin (2 * M) ↦ (k : ℕ) < M)).card = M :=
      card_filter_lt_fin (by omega)
    have hcard_ge : (Finset.univ.filter (fun k : Fin (2 * M) ↦ ¬ (k : ℕ) < M)).card = M := by
      have h := card_filter_not_lt_fin (n := 2 * M) (r := M) (by omega)
      omega
    rcases hsingle with hnorth | hsouth
    · set s₂ := Finset.univ.filter (fun k : Fin (2 * M) ↦ ¬ (k : ℕ) < M)
      calc (M : ℝ) * (2 * φ₀) ^ 2
          = ∑ _k ∈ s₂, (2 * φ₀) ^ 2 := by rw [Finset.sum_const, hcard_ge, nsmul_eq_mul]
        _ ≤ ∑ k ∈ s₂, Metric.sphereSetDist Q (twoCircleSample φ₀ M k) ^ 2 := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            simp only [s₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            obtain ⟨q, hq, hEq⟩ := Metric.exists_mem_sphereSetDist_eq hQ (twoCircleSample φ₀ M k)
            have hq' := hnorth (Finset.mem_coe.mpr hq)
            rw [smallCircle_def] at hq'; obtain ⟨θ₂, rfl⟩ := hq'
            have htw : twoCircleSample φ₀ M k =
                spherePoint (-φ₀) (2 * Real.pi * (((k : ℕ) - M : ℕ) : ℝ) / (M : ℝ)) := by
              rw [twoCircleSample_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
            rw [htw] at hEq ⊢
            have hd : 2 * φ₀ ≤
                Metric.sphereSetDist Q
                  (spherePoint (-φ₀) (2 * Real.pi * (((k : ℕ) - M : ℕ) : ℝ) / (M : ℝ))) := by
              rw [← hEq, Metric.sphericalDist_comm]
              exact two_mul_le_sphericalDist_opp_lat h0 hπ _ _
            exact pow_le_pow_left₀ (by linarith) hd 2
        _ ≤ ∑ k : Fin (2 * M), Metric.sphereSetDist Q (twoCircleSample φ₀ M k) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    · set s₁ := Finset.univ.filter (fun k : Fin (2 * M) ↦ (k : ℕ) < M)
      calc (M : ℝ) * (2 * φ₀) ^ 2
          = ∑ _k ∈ s₁, (2 * φ₀) ^ 2 := by rw [Finset.sum_const, hcard_lt, nsmul_eq_mul]
        _ ≤ ∑ k ∈ s₁, Metric.sphereSetDist Q (twoCircleSample φ₀ M k) ^ 2 := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            obtain ⟨q, hq, hEq⟩ := Metric.exists_mem_sphereSetDist_eq hQ (twoCircleSample φ₀ M k)
            have hq' := hsouth (Finset.mem_coe.mpr hq)
            rw [smallCircle_def] at hq'; obtain ⟨θ₂, rfl⟩ := hq'
            have htw : twoCircleSample φ₀ M k =
                spherePoint φ₀ (2 * Real.pi * (k : ℝ) / (M : ℝ)) := by
              rw [twoCircleSample_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
            rw [htw] at hEq ⊢
            have hd : 2 * φ₀ ≤
                Metric.sphereSetDist Q (spherePoint φ₀ (2 * Real.pi * (k : ℝ) / (M : ℝ))) := by
              rw [← hEq]
              exact two_mul_le_sphericalDist_opp_lat h0 hπ _ _
            exact pow_le_pow_left₀ (by linarith) hd 2
        _ ≤ ∑ k : Fin (2 * M), Metric.sphereSetDist Q (twoCircleSample φ₀ M k) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hdiv := mul_le_mul_of_nonneg_left hsum_ge
    (by positivity : (0 : ℝ) ≤ 1 / ((2 * M : ℕ) : ℝ))
  have hlhs : (1 / ((2 * M : ℕ) : ℝ)) * ((M : ℝ) * (2 * φ₀) ^ 2) = 2 * φ₀ ^ 2 := by
    push_cast; field_simp [hM_pos.ne']
  linarith

private lemma divisible_opt_lt_two_mul_sq {φ₀ : ℝ} (hlo : Real.pi / 4 < φ₀)
    (hhi : φ₀ < Real.pi / 2) {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hdvd : k ∣ M) :
    ((k : ℝ) / (M : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (M / k) <
      2 * φ₀ ^ 2 := by
  have h0 : 0 ≤ φ₀ := by linarith [Real.pi_pos]
  let b0 : Fin k → ℕ := fun i ↦ if (i : ℕ) = 0 then M else 0
  have hb0_sum : ∑ i : Fin k, b0 i = M := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin k)]
    · simp [b0]
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [b0, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsmooth0 := smoothing_min_sum_dvd hk hdvd
    (smallCircleBlockDist_isStrictlyDiscreteConvexOn h0 hhi M) b0 hb0_sum
  have hsum_b0 : ∑ i : Fin k, smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (b0 i) =
      smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) M := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin k)]
    · simp [b0]
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [b0, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_b0] at hsmooth0
  have hstep1 : ((k : ℝ) / (M : ℝ)) *
      smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (M / k) ≤
      (1 / (M : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) M := by
    have h := mul_le_mul_of_nonneg_left hsmooth0 (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
    linarith [show (1 / (M : ℝ)) * ((k : ℝ) *
      smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (M / k)) =
      ((k : ℝ) / (M : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (M / k) by ring]
  have hstep2 := smallCircleBlockDist_full_avg_le h0 hhi hM
  have hstep3 : (1 / 2) * (Real.pi - 2 * φ₀) ^ 2 < 2 * φ₀ ^ 2 := by nlinarith
  linarith

private lemma modelII_divisible_lower_bound {φ₀ : ℝ} (hlo : Real.pi / 4 < φ₀)
    (hhi : φ₀ < Real.pi / 2) {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hdvd : k ∣ M)
    {Q : Finset UnitSphere2} (hQ : Q.Nonempty) (hcard : Q.card ≤ 2 * k)
    (hsub : (↑Q : Set UnitSphere2) ⊆ twoSmallCircles φ₀) :
    ((k : ℝ) / (M : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (M / k) ≤
      discreteDistortion (twoCircleSample φ₀ M) Q := by
  classical
  have h0 : 0 < φ₀ := by linarith [Real.pi_pos]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  set Qp : Finset UnitSphere2 := Q.filter (fun p ↦ p ∈ smallCircle φ₀)
  set Qm : Finset UnitSphere2 := Q.filter (fun p ↦ p ∈ smallCircle (-φ₀))
  have hQp_sub : (↑Qp : Set UnitSphere2) ⊆ smallCircle φ₀ := fun p hp ↦
    (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
  have hQm_sub : (↑Qm : Set UnitSphere2) ⊆ smallCircle (-φ₀) := fun p hp ↦
    (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
  have hQ_mem : ∀ q, q ∈ Q ↔ q ∈ Qp ∨ q ∈ Qm := fun q ↦ by
    simp only [Qp, Qm, Finset.mem_filter]
    constructor
    · intro hq
      have hm := hsub (Finset.mem_coe.mpr hq)
      rw [twoSmallCircles_def] at hm
      rcases hm with h1 | h2 <;> [exact Or.inl ⟨hq, h1⟩; exact Or.inr ⟨hq, h2⟩]
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  by_cases hQp_ne : Qp.Nonempty
  · by_cases hQm_ne : Qm.Nonempty
    · have hdisj : Disjoint Qp Qm := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
        Set.disjoint_left.mp (smallCircle_disjoint_neg h0 hhi)
          (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
      have hcard_sum : Qp.card + Qm.card ≤ 2 * k := by
        have hunion : Q = Qp ∪ Qm := by ext q; rw [Finset.mem_union]; exact hQ_mem q
        rw [← Finset.card_union_of_disjoint hdisj, ← hunion]
        exact hcard
      have hdec := (modelII_no_cross_circle_of_gt_pi_div_four hlo hhi hQp_sub hQm_sub hQ_mem
        hQp_ne hQm_ne).2.2 M
      rw [hdec]
      obtain ⟨k₁, start₁, b₁, θ₁, _, hk₁_card, hb₁_pos, hb₁_sum, _, _, _, hdist₁⟩ :=
        exists_cyclicBlock_partition_discreteDistortion h0.le hhi (by omega : 0 < M) hQp_ne hQp_sub
      set Qm' : Finset UnitSphere2 := Qm.image reflectXY
      have hQ'_mem : ∀ q', q' ∈ Qm' ↔ ∃ q ∈ Qm, reflectXY q = q' := fun q' ↦ by simp [Qm']
      have hQm'_ne : Qm'.Nonempty := hQm_ne.image reflectXY
      have hQm'_sub : (↑Qm' : Set UnitSphere2) ⊆ smallCircle φ₀ := fun p hp ↦ by
        obtain ⟨q, hq, rfl⟩ := (hQ'_mem p).mp (Finset.mem_coe.mp hp)
        have hq' := hQm_sub (Finset.mem_coe.mpr hq)
        rw [smallCircle_def] at hq'; obtain ⟨θ, rfl⟩ := hq'
        rw [reflectXY_spherePoint, neg_neg]
        exact spherePoint_mem_smallCircle φ₀ θ
      have hQm'_card : Qm'.card ≤ Qm.card := Finset.card_image_le
      have hdist_ref := discreteDistortion_neg_lat_eq φ₀ M hQ'_mem
      obtain ⟨k₂, start₂, b₂, θ₂, _, hk₂_card, hb₂_pos, hb₂_sum, _, _, _, hdist₂⟩ :=
        exists_cyclicBlock_partition_discreteDistortion h0.le hhi (by omega : 0 < M) hQm'_ne
          hQm'_sub
      have hlow₁ : (1 / (M : ℝ)) * ∑ i : Fin k₁,
          smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (b₁ i) ≤
          discreteDistortion (smallCircleSample φ₀ M) Qp := by
        rw [hdist₁]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
        have hle : b₁ i ≤ M := by
          rw [← hb₁_sum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        have hm := smallCircle_midpoint_le h0.le hhi (hb₁_pos i) hle
          (2 * Real.pi * (start₁ i : ℝ) / (M : ℝ)) (θ₁ i)
        exact hm.trans_eq (Finset.sum_congr rfl fun j _ ↦ by congr 2; push_cast; ring)
      have hlow₂ : (1 / (M : ℝ)) * ∑ j : Fin k₂,
          smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (b₂ j) ≤
          discreteDistortion (smallCircleSample (-φ₀) M) Qm := by
        rw [hdist_ref, hdist₂]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
        have hle : b₂ j ≤ M := by
          rw [← hb₂_sum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        have hm := smallCircle_midpoint_le h0.le hhi (hb₂_pos j) hle
          (2 * Real.pi * (start₂ j : ℝ) / (M : ℝ)) (θ₂ j)
        exact hm.trans_eq (Finset.sum_congr rfl fun r _ ↦ by congr 2; push_cast; ring)
      have hsmooth := smoothing_two_circle_min hk hdvd (show k₁ + k₂ ≤ 2 * k by omega)
        (smallCircleBlockDist_isStrictlyDiscreteConvexOn h0.le hhi M)
        (smallCircleBlockDist_zero _ _) b₁ hb₁_sum b₂ hb₂_sum
      have hmul := mul_le_mul_of_nonneg_left hsmooth (by positivity : (0 : ℝ) ≤ 1 / (2 * (M : ℝ)))
      have hlhs : (1 / (2 * (M : ℝ))) *
          (2 * (k : ℝ) * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (M / k)) =
          ((k : ℝ) / (M : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (M / k) := by
        field_simp [hM_pos.ne']
      have hrhs : (1 / (2 * (M : ℝ))) *
          (∑ i : Fin k₁, smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (b₁ i) +
            ∑ j : Fin k₂, smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (b₂ j)) =
          (1 / 2) * ((1 / (M : ℝ)) *
              ∑ i : Fin k₁, smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (b₁ i) +
            (1 / (M : ℝ)) *
              ∑ j : Fin k₂, smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (b₂ j)) := by
        ring
      linarith
    · have hQ_north : (↑Q : Set UnitSphere2) ⊆ smallCircle φ₀ := fun p hp ↦ by
        rcases (hQ_mem p).mp (Finset.mem_coe.mp hp) with h1 | h2
        · exact hQp_sub (Finset.mem_coe.mpr h1)
        · exact absurd ⟨p, h2⟩ hQm_ne
      exact (divisible_opt_lt_two_mul_sq hlo hhi hM hk hdvd).le.trans
        (single_circle_codebook_lower_bound h0.le hhi.le hM hQ (Or.inl hQ_north))
  · have hQ_south : (↑Q : Set UnitSphere2) ⊆ smallCircle (-φ₀) := fun p hp ↦ by
      rcases (hQ_mem p).mp (Finset.mem_coe.mp hp) with h1 | h2
      · exact absurd ⟨p, h1⟩ hQp_ne
      · exact hQm_sub (Finset.mem_coe.mpr h2)
    exact (divisible_opt_lt_two_mul_sq hlo hhi hM hk hdvd).le.trans
      (single_circle_codebook_lower_bound h0.le hhi.le hM hQ (Or.inr hQ_south))

private lemma modelII_canonical_codebook_props {φ₀ : ℝ} (hlo : Real.pi / 4 < φ₀)
    (hhi : φ₀ < Real.pi / 2) {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hdvd : k ∣ M) :
    ∃ Q : Finset UnitSphere2,
      Q.Nonempty ∧ Q.card = 2 * k ∧ (↑Q : Set UnitSphere2) ⊆ twoSmallCircles φ₀ ∧
      discreteDistortion (twoCircleSample φ₀ M) Q ≤
        ((k : ℝ) / (M : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (M / k) ∧
      (∀ q ∈ Q,
        (q ∈ smallCircle φ₀ ∧ ∀ x ∈ smallCircle (-φ₀), x ∉ Metric.sphericalVoronoiCell Q q) ∨
        (q ∈ smallCircle (-φ₀) ∧ ∀ x ∈ smallCircle φ₀, x ∉ Metric.sphericalVoronoiCell Q q)) ∧
      (Even M → ∀ q ∈ Q, -q ∈ Q) := by
  classical
  have h0 : 0 < φ₀ := by linarith [Real.pi_pos]
  have hcos : Real.cos φ₀ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hhi⟩).ne'
  have hcos_neg : Real.cos (-φ₀) ≠ 0 := by rwa [Real.cos_neg]
  set s : ℕ := M / 2
  set Qp : Finset UnitSphere2 := smallCircleRegularCodebook φ₀ M k 0
  set Qm : Finset UnitSphere2 :=
    smallCircleRegularCodebook (-φ₀) M k ((s : ℝ) * (2 * Real.pi / (M : ℝ)))
  set Q : Finset UnitSphere2 := Qp ∪ Qm
  have hQp_ne : Qp.Nonempty := smallCircleRegularCodebook_nonempty φ₀ M hk 0
  have hQm_ne : Qm.Nonempty := smallCircleRegularCodebook_nonempty (-φ₀) M hk _
  have hQp_sub : (↑Qp : Set UnitSphere2) ⊆ smallCircle φ₀ :=
    smallCircleRegularCodebook_subset φ₀ M k 0
  have hQm_sub : (↑Qm : Set UnitSphere2) ⊆ smallCircle (-φ₀) :=
    smallCircleRegularCodebook_subset (-φ₀) M k _
  have hQ_mem : ∀ q, q ∈ Q ↔ q ∈ Qp ∨ q ∈ Qm := fun _ ↦ Finset.mem_union
  have hdisj : Disjoint Qp Qm := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
    Set.disjoint_left.mp (smallCircle_disjoint_neg h0 hhi)
      (hQp_sub (Finset.mem_coe.mpr hp1)) (hQm_sub (Finset.mem_coe.mpr hp2))
  have hcard : Q.card = 2 * k := by
    rw [Finset.card_union_of_disjoint hdisj,
      smallCircleRegularCodebook_card hcos hM hk hdvd 0,
      smallCircleRegularCodebook_card hcos_neg hM hk hdvd _]
    omega
  have hsub : (↑Q : Set UnitSphere2) ⊆ twoSmallCircles φ₀ := fun p hp ↦ by
    rw [twoSmallCircles_def]
    rcases (hQ_mem p).mp (Finset.mem_coe.mp hp) with h1 | h2
    · exact Or.inl (hQp_sub (Finset.mem_coe.mpr h1))
    · exact Or.inr (hQm_sub (Finset.mem_coe.mpr h2))
  have hnc := modelII_no_cross_circle_of_gt_pi_div_four hlo hhi hQp_sub hQm_sub hQ_mem hQp_ne hQm_ne
  have hdist_p : discreteDistortion (smallCircleSample φ₀ M) Qp ≤
      ((k : ℝ) / (M : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (M / k) := by
    simpa only [Nat.cast_zero, zero_mul] using
      regularCodebook_discreteDistortion_le φ₀ hM hk hdvd 0
  have hdist_m : discreteDistortion (smallCircleSample (-φ₀) M) Qm ≤
      ((k : ℝ) / (M : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (M / k) := by
    set Qm' : Finset UnitSphere2 :=
      smallCircleRegularCodebook φ₀ M k ((s : ℝ) * (2 * Real.pi / (M : ℝ)))
    have hQ'_mem : ∀ q', q' ∈ Qm' ↔ ∃ q ∈ Qm, reflectXY q = q' := fun q' ↦ by
      rw [mem_smallCircleRegularCodebook]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨_, mem_smallCircleRegularCodebook.mpr ⟨i, rfl⟩,
          by rw [reflectXY_spherePoint, neg_neg]⟩
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨i, rfl⟩ := mem_smallCircleRegularCodebook.mp hq
        exact ⟨i, by rw [reflectXY_spherePoint, neg_neg]⟩
    rw [discreteDistortion_neg_lat_eq φ₀ M hQ'_mem]
    exact regularCodebook_discreteDistortion_le φ₀ hM hk hdvd s
  refine ⟨Q, hQp_ne.mono Finset.subset_union_left, hcard, hsub, ?_, ?_, ?_⟩
  · rw [hnc.2.2 M]; linarith
  · intro q hq
    rcases (hQ_mem q).mp hq with hqp | hqm
    · exact Or.inl ⟨hQp_sub (Finset.mem_coe.mpr hqp), fun x hx ↦ (hnc.2.1 x hx).2 q hqp⟩
    · exact Or.inr ⟨hQm_sub (Finset.mem_coe.mpr hqm), fun x hx ↦ (hnc.1 x hx).2 q hqm⟩
  · rintro ⟨r, hr⟩ q hq
    have hs_eq : (s : ℝ) * (2 * Real.pi / (M : ℝ)) = Real.pi := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have h2s : (2 : ℝ) * (s : ℝ) = (M : ℝ) := by exact_mod_cast (show 2 * s = M by omega)
      field_simp [hM_pos.ne']
      linarith
    rcases (hQ_mem q).mp hq with hqp | hqm
    · obtain ⟨i, rfl⟩ := mem_smallCircleRegularCodebook.mp hqp
      refine (hQ_mem _).mpr (Or.inr (mem_smallCircleRegularCodebook.mpr ⟨i, ?_⟩))
      rw [neg_spherePoint, hs_eq]
      congr 1; ring
    · obtain ⟨i, rfl⟩ := mem_smallCircleRegularCodebook.mp hqm
      refine (hQ_mem _).mpr (Or.inl (mem_smallCircleRegularCodebook.mpr ⟨i, ?_⟩))
      rw [neg_spherePoint, neg_neg, hs_eq]
      have harg : Real.pi +
          ((i : ℝ) * ((M / k : ℕ) : ℝ) + (((M / k : ℕ) : ℝ) - 1) / 2) *
            (2 * Real.pi / (M : ℝ)) + Real.pi =
          (0 + ((i : ℝ) * ((M / k : ℕ) : ℝ) + (((M / k : ℕ) : ℝ) - 1) / 2) *
            (2 * Real.pi / (M : ℝ))) + 2 * Real.pi := by ring
      rw [harg, spherePoint_add_two_pi]

/-- Exact circle-constrained quantization error on two small circles at latitudes `±φ₀` with
`φ₀ ∈ (π / 4, π / 2)` in the even divisible case `n = 2k`, `k ∣ M`. -/
theorem modelII_divisible_exact {φ₀ : ℝ} (hlo : Real.pi / 4 < φ₀) (hhi : φ₀ < Real.pi / 2)
    {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hdvd : k ∣ M) :
    constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ M) (2 * k) =
      ((k : ℝ) / (M : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (M / k) := by
  apply le_antisymm
  · obtain ⟨Q, hQ, hcard, hsub, hdist, _, _⟩ :=
      modelII_canonical_codebook_props hlo hhi hM hk hdvd
    exact (constrainedQuantError_le hQ hcard.le hsub).trans hdist
  · have hC : (twoSmallCircles φ₀).Nonempty := by
      refine ⟨spherePoint φ₀ 0, ?_⟩
      rw [twoSmallCircles_def]
      exact Or.inl (spherePoint_mem_smallCircle φ₀ 0)
    exact le_constrainedQuantError hC (by omega) fun Q hQ hcard hsub ↦
      modelII_divisible_lower_bound hlo hhi hM hk hdvd hQ hcard hsub

/-- Existence of an optimal non-crossing codebook of cardinality `2k` on `twoSmallCircles φ₀`
for `φ₀ ∈ (π / 4, π / 2)` and `k ∣ M`, which is additionally antipodally symmetric whenever `M`
is even. -/
theorem modelII_nocross_exists_optimal {φ₀ : ℝ} (hlo : Real.pi / 4 < φ₀) (hhi : φ₀ < Real.pi / 2)
    {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hdvd : k ∣ M) :
    ∃ Q : Finset UnitSphere2,
      Q.Nonempty ∧ Q.card = 2 * k ∧ (↑Q : Set UnitSphere2) ⊆ twoSmallCircles φ₀ ∧
      discreteDistortion (twoCircleSample φ₀ M) Q =
        constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ M) (2 * k) ∧
      (∀ q ∈ Q,
        (q ∈ smallCircle φ₀ ∧ ∀ x ∈ smallCircle (-φ₀), x ∉ Metric.sphericalVoronoiCell Q q) ∨
        (q ∈ smallCircle (-φ₀) ∧ ∀ x ∈ smallCircle φ₀, x ∉ Metric.sphericalVoronoiCell Q q)) ∧
      (Even M → ∀ q ∈ Q, -q ∈ Q) := by
  obtain ⟨Q, hQ, hcard, hsub, hdist, hnc, hant⟩ :=
    modelII_canonical_codebook_props hlo hhi hM hk hdvd
  refine ⟨Q, hQ, hcard, hsub, le_antisymm ?_ (constrainedQuantError_le hQ hcard.le hsub), hnc, hant⟩
  rw [modelII_divisible_exact hlo hhi hM hk hdvd]
  exact hdist

/-- Global two-sided curvature bounds for the divisible two-circle quantization error when
`φ₀ ∈ (π / 4, π / 2)`. -/
theorem modelII_divisible_global_bounds {φ₀ : ℝ} (hlo : Real.pi / 4 < φ₀) (hhi : φ₀ < Real.pi / 2)
    {M k : ℕ} (hk : 1 ≤ k) (hdvd : k ∣ M) (hm : 2 ≤ M / k) :
    (4 / Real.pi ^ 2) * Real.cos φ₀ ^ 2 *
        ((Real.pi ^ 2 / (3 * (M : ℝ) ^ 2)) * (((M : ℝ) / (k : ℝ)) ^ 2 - 1)) ≤
      constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ M) (2 * k) ∧
    constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ M) (2 * k) ≤
      Real.cos φ₀ ^ 2 *
        ((Real.pi ^ 2 / (3 * (M : ℝ) ^ 2)) * (((M : ℝ) / (k : ℝ)) ^ 2 - 1)) := by
  have hkm : k * (M / k) = M := Nat.mul_div_cancel' hdvd
  have hM : 1 ≤ M := by nlinarith
  have h0 : 0 ≤ φ₀ := by linarith [Real.pi_pos]
  rw [modelII_divisible_exact hlo hhi hM hk hdvd, ← modelIII_divisible_exact h0 hhi hM hk hdvd]
  exact modelIII_divisible_global_bounds h0 hhi hk hdvd hm

/-- Explicit uniform `O(k⁻⁴)` remainder bound for the divisible two-circle quantization error when
`φ₀ ∈ (π / 4, π / 2)` and `2 ≤ M / k`. -/
theorem modelII_divisible_asym_bounds {φ₀ : ℝ} (hlo : Real.pi / 4 < φ₀) (hhi : φ₀ < Real.pi / 2)
    {M k : ℕ} (hk : 1 ≤ k) (hdvd : k ∣ M) (hm : 2 ≤ M / k) :
    0 ≤ Real.cos φ₀ ^ 2 *
          (4 * Real.pi ^ 2 / (3 * (2 * (k : ℝ)) ^ 2) - Real.pi ^ 2 / (3 * (M : ℝ) ^ 2)) -
        constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ M) (2 * k) ∧
    Real.cos φ₀ ^ 2 *
          (4 * Real.pi ^ 2 / (3 * (2 * (k : ℝ)) ^ 2) - Real.pi ^ 2 / (3 * (M : ℝ) ^ 2)) -
        constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ M) (2 * k) ≤
      Real.cos φ₀ ^ 2 * Real.pi ^ 4 / (12 * (k : ℝ) ^ 4) := by
  have hkm : k * (M / k) = M := Nat.mul_div_cancel' hdvd
  have hM : 1 ≤ M := by nlinarith
  have h0 : 0 ≤ φ₀ := by linarith [Real.pi_pos]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [modelII_divisible_exact hlo hhi hM hk hdvd, ← modelIII_divisible_exact h0 hhi hM hk hdvd]
  have hlead : 4 * Real.pi ^ 2 / (3 * (2 * (k : ℝ)) ^ 2) = Real.pi ^ 2 / (3 * (k : ℝ) ^ 2) := by
    field_simp [hk_pos.ne']
    ring
  rw [hlead]
  exact modelIII_divisible_asym_bounds h0 hhi hk hdvd hm

/-- Uniform large-`k` asymptotic expansion for the divisible two-circle quantization error:
for any sequence `M k` with `k ∣ M k` and `2 ≤ M k / k` eventually, the deviation from
`cos² φ₀ · (4π² / (3 (2k)²) - π² / (3 M(k)²))` is `O(k⁻⁴)` as `k → ∞`. -/
theorem modelII_large_k_asymptotic {φ₀ : ℝ} (hlo : Real.pi / 4 < φ₀) (hhi : φ₀ < Real.pi / 2)
    {M : ℕ → ℕ} (hM : ∀ᶠ k in Filter.atTop, k ∣ M k ∧ 2 ≤ M k / k) :
    (fun k : ℕ ↦
      constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ (M k)) (2 * k) -
        Real.cos φ₀ ^ 2 *
          (4 * Real.pi ^ 2 / (3 * (2 * (k : ℝ)) ^ 2) -
            Real.pi ^ 2 / (3 * (M k : ℝ) ^ 2))) =O[Filter.atTop]
      (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 4) := by
  refine Asymptotics.IsBigO.of_bound (Real.cos φ₀ ^ 2 * Real.pi ^ 4 / 12) ?_
  filter_upwards [hM, Filter.eventually_ge_atTop 1] with k hkM hk1
  have hb := modelII_divisible_asym_bounds hlo hhi hk1 hkM.1 hkM.2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hb.1,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (k : ℝ) ^ 4)]
  calc Real.cos φ₀ ^ 2 *
          (4 * Real.pi ^ 2 / (3 * (2 * (k : ℝ)) ^ 2) - Real.pi ^ 2 / (3 * (M k : ℝ) ^ 2)) -
        constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ (M k)) (2 * k)
      ≤ Real.cos φ₀ ^ 2 * Real.pi ^ 4 / (12 * (k : ℝ) ^ 4) := hb.2
    _ = Real.cos φ₀ ^ 2 * Real.pi ^ 4 / 12 * (1 / (k : ℝ) ^ 4) := by ring

/-- Explicit two-circle quantization error for `M = 24` sample points per circle and `n = 6`
codepoints (`k = 3`, block size `m = 8`, longitudinal spacing `Δ = π / 12`). -/
theorem modelII_example_24_6 {φ₀ : ℝ} (hlo : Real.pi / 4 < φ₀) (hhi : φ₀ < Real.pi / 2) :
    constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ 24) 6 =
      (3 / 24 : ℝ) * smallCircleBlockDist φ₀ (Real.pi / 12) 8 := by
  have h := modelII_divisible_exact hlo hhi (M := 24) (k := 3)
    (by norm_num) (by norm_num) (by norm_num)
  have hΔ : 2 * Real.pi / (24 : ℝ) = Real.pi / 12 := by ring
  simpa only [show 2 * 3 = 6 by norm_num, show 24 / 3 = 8 by norm_num,
    Nat.cast_ofNat, hΔ] using h

/-- Explicit symmetric 4-term expansion of `smallCircleBlockDist φ₀ (π / 12) 8` over the centered
offsets `±(1 / 2, 3 / 2, 5 / 2, 7 / 2) · (π / 12)`. -/
theorem smallCircleBlockDist_example_24_6_explicit (φ₀ : ℝ) :
    smallCircleBlockDist φ₀ (Real.pi / 12) 8 =
      2 * (sigma φ₀ ((1 / 2 : ℝ) * (Real.pi / 12)) ^ 2 +
        sigma φ₀ ((3 / 2 : ℝ) * (Real.pi / 12)) ^ 2 +
        sigma φ₀ ((5 / 2 : ℝ) * (Real.pi / 12)) ^ 2 +
        sigma φ₀ ((7 / 2 : ℝ) * (Real.pi / 12)) ^ 2) := by
  rw [smallCircleBlockDist_def, Fin.sum_univ_eight]
  have h3 : (((3 : Fin 8) : ℕ) : ℝ) = 3 := by norm_num
  have h4 : (((4 : Fin 8) : ℕ) : ℝ) = 4 := by norm_num
  have h5 : (((5 : Fin 8) : ℕ) : ℝ) = 5 := by norm_num
  have h6 : (((6 : Fin 8) : ℕ) : ℝ) = 6 := by norm_num
  have h7 : (((7 : Fin 8) : ℕ) : ℝ) = 7 := by norm_num
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    h3, h4, h5, h6, h7]
  have e0 : ((0 : ℝ) - ((8 : ℝ) - 1) / 2) * (Real.pi / 12) = -((7 / 2 : ℝ) * (Real.pi / 12)) := by
    ring
  have e1 : ((1 : ℝ) - ((8 : ℝ) - 1) / 2) * (Real.pi / 12) = -((5 / 2 : ℝ) * (Real.pi / 12)) := by
    ring
  have e2 : ((2 : ℝ) - ((8 : ℝ) - 1) / 2) * (Real.pi / 12) = -((3 / 2 : ℝ) * (Real.pi / 12)) := by
    ring
  have e3 : ((3 : ℝ) - ((8 : ℝ) - 1) / 2) * (Real.pi / 12) = -((1 / 2 : ℝ) * (Real.pi / 12)) := by
    ring
  have e4 : ((4 : ℝ) - ((8 : ℝ) - 1) / 2) * (Real.pi / 12) = (1 / 2 : ℝ) * (Real.pi / 12) := by
    ring
  have e5 : ((5 : ℝ) - ((8 : ℝ) - 1) / 2) * (Real.pi / 12) = (3 / 2 : ℝ) * (Real.pi / 12) := by
    ring
  have e6 : ((6 : ℝ) - ((8 : ℝ) - 1) / 2) * (Real.pi / 12) = (5 / 2 : ℝ) * (Real.pi / 12) := by
    ring
  have e7 : ((7 : ℝ) - ((8 : ℝ) - 1) / 2) * (Real.pi / 12) = (7 / 2 : ℝ) * (Real.pi / 12) := by
    ring
  rw [e0, e1, e2, e3, e4, e5, e6, e7, sigma_neg_right, sigma_neg_right, sigma_neg_right,
    sigma_neg_right]
  ring

end

end

end Papers.arxiv_2605_00006
