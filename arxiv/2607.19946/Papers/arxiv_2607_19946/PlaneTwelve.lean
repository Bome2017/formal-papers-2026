module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Didin, Vsevolod Voronov, "The
   chromatic number of Euclidean space with dense color classes", arXiv:2607.19946,
   https://arxiv.org/abs/2607.19946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19946.MainTheorem

/-!
# Planar Upper Bound: `χ_ed(ℝ^2) ≤ 12`

This module formalizes Claim 2 (`main.tex:259-296`) and the multi-layer two-fold cover reduction
(`main.tex:247-250`) of Didin and Voronov (2026), *"The chromatic number of Euclidean space with
dense color classes"* (`arXiv:2607.19946`):

1. **General two-fold cover reduction**: any `k`-element unit-distance-free two-fold cover
   `A : Fin k → Set (EuclideanSpace ℝ (Fin 2))` yields
   `denseUnitChromaticNumber (EuclideanSpace ℝ (Fin 2)) ≤ k + 1` by refining `A` with pairwise
   disjoint dense algebraically independent nets `X i` and adding `sphereTupleInter X₀`.
2. **Explicit unit-distance-free 2-fold 11-cover (`planeTwoFoldCover`)**: periodic translates
   `(cx * (19/40), cy * (13/20))` modulo `(cx - 4 * cy) % 11` of a truncated disk tile
   `inPlaneTile` (`‖x‖ ≤ 499/1000`, `|(-57/40) x₀ + (13/10) x₁| ≤ 89/100`). Unit-distance
   freeness holds by lattice norm bounds and Cauchy-Schwarz across the unique cut direction
   `(-3, 2)`; 2-fold coverage of the fundamental period `[0, 19/40] × [0, 13/20]` is certified by
   a finite integer quadtree (`decide`).
3. **Main planar bound (`denseUnitChromaticNumber_euclidean_two_le_twelve`)**:
   `χ_ed(ℝ^2) ≤ 12`.

## Main declarations

- `Papers.arxiv_2607_19946.denseUnitChromaticNumber_euclidean_le_add_one_of_twoFold_cover`
- `Papers.arxiv_2607_19946.inPlaneTile`, `Papers.arxiv_2607_19946.planeTwoFoldCover`
- `Papers.arxiv_2607_19946.planeTwoFoldCover_unitDistFree`,
  `Papers.arxiv_2607_19946.planeTwoFoldCover_twoFold`
- `Papers.arxiv_2607_19946.denseUnitChromaticNumber_euclidean_two_le_twelve`

## Source correspondence

- `main.tex:247-250`: `denseUnitChromaticNumber_euclidean_le_add_one_of_twoFold_cover`.
- `main.tex:259-296` (Claim 2): `planeTwoFoldCover`, `planeTwoFoldCover_unitDistFree`,
  `planeTwoFoldCover_twoFold`, `denseUnitChromaticNumber_euclidean_two_le_twelve`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_19946

open SimpleGraph

/-! ### 1. General Two-Fold Cover Reduction in `ℝ^2` -/

section TwoFoldReduction

/-- Any finite two-fold cover of `EuclideanSpace ℝ (Fin 2)` by `k` unit-distance-free sets
implies `χ_ed(ℝ^2) ≤ k + 1` via dense algebraically independent refinements `A'_i` together with
the pair-intersection set `A^*`. -/
theorem denseUnitChromaticNumber_euclidean_le_add_one_of_twoFold_cover {k : ℕ}
    (A : Fin k → Set (EuclideanSpace ℝ (Fin 2)))
    (hA_free : ∀ i : Fin k, ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄,
      x ∈ A i → y ∈ A i → Dist.dist x y ≠ 1)
    (hA_two : ∀ z : EuclideanSpace ℝ (Fin 2),
      ∃ i₁ i₂ : Fin k, i₁ ≠ i₂ ∧ z ∈ A i₁ ∧ z ∈ A i₂) :
    denseUnitChromaticNumber (EuclideanSpace ℝ (Fin 2)) ≤ k + 1 := by
  have hk_pos : 0 < k := by
    obtain ⟨i₁, _, _, _, _⟩ := hA_two 0
    exact i₁.pos
  obtain ⟨X₀, _, hX₀_dense, hX₀_indep⟩ := exists_countable_dense_piLp_algIndep 2 2
  obtain ⟨X, hX_sub, hX_dense, hX_disj⟩ :=
    exists_partition_dense_subsets
      (fun _ hUo hUne ↦ isOpen_infinite_euclidean (by norm_num) hUo hUne)
      hX₀_dense hk_pos
  have hX_free : ∀ j : Fin k, ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄,
      x ∈ X j → y ∈ X j → Dist.dist x y ≠ 1 := fun j _ _ hx hy ↦
    unitDistFree_of_indexedCoordsAlgIndep hX₀_indep (hX_sub j hx) (hX_sub j hy)
  let B : Fin (k + 1) → Set (EuclideanSpace ℝ (Fin 2)) :=
    Fin.lastCases (sphereTupleInter X₀) fun i ↦ shiftedLayer (A i) (X i)
  refine denseUnitChromaticNumber_euclidean_le_of_dense_cover (by norm_num) B ?_ ?_ ?_
  · ext y
    refine ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ ?_⟩
    by_cases hcov : ∃ i : Fin k, y ∈ shiftedLayer (A i) (X i)
    · obtain ⟨i, hi⟩ := hcov
      exact Set.mem_iUnion.mpr ⟨i.castSucc, by simpa [B] using hi⟩
    · push Not at hcov
      obtain ⟨i₁, i₂, hne, hy₁, hy₂⟩ := hA_two y
      have hex₁ : ∃ x₁ ∈ X i₁, Dist.dist x₁ y = 1 := by
        have hnot := hcov i₁
        rw [mem_shiftedLayer_iff, not_or] at hnot
        have hnotA := not_and.mp hnot.2 hy₁
        push Not at hnotA
        obtain ⟨x₁, hx₁, hd₁⟩ := hnotA
        exact ⟨x₁, hx₁, by rwa [_root_.dist_comm]⟩
      have hex₂ : ∃ x₂ ∈ X i₂, Dist.dist x₂ y = 1 := by
        have hnot := hcov i₂
        rw [mem_shiftedLayer_iff, not_or] at hnot
        have hnotA := not_and.mp hnot.2 hy₂
        push Not at hnotA
        obtain ⟨x₂, hx₂, hd₂⟩ := hnotA
        exact ⟨x₂, hx₂, by rwa [_root_.dist_comm]⟩
      obtain ⟨x₁, hx₁_mem, hx₁_d⟩ := hex₁
      obtain ⟨x₂, hx₂_mem, hx₂_d⟩ := hex₂
      have hx_ne : x₁ ≠ x₂ := fun heq ↦
        (hX_disj hne).notMem_of_mem_left hx₁_mem (heq ▸ hx₂_mem)
      let f : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![x₁, x₂]
      refine Set.mem_iUnion.mpr ⟨Fin.last k, ?_⟩
      simp only [B, Fin.lastCases_last, mem_sphereTupleInter_iff]
      refine ⟨f, ?_, ?_, ?_⟩
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp only [f] at hab ⊢
        · exact absurd hab hx_ne
        · exact absurd hab.symm hx_ne
      · intro j
        fin_cases j
        · exact hX_sub i₁ hx₁_mem
        · exact hX_sub i₂ hx₂_mem
      · intro j
        fin_cases j <;> simp [f, hx₁_d, hx₂_d]
  · intro m
    refine Fin.lastCases ?_ (fun i ↦ ?_) m
    · simpa [B] using dense_sphereTupleInter_of_dense (n := 2) (by norm_num) hX₀_dense
    · simpa [B] using dense_shiftedLayer (A i) (hX_dense i)
  · intro m
    refine Fin.lastCases ?_ (fun i ↦ ?_) m
    · simpa [B] using unitDistFree_sphereTupleInter hX₀_indep
    · simp only [B, Fin.lastCases_castSucc]
      exact fun _ _ hu hv ↦ unitDistFree_shiftedLayer (hA_free i) (hX_free i) hu hv

end TwoFoldReduction

/-! ### 2. Explicit Two-Fold 11-Cover of `ℝ^2` and `χ_ed(ℝ^2) ≤ 12` -/

section PlaneElevenCover

/-- Base tile for the periodic two-fold 11-cover of `ℝ^2`: the disk of radius `499 / 1000`
truncated by the symmetric strip `|(-57 / 40) x + (13 / 10) y| ≤ 89 / 100`. -/
def inPlaneTile (x y : ℝ) : Prop :=
  x ^ 2 + y ^ 2 ≤ ((499 : ℝ) / 1000) ^ 2 ∧
    |(-(57 : ℝ) / 40) * x + ((13 : ℝ) / 10) * y| ≤ (89 : ℝ) / 100

/-- Definitional expansion of `inPlaneTile`. -/
theorem inPlaneTile_def (x y : ℝ) :
    inPlaneTile x y =
      (x ^ 2 + y ^ 2 ≤ ((499 : ℝ) / 1000) ^ 2 ∧
        |(-(57 : ℝ) / 40) * x + ((13 : ℝ) / 10) * y| ≤ (89 : ℝ) / 100) := rfl

/-- The `k`-th color class (`k : Fin 11`) of the explicit periodic two-fold cover of `ℝ^2`,
translating `inPlaneTile` over the lattice points `(cx * (19 / 40), cy * (13 / 20))` with
`(cx - 4 * cy) % 11 = k`. -/
def planeTwoFoldCover (k : Fin 11) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∃ cx cy : ℤ, (cx - 4 * cy) % 11 = (k : ℤ) ∧
    inPlaneTile (z 0 - (cx : ℝ) * (19 / 40)) (z 1 - (cy : ℝ) * (13 / 20))}

/-- Definitional expansion of `planeTwoFoldCover`. -/
theorem planeTwoFoldCover_def (k : Fin 11) :
    planeTwoFoldCover k =
      {z | ∃ cx cy : ℤ, (cx - 4 * cy) % 11 = (k : ℤ) ∧
        inPlaneTile (z 0 - (cx : ℝ) * (19 / 40)) (z 1 - (cy : ℝ) * (13 / 20))} := rfl

private lemma euclidean_two_dist_eq_one_iff (x y : EuclideanSpace ℝ (Fin 2)) :
    Dist.dist x y = 1 ↔ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 1 := by
  rw [dist_eq_norm]
  have hsq : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  constructor
  · intro h
    rw [← hsq, h, one_pow]
  · intro h
    have hnn : 0 ≤ ‖x - y‖ := norm_nonneg _
    rw [← hsq] at h
    nlinarith

private lemma sublattice_vector_norm_sq_gt_four (i j : ℤ)
    (hne0 : ¬ (i = 0 ∧ j = 0)) (hne1 : ¬ (i = -1 ∧ j = 2)) (hne2 : ¬ (i = 1 ∧ j = -2)) :
    (4 : ℝ) < ((11 * i + 4 * j : ℤ) : ℝ) ^ 2 * ((19 : ℝ) / 40) ^ 2 +
      ((j : ℝ) * (13 / 20)) ^ 2 := by
  have hj_abs : 4 ≤ j ∨ j ≤ -4 ∨
      j = -3 ∨ j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj_abs with hj4 | hj4 | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hjR : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj4
    have hj_sq : (16 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
    have h1 : (0 : ℝ) ≤ ((11 * i + 4 * j : ℤ) : ℝ) ^ 2 * ((19 : ℝ) / 40) ^ 2 := by positivity
    nlinarith
  · have hjR : (j : ℝ) ≤ -4 := by exact_mod_cast hj4
    have hj_sq : (16 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
    have h1 : (0 : ℝ) ≤ ((11 * i + 4 * j : ℤ) : ℝ) ^ 2 * ((19 : ℝ) / 40) ^ 2 := by positivity
    nlinarith
  · have h_int : (1 : ℤ) ≤ (11 * i + 4 * (-3)) ^ 2 := by
      have : 11 * i - 12 ≤ -1 ∨ 1 ≤ 11 * i - 12 := by omega
      rcases this with h | h <;> nlinarith
    have h1 : (1 : ℝ) ≤ (11 * (i : ℝ) + 4 * (-3)) ^ 2 := by exact_mod_cast h_int
    push_cast
    nlinarith
  · have hi_ne : i ≠ 1 := fun h ↦ hne2 ⟨h, rfl⟩
    have h_int : (64 : ℤ) ≤ (11 * i + 4 * (-2)) ^ 2 := by
      have hi' : i ≤ 0 ∨ 2 ≤ i := by omega
      rcases hi' with h | h <;> nlinarith
    have h1 : (64 : ℝ) ≤ ((11 * i + 4 * (-2) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h_int
    push_cast at h1 ⊢
    nlinarith
  · have h_int : (16 : ℤ) ≤ (11 * i + 4 * (-1)) ^ 2 := by
      have : 11 * i - 4 ≤ -4 ∨ 7 ≤ 11 * i - 4 := by omega
      rcases this with h | h <;> nlinarith
    have h1 : (16 : ℝ) ≤ (11 * (i : ℝ) + 4 * (-1)) ^ 2 := by exact_mod_cast h_int
    push_cast
    nlinarith
  · have hi_ne : i ≠ 0 := fun h ↦ hne0 ⟨h, rfl⟩
    have h_int : (121 : ℤ) ≤ (11 * i + 4 * 0) ^ 2 := by
      have : i ≤ -1 ∨ 1 ≤ i := by omega
      rcases this with h | h <;> nlinarith
    have h1 : (121 : ℝ) ≤ (11 * (i : ℝ) + 4 * 0) ^ 2 := by exact_mod_cast h_int
    push_cast
    nlinarith
  · have h_int : (16 : ℤ) ≤ (11 * i + 4 * 1) ^ 2 := by
      have : 11 * i + 4 ≤ -7 ∨ 4 ≤ 11 * i + 4 := by omega
      rcases this with h | h <;> nlinarith
    have h1 : (16 : ℝ) ≤ (11 * (i : ℝ) + 4 * 1) ^ 2 := by exact_mod_cast h_int
    push_cast
    nlinarith
  · have hi_ne : i ≠ -1 := fun h ↦ hne1 ⟨h, rfl⟩
    have h_int : (64 : ℤ) ≤ (11 * i + 4 * 2) ^ 2 := by
      have hi' : i ≤ -2 ∨ 0 ≤ i := by omega
      rcases hi' with h | h <;> nlinarith
    have h1 : (64 : ℝ) ≤ ((11 * i + 4 * 2 : ℤ) : ℝ) ^ 2 := by exact_mod_cast h_int
    push_cast at h1 ⊢
    nlinarith
  · have h_int : (1 : ℤ) ≤ (11 * i + 4 * 3) ^ 2 := by
      have : 11 * i + 12 ≤ -1 ∨ 1 ≤ 11 * i + 12 := by omega
      rcases this with h | h <;> nlinarith
    have h1 : (1 : ℝ) ≤ (11 * (i : ℝ) + 4 * 3) ^ 2 := by exact_mod_cast h_int
    push_cast
    nlinarith

/-- Each color class `planeTwoFoldCover k` (`k : Fin 11`) is unit-distance-free in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem planeTwoFoldCover_unitDistFree (k : Fin 11) :
    ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄,
      x ∈ planeTwoFoldCover k → y ∈ planeTwoFoldCover k → Dist.dist x y ≠ 1 := by
  intro x y hx hy hd
  rw [euclidean_two_dist_eq_one_iff] at hd
  rw [planeTwoFoldCover_def] at hx hy
  rcases hx with ⟨cx₁, cy₁, hk₁, hx_tile⟩
  rcases hy with ⟨cx₂, cy₂, hk₂, hy_tile⟩
  have hmod : ((cx₂ - 4 * cy₂) - (cx₁ - 4 * cy₁)) % 11 = 0 := by
    rw [Int.sub_emod, hk₂, hk₁, sub_self, Int.zero_emod]
  obtain ⟨i, hi_eq⟩ := Int.dvd_of_emod_eq_zero hmod
  let j : ℤ := cy₂ - cy₁
  have hcx_eq : cx₂ - cx₁ = 11 * i + 4 * j := by linarith
  by_cases hij0 : i = 0 ∧ j = 0
  · rcases hij0 with ⟨hi0, hj0⟩
    have hcx : cx₂ = cx₁ := by linarith
    have hcy : cy₂ = cy₁ := by linarith
    let u₀ : ℝ := x 0 - (cx₁ : ℝ) * (19 / 40)
    let u₁ : ℝ := x 1 - (cy₁ : ℝ) * (13 / 20)
    let w₀ : ℝ := y 0 - (cx₁ : ℝ) * (19 / 40)
    let w₁ : ℝ := y 1 - (cy₁ : ℝ) * (13 / 20)
    have hdiff0 : x 0 - y 0 = u₀ - w₀ := by ring
    have hdiff1 : x 1 - y 1 = u₁ - w₁ := by ring
    have hu_le : u₀ ^ 2 + u₁ ^ 2 ≤ ((499 : ℝ) / 1000) ^ 2 := hx_tile.1
    have hw_le : w₀ ^ 2 + w₁ ^ 2 ≤ ((499 : ℝ) / 1000) ^ 2 := by
      simpa [w₀, w₁, hcx, hcy] using hy_tile.1
    rw [hdiff0, hdiff1] at hd
    nlinarith [sq_nonneg (u₀ + w₀), sq_nonneg (u₁ + w₁)]
  by_cases hcut : (i = -1 ∧ j = 2) ∨ (i = 1 ∧ j = -2)
  · have hcut_core : ∀ (cxA cyA cxB cyB : ℤ) (pA pB : EuclideanSpace ℝ (Fin 2)),
        cxB - cxA = -3 → cyB - cyA = 2 →
        inPlaneTile (pA 0 - (cxA : ℝ) * (19 / 40)) (pA 1 - (cyA : ℝ) * (13 / 20)) →
        inPlaneTile (pB 0 - (cxB : ℝ) * (19 / 40)) (pB 1 - (cyB : ℝ) * (13 / 20)) →
        (pA 0 - pB 0) ^ 2 + (pA 1 - pB 1) ^ 2 ≠ 1 := by
      intro cxA cyA cxB cyB pA pB hdx hdy hpA hpB h1
      let u₀ : ℝ := pA 0 - (cxA : ℝ) * (19 / 40)
      let u₁ : ℝ := pA 1 - (cyA : ℝ) * (13 / 20)
      let w₀ : ℝ := pB 0 - (cxB : ℝ) * (19 / 40)
      let w₁ : ℝ := pB 1 - (cyB : ℝ) * (13 / 20)
      have hcxB : (cxB : ℝ) = (cxA : ℝ) - 3 := by exact_mod_cast (by linarith : cxB = cxA - 3)
      have hcyB : (cyB : ℝ) = (cyA : ℝ) + 2 := by exact_mod_cast (by linarith : cyB = cyA + 2)
      have hd₀ : pB 0 - pA 0 = -(57 : ℝ) / 40 + w₀ - u₀ := by
        dsimp only [u₀, w₀]; rw [hcxB]; ring
      have hd₁ : pB 1 - pA 1 = (13 : ℝ) / 10 + w₁ - u₁ := by
        dsimp only [u₁, w₁]; rw [hcyB]; ring
      have hu_strip : |(-(57 : ℝ) / 40) * u₀ + ((13 : ℝ) / 10) * u₁| ≤ (89 : ℝ) / 100 :=
        hpA.2
      have hw_strip : |(-(57 : ℝ) / 40) * w₀ + ((13 : ℝ) / 10) * w₁| ≤ (89 : ℝ) / 100 :=
        hpB.2
      have hdot : (-(57 : ℝ) / 40) * (pB 0 - pA 0) + ((13 : ℝ) / 10) * (pB 1 - pA 1) ≥
          (3720625 : ℝ) / 1000000 - 2 * ((89 : ℝ) / 100) := by
        have h1' := (abs_le.mp hu_strip).2
        have h2' := (abs_le.mp hw_strip).1
        rw [hd₀, hd₁]
        linarith
      have hsq_sum : (pB 0 - pA 0) ^ 2 + (pB 1 - pA 1) ^ 2 = 1 := by
        have : (pB 0 - pA 0) ^ 2 + (pB 1 - pA 1) ^ 2 =
            (pA 0 - pB 0) ^ 2 + (pA 1 - pB 1) ^ 2 := by ring
        linarith
      nlinarith [sq_nonneg ((-(57 : ℝ) / 40) * (pB 1 - pA 1) - ((13 : ℝ) / 10) * (pB 0 - pA 0))]
    rcases hcut with ⟨hi1, hj2⟩ | ⟨hi1, hj2⟩
    · exact hcut_core cx₁ cy₁ cx₂ cy₂ x y (by linarith) (by linarith) hx_tile hy_tile hd
    · have hd' : (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 = 1 := by linarith
      exact hcut_core cx₂ cy₂ cx₁ cy₁ y x (by linarith) (by linarith) hy_tile hx_tile hd'
  · rw [not_or] at hcut
    have hgt := sublattice_vector_norm_sq_gt_four i j hij0 hcut.1 hcut.2
    let u₀ : ℝ := x 0 - (cx₁ : ℝ) * (19 / 40)
    let u₁ : ℝ := x 1 - (cy₁ : ℝ) * (13 / 20)
    let w₀ : ℝ := y 0 - (cx₂ : ℝ) * (19 / 40)
    let w₁ : ℝ := y 1 - (cy₂ : ℝ) * (13 / 20)
    have hu_le : u₀ ^ 2 + u₁ ^ 2 ≤ ((499 : ℝ) / 1000) ^ 2 := hx_tile.1
    have hw_le : w₀ ^ 2 + w₁ ^ 2 ≤ ((499 : ℝ) / 1000) ^ 2 := hy_tile.1
    have he_le : (u₀ - w₀) ^ 2 + (u₁ - w₁) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (u₀ + w₀), sq_nonneg (u₁ + w₁)]
    have hcx_r : ((11 * i + 4 * j : ℤ) : ℝ) = (cx₂ : ℝ) - (cx₁ : ℝ) := by
      exact_mod_cast hcx_eq.symm
    have hcy_r : (j : ℝ) = (cy₂ : ℝ) - (cy₁ : ℝ) := by exact_mod_cast rfl
    have hv₀ : ((11 * i + 4 * j : ℤ) : ℝ) * (19 / 40) = (y 0 - x 0) + (u₀ - w₀) := by
      rw [hcx_r]; dsimp only [u₀, w₀]; ring
    have hv₁ : (j : ℝ) * (13 / 20) = (y 1 - x 1) + (u₁ - w₁) := by
      rw [hcy_r]; dsimp only [u₁, w₁]; ring
    have htri : (((11 * i + 4 * j : ℤ) : ℝ) * (19 / 40)) ^ 2 + ((j : ℝ) * (13 / 20)) ^ 2 ≤
        2 * ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) + 2 * ((u₀ - w₀) ^ 2 + (u₁ - w₁) ^ 2) := by
      rw [hv₀, hv₁]
      nlinarith [sq_nonneg ((y 0 - x 0) - (u₀ - w₀)), sq_nonneg ((y 1 - x 1) - (u₁ - w₁))]
    have hdsq : (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 = 1 := by linarith
    have hlt_four :
        (((11 * i + 4 * j : ℤ) : ℝ) * (19 / 40)) ^ 2 + ((j : ℝ) * (13 / 20)) ^ 2 ≤ 4 := by
      linarith
    have heq_mul : ((11 * i + 4 * j : ℤ) : ℝ) ^ 2 * ((19 : ℝ) / 40) ^ 2 =
        (((11 * i + 4 * j : ℤ) : ℝ) * (19 / 40)) ^ 2 := by ring
    linarith

private def boxCoveredZ (cx cy ix0 ix1 iy0 iy1 : ℤ) : Bool :=
  let dx : ℕ := max (ix0 - cx * 9728).natAbs (ix1 - cx * 9728).natAbs
  let dy : ℕ := max (iy0 - cy * 13312).natAbs (iy1 - cy * 13312).natAbs
  let twoMx : ℤ := ix0 + ix1 - 2 * cx * 9728
  let twoMy : ℤ := iy0 + iy1 - 2 * cy * 13312
  let twoHx : ℕ := (ix1 - ix0).natAbs
  let twoHy : ℕ := (iy1 - iy0).natAbs
  Nat.ble (1000000 * (dx * dx + dy * dy)) (499 * 20480 * (499 * 20480)) &&
    Nat.ble (100 * (-57 * twoMx + 52 * twoMy).natAbs + 5700 * twoHx + 5200 * twoHy)
      (89 * 2 * 20480 * 40)

private def centerGrid : List (ℤ × ℤ) :=
  [-1, 0, 1, 2].flatMap fun cx ↦ [-1, 0, 1, 2].map fun cy ↦ (cx, cy)

private def hasTwoDistinctColorsZ (ix0 ix1 iy0 iy1 : ℤ) : Bool :=
  let good := centerGrid.filter fun p ↦ boxCoveredZ p.1 p.2 ix0 ix1 iy0 iy1
  good.any fun p₁ ↦ good.any fun p₂ ↦
    ((p₁.1 - 4 * p₁.2) % 11 != (p₂.1 - 4 * p₂.2) % 11)

private def quadOkZ : ℕ → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, ix0, ix1, iy0, iy1 => hasTwoDistinctColorsZ ix0 ix1 iy0 iy1
  | d + 1, ix0, ix1, iy0, iy1 =>
      if hasTwoDistinctColorsZ ix0 ix1 iy0 iy1 then true
      else
        let xm := (ix0 + ix1) / 2
        let ym := (iy0 + iy1) / 2
        quadOkZ d ix0 xm iy0 ym && quadOkZ d xm ix1 iy0 ym &&
          quadOkZ d ix0 xm ym iy1 && quadOkZ d xm ix1 ym iy1

private lemma abs_le_max_abs_of_mem_Icc {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    |v| ≤ max |u| |w| := by
  rw [abs_le]
  constructor
  · have h1 : -max |u| |w| ≤ -|u| := neg_le_neg (le_max_left _ _)
    have h2 : -|u| ≤ u := neg_abs_le u
    linarith
  · have h1 : w ≤ |w| := le_abs_self w
    have h2 : |w| ≤ max |u| |w| := le_max_right _ _
    linarith

private lemma boxCoveredZ_sound {cx cy ix0 ix1 iy0 iy1 : ℤ}
    (hok : boxCoveredZ cx cy ix0 ix1 iy0 iy1 = true)
    {px py : ℝ}
    (hx0 : (ix0 : ℝ) / 20480 ≤ px) (hx1 : px ≤ (ix1 : ℝ) / 20480)
    (hy0 : (iy0 : ℝ) / 20480 ≤ py) (hy1 : py ≤ (iy1 : ℝ) / 20480) :
    inPlaneTile (px - (cx : ℝ) * (19 / 40)) (py - (cy : ℝ) * (13 / 20)) := by
  simp only [boxCoveredZ, Bool.and_eq_true, Nat.ble_eq] at hok
  let dx : ℕ := max (ix0 - cx * 9728).natAbs (ix1 - cx * 9728).natAbs
  let dy : ℕ := max (iy0 - cy * 13312).natAbs (iy1 - cy * 13312).natAbs
  let twoMx : ℤ := ix0 + ix1 - 2 * cx * 9728
  let twoMy : ℤ := iy0 + iy1 - 2 * cy * 13312
  let twoHx : ℕ := (ix1 - ix0).natAbs
  let twoHy : ℕ := (iy1 - iy0).natAbs
  have h1N : 1000000 * (dx * dx + dy * dy) ≤ 499 * 20480 * (499 * 20480) := hok.1
  have h2N : 100 * (-57 * twoMx + 52 * twoMy).natAbs + 5700 * twoHx + 5200 * twoHy ≤
      89 * 2 * 20480 * 40 := hok.2
  have h1R : (1000000 : ℝ) * ((dx : ℝ) ^ 2 + (dy : ℝ) ^ 2) ≤ (499 * 20480 : ℝ) ^ 2 := by
    have h := (Nat.cast_le (α := ℝ)).mpr h1N
    push_cast at h
    linarith
  have natAbs_cast (k : ℤ) : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    push_cast
    rfl
  have h2R : (100 : ℝ) * |-57 * (twoMx : ℝ) + 52 * (twoMy : ℝ)| +
      5700 * (twoHx : ℝ) + 5200 * (twoHy : ℝ) ≤ 89 * 2 * 20480 * 40 := by
    have h := (Nat.cast_le (α := ℝ)).mpr h2N
    have hab : ((-57 * twoMx + 52 * twoMy).natAbs : ℝ) =
        |-57 * (twoMx : ℝ) + 52 * (twoMy : ℝ)| := by
      have hn := natAbs_cast (-57 * twoMx + 52 * twoMy)
      simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat] at hn
      exact hn
    push_cast at h
    linarith
  have hax : |px - (cx : ℝ) * (19 / 40)| ≤ (dx : ℝ) / 20480 := by
    have hlo : ((ix0 - cx * 9728 : ℤ) : ℝ) / 20480 ≤ px - (cx : ℝ) * (19 / 40) := by
      push_cast; linarith
    have hhi : px - (cx : ℝ) * (19 / 40) ≤ ((ix1 - cx * 9728 : ℤ) : ℝ) / 20480 := by
      push_cast; linarith
    have hm := abs_le_max_abs_of_mem_Icc hlo hhi
    have hdx_eq : (dx : ℝ) = max |((ix0 - cx * 9728 : ℤ) : ℝ)| |((ix1 - cx * 9728 : ℤ) : ℝ)| := by
      dsimp only [dx]
      rw [Nat.cast_max, natAbs_cast, natAbs_cast]
    have heq0 : |((ix0 - cx * 9728 : ℤ) : ℝ) / 20480| = |((ix0 - cx * 9728 : ℤ) : ℝ)| / 20480 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20480)]
    have heq1 : |((ix1 - cx * 9728 : ℤ) : ℝ) / 20480| = |((ix1 - cx * 9728 : ℤ) : ℝ)| / 20480 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20480)]
    rw [heq0, heq1] at hm
    have hle0 : |((ix0 - cx * 9728 : ℤ) : ℝ)| / 20480 ≤ (dx : ℝ) / 20480 := by
      rw [hdx_eq]
      exact div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)
    have hle1 : |((ix1 - cx * 9728 : ℤ) : ℝ)| / 20480 ≤ (dx : ℝ) / 20480 := by
      rw [hdx_eq]
      exact div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)
    exact hm.trans (max_le hle0 hle1)
  have hay : |py - (cy : ℝ) * (13 / 20)| ≤ (dy : ℝ) / 20480 := by
    have hlo : ((iy0 - cy * 13312 : ℤ) : ℝ) / 20480 ≤ py - (cy : ℝ) * (13 / 20) := by
      push_cast; linarith
    have hhi : py - (cy : ℝ) * (13 / 20) ≤ ((iy1 - cy * 13312 : ℤ) : ℝ) / 20480 := by
      push_cast; linarith
    have hm := abs_le_max_abs_of_mem_Icc hlo hhi
    have hdy_eq : (dy : ℝ) = max |((iy0 - cy * 13312 : ℤ) : ℝ)| |((iy1 - cy * 13312 : ℤ) : ℝ)| := by
      dsimp only [dy]
      rw [Nat.cast_max, natAbs_cast, natAbs_cast]
    have heq0 :
        |((iy0 - cy * 13312 : ℤ) : ℝ) / 20480| = |((iy0 - cy * 13312 : ℤ) : ℝ)| / 20480 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20480)]
    have heq1 :
        |((iy1 - cy * 13312 : ℤ) : ℝ) / 20480| = |((iy1 - cy * 13312 : ℤ) : ℝ)| / 20480 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20480)]
    rw [heq0, heq1] at hm
    have hle0 : |((iy0 - cy * 13312 : ℤ) : ℝ)| / 20480 ≤ (dy : ℝ) / 20480 := by
      rw [hdy_eq]
      exact div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)
    have hle1 : |((iy1 - cy * 13312 : ℤ) : ℝ)| / 20480 ≤ (dy : ℝ) / 20480 := by
      rw [hdy_eq]
      exact div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)
    exact hm.trans (max_le hle0 hle1)
  have hsqx : (px - (cx : ℝ) * (19 / 40)) ^ 2 ≤ ((dx : ℝ) / 20480) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hax 2
  have hsqy : (py - (cy : ℝ) * (13 / 20)) ^ 2 ≤ ((dy : ℝ) / 20480) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hay 2
  refine ⟨by linarith, ?_⟩
  let ex : ℝ := px - ((ix0 : ℝ) + ix1) / 40960
  let ey : ℝ := py - ((iy0 : ℝ) + iy1) / 40960
  have hix_le : (ix0 : ℝ) ≤ ix1 := by linarith
  have hiy_le : (iy0 : ℝ) ≤ iy1 := by linarith
  have htwoHx_eq : (twoHx : ℝ) = (ix1 : ℝ) - ix0 := by
    dsimp only [twoHx]
    rw [natAbs_cast]
    push_cast
    exact abs_of_nonneg (sub_nonneg.mpr hix_le)
  have htwoHy_eq : (twoHy : ℝ) = (iy1 : ℝ) - iy0 := by
    dsimp only [twoHy]
    rw [natAbs_cast]
    push_cast
    exact abs_of_nonneg (sub_nonneg.mpr hiy_le)
  have hex : |ex| ≤ (twoHx : ℝ) / 40960 := by
    rw [htwoHx_eq, abs_le]
    constructor <;> dsimp only [ex] <;> linarith
  have hey : |ey| ≤ (twoHy : ℝ) / 40960 := by
    rw [htwoHy_eq, abs_le]
    constructor <;> dsimp only [ey] <;> linarith
  have hlin : (-(57 : ℝ) / 40) * (px - (cx : ℝ) * (19 / 40)) +
      ((13 : ℝ) / 10) * (py - (cy : ℝ) * (13 / 20)) =
      ((-57 * (twoMx : ℝ) + 52 * (twoMy : ℝ)) / (40 * 40960)) +
      ((-(57 : ℝ) / 40) * ex + ((13 : ℝ) / 10) * ey) := by
    dsimp only [ex, ey, twoMx, twoMy]
    push_cast
    ring
  rw [hlin]
  have habs_m : |(-57 * (twoMx : ℝ) + 52 * (twoMy : ℝ)) / (40 * 40960)| =
      |-57 * (twoMx : ℝ) + 52 * (twoMy : ℝ)| / (40 * 40960) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 40 * 40960)]
  calc |((-57 * (twoMx : ℝ) + 52 * (twoMy : ℝ)) / (40 * 40960)) +
        ((-(57 : ℝ) / 40) * ex + ((13 : ℝ) / 10) * ey)|
      ≤ |(-57 * (twoMx : ℝ) + 52 * (twoMy : ℝ)) / (40 * 40960)| +
        |(-(57 : ℝ) / 40) * ex + ((13 : ℝ) / 10) * ey| := abs_add_le _ _
    _ ≤ |-57 * (twoMx : ℝ) + 52 * (twoMy : ℝ)| / (40 * 40960) +
        (|-(57 : ℝ) / 40| * |ex| + |(13 : ℝ) / 10| * |ey|) := by
          rw [habs_m]
          gcongr
          calc |(-(57 : ℝ) / 40) * ex + ((13 : ℝ) / 10) * ey|
              ≤ |(-(57 : ℝ) / 40) * ex| + |((13 : ℝ) / 10) * ey| := abs_add_le _ _
            _ = |-(57 : ℝ) / 40| * |ex| + |(13 : ℝ) / 10| * |ey| := by rw [abs_mul, abs_mul]
    _ ≤ |-57 * (twoMx : ℝ) + 52 * (twoMy : ℝ)| / (40 * 40960) +
        (((57 : ℝ) / 40) * ((twoHx : ℝ) / 40960) +
         ((13 : ℝ) / 10) * ((twoHy : ℝ) / 40960)) := by
          have h57 : |-(57 : ℝ) / 40| = (57 : ℝ) / 40 := by norm_num
          have h13 : |(13 : ℝ) / 10| = (13 : ℝ) / 10 := by norm_num
          rw [h57, h13]
          gcongr
    _ ≤ (89 : ℝ) / 100 := by linarith

private lemma hasTwoDistinctColorsZ_sound {ix0 ix1 iy0 iy1 : ℤ}
    (hok : hasTwoDistinctColorsZ ix0 ix1 iy0 iy1 = true)
    {px py : ℝ}
    (hx0 : (ix0 : ℝ) / 20480 ≤ px) (hx1 : px ≤ (ix1 : ℝ) / 20480)
    (hy0 : (iy0 : ℝ) / 20480 ≤ py) (hy1 : py ≤ (iy1 : ℝ) / 20480) :
    ∃ cx₁ cy₁ cx₂ cy₂ : ℤ,
      (cx₁ - 4 * cy₁) % 11 ≠ (cx₂ - 4 * cy₂) % 11 ∧
      inPlaneTile (px - (cx₁ : ℝ) * (19 / 40)) (py - (cy₁ : ℝ) * (13 / 20)) ∧
      inPlaneTile (px - (cx₂ : ℝ) * (19 / 40)) (py - (cy₂ : ℝ) * (13 / 20)) := by
  dsimp only [hasTwoDistinctColorsZ] at hok
  rw [List.any_eq_true] at hok
  rcases hok with ⟨⟨cx₁, cy₁⟩, hmem₁, hrest⟩
  rw [List.any_eq_true] at hrest
  rcases hrest with ⟨⟨cx₂, cy₂⟩, hmem₂, hne⟩
  rw [List.mem_filter] at hmem₁ hmem₂
  rw [bne_iff_ne] at hne
  exact ⟨cx₁, cy₁, cx₂, cy₂, hne, boxCoveredZ_sound hmem₁.2 hx0 hx1 hy0 hy1,
    boxCoveredZ_sound hmem₂.2 hx0 hx1 hy0 hy1⟩

private lemma quadOkZ_sound : ∀ (d : ℕ) (ix0 ix1 iy0 iy1 : ℤ),
    quadOkZ d ix0 ix1 iy0 iy1 = true →
    ∀ {px py : ℝ},
      (ix0 : ℝ) / 20480 ≤ px → px ≤ (ix1 : ℝ) / 20480 →
      (iy0 : ℝ) / 20480 ≤ py → py ≤ (iy1 : ℝ) / 20480 →
      ∃ cx₁ cy₁ cx₂ cy₂ : ℤ,
        (cx₁ - 4 * cy₁) % 11 ≠ (cx₂ - 4 * cy₂) % 11 ∧
        inPlaneTile (px - (cx₁ : ℝ) * (19 / 40)) (py - (cy₁ : ℝ) * (13 / 20)) ∧
        inPlaneTile (px - (cx₂ : ℝ) * (19 / 40)) (py - (cy₂ : ℝ) * (13 / 20))
  | 0, _, _, _, _, hok, _, _, hx0, hx1, hy0, hy1 =>
      hasTwoDistinctColorsZ_sound hok hx0 hx1 hy0 hy1
  | d + 1, ix0, ix1, iy0, iy1, hok, px, py, hx0, hx1, hy0, hy1 => by
      dsimp only [quadOkZ] at hok
      by_cases hbase : hasTwoDistinctColorsZ ix0 ix1 iy0 iy1 = true
      · exact hasTwoDistinctColorsZ_sound hbase hx0 hx1 hy0 hy1
      · have hbase_f : hasTwoDistinctColorsZ ix0 ix1 iy0 iy1 = false :=
          Bool.eq_false_iff.mpr hbase
        rw [hbase_f] at hok
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
        rcases hok with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        let xm : ℤ := (ix0 + ix1) / 2
        let ym : ℤ := (iy0 + iy1) / 2
        rcases le_total px ((xm : ℝ) / 20480) with hpx | hpx <;>
          rcases le_total py ((ym : ℝ) / 20480) with hpy | hpy
        · exact quadOkZ_sound d ix0 xm iy0 ym h1 hx0 hpx hy0 hpy
        · exact quadOkZ_sound d ix0 xm ym iy1 h3 hx0 hpx hpy hy1
        · exact quadOkZ_sound d xm ix1 iy0 ym h2 hpx hx1 hy0 hpy
        · exact quadOkZ_sound d xm ix1 ym iy1 h4 hpx hx1 hpy hy1

private lemma quadOkZ_root : quadOkZ 9 0 9728 0 13312 = true := by
  decide

/-- The family `planeTwoFoldCover` forms a two-fold cover of `EuclideanSpace ℝ (Fin 2)`. -/
theorem planeTwoFoldCover_twoFold (z : EuclideanSpace ℝ (Fin 2)) :
    ∃ k₁ k₂ : Fin 11, k₁ ≠ k₂ ∧ z ∈ planeTwoFoldCover k₁ ∧ z ∈ planeTwoFoldCover k₂ := by
  let m₀ : ℤ := ⌊z 0 / ((19 : ℝ) / 40)⌋
  let n₀ : ℤ := ⌊z 1 / ((13 : ℝ) / 20)⌋
  let px : ℝ := z 0 - (m₀ : ℝ) * (19 / 40)
  let py : ℝ := z 1 - (n₀ : ℝ) * (13 / 20)
  have hx0 : ((0 : ℤ) : ℝ) / 20480 ≤ px := by
    have hfl := Int.floor_le (z 0 / ((19 : ℝ) / 40))
    have hs : (0 : ℝ) < (19 : ℝ) / 40 := by norm_num
    have hmul := (le_div_iff₀ hs).mp hfl
    dsimp only [px, m₀]
    norm_num
    linarith
  have hx1 : px ≤ ((9728 : ℤ) : ℝ) / 20480 := by
    have hfl := Int.lt_floor_add_one (z 0 / ((19 : ℝ) / 40))
    have hs : (0 : ℝ) < (19 : ℝ) / 40 := by norm_num
    have hmul := (div_lt_iff₀ hs).mp hfl
    dsimp only [px, m₀]
    norm_num
    linarith
  have hy0 : ((0 : ℤ) : ℝ) / 20480 ≤ py := by
    have hfl := Int.floor_le (z 1 / ((13 : ℝ) / 20))
    have hh : (0 : ℝ) < (13 : ℝ) / 20 := by norm_num
    have hmul := (le_div_iff₀ hh).mp hfl
    dsimp only [py, n₀]
    norm_num
    linarith
  have hy1 : py ≤ ((13312 : ℤ) : ℝ) / 20480 := by
    have hfl := Int.lt_floor_add_one (z 1 / ((13 : ℝ) / 20))
    have hh : (0 : ℝ) < (13 : ℝ) / 20 := by norm_num
    have hmul := (div_lt_iff₀ hh).mp hfl
    dsimp only [py, n₀]
    norm_num
    linarith
  obtain ⟨cx₁, cy₁, cx₂, cy₂, hne_mod, htile₁, htile₂⟩ :=
    quadOkZ_sound 9 0 9728 0 13312 quadOkZ_root hx0 hx1 hy0 hy1
  let r₁ : ℤ := ((m₀ + cx₁) - 4 * (n₀ + cy₁)) % 11
  let r₂ : ℤ := ((m₀ + cx₂) - 4 * (n₀ + cy₂)) % 11
  have hr₁_nonneg : 0 ≤ r₁ := Int.emod_nonneg _ (by norm_num)
  have hr₁_lt : r₁ < 11 := Int.emod_lt_of_pos _ (by norm_num)
  have hr₂_nonneg : 0 ≤ r₂ := Int.emod_nonneg _ (by norm_num)
  have hr₂_lt : r₂ < 11 := Int.emod_lt_of_pos _ (by norm_num)
  let k₁ : Fin 11 := ⟨r₁.toNat, by omega⟩
  let k₂ : Fin 11 := ⟨r₂.toNat, by omega⟩
  have hk₁_z : (k₁ : ℤ) = r₁ := by dsimp only [k₁]; omega
  have hk₂_z : (k₂ : ℤ) = r₂ := by dsimp only [k₂]; omega
  have hne : k₁ ≠ k₂ := by
    intro heq
    have hz : r₁ = r₂ := hk₁_z.symm.trans ((congrArg (fun k : Fin 11 ↦ (k : ℤ)) heq).trans hk₂_z)
    have hsub_mod : (((m₀ + cx₁) - 4 * (n₀ + cy₁)) - ((m₀ + cx₂) - 4 * (n₀ + cy₂))) % 11 = 0 := by
      rw [Int.sub_emod]
      change (r₁ - r₂) % 11 = 0
      rw [hz, sub_self, Int.zero_emod]
    have hsame : ((m₀ + cx₁) - 4 * (n₀ + cy₁)) - ((m₀ + cx₂) - 4 * (n₀ + cy₂)) =
        (cx₁ - 4 * cy₁) - (cx₂ - 4 * cy₂) := by ring
    rw [hsame, Int.sub_emod] at hsub_mod
    have h1 : 0 ≤ (cx₁ - 4 * cy₁) % 11 := Int.emod_nonneg _ (by norm_num)
    have h2 : (cx₁ - 4 * cy₁) % 11 < 11 := Int.emod_lt_of_pos _ (by norm_num)
    have h3 : 0 ≤ (cx₂ - 4 * cy₂) % 11 := Int.emod_nonneg _ (by norm_num)
    have h4 : (cx₂ - 4 * cy₂) % 11 < 11 := Int.emod_lt_of_pos _ (by norm_num)
    have heq_mod : (cx₁ - 4 * cy₁) % 11 = (cx₂ - 4 * cy₂) % 11 := by omega
    exact hne_mod heq_mod
  refine ⟨k₁, k₂, hne, ?_, ?_⟩
  · refine ⟨m₀ + cx₁, n₀ + cy₁, hk₁_z.symm, ?_⟩
    have hx_eq : z 0 - ((m₀ + cx₁ : ℤ) : ℝ) * (19 / 40) = px - (cx₁ : ℝ) * (19 / 40) := by
      push_cast; dsimp only [px]; ring
    have hy_eq : z 1 - ((n₀ + cy₁ : ℤ) : ℝ) * (13 / 20) = py - (cy₁ : ℝ) * (13 / 20) := by
      push_cast; dsimp only [py]; ring
    rwa [hx_eq, hy_eq]
  · refine ⟨m₀ + cx₂, n₀ + cy₂, hk₂_z.symm, ?_⟩
    have hx_eq : z 0 - ((m₀ + cx₂ : ℤ) : ℝ) * (19 / 40) = px - (cx₂ : ℝ) * (19 / 40) := by
      push_cast; dsimp only [px]; ring
    have hy_eq : z 1 - ((n₀ + cy₂ : ℤ) : ℝ) * (13 / 20) = py - (cy₂ : ℝ) * (13 / 20) := by
      push_cast; dsimp only [py]; ring
    rwa [hx_eq, hy_eq]

/-- **Claim 2** (`main.tex:259-296`): `χ_ed(ℝ^2) ≤ 12`. -/
theorem denseUnitChromaticNumber_euclidean_two_le_twelve :
    denseUnitChromaticNumber (EuclideanSpace ℝ (Fin 2)) ≤ 12 := by
  have h12 : (11 : ℕ∞) + 1 = 12 := by norm_num
  simpa [h12] using denseUnitChromaticNumber_euclidean_le_add_one_of_twoFold_cover
    planeTwoFoldCover planeTwoFoldCover_unitDistFree planeTwoFoldCover_twoFold

end PlaneElevenCover

end Papers.arxiv_2607_19946
