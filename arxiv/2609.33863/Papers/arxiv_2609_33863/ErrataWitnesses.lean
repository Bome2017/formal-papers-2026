module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykhailo Koreshkov, Maryna Nesterenko,
   "Interactive Torus Parametrization of the One-Dimensional Fibonacci Quasicrystal",
   arXiv:2609.33863, https://arxiv.org/abs/2609.33863. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33863.DeloneHull
public import Papers.arxiv_2609_33863.FibonacciGeometry

/-!
# Formal Counterexamples for Source Statement Discrepancies

This module constructs concrete, compiling counterexamples on genuine Euclidean and Delone-space
carriers for the three statement discrepancies documented in `README.md#formalization-notes`:

1. `norm_sq_fibPhysVec_ne_two_add`: `‖e_phys‖² = 1 + τ⁻² = 2 - τ⁻¹ ≠ 2 + τ⁻¹` (`main.tex`
   line 382).
2. `localNbhd_not_isOpen`: the `(R, ε)`-neighborhood `U_{1, 1/2}(3ℤ)` is not an open set in the
   local topology on `DeloneSpace 1 (1 / 2) 3` (`main.tex` lines 286–294).
3. `puncturedIntGrid_in_hull_not_locallyIndistinguishable`: for the finite-local-complexity
   non-repetitive Delone set `Λ = ℤ \ {0}`, the full integer lattice `ℤ` belongs to `localHull Λ`
   without being locally indistinguishable from `Λ` (`main.tex` line 314).

## Main declarations

- `norm_sq_fibPhysVec_ne_two_add`: squared norm of `fibPhysVec` disagrees with `2 + τ⁻¹`.
- `threeIntSet`, `threeIntDelone`, `localNbhd_not_isOpen`: counterexample showing `U_{R, ε}(A)` is
  a neighborhood basis element rather than an open set.
- `puncturedIntGridSet`, `puncturedIntGridDelone`, `hasFiniteLocalComplexity_puncturedIntGridSet`,
  `intGridDelone_mem_localHull_punctured`,
  `puncturedIntGrid_in_hull_not_locallyIndistinguishable`: counterexample showing repetitivity is
  required for LI-class equality with the local hull.

## Source correspondence

- `main.tex` line 382 (`eq:coord_transform` prose).
- `main.tex` lines 286–294 (local topology neighborhoods).
- `main.tex` line 314 (local hull vs. LI class).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Pointwise

namespace Papers.arxiv_2609_33863

/-- Embedding of `ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def embedReal1D (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![x]

@[simp] theorem embedReal1D_ofLp_zero (x : ℝ) : (embedReal1D x).ofLp 0 = x := rfl

theorem dist_embedReal1D (x y : ℝ) : dist (embedReal1D x) (embedReal1D y) = |x - y| := by
  rw [PiLp.dist_eq_of_L2, Fin.sum_univ_one, embedReal1D_ofLp_zero, embedReal1D_ofLp_zero,
    Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs]

theorem norm_embedReal1D (x : ℝ) : ‖embedReal1D x‖ = |x| := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, embedReal1D_ofLp_zero, Real.norm_eq_abs,
    Real.sqrt_sq_eq_abs, abs_abs]

/-! ### 1. Basis vector squared norm (`main.tex` line 382) -/

/-- The squared norm `‖fibPhysVec‖ ^ 2 = 1 + τ⁻² = 2 - τ⁻¹` does not equal `2 + τ⁻¹`. -/
theorem norm_sq_fibPhysVec_ne_two_add :
    ‖fibPhysVec‖ ^ 2 ≠ 2 + Real.goldenRatio⁻¹ := by
  rw [norm_sq_fibPhysVec]
  exact one_add_inv_goldenRatio_sq_ne_two_add

/-! ### 2. Non-openness of `(R, ε)`-neighborhoods (`main.tex` lines 286–294) -/

/-- The scaled lattice `3ℤ ⊂ ℝ¹`. -/
noncomputable def threeIntSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  Set.range fun k : ℤ ↦ embedReal1D (3 * (k : ℝ))

/-- `3ℤ` is `(1/2, 3)`-Delone in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isDeloneWith_threeIntSet : IsDeloneWith (1 / 2) 3 threeIntSet := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, fun x ↦ ?_⟩⟩
  · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
    have hk : k₁ ≠ k₂ := fun h ↦ hne (by subst h; rfl)
    rw [dist_embedReal1D]
    have h1 : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| :=
      by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)
    have h3 : |(3 * (k₁ : ℝ)) - (3 * (k₂ : ℝ))| = 3 * |(k₁ : ℝ) - (k₂ : ℝ)| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  · let k : ℤ := ⌊x.ofLp 0 / 3⌋
    refine ⟨embedReal1D (3 * (k : ℝ)), ⟨k, rfl⟩, ?_⟩
    have hx : x = embedReal1D (x.ofLp 0) := by ext i; fin_cases i; rfl
    rw [hx, dist_embedReal1D]
    have h0 : 0 ≤ x.ofLp 0 / 3 - (k : ℝ) := sub_nonneg.mpr (Int.floor_le _)
    have h1 : x.ofLp 0 / 3 - (k : ℝ) ≤ 1 := (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- `3ℤ` as a point of `DeloneSpace 1 (1 / 2) 3`. -/
noncomputable def threeIntDelone : DeloneSpace 1 (1 / 2) 3 :=
  ⟨threeIntSet, isDeloneWith_threeIntSet⟩

/-- The set `3ℤ ∪ {u}` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def threeIntPlusPt (u : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  insert (embedReal1D u) threeIntSet

/-- For `1 / 2 ≤ u ≤ 1`, `3ℤ ∪ {u}` is `(1/2, 3)`-Delone. -/
theorem isDeloneWith_threeIntPlusPt {u : ℝ} (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 1) :
    IsDeloneWith (1 / 2) 3 (threeIntPlusPt u) := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩⟩
  · have hsep_k : ∀ k : ℤ, 1 / 2 ≤ dist (embedReal1D u) (embedReal1D (3 * (k : ℝ))) := fun k ↦ by
      rw [dist_embedReal1D]
      rcases le_or_gt k 0 with hk0 | hk1
      · have hkR : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        rw [abs_of_neg (by linarith)]; linarith
    rintro a (rfl | ⟨k₁, rfl⟩) b (rfl | ⟨k₂, rfl⟩) hne
    · exact absurd rfl hne
    · exact hsep_k k₂
    · rw [dist_comm]; exact hsep_k k₁
    · exact isDeloneWith_threeIntSet.1.2 _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
  · intro x
    obtain ⟨y, hy, hxy⟩ := isDeloneWith_threeIntSet.2.2 x
    exact ⟨y, Or.inr hy, hxy⟩

/-- The `(1, 1/2)`-neighborhood of `3ℤ` in `DeloneSpace 1 (1 / 2) 3` is not open in the local
topology. -/
theorem localNbhd_not_isOpen :
    ¬ IsOpen {B : DeloneSpace 1 (1 / 2) 3 | localClose 1 (1 / 2) threeIntDelone.1 B.1} := by
  intro hopen
  let B₀ : DeloneSpace 1 (1 / 2) 3 :=
    ⟨threeIntPlusPt 1, isDeloneWith_threeIntPlusPt (by norm_num) (le_refl 1)⟩
  have hB₀ : B₀ ∈ {B : DeloneSpace 1 (1 / 2) 3 | localClose 1 (1 / 2) threeIntDelone.1 B.1} := by
    refine ⟨?_, ?_⟩
    · rintro y ⟨rfl | ⟨k, rfl⟩, hyR⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_embedReal1D] at hyR
        norm_num at hyR
      · exact mem_add_ball_zero_iff.mpr ⟨embedReal1D (3 * (k : ℝ)), ⟨k, rfl⟩, by norm_num⟩
    · rintro y ⟨hy, _⟩
      exact mem_add_ball_zero_iff.mpr ⟨y, Or.inr hy, by norm_num⟩
  obtain ⟨⟨R', ε'⟩, ⟨hR', hε'⟩, hsub⟩ :=
    (nhds_hasBasis_localClose B₀).mem_iff.mp (hopen.mem_nhds hB₀)
  let δ : ℝ := min (1 / 4) (ε' / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε')
  have hδ_le1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_lt : δ < ε' := (min_le_right _ _).trans_lt (half_lt_self hε')
  let C : DeloneSpace 1 (1 / 2) 3 :=
    ⟨threeIntPlusPt (1 - δ), isDeloneWith_threeIntPlusPt (by linarith) (by linarith)⟩
  have hBC : localClose R' ε' B₀.1 C.1 := by
    refine ⟨?_, ?_⟩
    · rintro y ⟨rfl | ⟨k, rfl⟩, _⟩
      · refine mem_add_ball_zero_iff.mpr ⟨embedReal1D 1, Or.inl rfl, ?_⟩
        rw [dist_embedReal1D, show (1 - δ) - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
        exact hδ_lt
      · exact mem_add_ball_zero_iff.mpr ⟨embedReal1D (3 * (k : ℝ)), Or.inr ⟨k, rfl⟩,
          by simpa using hε'⟩
    · rintro y ⟨rfl | ⟨k, rfl⟩, _⟩
      · refine mem_add_ball_zero_iff.mpr ⟨embedReal1D (1 - δ), Or.inl rfl, ?_⟩
        rw [dist_embedReal1D, show 1 - (1 - δ) = δ by ring, abs_of_pos hδ_pos]; exact hδ_lt
      · exact mem_add_ball_zero_iff.mpr ⟨embedReal1D (3 * (k : ℝ)), Or.inr ⟨k, rfl⟩,
          by simpa using hε'⟩
  have hAC := hsub hBC
  have hmem_ball : embedReal1D (1 - δ) ∈ C.1 ∩ Metric.ball 0 1 := by
    refine ⟨Or.inl rfl, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_embedReal1D, abs_of_pos (by linarith)]
    linarith
  obtain ⟨a, ⟨k, rfl⟩, hdist⟩ := mem_add_ball_zero_iff.mp (hAC.1 hmem_ball)
  rw [dist_embedReal1D] at hdist
  rcases le_or_gt k 0 with hk0 | hk1
  · have hkR : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
    rw [abs_of_nonneg (by linarith)] at hdist; linarith
  · have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    rw [abs_of_neg (by linarith)] at hdist; linarith

/-! ### 3. Non-repetitive FLC Delone set with strictly larger local hull (`main.tex` line 314) -/

/-- The punctured integer grid `ℤ \ {0}` embedded in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def puncturedIntGridSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  intGridSet 1 \ {0}

private lemma toLp_fin1_eq_embedReal1D (k : Fin 1 → ℤ) :
    (WithLp.toLp 2 fun i : Fin 1 ↦ (k i : ℝ)) = embedReal1D (k 0 : ℝ) := by
  ext i; fin_cases i; rfl

theorem mem_puncturedIntGridSet_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ puncturedIntGridSet ↔ ∃ k : ℤ, k ≠ 0 ∧ embedReal1D (k : ℝ) = x := by
  simp only [puncturedIntGridSet, Set.mem_sdiff, Set.mem_singleton_iff]
  rw [mem_intGridSet_iff]
  constructor
  · rintro ⟨⟨k, rfl⟩, hne⟩
    refine ⟨k 0, fun hk ↦ hne ?_, (toLp_fin1_eq_embedReal1D k).symm⟩
    ext i; fin_cases i; simp [hk]
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨fun _ ↦ k, ?_⟩, fun h0 ↦ hk ?_⟩
    · ext i; fin_cases i; rfl
    · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
      exact Int.cast_eq_zero.mp h

/-- `ℤ \ {0}` is `(1, 3)`-Delone in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isDeloneWith_puncturedIntGridSet : IsDeloneWith 1 3 puncturedIntGridSet := by
  refine ⟨⟨zero_lt_one, fun x hx y hy hne ↦
      (isDeloneWith_intGridSet 1).1.2 x hx.1 y hy.1 hne⟩, ⟨by norm_num, fun x ↦ ?_⟩⟩
  obtain ⟨y, ⟨k, rfl⟩, hxy⟩ := (isDeloneWith_intGridSet 1).2.2 x
  dsimp only at hxy
  rw [toLp_fin1_eq_embedReal1D] at hxy
  norm_num at hxy
  by_cases hk : k 0 = 0
  · refine ⟨embedReal1D 1, mem_puncturedIntGridSet_iff.mpr ⟨1, one_ne_zero, by simp⟩, ?_⟩
    have h01 : dist (embedReal1D (k 0 : ℝ)) (embedReal1D 1) = 1 := by
      rw [hk, Int.cast_zero, dist_embedReal1D]; norm_num
    exact (dist_triangle x (embedReal1D (k 0 : ℝ)) (embedReal1D 1)).trans (by linarith)
  · exact ⟨embedReal1D (k 0 : ℝ), mem_puncturedIntGridSet_iff.mpr ⟨k 0, hk, rfl⟩,
      hxy.trans (by norm_num)⟩

/-- `ℤ \ {0}` as a point of `DeloneSpace 1 1 3`. -/
noncomputable def puncturedIntGridDelone : DeloneSpace 1 1 3 :=
  ⟨puncturedIntGridSet, isDeloneWith_puncturedIntGridSet⟩

/-- `ℤ` as a point of `DeloneSpace 1 1 3`. -/
noncomputable def intGridDeloneOne : DeloneSpace 1 1 3 :=
  ⟨intGridSet 1, by
    have h := isDeloneWith_intGridSet 1
    refine ⟨h.1, ⟨by norm_num, fun x ↦ ?_⟩⟩
    obtain ⟨y, hy, hxy⟩ := h.2.2 x
    norm_num at hxy
    exact ⟨y, hy, hxy.trans (by norm_num)⟩⟩

/-- `ℤ \ {0}` has finite local complexity because every centered `r`-patch is a subset of the
finite set `ℤ ∩ B_r(0)`. -/
theorem hasFiniteLocalComplexity_puncturedIntGridSet :
    HasFiniteLocalComplexity puncturedIntGridSet := by
  intro r hr
  let B : Set (EuclideanSpace ℝ (Fin 1)) := intGridSet 1 ∩ Metric.ball 0 r
  have hB_fin : B.Finite := (isDeloneWith_intGridSet 1).1.finite_inter_ball 0 r
  refine (hB_fin.powerset).subset ?_
  rintro P ⟨x, hx, rfl⟩ z ⟨u, ⟨hu, hur⟩, rfl⟩
  obtain ⟨kx, -, rfl⟩ := mem_puncturedIntGridSet_iff.mp hx
  obtain ⟨ku, -, rfl⟩ := mem_puncturedIntGridSet_iff.mp hu
  refine ⟨⟨fun _ ↦ ku - kx, ?_⟩, ?_⟩
  · ext i; fin_cases i; simp [embedReal1D, vadd_eq_add]; ring
  · dsimp only [vadd_eq_add]
    rw [Metric.mem_ball] at hur
    rw [Metric.mem_ball, dist_zero_right, neg_add_eq_sub, ← dist_eq_norm]
    exact hur

/-- `ℤ` belongs to the local hull of `ℤ \ {0}`. -/
theorem intGridDelone_mem_localHull_punctured :
    intGridDeloneOne ∈ localHull puncturedIntGridDelone := by
  rw [mem_localHull_iff_forall_localClose]
  intro R₀ hR₀ ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge (R₀ + 1)
  let t : EuclideanSpace ℝ (Fin 1) := embedReal1D ((N : ℝ) + 1)
  have hball_eq : (t +ᵥ puncturedIntGridSet) ∩ Metric.ball 0 R₀ =
      intGridSet 1 ∩ Metric.ball 0 R₀ := by
    ext z; simp only [mem_inter_iff, Metric.mem_ball, dist_zero_right]
    refine ⟨fun ⟨⟨u, hu, heq⟩, hzR⟩ ↦ ⟨?_, hzR⟩, fun ⟨hzZ, hzR⟩ ↦ ⟨?_, hzR⟩⟩
    · obtain ⟨k, -, rfl⟩ := mem_puncturedIntGridSet_iff.mp hu
      refine ⟨fun _ ↦ (N + 1 : ℤ) + k, ?_⟩
      ext i; fin_cases i
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
      simp only [vadd_eq_add, PiLp.add_apply, embedReal1D, t, Matrix.cons_val_zero] at h0 ⊢
      push_cast; linarith
    · obtain ⟨m, rfl⟩ := hzZ
      dsimp only at hzR ⊢
      rw [toLp_fin1_eq_embedReal1D] at hzR ⊢
      let k : ℤ := m 0 - (N + 1 : ℤ)
      have hk : k ≠ 0 := by
        intro hk0
        have hm : m 0 = (N + 1 : ℤ) := sub_eq_zero.mp hk0
        rw [norm_embedReal1D, hm] at hzR
        have hpos : (0 : ℝ) ≤ ((N + 1 : ℤ) : ℝ) := by positivity
        rw [abs_of_nonneg hpos] at hzR; push_cast at hzR; linarith
      refine ⟨embedReal1D (k : ℝ), mem_puncturedIntGridSet_iff.mpr ⟨k, hk, rfl⟩, ?_⟩
      ext i; fin_cases i
      simp only [vadd_eq_add, PiLp.add_apply, embedReal1D, t, k]
      push_cast; ring_nf
  refine ⟨t, ?_⟩
  change (t +ᵥ puncturedIntGridSet) ∩ Metric.ball 0 R₀ ⊆ intGridSet 1 + Metric.ball 0 ε ∧
    intGridSet 1 ∩ Metric.ball 0 R₀ ⊆ (t +ᵥ puncturedIntGridSet) + Metric.ball 0 ε
  exact ⟨by rw [hball_eq]; exact (localClose_refl hε _).1,
    by rw [← hball_eq]; exact (localClose_refl hε _).2⟩

/-- `ℤ` is in `localHull (ℤ \ {0})`, yet `ℤ \ {0}` and `ℤ` are not locally indistinguishable
because `1 ∈ ℤ \ {0}` has no neighbor at distance `1` to its left. -/
theorem puncturedIntGrid_in_hull_not_locallyIndistinguishable :
    intGridDeloneOne ∈ localHull puncturedIntGridDelone ∧
      ¬ LocallyIndistinguishable puncturedIntGridDelone.1 intGridDeloneOne.1 := by
  refine ⟨intGridDelone_mem_localHull_punctured, fun hLI ↦ ?_⟩
  have h1 : embedReal1D 1 ∈ puncturedIntGridSet :=
    mem_puncturedIntGridSet_iff.mpr ⟨1, one_ne_zero, by simp⟩
  obtain ⟨t, ht⟩ := hLI.1 (embedReal1D 1) h1 (3 / 2) (by norm_num)
  have h1_patch : embedReal1D 1 ∈ patch puncturedIntGridSet (embedReal1D 1) (3 / 2) :=
    ⟨h1, mem_ball_self (by norm_num)⟩
  have ht1_mem : t + embedReal1D 1 ∈ intGridSet 1 :=
    (ht ▸ (Set.vadd_mem_vadd_set (a := t) h1_patch)).1
  obtain ⟨m, hm⟩ := ht1_mem
  dsimp only at hm
  rw [toLp_fin1_eq_embedReal1D] at hm
  have ht_eq : t = embedReal1D ((m 0 : ℝ) - 1) := by
    ext i; fin_cases i
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hm
    simp only [PiLp.add_apply, embedReal1D_ofLp_zero] at h0 ⊢
    change t.ofLp 0 = (m 0 : ℝ) - 1
    linarith
  have ht_patch : t ∈ patch (intGridSet 1) (t + embedReal1D 1) (3 / 2) := by
    refine ⟨⟨fun _ ↦ m 0 - 1, ?_⟩, ?_⟩
    · ext i; fin_cases i; simp [ht_eq, embedReal1D]
    · rw [Metric.mem_ball, dist_eq_norm, show t - (t + embedReal1D 1) = -embedReal1D 1 by abel,
        norm_neg, norm_embedReal1D]
      norm_num
  have ht_pre : t ∈ t +ᵥ patch puncturedIntGridSet (embedReal1D 1) (3 / 2) := ht.symm ▸ ht_patch
  obtain ⟨u, ⟨hu, _⟩, hut⟩ := ht_pre
  have hu0 : u = 0 := add_left_cancel (hut.trans (add_zero t).symm)
  exact hu.2 hu0

end Papers.arxiv_2609_33863
