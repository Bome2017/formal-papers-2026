module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabh Singh, "Proof of the Finiteness of the
   Chromatic Number of Two-Dimensional Lacunary Distance Graphs", arXiv:2606.22539,
   https://arxiv.org/abs/2606.22539. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.LacunaryMatrix.Avoidance
public import Papers.arxiv_2606_22539.TorusBinColoring

/-!
# Finiteness of the Chromatic Number of 2D Lacunary Integer Distance Graphs

This module formalizes Sections 3 and 4 of `arXiv:2606.22539`: the Broderick–Fishman–Kleinbock
lacunary matrix avoidance theorem (in the uniformly separated form; see
`README.md#formalization-notes`), the
deduction that every lacunary 2D integer displacement sequence yields a lonely distance set, and
the main theorem establishing finite chromatic number for `intDistanceGraph (Set.range d)`,
together with a concrete non-degenerate 2D witness and the matrix-level counterexample for per-`k`
uniform discreteness.

## Main declarations

- `Papers.arxiv_2606_22539.bfk_lacunary_matrix`: Broderick–Fishman–Kleinbock lacunary matrix
  avoidance theorem for uniformly `ρ`-separated target sets `Z k`.
- `Papers.arxiv_2606_22539.bfk_per_k_uniformly_discrete_counterexample`: `1 × 1` matrix
  counterexample showing that per-`k` `Metric.IsUniformlyDiscrete (Z k)` without a uniform
  separation lower bound permits `Matrix.lacunaryAvoidanceSet M Z = ∅`.
- `Papers.arxiv_2606_22539.isLonely_of_isLacunary2D`: every lacunary sequence
  `d : ℕ → ℤ × ℤ` has a lonely range `Set.range d`.
- `Papers.arxiv_2606_22539.exists_colorable_of_isLacunary2D`,
  `Papers.arxiv_2606_22539.chromaticNumber_lt_top_of_isLacunary2D`,
  `Papers.arxiv_2606_22539.chromaticNumber_ne_top_of_isLacunary2D`: main theorem showing
  `intDistanceGraph (Set.range d)` has finite chromatic number.
- `Papers.arxiv_2606_22539.isLacunary2D_two_three_pow`,
  `Papers.arxiv_2606_22539.chromaticNumber_intDistanceGraph_two_three_pow_ne_top`: explicit
  non-degenerate 2D witness `d k = (2 ^ k, 3 ^ k)`.

## Source correspondence

- `main-paper.tex` (`arXiv:2606.22539`):
  - Section 3 (Theorem 1 `bfk_lacunary_matrix`, Proposition 1 `isLonely_of_isLacunary2D`).
  - Section 4 (Main Theorem `chromaticNumber_ne_top_of_isLacunary2D`).

## Formalization Notes

- Theorem 1 in `main-paper.tex` assumes only that each `Z_k` is uniformly discrete without a
  uniform separation lower bound `ρ > 0` independent of `k`. The counterexample
  `bfk_per_k_uniformly_discrete_counterexample` refutes that literal statement; Theorem 1 is
  repaired via `∀ k, Metric.IsUniformlyDiscreteWith ρ (Z k)`. Proposition 1 and the Main
  Theorem use constant `Z_k = ℤ` (`ρ = 1`) and are unaffected.
-/

@[expose] public section

namespace Papers.arxiv_2606_22539

open scoped Matrix.Norms.L2Operator

/-- **Broderick–Fishman–Kleinbock lacunary matrix avoidance theorem** (uniformly `ρ`-separated
repaired form): for any lacunary sequence of `m × n` real matrices `M` and uniformly
`ρ`-separated sequence `Z : ℕ → Set (EuclideanSpace ℝ (Fin m))`, the avoidance set
`Matrix.lacunaryAvoidanceSet M Z` is nonempty. -/
theorem bfk_lacunary_matrix {m n : ℕ} {M : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hM : PaperLib.Matrix.IsLacunaryMatrixSeq M) {ρ : ℝ} {Z : ℕ → Set (EuclideanSpace ℝ (Fin m))}
    (hZ : ∀ k : ℕ, Metric.IsUniformlyDiscreteWith ρ (Z k)) :
    (PaperLib.Matrix.lacunaryAvoidanceSet M Z).Nonempty :=
  PaperLib.Matrix.nonempty_lacunaryAvoidanceSet hM hZ

/-- Counterexample showing that per-`k` uniform discreteness (`∀ k, Metric.IsUniformlyDiscrete
(Z k)`) without a uniform separation bound `ρ > 0` across `k` is insufficient for the lacunary
matrix avoidance theorem: for `M k = (2 ^ k)` and `Z k = {m / (k + 1) : m ∈ ℤ}`, `M` is
lacunary and every `Z k` is uniformly discrete, yet `Matrix.lacunaryAvoidanceSet M Z = ∅`. -/
theorem bfk_per_k_uniformly_discrete_counterexample :
    let M : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ Matrix.of (fun _ _ ↦ (2 : ℝ) ^ k)
    let Z : ℕ → Set (EuclideanSpace ℝ (Fin 1)) :=
      fun k ↦ Set.range fun m : ℤ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (m : ℝ) / ((k + 1 : ℕ) : ℝ))
    PaperLib.Matrix.IsLacunaryMatrixSeq M ∧
      (∀ k : ℕ, Metric.IsUniformlyDiscrete (Z k)) ∧
      PaperLib.Matrix.lacunaryAvoidanceSet M Z = ∅ := by
  intro M Z
  have hnorm (k : ℕ) : ‖M k‖ = (2 : ℝ) ^ k := by
    rw [← PaperLib.Matrix.norm_euclideanCLM]
    have hrow : M k = Matrix.of (fun _ : Fin 1 ↦ ![(2 : ℝ) ^ k]) := by
      ext i j
      fin_cases i
      fin_cases j
      simp [M]
    rw [hrow, PaperLib.Matrix.norm_euclideanCLM_row, EuclideanSpace.norm_eq]
    simp [Finset.univ_unique]
  refine ⟨?_, ?_, ?_⟩
  · rw [PaperLib.Matrix.isLacunaryMatrixSeq_iff]
    refine ⟨by simp [hnorm 0], 2, by norm_num, fun k ↦ ?_⟩
    rw [hnorm k, hnorm (k + 1), pow_succ']
  · intro k
    refine ⟨1 / ((k + 1 : ℕ) : ℝ), by positivity, fun _ hx _ hy hxy ↦ ?_⟩
    rcases hx with ⟨m, rfl⟩
    rcases hy with ⟨n, rfl⟩
    have hmn : m ≠ n := fun h ↦ hxy (by subst h; rfl)
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have h1 : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
    rw [EuclideanSpace.dist_eq, Finset.univ_unique, Finset.sum_singleton,
      Real.sqrt_sq dist_nonneg, Real.dist_eq]
    simp only [← sub_div, abs_div, abs_of_pos hk_pos]
    exact div_le_div_of_nonneg_right h1 hk_pos.le
  · ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hx_real :
        x ∈ PaperLib.Real.lacunaryAvoidanceSet
          (fun k (u : EuclideanSpace ℝ (Fin 1)) ↦
            ((2 : ℝ) ^ k • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) u)
          (fun k ↦ Set.range fun m : ℤ ↦ (m : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      rw [PaperLib.Real.mem_lacunaryAvoidanceSet_iff_exists_pos]
      rw [PaperLib.Matrix.lacunaryAvoidanceSet_def,
        PaperLib.Real.mem_lacunaryAvoidanceSet_iff_exists_pos] at hx
      obtain ⟨δ, hδ, hdist⟩ := hx
      refine ⟨δ, hδ, fun k _ ⟨m, hm⟩ ↦ ?_⟩
      subst hm
      have hmem := hdist k (WithLp.toLp 2 (fun _ : Fin 1 ↦ (m : ℝ) / ((k + 1 : ℕ) : ℝ))) ⟨m, rfl⟩
      have hcoord :
          dist (PaperLib.Matrix.euclideanCLM (M k) x)
              (WithLp.toLp 2 (fun _ : Fin 1 ↦ (m : ℝ) / ((k + 1 : ℕ) : ℝ))) =
            dist (((2 : ℝ) ^ k • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) x)
              ((m : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        rw [EuclideanSpace.dist_eq, Finset.univ_unique, Finset.sum_singleton,
          Real.sqrt_sq dist_nonneg]
        congr 1
        change PaperLib.Matrix.euclideanCLM (M k) x 0 =
          ((2 : ℝ) ^ k • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) x
        rw [PaperLib.Matrix.euclideanCLM_apply_coord, Finset.univ_unique, Finset.sum_singleton]
        simp [M, smul_eq_mul]
      rwa [hcoord] at hmem
    have hempty := PaperLib.Real.lacunaryAvoidanceSet_inv_nat_eq_empty.2.2.2
    rw [hempty] at hx_real
    exact hx_real

/-- Every lacunary sequence `d : ℕ → ℤ × ℤ` has a lonely displacement set `Set.range d`. -/
theorem isLonely_of_isLacunary2D {d : ℕ → ℤ × ℤ} (hd : IsLacunary2D d) :
    IsLonely (Set.range d) := by
  let M : ℕ → Matrix (Fin 1) (Fin 2) ℝ :=
    fun k ↦ Matrix.of (fun (_ : Fin 1) ↦ ![(d k).1, (d k).2])
  have hM_norm (k : ℕ) : ‖M k‖ = ‖toEuclidean (d k)‖ := by
    rw [← PaperLib.Matrix.norm_euclideanCLM]
    exact PaperLib.Matrix.norm_euclideanCLM_row ![(d k).1, (d k).2]
  have hM : PaperLib.Matrix.IsLacunaryMatrixSeq M := by
    rw [PaperLib.Matrix.isLacunaryMatrixSeq_iff]
    rcases hd.2 with ⟨r, hr, hstep⟩
    refine ⟨?_, r, hr, fun k ↦ ?_⟩
    · rw [hM_norm 0]
      exact norm_toEuclidean_pos (hd.ne_zero 0)
    · rw [hM_norm k, hM_norm (k + 1)]
      exact hstep k
  let Z : ℕ → Set (EuclideanSpace ℝ (Fin 1)) :=
    fun _ ↦ Set.range fun m : ℤ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (m : ℝ))
  have hZ : ∀ k : ℕ, Metric.IsUniformlyDiscreteWith 1 (Z k) := by
    intro _
    refine ⟨zero_lt_one, fun _ hx _ hy hxy ↦ ?_⟩
    rcases hx with ⟨m, rfl⟩
    rcases hy with ⟨n, rfl⟩
    have hmn : m ≠ n := fun h ↦ hxy (by subst h; rfl)
    have h1 : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
    rw [EuclideanSpace.dist_eq, Finset.univ_unique, Finset.sum_singleton,
      Real.sqrt_sq dist_nonneg, Real.dist_eq]
    simpa using h1
  obtain ⟨α₀, δ, hδ, hdist⟩ :=
    PaperLib.Matrix.exists_forall_dist_ge_of_isLacunaryMatrixSeq hM hZ
  let α : ℝ × ℝ := (Int.fract (α₀ 0), Int.fract (α₀ 1))
  refine ⟨δ, α, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hδ, ?_⟩
  rintro _ ⟨k, rfl⟩
  have heval : PaperLib.Matrix.euclideanCLM (M k) α₀ 0 =
      ((d k).1 : ℝ) * α₀ 0 + ((d k).2 : ℝ) * α₀ 1 := by
    rw [PaperLib.Matrix.euclideanCLM_apply_coord, Fin.sum_univ_two]
    simp [M]
  have hdist_int : δ ≤ Real.distInt (((d k).1 : ℝ) * α₀ 0 + ((d k).2 : ℝ) * α₀ 1) := by
    obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (((d k).1 : ℝ) * α₀ 0 + ((d k).2 : ℝ) * α₀ 1)
    rw [hm, ← heval]
    have hmem := hdist k (WithLp.toLp 2 (fun _ : Fin 1 ↦ (m : ℝ))) ⟨m, rfl⟩
    have hnorm :
        dist (PaperLib.Matrix.euclideanCLM (M k) α₀)
            (WithLp.toLp 2 (fun _ : Fin 1 ↦ (m : ℝ))) =
          |PaperLib.Matrix.euclideanCLM (M k) α₀ 0 - (m : ℝ)| := by
      rw [EuclideanSpace.dist_eq, Finset.univ_unique, Finset.sum_singleton,
        Real.sqrt_sq dist_nonneg, Real.dist_eq]
      rfl
    rwa [hnorm] at hmem
  have hshift :
      ((d k).1 : ℝ) * α.1 + ((d k).2 : ℝ) * α.2 =
        (((d k).1 : ℝ) * α₀ 0 + ((d k).2 : ℝ) * α₀ 1) -
          ((((d k).1 * ⌊α₀ 0⌋ + (d k).2 * ⌊α₀ 1⌋ : ℤ)) : ℝ) := by
    have ha0 : Int.fract (α₀ 0) = α₀ 0 - (⌊α₀ 0⌋ : ℝ) := rfl
    have ha1 : Int.fract (α₀ 1) = α₀ 1 - (⌊α₀ 1⌋ : ℝ) := rfl
    dsimp only [α]
    rw [ha0, ha1]
    push_cast
    ring
  rwa [hshift, Real.distInt_sub_intCast]

/-- **Main theorem** (colorability form): for every lacunary sequence `d : ℕ → ℤ × ℤ`, the
integer distance graph `intDistanceGraph (Set.range d)` is `n`-colourable for some `n : ℕ`. -/
theorem exists_colorable_of_isLacunary2D {d : ℕ → ℤ × ℤ} (hd : IsLacunary2D d) :
    ∃ n : ℕ, (intDistanceGraph (Set.range d)).Colorable n := by
  obtain ⟨δ, hδ⟩ := isLonely_of_isLacunary2D hd
  exact ⟨(Nat.floor (2 / δ) + 1) ^ 2, colorable_of_isLonelyWith hδ⟩

/-- **Main theorem** (`< ⊤` form): for every lacunary sequence `d : ℕ → ℤ × ℤ`,
`(intDistanceGraph (Set.range d)).chromaticNumber < ⊤`. -/
theorem chromaticNumber_lt_top_of_isLacunary2D {d : ℕ → ℤ × ℤ} (hd : IsLacunary2D d) :
    (intDistanceGraph (Set.range d)).chromaticNumber < ⊤ := by
  obtain ⟨δ, hδ⟩ := isLonely_of_isLacunary2D hd
  exact (chromaticNumber_le_of_isLonelyWith hδ).trans_lt (ENat.natCast_lt_top _)

/-- **Main theorem**: for every lacunary sequence `d : ℕ → ℤ × ℤ`, the integer distance graph
`intDistanceGraph (Set.range d)` has finite chromatic number (`chromaticNumber ≠ ⊤`). -/
theorem chromaticNumber_ne_top_of_isLacunary2D {d : ℕ → ℤ × ℤ} (hd : IsLacunary2D d) :
    (intDistanceGraph (Set.range d)).chromaticNumber ≠ ⊤ :=
  (chromaticNumber_lt_top_of_isLacunary2D hd).ne

/-- Non-degenerate 2D non-vacuity witness: `d k = (2 ^ k, 3 ^ k)` satisfies `IsLacunary2D`
with growth ratio `r = 2`. -/
theorem isLacunary2D_two_three_pow :
    IsLacunary2D (fun k : ℕ ↦ ((2 : ℤ) ^ k, (3 : ℤ) ^ k)) := by
  refine ⟨fun k h ↦ ?_, 2, by norm_num, fun k ↦ ?_⟩
  · have h1 := congrArg Prod.fst h
    simp only [Prod.fst_zero, pow_eq_zero_iff', OfNat.ofNat_ne_zero, ne_eq, false_and] at h1
  · rw [← Real.sqrt_sq (norm_nonneg (toEuclidean ((2 : ℤ) ^ (k + 1), (3 : ℤ) ^ (k + 1))))]
    have hnonneg : 0 ≤ (2 : ℝ) * ‖toEuclidean ((2 : ℤ) ^ k, (3 : ℤ) ^ k)‖ := by positivity
    rw [← Real.sqrt_sq hnonneg]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, norm_toEuclidean_sq, norm_toEuclidean_sq]
    push_cast
    rw [pow_succ (2 : ℝ) k, pow_succ (3 : ℝ) k]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k, pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) k]

/-- Non-degenerate 2D non-vacuity witness for the Main Theorem: the integer distance graph
generated by `(2 ^ k, 3 ^ k)` has finite chromatic number. -/
theorem chromaticNumber_intDistanceGraph_two_three_pow_ne_top :
    (intDistanceGraph (Set.range fun k : ℕ ↦ ((2 : ℤ) ^ k, (3 : ℤ) ^ k))).chromaticNumber ≠ ⊤ :=
  chromaticNumber_ne_top_of_isLacunary2D isLacunary2D_two_three_pow

end Papers.arxiv_2606_22539
