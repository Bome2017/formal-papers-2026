module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Pena, Elias Wirth, "Calculus of the
   Facial Distance", arXiv:2608.28971, https://arxiv.org/abs/2608.28971. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28971.Facets

import Mathlib.Algebra.Order.Chebyshev

/-!
# Facial Distance of Simplex-Like Polytopes and Standard Simplices

Concrete evaluations and facet-exposing lower bounds on the facial distance, diameter, and
facial-distance-to-diameter ratio for simplex-like polytopes and the standard simplex in
$\mathbb{R}^n$:

- **Simplex-like polytopes**: `IsSimplexLikePolytope`, coordinate facet-exposing directions for
  polytopes of the form $\{x \in \mathbb{R}^n \mid A x = b,\; x \ge 0\}$, unit inner exposing gaps
  $\sigma(e_j) = 1$, sparsity-based affine-distance lower bounds via `zeroCoords`, facial distance
  bound $1 / \sqrt{n} \le \Phi(\mathcal{C})$, Euclidean diameter bound
  $\mathrm{diam}(\mathcal{C}) \le \sqrt{n}$, and ratio bound
  $1 / n \le \Phi(\mathcal{C}) / \mathrm{diam}(\mathcal{C})$.
- **Standard simplex**: `euclideanStdSimplex`, convex-hull and extreme-point characterization,
  coordinate facets and unit exposing gaps for $n \ge 2$, facet-calculus lower bound
  $1 / \sqrt{n - 1} \le \Phi(\Delta_n)$, exact parity formula for $\Phi(\Delta_n)$, exact Euclidean
  diameter $\sqrt{2}$, and ratio bound $\sqrt{2} / \sqrt{n} \le \Phi(\Delta_n) /
  \mathrm{diam}(\Delta_n)$.

## Main declarations

- `Papers.arxiv_2608_28971.IsSimplexLikePolytope`: polytopes of the form
  $\{x \in \mathbb{R}^n \mid A x = b,\; x \ge 0\}$ with vertices in $\{0, 1\}^n$.
- `Papers.arxiv_2608_28971.exists_coord_isInnerFaceExposingDir_of_isFacet`,
  `Papers.arxiv_2608_28971.innerExposingGap_single_of_isSimplexLikePolytope`,
  `Papers.arxiv_2608_28971.zeroCoords`,
  `Papers.arxiv_2608_28971.one_div_sqrt_zeroCoords_le_setDist_affineSpan`,
  `Papers.arxiv_2608_28971.one_div_sqrt_le_facialDist_of_isSimplexLikePolytope`,
  `Papers.arxiv_2608_28971.diam_le_sqrt_of_isSimplexLikePolytope`,
  `Papers.arxiv_2608_28971.one_div_le_facialDist_div_diam_of_isSimplexLikePolytope`:
  coordinate facet exposure and $1 / \sqrt{n}$ facial-distance and $1 / n$ ratio lower bounds for
  simplex-like polytopes.
- `Papers.arxiv_2608_28971.euclideanStdSimplex`,
  `Papers.arxiv_2608_28971.isSimplexLikePolytope_euclideanStdSimplex`,
  `Papers.arxiv_2608_28971.isFacet_euclideanStdSimplex_iff`,
  `Papers.arxiv_2608_28971.one_div_sqrt_sub_one_le_facialDist_euclideanStdSimplex`,
  `Papers.arxiv_2608_28971.facialDist_euclideanStdSimplex`,
  `Papers.arxiv_2608_28971.diam_euclideanStdSimplex`,
  `Papers.arxiv_2608_28971.sqrt_two_div_sqrt_le_facialDist_div_diam_euclideanStdSimplex`:
  standard simplex facets, facet-calculus bound, exact parity formula, diameter, and ratio bound.

## Source correspondence

`arxiv.tex` (`arXiv:2608.28971v1`, formalized under standard Lean
axioms):
- Section 6, Example 6.1 (, lines 461–492) and Section 7 (line 615):
  `euclideanStdSimplex`, `euclideanStdSimplex_eq_convexHull`, `isPolytope_euclideanStdSimplex`,
  `extremePoints_euclideanStdSimplex`, `isSimplexLikePolytope_euclideanStdSimplex`,
  `isFacet_euclideanStdSimplex_coord`, `one_div_sqrt_sub_one_le_facialDist_euclideanStdSimplex`,
  `facialDist_euclideanStdSimplex`, `diam_euclideanStdSimplex`,
  `sqrt_two_div_sqrt_le_facialDist_div_diam_euclideanStdSimplex`.
- Section 6, Definition 6.5 (lines 575–578), Proposition 6.6 (,
  lines 582–595), Example 6.7 (, lines 598–609), and Section 7 (line 615):
  `IsSimplexLikePolytope`, `exists_coord_isInnerFaceExposingDir_of_isFacet`,
  `innerExposingGap_single_of_isSimplexLikePolytope`, `zeroCoords`,
  `one_div_sqrt_zeroCoords_le_setDist_affineSpan`,
  `one_div_sqrt_le_facialDist_of_isSimplexLikePolytope`,
  `diam_le_sqrt_of_isSimplexLikePolytope`,
  `one_div_le_facialDist_div_diam_of_isSimplexLikePolytope`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology Matrix

namespace Papers.arxiv_2608_28971

/-! ### Simplex-like polytopes and coordinate facet exposure -/

section SimplexLikePolytopes

/-- A subset `C` of `EuclideanSpace ℝ (Fin n)` is a **simplex-like polytope** if it is a convex
polytope representable in standard equality-nonnegativity form
$\{x \in \mathbb{R}^n \mid A x = b,\; x \ge 0\}$ whose vertices all lie in $\{0, 1\}^n$. -/
@[expose] def IsSimplexLikePolytope {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Convex.IsPolytope C ∧
    (∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
      C = {x : EuclideanSpace ℝ (Fin n) | A *ᵥ (WithLp.ofLp x) = b ∧ ∀ j, 0 ≤ x j}) ∧
    ∀ v ∈ C.extremePoints ℝ, ∀ j : Fin n, v j = 0 ∨ v j = 1

theorem isSimplexLikePolytope_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsSimplexLikePolytope C =
      (Convex.IsPolytope C ∧
        (∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
          C = {x : EuclideanSpace ℝ (Fin n) | A *ᵥ (WithLp.ofLp x) = b ∧ ∀ j, 0 ≤ x j}) ∧
        ∀ v ∈ C.extremePoints ℝ, ∀ j : Fin n, v j = 0 ∨ v j = 1) := rfl

@[simp, grind =]
theorem isSimplexLikePolytope_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} :
    IsSimplexLikePolytope C ↔
      Convex.IsPolytope C ∧
        (∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
          C = {x : EuclideanSpace ℝ (Fin n) | A *ᵥ (WithLp.ofLp x) = b ∧ ∀ j, 0 ≤ x j}) ∧
        ∀ v ∈ C.extremePoints ℝ, ∀ j : Fin n, v j = 0 ∨ v j = 1 := Iff.rfl

theorem IsSimplexLikePolytope.isPolytope {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsSimplexLikePolytope C) : Convex.IsPolytope C := hC.1

private lemma sum_euclideanSpace_apply {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j :=
  _root_.map_sum (EuclideanSpace.projₗ (𝕜 := ℝ) j) f s

private lemma norm_sum_euclidean_single {n : ℕ} (S : Finset (Fin n)) :
    ‖∑ j ∈ S, (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ =
      Real.sqrt S.card := by
  have happly (i : Fin n) :
      (∑ j ∈ S, (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))) i =
        if i ∈ S then 1 else 0 := by
    rw [sum_euclideanSpace_apply]; simp [PiLp.single_apply]
  have hsq : ‖∑ j ∈ S, (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      S.card := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin n,
          ((∑ j ∈ S, (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))) i) ^ 2
        = ∑ i : Fin n, (if i ∈ S then (1 : ℝ) else 0) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [happly i]
      _ = ∑ i : Fin n, (if i ∈ S then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> norm_num
      _ = S.card := by simp
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma isInnerFaceExposingDir_single_of_nonneg {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hnn : ∀ x ∈ C, ∀ j : Fin n, 0 ≤ x j) {j : Fin n} (h0 : ∃ x₀ ∈ C, x₀ j = 0) :
    IsInnerFaceExposingDir C {x ∈ C | x j = 0} (EuclideanSpace.single j (1 : ℝ)) := by
  refine ⟨by simp, ?_⟩
  obtain ⟨x₀, hx₀C, hx₀0⟩ := h0
  ext x
  simp only [mem_ofPred_eq, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
  exact and_congr_right fun hxC ↦
    ⟨fun hxj y hyC ↦ hxj ▸ hnn y hyC j,
     fun hmin ↦ le_antisymm (hx₀0 ▸ hmin x₀ hx₀C) (hnn x hxC j)⟩

private lemma strict_lt_affineDim_of_face_ssubset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {C F H : Set E}
    (hC : Convex.IsPolytope C) (hF : Convex.IsFace C F) (hH : Convex.IsFace C H)
    (hFne : F.Nonempty) (hFH : F ⊂ H) :
    Convex.affineDim F < Convex.affineDim H := by
  obtain ⟨K, hKfacet, hFK⟩ := Convex.exists_isFacet_superset (hC.of_isFace hH)
    (hF.mono hH.subset hFH.subset) hFne hFH.ne
  have hle : Convex.affineDim F ≤ Convex.affineDim K := Convex.affineDim_mono hFK
  have hKdim : Convex.affineDim K + 1 = Convex.affineDim H := hKfacet.2.2.2
  omega

/-- Every facet `F` of a polytope $C = \{x \in \mathbb{R}^n \mid A x = b,\; x \ge 0\}$ equals
$\{x \in C \mid x_j = 0\}$ for some coordinate $j \in \{0, \dots, n - 1\}$ and has coordinate unit
vector `EuclideanSpace.single j 1` as an inner face-exposing direction. -/
theorem exists_coord_isInnerFaceExposingDir_of_isFacet {n m : ℕ}
    {C F : Set (EuclideanSpace ℝ (Fin n))} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hC : Convex.IsPolytope C)
    (hCeq : C = {x : EuclideanSpace ℝ (Fin n) | A *ᵥ (WithLp.ofLp x) = b ∧ ∀ j, 0 ≤ x j})
    (hF : Convex.IsFacet C F) :
    ∃ j : Fin n, F = {x ∈ C | x j = 0} ∧
      IsInnerFaceExposingDir C F (EuclideanSpace.single j (1 : ℝ)) := by
  classical
  have hnn : ∀ x ∈ C, ∀ j : Fin n, 0 ≤ x j := fun x hx j ↦ by rw [hCeq] at hx; exact hx.2 j
  have hAx : ∀ x ∈ C, A *ᵥ (WithLp.ofLp x) = b := fun x hx ↦ by rw [hCeq] at hx; exact hx.1
  let J : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ ∀ x ∈ F, x i = 0)
  obtain ⟨x₁, hx₁C, hx₁notF⟩ := Set.exists_of_ssubset hF.ssubset
  have hex_j : ∃ j ∈ J, 0 < x₁ j := by
    by_contra hall; push Not at hall
    have hx₁J : ∀ i ∈ J, x₁ i = 0 := fun i hi ↦ le_antisymm (hall i hi) (hnn x₁ hx₁C i)
    let K : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i ∉ J)
    have hK_pos : ∀ i ∈ K, ∃ x ∈ F, 0 < x i := fun i hi ↦ by
      have hiJ : ¬ ∀ x ∈ F, x i = 0 := fun h ↦
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      push Not at hiJ; obtain ⟨x, hxF, hxne⟩ := hiJ
      exact ⟨x, hxF, lt_of_le_of_ne (hnn x (hF.isFace.subset hxF) i) hxne.symm⟩
    have hx₀_ex : ∃ x₀ ∈ F, ∀ i ∈ K, 0 < x₀ i := by
      rcases K.eq_empty_or_nonempty with hKe | hKne
      · obtain ⟨x₀, hx₀F⟩ := hF.nonempty
        exact ⟨x₀, hx₀F, fun i hi ↦ False.elim (by rw [hKe] at hi; exact Finset.notMem_empty i hi)⟩
      · choose pts hptsF hpts_pos using hK_pos
        let p : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ if hi : i ∈ K then pts i hi else 0
        have hcard : (0 : ℝ) < K.card := Nat.cast_pos.mpr hKne.card_pos
        refine ⟨∑ i ∈ K, (K.card : ℝ)⁻¹ • p i,
          (hF.isFace.convex hC.convex).sum_mem (fun _ _ ↦ inv_nonneg.mpr hcard.le)
            (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'])
            (fun i hi ↦ by simpa [p, hi] using hptsF i hi), fun j hj ↦ ?_⟩
        rw [sum_euclideanSpace_apply]
        exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (inv_nonneg.mpr hcard.le)
          (by by_cases hi' : i ∈ K
              · simpa [p, hi'] using hnn _ (hF.isFace.subset (hptsF i hi')) j
              · simp [p, hi']))
          ⟨j, hj, mul_pos (inv_pos.mpr hcard) (by simpa [p, hj] using hpts_pos j hj)⟩
    obtain ⟨x₀, hx₀F, hx₀_pos⟩ := hx₀_ex
    have hx₀C : x₀ ∈ C := hF.isFace.subset hx₀F
    let M : ℝ := 1 + ∑ i ∈ K, |x₀ i - x₁ i| / x₀ i
    have hterm_nn : ∀ i ∈ K, 0 ≤ |x₀ i - x₁ i| / x₀ i := fun i hi ↦
      div_nonneg (abs_nonneg _) (hx₀_pos i hi).le
    have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg hterm_nn)
    let ε : ℝ := M⁻¹; have hε_pos : 0 < ε := inv_pos.mpr hM_pos
    let z : EuclideanSpace ℝ (Fin n) := x₀ + ε • (x₀ - x₁)
    have hzC : z ∈ C := by
      rw [hCeq]; refine ⟨?_, fun i ↦ ?_⟩
      · have hlin : WithLp.ofLp z =
            WithLp.ofLp x₀ + ε • (WithLp.ofLp x₀ - WithLp.ofLp x₁) := rfl
        rw [hlin, mulVec_add, mulVec_smul, mulVec_sub, hAx x₀ hx₀C, hAx x₁ hx₁C, sub_self,
          smul_zero, add_zero]
      · by_cases hiJ : i ∈ J
        · simp [z, (Finset.mem_filter.mp hiJ).2 x₀ hx₀F, hx₁J i hiJ]
        · have hiK : i ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiJ⟩
          have hleM : |x₀ i - x₁ i| / x₀ i ≤ M := by
            have := Finset.single_le_sum hterm_nn hiK; dsimp [M]; linarith
          have hmul : ε * |x₀ i - x₁ i| ≤ x₀ i := by
            rw [inv_mul_le_iff₀ hM_pos]; rwa [div_le_iff₀ (hx₀_pos i hiK)] at hleM
          have habs : -(x₀ i - x₁ i) ≤ |x₀ i - x₁ i| := neg_le_abs _
          have hval : z i = x₀ i + ε * (x₀ i - x₁ i) := rfl
          rw [hval]; nlinarith
    have h1ne : (1 : ℝ) + ε ≠ 0 := by linarith
    have hopen : x₀ ∈ openSegment ℝ x₁ z := by
      refine ⟨ε * (1 + ε)⁻¹, (1 + ε)⁻¹, mul_pos hε_pos (inv_pos.mpr (by linarith)),
        inv_pos.mpr (by linarith), by field_simp; ring, ?_⟩
      dsimp [z]
      calc (ε * (1 + ε)⁻¹) • x₁ + (1 + ε)⁻¹ • (x₀ + ε • (x₀ - x₁))
          = ((1 + ε)⁻¹ * (1 + ε)) • x₀ + (ε * (1 + ε)⁻¹ - (1 + ε)⁻¹ * ε) • x₁ := by module
        _ = x₀ := by
          rw [inv_mul_cancel₀ h1ne, one_smul, show ε * (1 + ε)⁻¹ - (1 + ε)⁻¹ * ε = 0 by ring,
            zero_smul, add_zero]
    exact hx₁notF (hF.isFace.isExtreme.left_mem_of_mem_openSegment hx₁C hzC hx₀F hopen)
  obtain ⟨j, hjJ, hxj_pos⟩ := hex_j
  let H : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ C | x j = 0}
  have hFH : F ⊆ H := fun x hxF ↦ ⟨hF.isFace.subset hxF, (Finset.mem_filter.mp hjJ).2 x hxF⟩
  obtain ⟨x₀, hx₀F⟩ := hF.nonempty
  have hHdir : IsInnerFaceExposingDir C H (EuclideanSpace.single j (1 : ℝ)) :=
    isInnerFaceExposingDir_single_of_nonneg hnn ⟨x₀, (hFH hx₀F).1, (hFH hx₀F).2⟩
  have hHface : Convex.IsFace C H := (isFaceExposingDir_toDual_iff.mpr hHdir).isFace
  have hHC : H ⊂ C := ssubset_iff_subset_not_subset.mpr
    ⟨fun _ hx ↦ hx.1, fun hsub ↦ hxj_pos.ne' (hsub hx₁C).2⟩
  have hFEqH : F = H := by
    by_contra hne
    have hlt1 := strict_lt_affineDim_of_face_ssubset hC hF.isFace hHface ⟨x₀, hx₀F⟩
      (hFH.ssubset_of_ne hne)
    have hlt2 := strict_lt_affineDim_of_face_ssubset hC hHface (Convex.isFace_self C)
      ⟨x₀, hFH hx₀F⟩ hHC
    have hdim := hF.2.2.2; omega
  exact ⟨j, hFEqH, hFEqH ▸ hHdir⟩

/-- On a simplex-like polytope `C`, every facet `H` exposed by `EuclideanSpace.single j 1` has
inner exposing gap `1`. -/
theorem innerExposingGap_single_of_isSimplexLikePolytope {n : ℕ}
    {C H : Set (EuclideanSpace ℝ (Fin n))} {j : Fin n}
    (hSL : IsSimplexLikePolytope C) (hH : Convex.IsFacet C H)
    (hdir : IsInnerFaceExposingDir C H (EuclideanSpace.single j (1 : ℝ))) :
    innerExposingGap C H (EuclideanSpace.single j (1 : ℝ)) = 1 := by
  obtain ⟨hC, ⟨m, A, b, hCeq⟩, hv01⟩ := hSL
  have hnn : ∀ x ∈ C, 0 ≤ x j := fun x hx ↦ by rw [hCeq] at hx; exact hx.2 j
  obtain ⟨x₀, hx₀H⟩ := hH.nonempty
  have hx₀C : x₀ ∈ C := hH.isFace.subset hx₀H
  have hinner (z : EuclideanSpace ℝ (Fin n)) :
      inner ℝ (EuclideanSpace.single j (1 : ℝ)) z = z j := by
    simp [EuclideanSpace.inner_single_left]
  have hx₀0 : x₀ j = 0 := by
    by_contra hne
    have hpos : 0 < x₀ j := lt_of_le_of_ne (hnn x₀ hx₀C) (Ne.symm hne)
    have hmin : ∀ y ∈ C, x₀ j ≤ y j := fun y hyC ↦ by
      have h0 := (hdir.2 ▸ hx₀H).2 y hyC
      rwa [hinner x₀, hinner y] at h0
    have hall_pos : ∀ v ∈ C.extremePoints ℝ, v j = 1 := fun v hv ↦ by
      rcases hv01 v hv j with hv0 | hv1
      · exfalso; have hle := hmin v (extremePoints_subset hv); linarith
      · exact hv1
    have hallC : ∀ y ∈ C, y j = 1 := fun y hy ↦ by
      have hsub : C ⊆ {z : EuclideanSpace ℝ (Fin n) | z j = 1} :=
        hC.convexHull_extremePoints ▸ convexHull_min hall_pos
          (fun u hu w hw c d _ _ hcd ↦ by
            change c * u j + d * w j = 1; change u j = 1 at hu; change w j = 1 at hw
            rw [hu, hw, ← add_mul, hcd, one_mul])
      exact hsub hy
    have hHC : H = C := by
      rw [hdir.2]; ext y
      exact ⟨fun hy ↦ hy.1, fun hyC ↦ ⟨hyC, fun z hzC ↦ by
        rw [hinner y, hinner z, hallC y hyC, hallC z hzC]⟩⟩
    exact hH.ne hHC
  rw [innerExposingGap_eq_sInf_of_inner_eq_zero hdir hx₀H (by simp [hinner, hx₀0])]
  obtain ⟨v₀, hv₀⟩ := extremePoints_diff_nonempty hC (hH.isFace.convex hC.convex) hH.ssubset.2
  have himg : (fun v ↦ inner ℝ (EuclideanSpace.single j (1 : ℝ)) v) ''
      (C.extremePoints ℝ \ H) = {1} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, ⟨hvExt, hvnotH⟩, rfl⟩
      rw [mem_singleton_iff]; dsimp only; rw [hinner]
      rcases hv01 v hvExt j with hv0 | hv1
      · exfalso; apply hvnotH; rw [hdir.2]
        exact ⟨extremePoints_subset hvExt, fun y hyC ↦ by simp [hinner, hv0, hnn y hyC]⟩
      · exact hv1
    · refine singleton_subset_iff.mpr ⟨v₀, hv₀, ?_⟩
      dsimp only; rw [hinner]
      rcases hv01 v₀ hv₀.1 j with hv0 | hv1
      · exfalso; apply hv₀.2; rw [hdir.2]
        exact ⟨extremePoints_subset hv₀.1, fun y hyC ↦ by simp [hinner, hv0, hnn y hyC]⟩
      · exact hv1
  rw [himg, csInf_singleton]

/-- The finite set of coordinates vanishing identically on a subset `F ⊆ EuclideanSpace ℝ (Fin n)`:
`{j : Fin n | ∀ x ∈ F, x j = 0}`. -/
@[expose] noncomputable def zeroCoords {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n))) :
    Finset (Fin n) :=
  (Set.toFinite {j : Fin n | ∀ x ∈ F, x j = 0}).toFinset

theorem zeroCoords_def {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n))) :
    zeroCoords F = (Set.toFinite {j : Fin n | ∀ x ∈ F, x j = 0}).toFinset := rfl

@[simp, grind =]
theorem mem_zeroCoords_iff {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))} {j : Fin n} :
    j ∈ zeroCoords F ↔ ∀ x ∈ F, x j = 0 := by
  rw [zeroCoords_def, Set.Finite.mem_toFinset]; rfl

theorem zeroCoords_card_le {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n))) :
    (zeroCoords F).card ≤ n :=
  (Finset.card_le_univ (zeroCoords F)).trans_eq (Fintype.card_fin n)

/-- For any proper nonempty face `F` of a polytope $C = \{x \in \mathbb{R}^n \mid A x = b,\;
x \ge 0\}$, `zeroCoords F` is nonempty (`0 < (zeroCoords F).card`). -/
theorem zeroCoords_card_pos_of_eq_polyhedron {n m : ℕ}
    {C F : Set (EuclideanSpace ℝ (Fin n))} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hC : Convex.IsPolytope C)
    (hCeq : C = {x : EuclideanSpace ℝ (Fin n) | A *ᵥ (WithLp.ofLp x) = b ∧ ∀ j, 0 ≤ x j})
    (hF : F ∈ nonemptyFaces C) (hFC : F ⊂ C) :
    0 < (zeroCoords F).card := by
  obtain ⟨H, hH⟩ := activeFacets_nonempty hC hF hFC
  obtain ⟨hHfacet, hFH⟩ := (mem_activeFacets_iff hC).mp hH
  obtain ⟨j, hHeq, -⟩ := exists_coord_isInnerFaceExposingDir_of_isFacet hC hCeq hHfacet
  exact Finset.card_pos.mpr ⟨j, mem_zeroCoords_iff.mpr fun x hxF ↦ (hHeq ▸ hFH hxF).2⟩

theorem zeroCoords_card_pos {n : ℕ} {C F : Set (EuclideanSpace ℝ (Fin n))}
    (hSL : IsSimplexLikePolytope C) (hF : F ∈ nonemptyFaces C) (hFC : F ⊂ C) :
    0 < (zeroCoords F).card := by
  obtain ⟨hC, ⟨m, A, b, hCeq⟩, -⟩ := hSL
  exact zeroCoords_card_pos_of_eq_polyhedron hC hCeq hF hFC

/-- **Sparsity affine-distance lower bound for simplex-like polytopes**: for every proper nonempty
face `F` of a simplex-like polytope `C ⊆ EuclideanSpace ℝ (Fin n)`,
`1 / Real.sqrt (zeroCoords F).card ≤ setDist (affineSpan ℝ F) (vertexComp C F)`. -/
theorem one_div_sqrt_zeroCoords_le_setDist_affineSpan {n : ℕ}
    {C F : Set (EuclideanSpace ℝ (Fin n))}
    (hSL : IsSimplexLikePolytope C) (hF : F ∈ nonemptyFaces C) (hFC : F ⊂ C) :
    1 / Real.sqrt (zeroCoords F).card ≤
      setDist (affineSpan ℝ F : Set (EuclideanSpace ℝ (Fin n))) (vertexComp C F) := by
  classical
  obtain ⟨hC, ⟨m, A, b, hCeq⟩, hv01⟩ := hSL
  have hSL' : IsSimplexLikePolytope C := ⟨hC, ⟨m, A, b, hCeq⟩, hv01⟩
  have hex (H : Set (EuclideanSpace ℝ (Fin n))) :
      ∃ j : Fin n, H ∈ facetsFinset hC →
        H = {x ∈ C | x j = 0} ∧
          IsInnerFaceExposingDir C H (EuclideanSpace.single j (1 : ℝ)) := by
    by_cases hH : H ∈ facetsFinset hC
    · obtain ⟨j, hHeq, hdir⟩ := exists_coord_isInnerFaceExposingDir_of_isFacet hC hCeq
        ((mem_facetsFinset_iff hC).mp hH)
      exact ⟨j, fun _ ↦ ⟨hHeq, hdir⟩⟩
    · have hn : 0 < n := lt_of_lt_of_le (zeroCoords_card_pos hSL' hF hFC) (zeroCoords_card_le F)
      exact ⟨⟨0, hn⟩, fun h ↦ False.elim (hH h)⟩
  choose idx hidx using hex
  let a : Set (EuclideanSpace ℝ (Fin n)) → StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    fun H ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace.single (idx H) (1 : ℝ))
  have ha_dir : ∀ H ∈ facetsFinset hC, IsFaceExposingDir C H (a H) := fun H hH ↦
    isFaceExposingDir_toDual_iff.mpr (hidx H hH).2
  have hbound := one_div_norm_sum_activeFacets_le_setDist_affineSpan hC a ha_dir hF hFC
  have hgap_one : ∀ H ∈ activeFacets hC F, exposingGap C H (a H) = 1 := fun H hH ↦ by
    have hHf : H ∈ facetsFinset hC := activeFacets_subset_facetsFinset hC F hH
    rw [exposingGap_toDual]
    exact innerExposingGap_single_of_isSimplexLikePolytope hSL'
      ((mem_facetsFinset_iff hC).mp hHf) (hidx H hHf).2
  have hinj : Set.InjOn idx (activeFacets hC F : Set (Set (EuclideanSpace ℝ (Fin n)))) := by
    intro H₁ hH₁ H₂ hH₂ heq
    have h₁ := (hidx H₁ (activeFacets_subset_facetsFinset hC F hH₁)).1
    have h₂ := (hidx H₂ (activeFacets_subset_facetsFinset hC F hH₂)).1
    rw [h₁, h₂, heq]
  let S : Finset (Fin n) := (activeFacets hC F).image idx
  have hS_sub : S ⊆ zeroCoords F := by
    intro j hj; obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hj
    have hHf := activeFacets_subset_facetsFinset hC F hH
    have hFH := ((mem_activeFacets_iff hC).mp hH).2
    exact mem_zeroCoords_iff.mpr fun x hxF ↦ ((hidx H hHf).1 ▸ hFH hxF).2
  have hnorm_eq : ‖∑ H ∈ activeFacets hC F, (exposingGap C H (a H))⁻¹ • a H‖ =
      Real.sqrt S.card := by
    have hsum1 : ∑ H ∈ activeFacets hC F, (exposingGap C H (a H))⁻¹ • a H =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (∑ H ∈ activeFacets hC F,
            (EuclideanSpace.single (idx H) (1 : ℝ) : EuclideanSpace ℝ (Fin n))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun H hH ↦ ?_
      rw [hgap_one H hH, inv_one, one_smul]
    have hsum2 : ∑ H ∈ activeFacets hC F,
        (EuclideanSpace.single (idx H) (1 : ℝ) : EuclideanSpace ℝ (Fin n)) =
        ∑ j ∈ S, (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n)) :=
      (Finset.sum_image (f := fun j : Fin n ↦
        (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))) hinj).symm
    rw [hsum1, LinearIsometryEquiv.norm_map, hsum2, norm_sum_euclidean_single]
  have hS_pos : (0 : ℝ) < Real.sqrt S.card :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr ((activeFacets_nonempty hC hF hFC).image idx).card_pos)
  have hsqrt_le : Real.sqrt S.card ≤ Real.sqrt (zeroCoords F).card :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (Finset.card_le_card hS_sub))
  exact (one_div_le_one_div_of_le hS_pos hsqrt_le).trans (hnorm_eq ▸ hbound)

/-- **Facial distance lower bound for simplex-like polytopes**: for every nontrivial simplex-like
polytope `C ⊆ EuclideanSpace ℝ (Fin n)`, `1 / Real.sqrt n ≤ facialDist C`. -/
theorem one_div_sqrt_le_facialDist_of_isSimplexLikePolytope {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hSL : IsSimplexLikePolytope C) (hCn : C.Nontrivial) :
    1 / Real.sqrt n ≤ facialDist C := by
  rw [facialDist_eq_sInf_setDist_affineSpan hSL.isPolytope hCn]
  refine le_csInf ((properNonemptyFaces_nonempty_of_nontrivial hSL.isPolytope hCn
    (self_mem_nonemptyFaces hCn.nonempty)).image _) ?_
  rintro _ ⟨F, ⟨hFF, hFC⟩, rfl⟩
  have hpos : (0 : ℝ) < Real.sqrt (zeroCoords F).card :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (zeroCoords_card_pos hSL hFF hFC))
  have hle : Real.sqrt (zeroCoords F).card ≤ Real.sqrt n :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (zeroCoords_card_le F))
  exact (one_div_le_one_div_of_le hpos hle).trans
    (one_div_sqrt_zeroCoords_le_setDist_affineSpan hSL hFF hFC)

/-- **Diameter upper bound for simplex-like polytopes**: for every simplex-like polytope
`C ⊆ EuclideanSpace ℝ (Fin n)`, `Metric.diam C ≤ Real.sqrt n`. -/
theorem diam_le_sqrt_of_isSimplexLikePolytope {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hSL : IsSimplexLikePolytope C) :
    Metric.diam C ≤ Real.sqrt n := by
  obtain ⟨hC, -, hv01⟩ := hSL
  have hC01 : ∀ x ∈ C, ∀ j : Fin n, 0 ≤ x j ∧ x j ≤ 1 := fun x hx j ↦ by
    have hsub : C ⊆ {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, 0 ≤ x j ∧ x j ≤ 1} := by
      rw [hC.convexHull_extremePoints]
      refine convexHull_min (fun v hv i ↦ ?_) (fun u hu v hv a b ha hb hab i ↦ ?_)
      · rcases hv01 v hv i with hv0 | hv1
        · simp [hv0]
        · simp [hv1]
      · have happly : (a • u + b • v) i = a * u i + b * v i := rfl
        rw [happly]
        have hle1 : a * u i + b * v i ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hu i).2 ha)
            (mul_le_mul_of_nonneg_left (hv i).2 hb)
        exact ⟨add_nonneg (mul_nonneg ha (hu i).1) (mul_nonneg hb (hv i).1), by linarith⟩
    exact hsub hx j
  refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg n) fun x hx y hy ↦ ?_
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (x - y))]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ j : Fin n, ((x - y) j) ^ 2
      = ∑ j : Fin n, (x j - y j) ^ 2 := rfl
    _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        have h1 := hC01 x hx j; have h2 := hC01 y hy j; nlinarith
    _ = n := by simp

/-- **Facial-distance-to-diameter ratio bound for simplex-like polytopes**: for every nontrivial
simplex-like polytope `C ⊆ EuclideanSpace ℝ (Fin n)`,
`1 / (n : ℝ) ≤ facialDist C / Metric.diam C`. -/
theorem one_div_le_facialDist_div_diam_of_isSimplexLikePolytope {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hSL : IsSimplexLikePolytope C) (hCn : C.Nontrivial) :
    1 / (n : ℝ) ≤ facialDist C / Metric.diam C := by
  obtain ⟨F, hFF, hFC, -⟩ := exists_mem_properNonemptyFaces_eq_facialDist hSL.isPolytope hCn
  have hn_pos : 0 < n := lt_of_lt_of_le (zeroCoords_card_pos hSL hFF hFC) (zeroCoords_card_le F)
  have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hdiam_pos : 0 < Metric.diam C := diam_pos_of_isPolytope hSL.isPolytope hCn
  have hfd_ge : 1 / Real.sqrt n ≤ facialDist C :=
    one_div_sqrt_le_facialDist_of_isSimplexLikePolytope hSL hCn
  have hdiam_le : Metric.diam C ≤ Real.sqrt n := diam_le_sqrt_of_isSimplexLikePolytope hSL
  calc 1 / (n : ℝ)
      = (1 / Real.sqrt n) / Real.sqrt n := by
          rw [div_div, Real.mul_self_sqrt hnr_pos.le]
    _ ≤ (1 / Real.sqrt n) / Metric.diam C :=
          div_le_div_of_nonneg_left (by positivity) hdiam_pos hdiam_le
    _ ≤ facialDist C / Metric.diam C :=
          div_le_div_of_nonneg_right hfd_ge hdiam_pos.le

end SimplexLikePolytopes

/-! ### Example 6.1: Standard simplex in Euclidean space -/

section StandardSimplex

/-- The **standard simplex** $\Delta_n = \{x \in \mathbb{R}^n \mid x \ge 0,\; \sum_i x_i = 1\}$ in
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] def euclideanStdSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

theorem euclideanStdSimplex_def (n : ℕ) :
    euclideanStdSimplex n = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := rfl

@[simp, grind =]
theorem mem_euclideanStdSimplex_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ euclideanStdSimplex n ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := Iff.rfl

theorem convex_euclideanStdSimplex (n : ℕ) : Convex ℝ (euclideanStdSimplex n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  have hsum : ∑ i : Fin n, (a • x + b • y) i = a * ∑ i, x i + b * ∑ i, y i := by
    calc ∑ i : Fin n, (a • x + b • y) i
        = ∑ i : Fin n, (a * x i + b * y i) := rfl
      _ = a * ∑ i, x i + b * ∑ i, y i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum, hx.2, hy.2, ← add_mul, hab, one_mul]

theorem single_mem_euclideanStdSimplex {n : ℕ} (i : Fin n) :
    (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) ∈ euclideanStdSimplex n := by
  refine ⟨fun j ↦ by simp [PiLp.single_apply]; split_ifs <;> norm_num, ?_⟩
  simp [PiLp.single_apply]

/-- For every `n : ℕ`, `euclideanStdSimplex n` is the convex hull of the standard basis vectors
`{EuclideanSpace.single i 1 | i : Fin n}`. -/
theorem euclideanStdSimplex_eq_convexHull (n : ℕ) :
    euclideanStdSimplex n =
      convexHull ℝ (Set.range fun i : Fin n ↦
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))) := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (convexHull_min (by rintro _ ⟨i, rfl⟩; exact single_mem_euclideanStdSimplex i)
      (convex_euclideanStdSimplex n))
  rcases Nat.eq_zero_or_pos n with rfl | _
  · have h := hx.2; simp at h
  · rw [mem_convexHull_iff_exists_fintype]
    refine ⟨Fin n, inferInstance, fun i ↦ x i,
      fun i ↦ EuclideanSpace.single i (1 : ℝ), hx.1, hx.2, fun i ↦ ⟨i, rfl⟩, ?_⟩
    ext j; rw [sum_euclideanSpace_apply]; simp [PiLp.single_apply]

/-- For every `n : ℕ`, `euclideanStdSimplex n` is a convex polytope. -/
theorem isPolytope_euclideanStdSimplex (n : ℕ) : Convex.IsPolytope (euclideanStdSimplex n) := by
  classical
  refine ⟨Finset.univ.image (fun i : Fin n ↦
    (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← euclideanStdSimplex_eq_convexHull]

/-- The extreme points of `euclideanStdSimplex n` are precisely the standard unit basis vectors. -/
theorem extremePoints_euclideanStdSimplex (n : ℕ) :
    (euclideanStdSimplex n).extremePoints ℝ =
      Set.range (fun i : Fin n ↦
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))) := by
  refine Subset.antisymm ?_ ?_
  · rw [euclideanStdSimplex_eq_convexHull]; exact extremePoints_convexHull_subset
  · rintro _ ⟨i, rfl⟩
    refine ⟨single_mem_euclideanStdSimplex i, fun x hx y hy ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have hi_eq : a * x i + b * y i = 1 := by
      simpa [PiLp.single_apply, smul_eq_mul] using
        congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hcomb
    have hx_le1 : x i ≤ 1 := by
      rw [← hx.2]; exact Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)
    have hy_le1 : y i ≤ 1 := by
      rw [← hy.2]; exact Finset.single_le_sum (fun j _ ↦ hy.1 j) (Finset.mem_univ i)
    have hxi1 : x i = 1 := by nlinarith
    ext j
    by_cases hji : j = i
    · subst hji; simp [hxi1]
    · have hsum_zero : ∑ k ∈ Finset.univ.erase i, x k = 0 := by
        have := Finset.add_sum_erase Finset.univ (fun k ↦ x k) (Finset.mem_univ i)
        linarith [hx.2]
      have hxj0 : x j = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hx.1 k).mp hsum_zero
        j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      simp [hji, hxj0]

/-- For every `n : ℕ`, `euclideanStdSimplex n` is a simplex-like polytope. -/
theorem isSimplexLikePolytope_euclideanStdSimplex (n : ℕ) :
    IsSimplexLikePolytope (euclideanStdSimplex n) := by
  refine ⟨isPolytope_euclideanStdSimplex n,
    ⟨1, Matrix.of (fun _ _ ↦ (1 : ℝ)), fun _ ↦ 1, ?_⟩, ?_⟩
  · ext x
    simp only [mem_euclideanStdSimplex_iff, mem_ofPred_eq, funext_iff, Fin.forall_fin_one,
      mulVec, dotProduct, of_apply, one_mul]
    exact and_comm
  · intro v hv j; rw [extremePoints_euclideanStdSimplex] at hv; obtain ⟨i, rfl⟩ := hv
    by_cases hji : j = i
    · subst hji; exact Or.inr (by simp)
    · exact Or.inl (by simp [hji])

/-- When `2 ≤ n`, `euclideanStdSimplex n` is nontrivial. -/
theorem nontrivial_euclideanStdSimplex {n : ℕ} (hn : 2 ≤ n) :
    (euclideanStdSimplex n).Nontrivial := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  refine ⟨EuclideanSpace.single i₀ 1, single_mem_euclideanStdSimplex i₀,
    EuclideanSpace.single i₁ 1, single_mem_euclideanStdSimplex i₁, fun h ↦ ?_⟩
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i₀) h
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁]
  simp [hi.symm] at h0

/-- For `2 ≤ n` and every `i : Fin n`, the coordinate zero-section
`{x ∈ euclideanStdSimplex n | x i = 0}` is a facet of `euclideanStdSimplex n`. -/
theorem isFacet_euclideanStdSimplex_coord {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    Convex.IsFacet (euclideanStdSimplex n) {x ∈ euclideanStdSimplex n | x i = 0} := by
  let F : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ euclideanStdSimplex n | x i = 0}
  obtain ⟨k₀, hk₀i⟩ : ∃ k₀ : Fin n, k₀ ≠ i := by
    by_cases h0 : (⟨0, by omega⟩ : Fin n) = i
    · exact ⟨⟨1, by omega⟩, fun h1 ↦ by
        have : (0 : ℕ) = 1 := Fin.ext_iff.mp (h0.trans h1.symm); omega⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  have hk₀F : EuclideanSpace.single k₀ (1 : ℝ) ∈ F :=
    ⟨single_mem_euclideanStdSimplex k₀, by simp [hk₀i.symm]⟩
  have hdir : IsInnerFaceExposingDir (euclideanStdSimplex n) F (EuclideanSpace.single i (1 : ℝ)) :=
    isInnerFaceExposingDir_single_of_nonneg (fun x (hx : x ∈ euclideanStdSimplex n) ↦ hx.1)
      ⟨EuclideanSpace.single k₀ (1 : ℝ), hk₀F.1, hk₀F.2⟩
  let L : vectorSpan ℝ (euclideanStdSimplex n) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.projₗ (𝕜 := ℝ) i).domRestrict (vectorSpan ℝ (euclideanStdSimplex n))
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have hev := LinearMap.congr_fun h0
      ⟨EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single k₀ (1 : ℝ),
       vsub_mem_vectorSpan ℝ (single_mem_euclideanStdSimplex i)
         (single_mem_euclideanStdSimplex k₀)⟩
    simp [L, hk₀i] at hev
  have hspanF : vectorSpan ℝ F =
      (LinearMap.ker L).map (vectorSpan ℝ (euclideanStdSimplex n)).subtype := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hxF, y, hyF, rfl⟩
      refine ⟨⟨x - y, vsub_mem_vectorSpan ℝ hxF.1 hyF.1⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      simp [L, hxF.2, hyF.2]
    · rintro v ⟨⟨v', hv'S⟩, hv'ker, rfl⟩
      have hv'i : v' i = 0 := by simpa [L] using LinearMap.mem_ker.mp hv'ker
      have hv'_sum : ∑ j : Fin n, v' j = 0 := by
        let Lsum : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
          ∑ j : Fin n, EuclideanSpace.projₗ (𝕜 := ℝ) j
        have hsub : vectorSpan ℝ (euclideanStdSimplex n) ≤ LinearMap.ker Lsum := by
          rw [vectorSpan_def, Submodule.span_le]
          rintro _ ⟨x, hx, y, hy, rfl⟩
          change Lsum (x - y) = 0
          simp [Lsum, Finset.sum_sub_distrib, hx.2, hy.2]
        simpa [Lsum, LinearMap.mem_ker] using hsub hv'S
      have hv'_decomp : v' = ∑ j : Fin n, v' j •
          ((EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n)) -
            EuclideanSpace.single k₀ (1 : ℝ)) := by
        ext m; rw [sum_euclideanSpace_apply]
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
        have hs1 : ∑ j : Fin n, v' j *
            (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n)) m = v' m := by
          simp [PiLp.single_apply]
        have hs2 : ∑ j : Fin n, v' j *
            (EuclideanSpace.single k₀ (1 : ℝ) : EuclideanSpace ℝ (Fin n)) m = 0 := by
          rw [← Finset.sum_mul, hv'_sum, zero_mul]
        rw [hs1, hs2, sub_zero]
      change v' ∈ vectorSpan ℝ F; rw [hv'_decomp]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simp [hv'i]
      · have hij : i ≠ j := fun h ↦ hji h.symm
        exact Submodule.smul_mem _ (v' j) (vsub_mem_vectorSpan ℝ
          ⟨single_mem_euclideanStdSimplex j, by simp [hij]⟩ hk₀F)
  rw [Convex.isFacet_iff_finrank_vectorSpan]
  refine ⟨(isFaceExposingDir_toDual_iff.mpr hdir).isFace, ⟨_, hk₀F⟩, ?_⟩
  rw [hspanF, Submodule.finrank_map_subtype_eq _ (LinearMap.ker L)]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hL_ne

/-- Complete classification of the facets of `euclideanStdSimplex n` for `2 ≤ n`: `H` is a facet
if and only if `H = {x ∈ euclideanStdSimplex n | x i = 0}` for some `i : Fin n`. -/
theorem isFacet_euclideanStdSimplex_iff {n : ℕ} (hn : 2 ≤ n)
    {H : Set (EuclideanSpace ℝ (Fin n))} :
    Convex.IsFacet (euclideanStdSimplex n) H ↔
      ∃ i : Fin n, H = {x ∈ euclideanStdSimplex n | x i = 0} := by
  refine ⟨fun hH ↦ ?_, ?_⟩
  · obtain ⟨hC, ⟨m, A, b, hCeq⟩, -⟩ := isSimplexLikePolytope_euclideanStdSimplex n
    obtain ⟨i, hHeq, -⟩ := exists_coord_isInnerFaceExposingDir_of_isFacet hC hCeq hH
    exact ⟨i, hHeq⟩
  · rintro ⟨i, rfl⟩; exact isFacet_euclideanStdSimplex_coord hn i

/-- Every coordinate facet `{x ∈ euclideanStdSimplex n | x i = 0}` (`2 ≤ n`) is exposed by
`EuclideanSpace.single i 1` with `innerExposingGap = 1`. -/
theorem isInnerFacetExposingDir_and_gap_euclideanStdSimplex {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    IsInnerFacetExposingDir (euclideanStdSimplex n)
      {x ∈ euclideanStdSimplex n | x i = 0} (EuclideanSpace.single i (1 : ℝ)) ∧
    innerExposingGap (euclideanStdSimplex n)
      {x ∈ euclideanStdSimplex n | x i = 0} (EuclideanSpace.single i (1 : ℝ)) = 1 := by
  have hfacet := isFacet_euclideanStdSimplex_coord hn i
  obtain ⟨x₀, hx₀⟩ := hfacet.nonempty
  have hdir : IsInnerFaceExposingDir (euclideanStdSimplex n)
      {x ∈ euclideanStdSimplex n | x i = 0} (EuclideanSpace.single i (1 : ℝ)) :=
    isInnerFaceExposingDir_single_of_nonneg (fun x (hx : x ∈ euclideanStdSimplex n) ↦ hx.1)
      ⟨x₀, hx₀.1, hx₀.2⟩
  exact ⟨⟨hfacet, hdir⟩, innerExposingGap_single_of_isSimplexLikePolytope
    (isSimplexLikePolytope_euclideanStdSimplex n) hfacet hdir⟩

/-- For any nonempty face `F` of `euclideanStdSimplex n`, `(zeroCoords F).card ≤ n - 1`. -/
theorem zeroCoords_card_le_sub_one_euclideanStdSimplex {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : F ∈ nonemptyFaces (euclideanStdSimplex n)) :
    (zeroCoords F).card ≤ n - 1 := by
  obtain ⟨hFface, ⟨x, hxF⟩⟩ := mem_nonemptyFaces_iff.mp hF
  have hxS := hFface.subset hxF
  have hex : ∃ i₀ : Fin n, x i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hsum := hxS.2; simp [hall] at hsum
  obtain ⟨i₀, hxi₀⟩ := hex
  have hi₀_not : i₀ ∉ zeroCoords F := fun h ↦ hxi₀ (mem_zeroCoords_iff.mp h x hxF)
  have hsub : zeroCoords F ⊆ Finset.univ.erase i₀ := fun j hj ↦
    Finset.mem_erase.mpr ⟨fun hji ↦ hi₀_not (hji ▸ hj), Finset.mem_univ j⟩
  calc (zeroCoords F).card
      ≤ (Finset.univ.erase i₀).card := Finset.card_le_card hsub
    _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]

/-- Affine-distance lower bound for any proper nonempty face `F` of `euclideanStdSimplex n`:
`1 / Real.sqrt (zeroCoords F).card ≤ setDist (affineSpan ℝ F) (vertexComp _ F)`. -/
theorem one_div_sqrt_zeroCoords_le_setDist_euclideanStdSimplex {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : F ∈ nonemptyFaces (euclideanStdSimplex n)) (hFC : F ⊂ euclideanStdSimplex n) :
    1 / Real.sqrt (zeroCoords F).card ≤
      setDist (affineSpan ℝ F : Set (EuclideanSpace ℝ (Fin n)))
        (vertexComp (euclideanStdSimplex n) F) :=
  one_div_sqrt_zeroCoords_le_setDist_affineSpan (isSimplexLikePolytope_euclideanStdSimplex n)
    hF hFC

/-- **Facet-calculus facial distance lower bound on the standard simplex**: for `2 ≤ n`,
`1 / Real.sqrt (n - 1 : ℕ) ≤ facialDist (euclideanStdSimplex n)`. -/
theorem one_div_sqrt_sub_one_le_facialDist_euclideanStdSimplex {n : ℕ} (hn : 2 ≤ n) :
    1 / Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ facialDist (euclideanStdSimplex n) := by
  have hpoly := isPolytope_euclideanStdSimplex n
  have hCn := nontrivial_euclideanStdSimplex hn
  rw [facialDist_eq_sInf_setDist_affineSpan hpoly hCn]
  refine le_csInf ((properNonemptyFaces_nonempty_of_nontrivial hpoly hCn
    (self_mem_nonemptyFaces hCn.nonempty)).image _) ?_
  rintro _ ⟨F, ⟨hFF, hFC⟩, rfl⟩
  have hpos : (0 : ℝ) < Real.sqrt (zeroCoords F).card :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (zeroCoords_card_pos (isSimplexLikePolytope_euclideanStdSimplex n) hFF hFC))
  have hle : Real.sqrt (zeroCoords F).card ≤ Real.sqrt ((n - 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (zeroCoords_card_le_sub_one_euclideanStdSimplex hFF))
  exact (one_div_le_one_div_of_le hpos hle).trans
    (one_div_sqrt_zeroCoords_le_setDist_euclideanStdSimplex hFF hFC)

private lemma mem_convexHull_single_finset_iff {n : ℕ} (S : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ convexHull ℝ ((fun i : Fin n ↦
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))) '' (S : Set (Fin n))) ↔
      (∀ i, 0 ≤ x i) ∧ (∀ i, i ∉ S → x i = 0) ∧ ∑ i ∈ S, x i = 1 := by
  constructor
  · intro hx
    refine convexHull_min (s := (fun i : Fin n ↦
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))) '' (S : Set (Fin n)))
      (t := {z : EuclideanSpace ℝ (Fin n) |
        (∀ i, 0 ≤ z i) ∧ (∀ i, i ∉ S → z i = 0) ∧ ∑ i ∈ S, z i = 1}) ?_ ?_ hx
    · rintro _ ⟨i, hiS, rfl⟩
      refine ⟨fun j ↦ by simp [PiLp.single_apply]; split_ifs <;> norm_num,
        fun j hjnot ↦ by simp [show j ≠ i from fun h ↦ hjnot (h ▸ hiS)],
        by simp [PiLp.single_apply, Finset.mem_coe.mp hiS]⟩
    · intro u hu v hv a b ha hb hab
      refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)),
        fun i hi ↦ by
          have happly : (a • u + b • v) i = a * u i + b * v i := rfl
          rw [happly, hu.2.1 i hi, hv.2.1 i hi, mul_zero, mul_zero, add_zero], ?_⟩
      have hsum : ∑ i ∈ S, (a • u + b • v) i = a * ∑ i ∈ S, u i + b * ∑ i ∈ S, v i := by
        calc ∑ i ∈ S, (a • u + b • v) i
            = ∑ i ∈ S, (a * u i + b * v i) := rfl
          _ = a * ∑ i ∈ S, u i + b * ∑ i ∈ S, v i := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hsum, hu.2.2, hv.2.2, ← add_mul, hab, one_mul]
  · rintro ⟨hnn, hzero, hsum⟩
    have hSne : S.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty] at hsum; simp at hsum
    have hx_eq : ∑ i ∈ S, x i • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) =
        x := by
      ext j; rw [sum_euclideanSpace_apply]
      by_cases hjS : j ∈ S
      · simp [PiLp.single_apply, hjS]
      · rw [hzero j hjS]
        exact Finset.sum_eq_zero fun i hiS ↦ by
          simp [show j ≠ i from fun h ↦ hjS (h ▸ hiS)]
    rw [← hx_eq]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hnn i) hsum
      fun i hiS ↦ subset_convexHull ℝ _ ⟨i, hiS, rfl⟩

private lemma setDist_face_single_finset {n : ℕ} (S : Finset (Fin n))
    (hSne : S.Nonempty) (hSc_ne : Sᶜ.Nonempty) :
    let G : Set (EuclideanSpace ℝ (Fin n)) :=
      convexHull ℝ ((fun i : Fin n ↦
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))) '' (S : Set (Fin n)))
    setDist G (vertexComp (euclideanStdSimplex n) G) =
      Real.sqrt ((n : ℝ) / ((S.card : ℝ) * ((n - S.card : ℕ) : ℝ))) := by
  intro G
  let k : ℝ := S.card; let m : ℝ := (n - S.card : ℕ)
  have hS_lt : S.card < n := by
    have hcard : S.card + Sᶜ.card = n := by simp
    have hc_pos := hSc_ne.card_pos; omega
  have hk_pos : 0 < k := Nat.cast_pos.mpr hSne.card_pos
  have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hS_lt)
  have hSc_card : (Sᶜ.card : ℝ) = m := by
    have hcard : S.card + Sᶜ.card = n := by simp
    have hsub : Sᶜ.card = n - S.card := by omega
    dsimp [m]; exact_mod_cast hsub
  have hkm : k + m = n := by dsimp [k, m]; exact_mod_cast Nat.add_sub_of_le hS_lt.le
  have hVC_eq : vertexComp (euclideanStdSimplex n) G =
      convexHull ℝ ((fun i : Fin n ↦
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))) ''
          ((Sᶜ : Finset (Fin n)) : Set (Fin n))) := by
    rw [vertexComp_def, extremePoints_euclideanStdSimplex]; congr 1; ext v
    simp only [Set.mem_sdiff, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨⟨i, rfl⟩, hvnotG⟩
      exact ⟨i, by simpa using fun hiS ↦ hvnotG (subset_convexHull ℝ _ ⟨i, hiS, rfl⟩), rfl⟩
    · rintro ⟨i, hiSc, rfl⟩
      have hiSc' : i ∉ S := by simpa using hiSc
      refine ⟨⟨i, rfl⟩, fun hvG ↦ ?_⟩
      have h0 := ((mem_convexHull_single_finset_iff S _).mp hvG).2.1 i hiSc'
      simp at h0
  let x₀ : EuclideanSpace ℝ (Fin n) :=
    ∑ i ∈ S, k⁻¹ • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))
  let y₀ : EuclideanSpace ℝ (Fin n) :=
    ∑ j ∈ Sᶜ, m⁻¹ • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))
  have hx₀G : x₀ ∈ G := (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ inv_nonneg.mpr hk_pos.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne'])
    (fun i hi ↦ subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
  have hy₀VC : y₀ ∈ vertexComp (euclideanStdSimplex n) G := by
    rw [hVC_eq]
    exact (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ inv_nonneg.mpr hm_pos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, hSc_card, mul_inv_cancel₀ hm_pos.ne'])
      (fun j hj ↦ subset_convexHull ℝ _ ⟨j, Finset.mem_coe.mpr hj, rfl⟩)
  have hnorm_xy₀ : ‖x₀ - y₀‖ = Real.sqrt ((n : ℝ) / (k * m)) := by
    have hx₀_val (r : Fin n) : x₀ r = if r ∈ S then k⁻¹ else 0 := by
      dsimp [x₀]; rw [sum_euclideanSpace_apply]; simp [PiLp.single_apply]
    have hy₀_val (r : Fin n) : y₀ r = if r ∈ S then 0 else m⁻¹ := by
      dsimp [y₀]; rw [sum_euclideanSpace_apply]; simp [PiLp.single_apply]
    rw [← Real.sqrt_sq (norm_nonneg (x₀ - y₀))]; congr 1
    rw [EuclideanSpace.real_norm_sq_eq]
    rw [← Finset.sum_add_sum_compl S fun r : Fin n ↦ ((x₀ - y₀) r) ^ 2]
    have hsum1 : ∑ r ∈ S, ((x₀ - y₀) r) ^ 2 = k⁻¹ := by
      have : ∀ r ∈ S, ((x₀ - y₀) r) ^ 2 = (k⁻¹) ^ 2 := fun r hr ↦ by
        change (x₀ r - y₀ r) ^ 2 = _
        rw [hx₀_val r, hy₀_val r, ite_eq_left hr, ite_eq_left hr, sub_zero]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      change k * (k⁻¹) ^ 2 = k⁻¹; field_simp
    have hsum2 : ∑ r ∈ Sᶜ, ((x₀ - y₀) r) ^ 2 = m⁻¹ := by
      have : ∀ r ∈ Sᶜ, ((x₀ - y₀) r) ^ 2 = (m⁻¹) ^ 2 := fun r hr ↦ by
        have hrnot : r ∉ S := Finset.mem_compl.mp hr
        change (x₀ r - y₀ r) ^ 2 = _
        rw [hx₀_val r, hy₀_val r, ite_eq_right hrnot, ite_eq_right hrnot, zero_sub, neg_sq]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hSc_card]; field_simp
    rw [hsum1, hsum2, ← hkm]; field_simp; ring
  refine le_antisymm (hnorm_xy₀ ▸ setDist_le_norm_sub hx₀G hy₀VC) ?_
  refine (le_setDist_iff ⟨x₀, hx₀G⟩ ⟨y₀, hy₀VC⟩).mpr fun x hx y hy ↦ ?_
  rw [mem_convexHull_single_finset_iff S] at hx
  rw [hVC_eq] at hy
  rw [mem_convexHull_single_finset_iff Sᶜ] at hy
  rw [← Real.sqrt_sq (norm_nonneg (x - y))]; refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  rw [← Finset.sum_add_sum_compl S fun r : Fin n ↦ ((x - y) r) ^ 2]
  have hS_eq : ∑ r ∈ S, ((x - y) r) ^ 2 = ∑ r ∈ S, (x r) ^ 2 :=
    Finset.sum_congr rfl fun r hr ↦ by
      have hy0 : y r = 0 := hy.2.1 r (by simp [hr])
      change (x r - y r) ^ 2 = (x r) ^ 2; rw [hy0, sub_zero]
  have hSc_eq : ∑ r ∈ Sᶜ, ((x - y) r) ^ 2 = ∑ r ∈ Sᶜ, (y r) ^ 2 :=
    Finset.sum_congr rfl fun r hr ↦ by
      have hx0 : x r = 0 := hx.2.1 r (Finset.mem_compl.mp hr)
      change (x r - y r) ^ 2 = (y r) ^ 2; rw [hx0, zero_sub, neg_sq]
  have hcs1 : k⁻¹ ≤ ∑ r ∈ S, (x r) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun r ↦ x r)
    rw [hx.2.2, one_pow] at hcs; exact (inv_le_iff_one_le_mul₀' hk_pos).mpr hcs
  have hcs2 : m⁻¹ ≤ ∑ r ∈ Sᶜ, (y r) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Sᶜ) (f := fun r ↦ y r)
    rw [hy.2.2, one_pow, hSc_card] at hcs; exact (inv_le_iff_one_le_mul₀' hm_pos).mpr hcs
  have htarget : k⁻¹ + m⁻¹ = (n : ℝ) / (k * m) := by rw [← hkm]; field_simp; ring
  linarith

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Exact facial distance of the standard simplex**: for `2 ≤ n`,
`facialDist (euclideanStdSimplex n) =
if Even n then 2 / Real.sqrt n else 2 / Real.sqrt (n - 1 / n)`. -/
theorem facialDist_euclideanStdSimplex {n : ℕ} (hn : 2 ≤ n) :
    facialDist (euclideanStdSimplex n) =
      if Even n then 2 / Real.sqrt n else 2 / Real.sqrt ((n : ℝ) - 1 / (n : ℝ)) := by
  classical
  let target : ℝ := if Even n then 2 / Real.sqrt n else 2 / Real.sqrt ((n : ℝ) - 1 / (n : ℝ))
  change facialDist (euclideanStdSimplex n) = target
  have hpoly := isPolytope_euclideanStdSimplex n
  have hCn := nontrivial_euclideanStdSimplex hn
  have hnr_pos : (0 : ℝ) < n := by positivity
  have hface_of_finset (S : Finset (Fin n)) :
      Convex.IsFace (euclideanStdSimplex n)
        (convexHull ℝ ((fun i : Fin n ↦
          (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))) ''
            (S : Set (Fin n)))) := by
    rw [hpoly.isFace_iff_convex_and_isExtreme]
    refine ⟨convex_convexHull ℝ _, ⟨fun _ hx ↦ ?_,
      fun x hx y hy z hz ⟨a, b, ha, hb, _, hcomb⟩ ↦ ?_⟩⟩
    · exact convexHull_min
        (by rintro _ ⟨i, _, rfl⟩; exact single_mem_euclideanStdSimplex i)
        (convex_euclideanStdSimplex n) hx
    · have hz' := (mem_convexHull_single_finset_iff S z).mp hz
      have hzero_x : ∀ i : Fin n, i ∉ S → x i = 0 := fun i hiS ↦ by
        have hci : a * x i + b * y i = 0 := by
          simpa [smul_eq_mul] using (hz'.2.1 i hiS).symm ▸
            congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) hcomb
        have hxnn := hx.1 i; have hynn := hy.1 i
        nlinarith
      refine (mem_convexHull_single_finset_iff S x).mpr ⟨hx.1, hzero_x, ?_⟩
      calc ∑ i ∈ S, x i = ∑ i : Fin n, x i :=
            Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ hzero_x i hi
        _ = 1 := hx.2
  have hprod_bound (k : ℕ) :
      ((k : ℝ) * ((n - k : ℕ) : ℝ)) ≤
        if Even n then (n : ℝ) ^ 2 / 4 else ((n : ℝ) ^ 2 - 1) / 4 := by
    by_cases hle : k ≤ n
    · rw [Nat.cast_sub hle]
      by_cases hev : Even n
      · simp only [hev, ↓reduceIte]; have hsq : 0 ≤ (2 * (k : ℝ) - n) ^ 2 := sq_nonneg _; linarith
      · simp only [hev, ↓reduceIte]
        have hdiff_int : ((2 * (k : ℤ) - n) ^ 2 : ℤ) ≥ 1 := by
          have hodd : ¬ Even (2 * (k : ℤ) - n) := by
            intro h; obtain ⟨t, ht⟩ := h
            have hev_nat : Even n := ⟨Int.natAbs ((k : ℤ) - t), by
              rcases Int.natAbs_eq ((k : ℤ) - t) with h1 | h1 <;> omega⟩
            exact hev hev_nat
          have hmod : (2 * (k : ℤ) - n) % 2 ≠ 0 := fun hm ↦ hodd (Int.even_iff.mpr hm)
          have hne0 : 2 * (k : ℤ) - n ≠ 0 := fun h0 ↦ hmod (by simp [h0])
          have hsq1 : 1 ≤ |2 * (k : ℤ) - n| := Int.one_le_abs hne0
          nlinarith [sq_abs (2 * (k : ℤ) - n)]
        have hdiff : (1 : ℝ) ≤ (2 * (k : ℝ) - n) ^ 2 := by exact_mod_cast hdiff_int
        linarith
    · have h0 : n - k = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [h0]; simp only [Nat.cast_zero, mul_zero]
      split_ifs <;> nlinarith [show (2 : ℝ) ≤ n from by exact_mod_cast hn]
  have htarget_eq :
      Real.sqrt ((n : ℝ) / (if Even n then (n : ℝ) ^ 2 / 4 else ((n : ℝ) ^ 2 - 1) / 4)) =
        target := by
    dsimp [target]
    by_cases hev : Even n
    · simp only [hev, ↓reduceIte]
      rw [show (n : ℝ) / ((n : ℝ) ^ 2 / 4) = 4 / (n : ℝ) by field_simp,
        Real.sqrt_div (by norm_num), sqrt_four]
    · simp only [hev, ↓reduceIte]
      have hne0 : (n : ℝ) ^ 2 - 1 ≠ 0 := by
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      rw [show (n : ℝ) / (((n : ℝ) ^ 2 - 1) / 4) = 4 / ((n : ℝ) - 1 / (n : ℝ)) by
          field_simp,
        Real.sqrt_div (by norm_num), sqrt_four]
  refine le_antisymm ?_ ?_
  · let k₀ : ℕ := n / 2
    let S₀ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k₀)
    have hS₀_card : S₀.card = k₀ := by
      let e : Fin k₀ ≃ S₀ :=
        { toFun := fun j ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
          invFun := fun j ↦ ⟨j.1.1, (Finset.mem_filter.mp j.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
      simpa [Fintype.card_coe] using (Fintype.card_congr e).symm
    have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (hS₀_card ▸ by dsimp [k₀]; omega)
    have hS₀c_ne : S₀ᶜ.Nonempty := by
      rw [← Finset.card_pos]; have hcard : S₀.card + S₀ᶜ.card = n := by simp
      omega
    let G₀ : Set (EuclideanSpace ℝ (Fin n)) :=
      convexHull ℝ ((fun i : Fin n ↦
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))) ''
          (S₀ : Set (Fin n)))
    have hG₀_face : G₀ ∈ nonemptyFaces (euclideanStdSimplex n) :=
      ⟨hface_of_finset S₀, by
        obtain ⟨i, hi⟩ := hS₀_ne; exact ⟨_, subset_convexHull ℝ _ ⟨i, hi, rfl⟩⟩⟩
    have hG₀_ss : G₀ ⊂ euclideanStdSimplex n := by
      refine ssubset_iff_subset_not_subset.mpr ⟨hG₀_face.1.subset, fun hsub ↦ ?_⟩
      obtain ⟨j, hj⟩ := hS₀c_ne
      have h0 := ((mem_convexHull_single_finset_iff S₀ _).mp
        (hsub (single_mem_euclideanStdSimplex j))).2.1 j (Finset.mem_compl.mp hj)
      simp at h0
    have hmax_k₀ : ((k₀ : ℝ) * ((n - k₀ : ℕ) : ℝ)) =
        if Even n then (n : ℝ) ^ 2 / 4 else ((n : ℝ) ^ 2 - 1) / 4 := by
      have hle : k₀ ≤ n := by dsimp [k₀]; omega
      rw [Nat.cast_sub hle]
      by_cases hev : Even n
      · simp only [hev, ↓reduceIte]; obtain ⟨m, rfl⟩ := hev
        have hk₀m : (k₀ : ℝ) = m := by dsimp [k₀]; exact_mod_cast (by omega : (m + m) / 2 = m)
        rw [hk₀m]; push_cast; ring
      · simp only [hev, ↓reduceIte]; obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev; subst hm
        have hk₀m : (k₀ : ℝ) = m := by
          dsimp [k₀]; exact_mod_cast (by omega : (2 * m + 1) / 2 = m)
        rw [hk₀m]; push_cast; ring
    have hdist_G₀ : setDist G₀ (vertexComp (euclideanStdSimplex n) G₀) = target := by
      rw [setDist_face_single_finset S₀ hS₀_ne hS₀c_ne, hS₀_card, hmax_k₀, htarget_eq]
    exact hdist_G₀ ▸ facialDist_le_setDist hG₀_face hG₀_ss
  · refine (le_facialDist_iff hpoly hCn).mpr fun G hG hGC ↦ ?_
    have hGconv : G = convexHull ℝ ((euclideanStdSimplex n).extremePoints ℝ ∩ G) :=
      Convex.IsFace.eq_convexHull_extremePoints hpoly hG.1
    rw [extremePoints_euclideanStdSimplex] at hGconv
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦
      (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) ∈ G)
    have hG_eq : G = convexHull ℝ ((fun i : Fin n ↦
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))) ''
          (S : Set (Fin n))) := by
      rw [hGconv]; congr 1; ext x
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and, S]
      exact ⟨fun ⟨⟨i, hi⟩, hxG⟩ ↦ ⟨i, hi ▸ hxG, hi⟩, fun ⟨i, hiG, hix⟩ ↦ ⟨⟨i, hix⟩, hix ▸ hiG⟩⟩
    have hSne : S.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.coe_empty, Set.image_empty, convexHull_empty] at hG_eq
      exact hG.2.ne_empty hG_eq
    have hSc_ne : Sᶜ.Nonempty := by
      rw [← Finset.card_pos]; by_contra h0
      have hcard0 : Sᶜ.card = 0 := by omega
      have hSc_empty : Sᶜ = ∅ := Finset.card_eq_zero.mp hcard0
      have hSuniv : S = Finset.univ := Finset.ext fun i ↦ by
        refine ⟨fun _ ↦ Finset.mem_univ i, fun _ ↦ ?_⟩
        by_contra hi
        exact Finset.notMem_empty i (hSc_empty ▸ Finset.mem_compl.mpr hi)
      exact hGC.ne (by
        rw [hG_eq, hSuniv, Finset.coe_univ, Set.image_univ, ← euclideanStdSimplex_eq_convexHull])
    have hS_lt : S.card < n := by
      have hcard : S.card + Sᶜ.card = n := by simp
      have := hSc_ne.card_pos; omega
    have hprod := hprod_bound S.card
    have hprod_pos : 0 < (S.card : ℝ) * ((n - S.card : ℕ) : ℝ) := by
      have h1 : 0 < n - S.card := by omega
      have h2 : 0 < S.card := hSne.card_pos
      exact mul_pos (Nat.cast_pos.mpr h2) (Nat.cast_pos.mpr h1)
    have hle : (n : ℝ) / (if Even n then (n : ℝ) ^ 2 / 4 else ((n : ℝ) ^ 2 - 1) / 4) ≤
        (n : ℝ) / ((S.card : ℝ) * ((n - S.card : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left hnr_pos.le hprod_pos hprod
    rw [hG_eq, setDist_face_single_finset S hSne hSc_ne, ← htarget_eq]
    exact Real.sqrt_le_sqrt hle

/-- For `2 ≤ n`, `Metric.diam (euclideanStdSimplex n) = Real.sqrt 2`. -/
theorem diam_euclideanStdSimplex {n : ℕ} (hn : 2 ≤ n) :
    Metric.diam (euclideanStdSimplex n) = Real.sqrt 2 := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2) fun x hx y hy ↦ ?_
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (x - y))]; refine Real.sqrt_le_sqrt ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsq_le (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ euclideanStdSimplex n) :
        ∑ i : Fin n, (z i) ^ 2 ≤ 1 := by
      have hle : ∀ i : Fin n, (z i) ^ 2 ≤ z i := fun i ↦ by
        have h0 := hz.1 i
        have h1 : z i ≤ 1 := by
          rw [← hz.2]; exact Finset.single_le_sum (fun j _ ↦ hz.1 j) (Finset.mem_univ i)
        nlinarith
      calc ∑ i : Fin n, (z i) ^ 2 ≤ ∑ i : Fin n, z i := Finset.sum_le_sum fun i _ ↦ hle i
        _ = 1 := hz.2
    have hinner_nn : 0 ≤ ∑ i : Fin n, x i * y i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx.1 i) (hy.1 i)
    have hnorm_expand : ∑ i : Fin n, ((x - y) i) ^ 2 =
        (∑ i : Fin n, (x i) ^ 2) + (∑ i : Fin n, (y i) ^ 2) - 2 * ∑ i : Fin n, x i * y i := by
      have hterm (i : Fin n) : ((x - y) i) ^ 2 = (x i) ^ 2 + (y i) ^ 2 - 2 * (x i * y i) := by
        change (x i - y i) ^ 2 = _; ring
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hnorm_expand]
    linarith [hsq_le x hx, hsq_le y hy]
  · let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
    have hi : i₀ ≠ i₁ := by simp [i₀, i₁]
    have hdist := Metric.dist_le_diam_of_mem (isPolytope_euclideanStdSimplex n).isCompact.isBounded
      (single_mem_euclideanStdSimplex i₀) (single_mem_euclideanStdSimplex i₁)
    have hnorm : dist (EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin n))
        (EuclideanSpace.single i₁ (1 : ℝ)) = Real.sqrt 2 := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]; congr 1
      have hterm (j : Fin n) :
          (((EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin n)) -
              EuclideanSpace.single i₁ (1 : ℝ)) j) ^ 2 =
            (if j = i₀ then 1 else 0) + (if j = i₁ then 1 else 0) := by
        change ((EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin n)) j -
          (EuclideanSpace.single i₁ (1 : ℝ) : EuclideanSpace ℝ (Fin n)) j) ^ 2 = _
        simp only [PiLp.single_apply]
        by_cases h0 : j = i₀ <;> by_cases h1 : j = i₁
        · exact False.elim (hi (h0.symm.trans h1))
        · simp [h0, hi]
        · simp [h1, hi.symm]
        · simp [h0, h1]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    linarith

/-- **Facial-distance-to-diameter ratio bound on the standard simplex**: for `2 ≤ n`,
`Real.sqrt 2 / Real.sqrt n ≤
facialDist (euclideanStdSimplex n) / Metric.diam (euclideanStdSimplex n)`. -/
theorem sqrt_two_div_sqrt_le_facialDist_div_diam_euclideanStdSimplex {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt 2 / Real.sqrt n ≤
      facialDist (euclideanStdSimplex n) / Metric.diam (euclideanStdSimplex n) := by
  have hnr_pos : (0 : ℝ) < n := by positivity
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnr_pos
  have hsqrt_2_pos : 0 < Real.sqrt 2 := by norm_num
  rw [facialDist_euclideanStdSimplex hn, diam_euclideanStdSimplex hn]
  have hfd_ge : 2 / Real.sqrt n ≤
      if Even n then 2 / Real.sqrt n else 2 / Real.sqrt ((n : ℝ) - 1 / (n : ℝ)) := by
    by_cases hev : Even n
    · simp [hev]
    · simp only [hev, ↓reduceIte]
      have hsub_pos : 0 < (n : ℝ) - 1 / (n : ℝ) := by
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ n) hnr_pos.le]
      exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hsub_pos)
        (Real.sqrt_le_sqrt (by linarith [div_pos zero_lt_one hnr_pos]))
  calc Real.sqrt 2 / Real.sqrt n
      = (2 / Real.sqrt n) / Real.sqrt 2 := by
          rw [div_div, div_eq_div_iff hsqrt_n_pos.ne' (mul_ne_zero hsqrt_n_pos.ne' hsqrt_2_pos.ne')]
          calc Real.sqrt 2 * (Real.sqrt n * Real.sqrt 2)
              = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt n := by ring
            _ = 2 * Real.sqrt n := by rw [Real.mul_self_sqrt (by norm_num)]
    _ ≤ (if Even n then 2 / Real.sqrt n else 2 / Real.sqrt ((n : ℝ) - 1 / (n : ℝ))) /
          Real.sqrt 2 := div_le_div_of_nonneg_right hfd_ge hsqrt_2_pos.le

end StandardSimplex


end Papers.arxiv_2608_28971
