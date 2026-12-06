module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Azadi, "Joint q-Numerical Ranges of
   Continuous Operator-Valued Functions", arXiv:2610.32504, https://arxiv.org/abs/2610.32504.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32504.TopologyAndSpectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Realization Theorems and Concrete Witnesses for Joint $q$-Numerical Ranges

This module formalizes Section 2 (Lemmas 2.14 and 2.15, Theorem 2.16, Corollaries 2.17 and 2.18,
Theorem 2.19, and Corollary 2.20) together with Section 1's Theorem 1.1 of
`q-JNR.tex` (`arXiv:2610.32504`):

1. **Lemma 2.14 (`Papers.arxiv_2610_32504.exists_norm_eq_one_eq_norm_mul_of_norm_tsum_eq`)**:
   phase alignment for summable complex sequences attaining equality in the triangle inequality.
2. **Lemma 2.15 (`Papers.arxiv_2610_32504.tsum_smul_mem_closedConvexHull`)**: every infinite
   convex combination `∑' n, r n • f n` of a bounded sequence in `C(Ω, ℂ)` lies in
   `closedConvexHull ℝ (Set.range f)`.
3. **Theorem 2.16 (`Papers.arxiv_2610_32504.exists_hilbertSpace_jointQNumericalRange_between`,
   `Papers.arxiv_2610_32504.exists_hilbertSpace_two_le_rank_jointQNumericalRange_between`)**:
   for any compact space `Ω`, any totally bounded subset `K ⊆ C(Ω, ℂ)`, and `q : ℂ` with
   `‖q‖ = 1`, constructing the diagonal point-evaluation multiplication operator family
   `F s h = (g ↦ g.1 s * h g)` on `ℓ²(K)` yields
   `(q • ·) '' K ⊆ jointQNumericalRange F q ⊆ (q • ·) '' closedConvexHull ℝ K` (and equality
   `jointQNumericalRange F q = (q • ·) '' K` when `K` is closed and convex). Specializes at
   `q = 1` to Theorem 1.1 (`exists_hilbertSpace_jointNumericalRange_between`).
4. **Corollaries 2.17 & 2.18**: realizations for bounded subsets of `Fin n → ℂ` and `ℂ`.
5. **Theorem 2.19 & Corollary 2.20**: Banach's isometric embedding into `C(E_1^*, ℂ)` and the
   realization
   `(q • ·) '' (Φ '' K) ⊆ jointQNumericalRange F q ⊆ (q • ·) '' (Φ '' closedConvexHull ℝ K)`
   for totally bounded subsets of any complex Banach space `E`.
6. **Intended-domain non-vacuity witnesses**: concrete non-degenerate realizations of a nontrivial
   closed convex segment in `C(Set.Icc (0 : ℝ) 1, ℂ)` (`realization_unitInterval_witness`) and of
   the closed unit disk in `ℂ` (`realization_complexDisk_witness`).

## Main declarations

- `Papers.arxiv_2610_32504.exists_norm_eq_one_eq_norm_mul_of_norm_tsum_eq`
- `Papers.arxiv_2610_32504.tsum_smul_mem_closedConvexHull`
- `Papers.arxiv_2610_32504.realizationHilbertSpace`,
  `Papers.arxiv_2610_32504.realizationDiracMulOp`,
  `Papers.arxiv_2610_32504.realizationDiracMul`,
  `Papers.arxiv_2610_32504.two_le_rank_realizationHilbertSpace`,
  `Papers.arxiv_2610_32504.realizationDiracMul_jointQNumericalRange_between`
- `Papers.arxiv_2610_32504.exists_hilbertSpace_jointQNumericalRange_between`
- `Papers.arxiv_2610_32504.exists_hilbertSpace_two_le_rank_jointQNumericalRange_between`
- `Papers.arxiv_2610_32504.exists_hilbertSpace_jointNumericalRange_between`
- `Papers.arxiv_2610_32504.exists_hilbertSpace_tupleQNumericalRange_between`
- `Papers.arxiv_2610_32504.exists_hilbertSpace_qNumericalRange_between`
- `Papers.arxiv_2610_32504.exists_banach_linearIsometry_continuousMap`
- `Papers.arxiv_2610_32504.exists_hilbertSpace_banach_jointQNumericalRange_between`
- `Papers.arxiv_2610_32504.realization_unitInterval_witness`,
  `Papers.arxiv_2610_32504.realization_complexDisk_witness`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_32504

open scoped InnerProductSpace ComplexConjugate ENNReal Pointwise
open InnerProductSpace Metric Set ContinuousMap ContinuousLinearMap NormedSpace

section SeriesLemmas

/-- Lemma 2.14: if a sequence `(t n)` in `ℂ` satisfies `Summable (fun n ↦ ‖t n‖)` and
`‖∑' n, t n‖ = ∑' n, ‖t n‖`, then there exists `u : ℂ` with `‖u‖ = 1` such that
`t n = (‖t n‖ : ℂ) * u` for all `n : ℕ`. -/
theorem exists_norm_eq_one_eq_norm_mul_of_norm_tsum_eq {t : ℕ → ℂ}
    (ht : Summable fun n ↦ ‖t n‖) (heq : ‖∑' n, t n‖ = ∑' n, ‖t n‖) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ n : ℕ, t n = (‖t n‖ : ℂ) * u :=
  Complex.exists_norm_eq_one_eq_norm_mul_of_norm_tsum_eq ht heq

/-- Lemma 2.15: if `(f i)` is a bounded sequence in `C(Ω, ℂ)` on a compact space `Ω` and
`(r i)` is a sequence in `[0, 1]` with `∑' i, r i = 1`, then `∑' i, r i • f i` converges in
`C(Ω, ℂ)` and belongs to `closedConvexHull ℝ (Set.range f)`. -/
theorem tsum_smul_mem_closedConvexHull {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {f : ℕ → C(Ω, ℂ)} (hf : Bornology.IsBounded (Set.range f))
    {r : ℕ → ℝ} (hr01 : ∀ i : ℕ, r i ∈ Set.Icc 0 1) (hr1 : ∑' i : ℕ, r i = 1) :
    Summable (fun i : ℕ ↦ r i • f i) ∧
      ∑' i : ℕ, r i • f i ∈ closedConvexHull ℝ (Set.range f) := by
  have hr_sum : Summable r := by
    by_contra hnot
    have hz : ∑' i : ℕ, r i = 0 := tsum_eq_zero_of_not_summable hnot
    linarith
  have hr0 : ∀ i : ℕ, 0 ≤ r i := fun i ↦ (hr01 i).1
  obtain ⟨R, hR⟩ := hf.subset_closedBall (0 : C(Ω, ℂ))
  have hf_bdd : BddAbove (Set.range fun i ↦ ‖f i‖) :=
    ⟨R, fun _ ⟨i, hi⟩ ↦ hi ▸ by simpa [mem_closedBall_zero_iff] using hR ⟨i, rfl⟩⟩
  exact ⟨Convex.summable_smul_of_bddAbove hr0 hr_sum hf_bdd,
    Convex.tsum_smul_mem_closedConvexHull hr0 hr_sum hr1 hf_bdd⟩

end SeriesLemmas

section MainRealization

/-- The Hilbert space `ℓ²(K)` used in the realization construction of Theorem 2.16. -/
abbrev realizationHilbertSpace (Ω : Type*) [TopologicalSpace Ω] (K : Set C(Ω, ℂ)) : Type _ :=
  lp (fun _ : K ↦ ℂ) 2

/-- When `K` contains at least two distinct elements, `realizationHilbertSpace Ω K` has
complex dimension at least `2`. -/
theorem two_le_rank_realizationHilbertSpace {Ω : Type*} [TopologicalSpace Ω] {K : Set C(Ω, ℂ)}
    {f₁ f₂ : C(Ω, ℂ)} (hf₁ : f₁ ∈ K) (hf₂ : f₂ ∈ K) (hne : f₁ ≠ f₂) :
    (2 : Cardinal) ≤ Module.rank ℂ (realizationHilbertSpace Ω K) := by
  classical
  let e₁ : realizationHilbertSpace Ω K := lp.single 2 ⟨f₁, hf₁⟩ (1 : ℂ)
  let e₂ : realizationHilbertSpace Ω K := lp.single 2 ⟨f₂, hf₂⟩ (1 : ℂ)
  have hli : LinearIndependent ℂ ![e₁, e₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hk : (⟨f₁, hf₁⟩ : K) ≠ ⟨f₂, hf₂⟩ := fun h ↦ hne (congr_arg Subtype.val h)
    fin_cases i
    · have h1 := congr_arg (fun f : realizationHilbertSpace Ω K ↦ f ⟨f₁, hf₁⟩) hc
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_zero] at h1
      change c 0 • e₁ ⟨f₁, hf₁⟩ + c 1 • e₂ ⟨f₁, hf₁⟩ = 0 at h1
      simpa [e₁, e₂, lp.single_apply, hk] using h1
    · have h2 := congr_arg (fun f : realizationHilbertSpace Ω K ↦ f ⟨f₂, hf₂⟩) hc
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_zero] at h2
      change c 0 • e₁ ⟨f₂, hf₂⟩ + c 1 • e₂ ⟨f₂, hf₂⟩ = 0 at h2
      simpa [e₁, e₂, lp.single_apply, hk.symm] using h2
  have hcard := hli.cardinal_lift_le_rank
  simpa using hcard

private lemma isBounded_of_totallyBounded_cm {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {K : Set C(Ω, ℂ)} (hK : TotallyBounded K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ g ∈ K, ‖g‖ ≤ R := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : C(Ω, ℂ))
  refine ⟨max R 0, le_max_right R 0, fun g hg ↦ ?_⟩
  exact (by simpa [mem_closedBall_zero_iff] using hR hg : ‖g‖ ≤ R).trans (le_max_left R 0)

/-- For a bounded subset `K ⊆ C(Ω, ℂ)` with radius bound `R ≥ 0` and point `s : Ω`, the
diagonal point-mass multiplication operator `h ↦ (g ↦ g.1 s * h g)` on `ℓ²(K)`. -/
@[expose] noncomputable def realizationDiracMulOp {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {K : Set C(Ω, ℂ)} {R : ℝ} (hR0 : 0 ≤ R) (hKR : ∀ g ∈ K, ‖g‖ ≤ R) (s : Ω) :
    realizationHilbertSpace Ω K →L[ℂ] realizationHilbertSpace Ω K :=
  have hsum : ∀ h : realizationHilbertSpace Ω K,
      Summable fun g : K ↦ ‖g.1 s * h g‖ ^ (2 : ℝ≥0∞).toReal := fun h ↦ by
    have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun g ↦ ?_)
      (((lp.memℓp h).summable hp2).mul_left (R ^ (2 : ℝ≥0∞).toReal))
    have hgR : ‖g.1 s‖ ≤ R := (g.1.norm_coe_le_norm s).trans (hKR g.1 g.2)
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) hgR hp2.le) (by positivity)
  LinearMap.mkContinuous
    { toFun := fun h ↦ ⟨fun g ↦ g.1 s * h g, memℓp_gen (hsum h)⟩
      map_add' := fun h₁ h₂ ↦ by ext g; exact mul_add (g.1 s) (h₁ g) (h₂ g)
      map_smul' := fun c h ↦ by ext g; exact mul_left_comm (g.1 s) c (h g) }
    R fun h ↦ by
      have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hR0 (norm_nonneg h)) hp2]
      rw [lp.norm_rpow_eq_tsum hp2, Real.mul_rpow hR0 (norm_nonneg h),
        lp.norm_rpow_eq_tsum hp2, ← tsum_mul_left]
      refine (hsum h).tsum_le_tsum (fun g ↦ ?_)
        (((lp.memℓp h).summable hp2).mul_left _)
      have hgR : ‖g.1 s‖ ≤ R := (g.1.norm_coe_le_norm s).trans (hKR g.1 g.2)
      change ‖g.1 s * h g‖ ^ (2 : ℝ≥0∞).toReal ≤
        R ^ (2 : ℝ≥0∞).toReal * ‖h g‖ ^ (2 : ℝ≥0∞).toReal
      rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) hgR hp2.le) (by positivity)

@[simp, grind =]
lemma realizationDiracMulOp_apply_apply {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {K : Set C(Ω, ℂ)} {R : ℝ} (hR0 : 0 ≤ R) (hKR : ∀ g ∈ K, ‖g‖ ≤ R) (s : Ω)
    (h : realizationHilbertSpace Ω K) (g : K) :
    realizationDiracMulOp hR0 hKR s h g = g.1 s * h g := rfl

/-- For a totally bounded subset `K ⊆ C(Ω, ℂ)`, the continuous operator-valued function
`F : C(Ω, ℓ²(K) →L[ℂ] ℓ²(K))` defined by `F s h g = g.1 s * h g`. -/
@[expose] noncomputable def realizationDiracMul {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {K : Set C(Ω, ℂ)} (hK : TotallyBounded K) {R : ℝ} (hR0 : 0 ≤ R) (hKR : ∀ g ∈ K, ‖g‖ ≤ R) :
    C(Ω, realizationHilbertSpace Ω K →L[ℂ] realizationHilbertSpace Ω K) :=
  ⟨fun s ↦ realizationDiracMulOp hR0 hKR s, by
    rw [continuous_iff_continuousAt]
    intro s₀
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨t, ht_fin, ht_cover⟩ := Metric.totallyBounded_iff.mp hK (ε / 4) (by positivity)
    have hcover_s₀ : ∀ g ∈ t, ∀ᶠ s in nhds s₀, ‖g s - g s₀‖ < ε / 4 := fun g _ ↦
      Filter.Eventually.mono (g.continuous.continuousAt.tendsto
        (Metric.ball_mem_nhds (g s₀) (show 0 < ε / 4 by positivity)))
        fun s hs ↦ by simpa [Metric.mem_ball, Complex.dist_eq] using hs
    have hnhds : ∀ᶠ s in nhds s₀, ∀ g ∈ t, ‖g s - g s₀‖ < ε / 4 :=
      (Set.Finite.eventually_all ht_fin).mpr hcover_s₀
    refine hnhds.mono fun s hs ↦ ?_
    have hpt : ∀ g : K, ‖g.1 s - g.1 s₀‖ ≤ 3 * ε / 4 := fun g ↦ by
      obtain ⟨g₀, hg₀t, hg₀⟩ := Set.mem_iUnion₂.mp (ht_cover g.2)
      have hdist_g : ‖g.1 - g₀‖ < ε / 4 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hg₀
      have h1 : ‖g.1 s - g₀ s‖ < ε / 4 := (g.1 - g₀).norm_coe_le_norm s |>.trans_lt hdist_g
      have h2 : ‖g₀ s - g₀ s₀‖ < ε / 4 := hs g₀ hg₀t
      have h3 : ‖g₀ s₀ - g.1 s₀‖ < ε / 4 := by
        rw [norm_sub_rev]
        exact (g.1 - g₀).norm_coe_le_norm s₀ |>.trans_lt hdist_g
      calc ‖g.1 s - g.1 s₀‖
          = ‖(g.1 s - g₀ s) + (g₀ s - g₀ s₀) + (g₀ s₀ - g.1 s₀)‖ := by
            congr 1; ring
        _ ≤ ‖(g.1 s - g₀ s) + (g₀ s - g₀ s₀)‖ + ‖g₀ s₀ - g.1 s₀‖ := norm_add_le _ _
        _ ≤ (‖g.1 s - g₀ s‖ + ‖g₀ s - g₀ s₀‖) + ‖g₀ s₀ - g.1 s₀‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ 3 * ε / 4 := by linarith
    have hle_op : ‖realizationDiracMulOp hR0 hKR s - realizationDiracMulOp hR0 hKR s₀‖ ≤
        3 * ε / 4 := by
      refine opNorm_le_bound _ (by positivity) fun h ↦ ?_
      have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg h)) hp2]
      rw [lp.norm_rpow_eq_tsum hp2, Real.mul_rpow (by positivity) (norm_nonneg h),
        lp.norm_rpow_eq_tsum hp2, ← tsum_mul_left]
      have hsum_h : Summable fun g : K ↦ ‖h g‖ ^ (2 : ℝ≥0∞).toReal :=
        (lp.memℓp h).summable hp2
      have hsum_diff : Summable fun g : K ↦
          ‖(realizationDiracMulOp hR0 hKR s - realizationDiracMulOp hR0 hKR s₀) h g‖ ^
            (2 : ℝ≥0∞).toReal :=
        (lp.memℓp ((realizationDiracMulOp hR0 hKR s - realizationDiracMulOp hR0 hKR s₀) h)).summable
          hp2
      refine hsum_diff.tsum_le_tsum (fun g ↦ ?_) (hsum_h.mul_left _)
      have happ : (realizationDiracMulOp hR0 hKR s - realizationDiracMulOp hR0 hKR s₀) h g =
          (g.1 s - g.1 s₀) * h g := by
        simp [sub_mul]
      rw [happ, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) (hpt g) hp2.le) (by positivity)
    rw [dist_eq_norm]
    exact hle_op.trans_lt (by linarith)⟩

@[simp, grind =]
lemma realizationDiracMul_apply {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {K : Set C(Ω, ℂ)} (hK : TotallyBounded K) {R : ℝ} (hR0 : 0 ≤ R) (hKR : ∀ g ∈ K, ‖g‖ ≤ R)
    (s : Ω) :
    realizationDiracMul hK hR0 hKR s = realizationDiracMulOp hR0 hKR s := rfl

/-- Explicit realization sandwich for `realizationDiracMul` on `realizationHilbertSpace Ω K`. -/
theorem realizationDiracMul_jointQNumericalRange_between
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    (K : Set C(Ω, ℂ)) (hK : TotallyBounded K) {R : ℝ} (hR0 : 0 ≤ R) (hKR : ∀ g ∈ K, ‖g‖ ≤ R)
    {q : ℂ} (hq : ‖q‖ = 1) :
    ((q • ·) '' K ⊆ jointQNumericalRange (realizationDiracMul hK hR0 hKR) q ∧
      jointQNumericalRange (realizationDiracMul hK hR0 hKR) q ⊆
        (q • ·) '' closedConvexHull ℝ K) ∧
    (IsClosed K → Convex ℝ K →
      jointQNumericalRange (realizationDiracMul hK hR0 hKR) q = (q • ·) '' K) := by
  classical
  let H := realizationHilbertSpace Ω K
  let F : C(Ω, H →L[ℂ] H) := realizationDiracMul hK hR0 hKR
  have hsub1 : (q • ·) '' K ⊆ jointQNumericalRange F q := by
    rintro _ ⟨f, hfK, rfl⟩
    let kf : K := ⟨f, hfK⟩
    let x : H := lp.single 2 kf (1 : ℂ)
    let y : H := star q • x
    have hx_norm : ‖x‖ = 1 := by
      simp [x, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, norm_star, hq, one_mul, hx_norm]
    have hyx : ⟪y, x⟫_ℂ = q := by
      rw [inner_smul_left, ← RCLike.star_def, star_star, inner_self_eq_norm_sq_to_K, hx_norm,
        RCLike.ofReal_one, one_pow, mul_one]
    refine mem_jointQNumericalRange_iff.mpr ⟨x, y, ⟨hx_norm, hy_norm, hyx⟩, ?_⟩
    ext s
    rw [jointCoeff_apply, ContinuousMap.smul_apply, smul_eq_mul, inner_smul_left,
      ← RCLike.star_def, star_star, realizationDiracMul_apply]
    have hinner : ⟪x, realizationDiracMulOp hR0 hKR s x⟫_ℂ = f s := by
      have hid : ⟪x, realizationDiracMulOp hR0 hKR s x⟫_ℂ =
          ⟪(1 : ℂ), realizationDiracMulOp hR0 hKR s x kf⟫_ℂ :=
        lp.inner_single_left kf (1 : ℂ) (realizationDiracMulOp hR0 hKR s x)
      rw [hid, realizationDiracMulOp_apply_apply]
      have hxkf : x kf = (1 : ℂ) := by simp [x, lp.single_apply]
      rw [hxkf, mul_one]
      simp [kf]
    rw [hinner]
  have hsub2 : jointQNumericalRange F q ⊆ (q • ·) '' closedConvexHull ℝ K := by
    rintro g hg
    obtain ⟨x, y, hxy, rfl⟩ := mem_jointQNumericalRange_iff.mp hg
    rcases K.eq_empty_or_nonempty with rfl | _
    · have hx_norm : ‖x‖ = 1 := (mem_qPairs_iff.mp hxy).1
      have hx_zero : x = 0 := by ext ⟨_, hf⟩; exact False.elim hf
      rw [hx_zero, norm_zero] at hx_norm
      exact False.elim (zero_ne_one hx_norm)
    · obtain ⟨hx_norm, hy_norm, hyx⟩ := mem_qPairs_iff.mp hxy
      let t : K → ℂ := fun k ↦ x k * star (y k)
      have hp2 : ((2 : ℝ≥0∞).toReal).HolderConjugate ((2 : ℝ≥0∞).toReal) :=
        Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
      have hmul_sum := lp.tsum_mul_le_mul_norm hp2 x y
      have ht_sum_norm : Summable fun k : K ↦ ‖t k‖ := by
        simpa [t, norm_mul, norm_star] using hmul_sum.1
      have ht_tsum_le : ∑' k : K, ‖t k‖ ≤ 1 := by
        calc ∑' k : K, ‖t k‖ = ∑' k : K, ‖x k‖ * ‖y k‖ := by simp [t]
          _ ≤ ‖x‖ * ‖y‖ := hmul_sum.2
          _ = 1 := by rw [hx_norm, hy_norm, mul_one]
      have hyx_tsum : ∑' k : K, t k = q := by
        have hinner : ⟪y, x⟫_ℂ = ∑' k : K, ⟪y k, x k⟫_ℂ :=
          lp.inner_eq_tsum (G := fun _ : K ↦ ℂ) y x
        rw [hyx] at hinner
        exact hinner.symm
      have htsum_eq : ‖∑' k : K, t k‖ = ∑' k : K, ‖t k‖ := by
        have htri : ‖∑' k : K, t k‖ ≤ ∑' k : K, ‖t k‖ := norm_tsum_le_tsum_norm ht_sum_norm
        rw [hyx_tsum, hq] at htri ⊢
        exact le_antisymm htri ht_tsum_le
      obtain ⟨u, -, hu⟩ :=
        Complex.exists_norm_eq_one_eq_norm_mul_of_norm_tsum_eq ht_sum_norm htsum_eq
      have hu_eq : u = q := by
        have hq_tsum : q = (∑' k : K, (‖t k‖ : ℂ)) * u := by
          calc q = ∑' k : K, t k := hyx_tsum.symm
            _ = ∑' k : K, (‖t k‖ : ℂ) * u := by congr 1 with k; exact hu k
            _ = (∑' k : K, (‖t k‖ : ℂ)) * u := tsum_mul_right
        have hnorm_sum_one : ∑' k : K, ‖t k‖ = 1 := by
          rw [← htsum_eq, hyx_tsum, hq]
        have hcoe_sum_one : (∑' k : K, (‖t k‖ : ℂ)) = 1 := by
          rw [← Complex.ofReal_tsum, hnorm_sum_one, Complex.ofReal_one]
        rw [hcoe_sum_one, one_mul] at hq_tsum
        exact hq_tsum.symm
      let r : K → ℝ := fun k ↦ ‖t k‖
      have hr0 : ∀ k : K, 0 ≤ r k := fun k ↦ norm_nonneg (t k)
      have hr1 : ∑' k : K, r k = 1 := by rw [← htsum_eq, hyx_tsum, hq]
      have hK_bdd : BddAbove (Set.range fun k : K ↦ ‖k.1‖) :=
        ⟨R, fun _ ⟨k, hk⟩ ↦ hk ▸ hKR k.1 k.2⟩
      have hsum_rf : Summable fun k : K ↦ r k • k.1 :=
        Convex.summable_smul_of_bddAbove hr0 ht_sum_norm hK_bdd
      have hmem_range :
          ∑' k : K, r k • k.1 ∈ closedConvexHull ℝ (Set.range (Subtype.val : K → C(Ω, ℂ))) :=
        Convex.tsum_smul_mem_closedConvexHull hr0 ht_sum_norm hr1 hK_bdd
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq] at hmem_range
      refine ⟨∑' k : K, r k • k.1, hmem_range, ?_⟩
      ext s
      rw [ContinuousMap.smul_apply, smul_eq_mul, jointCoeff_apply, realizationDiracMul_apply]
      have heval_tsum : (∑' k : K, r k • k.1) s = ∑' k : K, (r k : ℂ) * k.1 s := by
        have heval := (ContinuousMap.evalCLM ℝ s).map_tsum hsum_rf
        simpa [ContinuousMap.evalCLM_apply, ContinuousMap.coe_smul] using heval
      rw [heval_tsum]
      have hmul_q : q * ∑' k : K, (r k : ℂ) * k.1 s =
          ∑' k : K, q * ((r k : ℂ) * k.1 s) := tsum_mul_left.symm
      rw [hmul_q]
      have hF_inner : ⟪y, realizationDiracMulOp hR0 hKR s x⟫_ℂ =
          ∑' k : K, ⟪y k, k.1 s * x k⟫_ℂ :=
        lp.inner_eq_tsum y (realizationDiracMulOp hR0 hKR s x)
      rw [hF_inner]
      congr 1 with k
      have htk : t k = (r k : ℂ) * q := hu_eq ▸ hu k
      calc q * ((r k : ℂ) * k.1 s)
          = ((r k : ℂ) * q) * k.1 s := by ring
        _ = t k * k.1 s := by rw [htk]
        _ = (k.1 s * x k) * star (y k) := by simp [t]; ring
        _ = ⟪y k, k.1 s * x k⟫_ℂ := by rw [RCLike.inner_apply, RCLike.star_def]
  refine ⟨⟨hsub1, hsub2⟩, fun hcl hcv ↦ ?_⟩
  have hhull_eq : closedConvexHull ℝ K = K :=
    Subset.antisymm (closedConvexHull_min Subset.rfl hcv hcl) subset_closedConvexHull
  rw [hhull_eq] at hsub2
  exact Subset.antisymm hsub2 hsub1

/-- Theorem 2.16: for any compact space `Ω`, totally bounded subset `K ⊆ C(Ω, ℂ)`, and
`q : ℂ` with `‖q‖ = 1`, there exist a complex Hilbert space `H` and `F : C(Ω, H →L[ℂ] H)`
such that `(q • ·) '' K ⊆ jointQNumericalRange F q ⊆ (q • ·) '' closedConvexHull ℝ K`.
Moreover, if `K` is closed and convex, then `jointQNumericalRange F q = (q • ·) '' K`. -/
theorem exists_hilbertSpace_jointQNumericalRange_between.{u}
    {Ω : Type u} [TopologicalSpace Ω] [CompactSpace Ω]
    (K : Set C(Ω, ℂ)) (hK : TotallyBounded K) {q : ℂ} (hq : ‖q‖ = 1) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (F : C(Ω, H →L[ℂ] H)),
      ((q • ·) '' K ⊆ jointQNumericalRange F q ∧
        jointQNumericalRange F q ⊆ (q • ·) '' closedConvexHull ℝ K) ∧
      (IsClosed K → Convex ℝ K → jointQNumericalRange F q = (q • ·) '' K) := by
  obtain ⟨R, hR0, hKR⟩ := isBounded_of_totallyBounded_cm hK
  exact ⟨realizationHilbertSpace Ω K, inferInstance, inferInstance, inferInstance,
    realizationDiracMul hK hR0 hKR,
    realizationDiracMul_jointQNumericalRange_between K hK hR0 hKR hq⟩

/-- Theorem 2.16 (with explicit `2 ≤ Module.rank ℂ H`): for any nonempty totally bounded subset
`K ⊆ C(Ω, ℂ)` on a compact space `Ω` and `q : ℂ` with `‖q‖ = 1`, there exist a complex Hilbert
space `H` of dimension at least `2` and `F : C(Ω, H →L[ℂ] H)` realizing the sandwich
`(q • ·) '' K ⊆ jointQNumericalRange F q ⊆ (q • ·) '' closedConvexHull ℝ K` (and equality when
`K` is closed and convex). -/
theorem exists_hilbertSpace_two_le_rank_jointQNumericalRange_between.{u}
    {Ω : Type u} [TopologicalSpace Ω] [CompactSpace Ω]
    (K : Set C(Ω, ℂ)) (hKne : K.Nonempty) (hK : TotallyBounded K) {q : ℂ} (hq : ‖q‖ = 1) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (F : C(Ω, H →L[ℂ] H)),
      (2 : Cardinal) ≤ Module.rank ℂ H ∧
      ((q • ·) '' K ⊆ jointQNumericalRange F q ∧
        jointQNumericalRange F q ⊆ (q • ·) '' closedConvexHull ℝ K) ∧
      (IsClosed K → Convex ℝ K → jointQNumericalRange F q = (q • ·) '' K) := by
  by_cases hpair : ∃ f₁ ∈ K, ∃ f₂ ∈ K, f₁ ≠ f₂
  · obtain ⟨f₁, hf₁, f₂, hf₂, hne⟩ := hpair
    obtain ⟨R, hR0, hKR⟩ := isBounded_of_totallyBounded_cm hK
    exact ⟨realizationHilbertSpace Ω K, inferInstance, inferInstance, inferInstance,
      realizationDiracMul hK hR0 hKR,
      two_le_rank_realizationHilbertSpace hf₁ hf₂ hne,
      realizationDiracMul_jointQNumericalRange_between K hK hR0 hKR hq⟩
  · push Not at hpair
    obtain ⟨f₀, hf₀⟩ := hKne
    have hK_eq : K = {f₀} := by
      ext g
      simp only [Set.mem_singleton_iff]
      exact ⟨fun hg ↦ hpair g hg f₀ hf₀, fun h ↦ h ▸ hf₀⟩
    let H := EuclideanSpace ℂ (ULift.{u} (Fin 2))
    let F : C(Ω, H →L[ℂ] H) := f₀ • (1 : C(Ω, H →L[ℂ] H))
    have hrank : (2 : Cardinal) ≤ Module.rank ℂ H := by
      rw [rank_eq_card_basis (EuclideanSpace.basisFun (ULift.{u} (Fin 2)) ℂ).toBasis]
      simp
    have hrange : jointQNumericalRange F q = {q • f₀} :=
      jointQNumericalRange_smul_one (qPairs_nonempty hrank (by rw [hq])) f₀
    have himg : (q • ·) '' K = {q • f₀} := by
      rw [hK_eq, Set.image_singleton]
    have hhull : closedConvexHull ℝ K = {f₀} := by
      rw [hK_eq]
      exact Subset.antisymm
        (closedConvexHull_min Subset.rfl (convex_singleton f₀) isClosed_singleton)
        subset_closedConvexHull
    refine ⟨H, inferInstance, inferInstance, inferInstance, F, hrank, ?_, ?_⟩
    · rw [hrange, himg, hhull, Set.image_singleton]
      exact ⟨Subset.rfl, Subset.rfl⟩
    · intro _ _
      rw [hrange, himg]

/-- Theorem 1.1 (Abtahi--Azadi 2025): specialization of Theorem 2.16 to `q = 1`. -/
theorem exists_hilbertSpace_jointNumericalRange_between.{u}
    {Ω : Type u} [TopologicalSpace Ω] [CompactSpace Ω]
    (K : Set C(Ω, ℂ)) (hK : TotallyBounded K) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (F : C(Ω, H →L[ℂ] H)),
      (K ⊆ jointQNumericalRange F 1 ∧
        jointQNumericalRange F 1 ⊆ closedConvexHull ℝ K) ∧
      (IsClosed K → Convex ℝ K → jointQNumericalRange F 1 = K) := by
  obtain ⟨H, h1, h2, h3, F, hbtw, heq⟩ :=
    exists_hilbertSpace_jointQNumericalRange_between K hK (q := 1) norm_one
  refine ⟨H, h1, h2, h3, F, ?_, ?_⟩
  · simpa using hbtw
  · intro hcl hcv
    simpa using heq hcl hcv

/-- Corollary 2.17: for any bounded set `K ⊆ Fin n → ℂ` and `q : ℂ` with `‖q‖ = 1`, there exist a
complex Hilbert space `H` and an $n$-tuple `T : Fin n → H →L[ℂ] H` such that
`(q • ·) '' K ⊆ tupleQNumericalRange T q ⊆ (q • ·) '' closedConvexHull ℝ K` (and equality when
`K` is closed and convex). -/
theorem exists_hilbertSpace_tupleQNumericalRange_between {n : ℕ} (K : Set (Fin n → ℂ))
    (hK : Bornology.IsBounded K) {q : ℂ} (hq : ‖q‖ = 1) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (T : Fin n → H →L[ℂ] H),
      ((q • ·) '' K ⊆ tupleQNumericalRange T q ∧
        tupleQNumericalRange T q ⊆ (q • ·) '' closedConvexHull ℝ K) ∧
      (IsClosed K → Convex ℝ K → tupleQNumericalRange T q = (q • ·) '' K) := by
  let e : (Fin n → ℂ) ≃ₗᵢ[ℝ] C(Fin n, ℂ) :=
    { toFun := fun v ↦ ⟨v, continuous_of_discreteTopology⟩
      invFun := fun f i ↦ f i
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by ext i; rfl
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl
      norm_map' := fun v ↦ by
        rcases isEmpty_or_nonempty (Fin n) with hne | hne
        · have hv : v = 0 := Subsingleton.elim _ _
          have hc : (⟨v, continuous_of_discreteTopology⟩ : C(Fin n, ℂ)) = 0 :=
            Subsingleton.elim _ _
          simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hc, hv, norm_zero, norm_zero]
        · refine le_antisymm ?_ ?_
          · refine (ContinuousMap.norm_le _ (norm_nonneg v)).mpr fun i ↦ ?_
            exact norm_le_pi_norm v i
          · refine pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.mpr fun i ↦ ?_
            exact ContinuousMap.norm_coe_le_norm ⟨v, continuous_of_discreteTopology⟩ i }
  have he_tb : TotallyBounded (e '' K) :=
    (hK.isCompact_closure.totallyBounded.subset subset_closure).image e.isometry.uniformContinuous
  obtain ⟨H, _, _, _, F, ⟨hsub1, hsub2⟩, _⟩ :=
    exists_hilbertSpace_jointQNumericalRange_between (e '' K) he_tb hq
  let T : Fin n → H →L[ℂ] H := fun i ↦ F i
  have hF : tupleToContinuousMap T = F := by ext i x; rfl
  have hrange : tupleQNumericalRange T q =
      ((↑) : C(Fin n, ℂ) → (Fin n → ℂ)) '' jointQNumericalRange F q := by
    rw [← hF, tupleToContinuousMap_jointQNumericalRange]
  have hcoe_e : ∀ (S : Set (Fin n → ℂ)),
      ((↑) : C(Fin n, ℂ) → (Fin n → ℂ)) '' ((q • ·) '' (e '' S)) = (q • ·) '' S := by
    intro S
    ext v
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨q • e w, ⟨e w, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
  have hhull_eq : ((↑) : C(Fin n, ℂ) → (Fin n → ℂ)) ''
      ((q • ·) '' closedConvexHull ℝ (e '' K)) = (q • ·) '' closedConvexHull ℝ K := by
    have he_eq : e '' K = e.toLinearIsometry '' K := rfl
    rw [he_eq, ← e.toLinearIsometry.image_closedConvexHull_eq K]
    exact hcoe_e (closedConvexHull ℝ K)
  have h1 : (q • ·) '' K ⊆ tupleQNumericalRange T q := by
    rw [← hcoe_e K, hrange]
    exact Set.image_mono hsub1
  have h2 : tupleQNumericalRange T q ⊆ (q • ·) '' closedConvexHull ℝ K := by
    rw [hrange, ← hhull_eq]
    exact Set.image_mono hsub2
  refine ⟨H, inferInstance, inferInstance, inferInstance, T, ⟨h1, h2⟩, fun hcl hcv ↦ ?_⟩
  have hK_hull : closedConvexHull ℝ K = K :=
    Subset.antisymm (closedConvexHull_min Subset.rfl hcv hcl) subset_closedConvexHull
  rw [hK_hull] at h2
  exact Subset.antisymm h2 h1

/-- Corollary 2.18: for any bounded set `K ⊆ ℂ` and `q : ℂ` with `‖q‖ = 1`, there exist a
complex Hilbert space `H` and `T : H →L[ℂ] H` such that
`(q * ·) '' K ⊆ T.qNumericalRange q ⊆ (q * ·) '' closedConvexHull ℝ K` (and equality when `K` is
closed and convex). -/
theorem exists_hilbertSpace_qNumericalRange_between (K : Set ℂ)
    (hK : Bornology.IsBounded K) {q : ℂ} (hq : ‖q‖ = 1) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (T : H →L[ℂ] H),
      ((q * ·) '' K ⊆ T.qNumericalRange q ∧
        T.qNumericalRange q ⊆ (q * ·) '' closedConvexHull ℝ K) ∧
      (IsClosed K → Convex ℝ K → T.qNumericalRange q = (q * ·) '' K) := by
  let e : ℂ ≃ₗᵢ[ℝ] (Fin 1 → ℂ) :=
    { toFun := fun z _ ↦ z
      invFun := fun v ↦ v 0
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun z ↦ by
        refine le_antisymm ?_ ?_
        · exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun _ ↦ le_rfl
        · exact norm_le_pi_norm (fun _ : Fin 1 ↦ z) 0 }
  have hK1 : Bornology.IsBounded (e '' K) := e.isometry.lipschitzWith.isBounded_image hK
  obtain ⟨H, _, _, _, T₁, ⟨hsub1, hsub2⟩, _⟩ :=
    exists_hilbertSpace_tupleQNumericalRange_between (e '' K) hK1 hq
  let T : H →L[ℂ] H := T₁ 0
  have hrange : T.qNumericalRange q = (fun v : Fin 1 → ℂ ↦ v 0) '' tupleQNumericalRange T₁ q :=
    (tupleQNumericalRange_finOne (T := T₁) q).symm
  have hproj_e : ∀ S : Set ℂ, (fun v : Fin 1 → ℂ ↦ v 0) '' ((q • ·) '' (e '' S)) =
      (q * ·) '' S := by
    intro S
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨q • e w, ⟨e w, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
  have hhull : (fun v : Fin 1 → ℂ ↦ v 0) '' ((q • ·) '' closedConvexHull ℝ (e '' K)) =
      (q * ·) '' closedConvexHull ℝ K := by
    have he_eq : e '' K = e.toLinearIsometry '' K := rfl
    rw [he_eq, ← e.toLinearIsometry.image_closedConvexHull_eq K]
    exact hproj_e (closedConvexHull ℝ K)
  have h1 : (q * ·) '' K ⊆ T.qNumericalRange q := by
    rw [← hproj_e K, hrange]
    exact Set.image_mono hsub1
  have h2 : T.qNumericalRange q ⊆ (q * ·) '' closedConvexHull ℝ K := by
    rw [hrange, ← hhull]
    exact Set.image_mono hsub2
  refine ⟨H, inferInstance, inferInstance, inferInstance, T, ⟨h1, h2⟩, fun hcl hcv ↦ ?_⟩
  have hK_hull : closedConvexHull ℝ K = K :=
    Subset.antisymm (closedConvexHull_min Subset.rfl hcv hcl) subset_closedConvexHull
  rw [hK_hull] at h2
  exact Subset.antisymm h2 h1

/-- Theorem 2.19 (Banach): every complex normed (in particular, Banach) space `E` is linearly
isometrically isomorphic to a subspace of `C(Ω, ℂ)` for some compact Hausdorff space `Ω`. -/
theorem exists_banach_linearIsometry_continuousMap.{u} (E : Type u) [NormedAddCommGroup E]
    [NormedSpace ℂ E] :
    ∃ (Ω : Type u) (_ : TopologicalSpace Ω) (_ : CompactSpace Ω) (_ : T2Space Ω),
      Nonempty (E →ₗᵢ[ℂ] C(Ω, ℂ)) :=
  exists_linearIsometry_continuousMap ℂ E

/-- Corollary 2.20: for any totally bounded subset `K` of a complex Banach space `E` and `q : ℂ`
with `‖q‖ = 1`, with the canonical Banach isometric embedding
`Φ := WeakDual.evalClosedBallIsometry ℂ E : E →ₗᵢ[ℂ] C(WeakDual.dualUnitBall ℂ E, ℂ)`,
there exist a complex Hilbert space `H` and `F : C(WeakDual.dualUnitBall ℂ E, H →L[ℂ] H)` such
that `(q • ·) '' (Φ '' K) ⊆ jointQNumericalRange F q ⊆ (q • ·) '' (Φ '' closedConvexHull ℝ K)`
(identifying `K` with `Φ '' K` and `closedConvexHull ℝ K` with `Φ '' closedConvexHull ℝ K`).
Moreover, if `K` is closed and convex, then `jointQNumericalRange F q = (q • ·) '' (Φ '' K)`. -/
theorem exists_hilbertSpace_banach_jointQNumericalRange_between.{u}
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (K : Set E) (hK : TotallyBounded K) {q : ℂ} (hq : ‖q‖ = 1) :
    let Φ := WeakDual.evalClosedBallIsometry ℂ E
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (F : C(WeakDual.dualUnitBall ℂ E, H →L[ℂ] H)),
      ((q • ·) '' (Φ '' K) ⊆ jointQNumericalRange F q ∧
        jointQNumericalRange F q ⊆ (q • ·) '' (Φ '' closedConvexHull ℝ K)) ∧
      (IsClosed K → Convex ℝ K → jointQNumericalRange F q = (q • ·) '' (Φ '' K)) := by
  intro Φ
  have hΦK : TotallyBounded (Φ '' K) := hK.image Φ.isometry.uniformContinuous
  obtain ⟨H, h1, h2, h3, F, ⟨hsub1, hsub2⟩, heq⟩ :=
    exists_hilbertSpace_jointQNumericalRange_between (Φ '' K) hΦK hq
  rw [← Φ.image_closedConvexHull_eq K] at hsub2
  refine ⟨H, h1, h2, h3, F, ⟨hsub1, hsub2⟩, fun hcl hcv ↦ ?_⟩
  have hK_hull : closedConvexHull ℝ K = K :=
    Subset.antisymm (closedConvexHull_min Subset.rfl hcv hcl) subset_closedConvexHull
  rw [hK_hull] at hsub2
  exact Subset.antisymm hsub2 hsub1

section ConcreteWitnesses

/-- Concrete non-degenerate realization witness for Theorem 2.16 on `Ω = [0, 1]` and a closed
convex affine segment `K = {c • id_ℂ | c ∈ [0, 1]} ⊆ C([0, 1], ℂ)` at `q = Complex.I`:
`jointQNumericalRange F Complex.I = (Complex.I • ·) '' K` with `2 ≤ Module.rank ℂ H`. -/
theorem realization_unitInterval_witness :
    let Ω := Set.Icc (0 : ℝ) 1
    let g₀ : C(Ω, ℂ) := ⟨fun t ↦ (t.1 : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩
    let K : Set C(Ω, ℂ) := {f | ∃ c ∈ Set.Icc (0 : ℝ) 1, f = c • g₀}
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (F : C(Ω, H →L[ℂ] H)),
      (2 : Cardinal) ≤ Module.rank ℂ H ∧
        jointQNumericalRange F Complex.I = (Complex.I • ·) '' K := by
  intro Ω g₀ K
  have hKR : ∀ g ∈ K, ‖g‖ ≤ (1 : ℝ) := by
    rintro g ⟨c, hc, rfl⟩
    refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_
    rw [ContinuousMap.smul_apply, norm_smul]
    simp only [g₀, ContinuousMap.coe_mk, Complex.norm_real,
      Real.norm_of_nonneg hc.1, Real.norm_of_nonneg t.2.1]
    calc c * t.1 ≤ 1 * 1 := mul_le_mul hc.2 t.2.2 t.2.1 zero_le_one
      _ = 1 := one_mul 1
  have hK_cp : IsCompact K := by
    let φ : Set.Icc (0 : ℝ) 1 → C(Ω, ℂ) := fun c ↦ c.1 • g₀
    have hcont : Continuous φ := continuous_subtype_val.smul continuous_const
    have himg : K = Set.range φ := by
      ext f
      simp only [K, Set.mem_ofPred_eq, Set.mem_range, Subtype.exists, φ]
      exact exists_congr fun _ ↦ (and_congr_right' eq_comm).trans exists_prop.symm
    rw [himg]
    exact isCompact_range hcont
  have hK_tb : TotallyBounded K := hK_cp.totallyBounded
  have hK_cl : IsClosed K := hK_cp.isClosed
  have hK_cv : Convex ℝ K := by
    rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ a b ha hb hab
    refine ⟨a * c₁ + b * c₂, convex_Icc (0 : ℝ) 1 hc₁ hc₂ ha hb hab, ?_⟩
    rw [smul_smul, smul_smul, ← add_smul]
  have hqI : ‖Complex.I‖ = 1 := Complex.norm_I
  have hg₀0 : (0 : C(Ω, ℂ)) ∈ K := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hg₀1 : g₀ ∈ K := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hg₀ne : (0 : C(Ω, ℂ)) ≠ g₀ := by
    intro heq
    have h1 := DFunLike.congr_fun heq ⟨1, zero_le_one, le_rfl⟩
    simp [g₀] at h1
  exact ⟨realizationHilbertSpace Ω K, inferInstance, inferInstance, inferInstance,
    realizationDiracMul hK_tb zero_le_one hKR,
    two_le_rank_realizationHilbertSpace hg₀0 hg₀1 hg₀ne,
    (realizationDiracMul_jointQNumericalRange_between K hK_tb zero_le_one hKR hqI).2
      hK_cl hK_cv⟩

/-- Concrete non-degenerate realization witness for Corollary 2.18: the closed unit disk
`Metric.closedBall (0 : ℂ) 1` is realized as `T.qNumericalRange Complex.I` for a bounded
operator `T` on a complex Hilbert space `H`. -/
theorem realization_complexDisk_witness :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (T : H →L[ℂ] H),
      T.qNumericalRange Complex.I = (Complex.I * ·) '' Metric.closedBall (0 : ℂ) 1 := by
  obtain ⟨H, _, _, _, T, _, heq⟩ := exists_hilbertSpace_qNumericalRange_between
    (Metric.closedBall (0 : ℂ) 1) Metric.isBounded_closedBall Complex.norm_I
  exact ⟨H, inferInstance, inferInstance, inferInstance, T,
    heq isClosed_closedBall (convex_closedBall 0 1)⟩

end ConcreteWitnesses

end MainRealization

end Papers.arxiv_2610_32504
