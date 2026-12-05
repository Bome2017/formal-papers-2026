module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Alcala, Rayna Andreeva, Vladimir A.
   Kobzar, Dustin G. Mixon, Sanghoon Na, Shashank Sule, Yangxinyu Xie, "Neural collapse in the
   orthoplex regime", arXiv:2603.20587 (v1), https://arxiv.org/abs/2603.20587. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20587.Defs
public import Papers.arxiv_2603_20587.OrthoplexStructure
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Regular Simplex Batches and Reduced Cross-Entropy Decomposition

This module proves properties of origin-centered regular simplices, establishes Lemma 13
(`\label{lem.simplex batches}`) of `arXiv:2603.20587v1` showing that the reduced batch objective
$\mathcal{L}_{\tau,c}(X)$ is minimized precisely by origin-centered regular simplices, and derives
the orthogonal batch decomposition of $\mathcal{L}_{\mathrm{CE}}^{(\tau)}(W, W)$.

## Main declarations

- `sum_eq_zero_of_originRegularSimplex`, `card_ne_finrank_of_originRegularSimplex`, and
  `span_eq_of_originRegularSimplex`: centroid, linear dependence, and span properties of
  origin-centered regular simplices.
- `batchLoss_ge_regularSimplex`, `batchLoss_eq_regularSimplex_iff`,
  `batchLoss_minimizer_regularSimplex`, and `exists_batchLoss_minimizer`: Lemma 13
  (`\label{lem.simplex batches}`), showing that the reduced batch objective
  $\mathcal{L}_{\tau,c}(X)$ on $S^{d-1}$ is minimized precisely by origin-centered regular
  simplices.
- `finsetBatchLoss`, `finsetBatchLoss_ge_regularSimplex`, `finsetBatchLoss_eq_regularSimplex_iff`,
  `finsetBatchLoss_eq_scalarBatchObj`, and `selfCrossEntropyLoss_eq_sum_finsetBatchLoss`:
  batch-wise decomposition of $\mathcal{L}_{\mathrm{CE}}^{(\tau)}(W, W)$ over mutually
  orthogonal index blocks.

## Source correspondence

- `nc_submitted_version.tex`, Section 4 (`\label{lem.simplex batches}` and the orthogonal batch
  decomposition of $\mathcal{L}_{\mathrm{CE}}^{(\tau)}(W, W)$).
-/

namespace Papers.arxiv_2603_20587

open scoped InnerProductSpace
open Finset Set

public section

/-! ### 1. Origin-Centered Regular Simplex Properties -/

/-- The vertices of any origin-centered regular simplex sum to zero. -/
theorem sum_eq_zero_of_originRegularSimplex {d n : ℕ} {S : Finset (Fin n)}
    {W : Fin n → EuclideanSpace ℝ (Fin d)} (hS : IsOriginRegularSimplex S W) :
    ∑ i ∈ S, W i = 0 := by
  obtain ⟨hcard, hnorm, hinner⟩ := hS
  have hm1_pos : (0 : ℝ) < ((S.card - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_ne : ((S.card - 1 : ℕ) : ℝ) ≠ 0 := hm1_pos.ne'
  have hsq : ‖∑ i ∈ S, W i‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [inner_sum, ← Finset.add_sum_erase S _ hi, real_inner_self_eq_norm_sq, hnorm i hi, one_pow]
    have hrest : ∑ j ∈ S.erase i, ⟪W i, W j⟫_ℝ =
        ((S.card - 1 : ℕ) : ℝ) * (-((S.card - 1 : ℕ) : ℝ)⁻¹) := by
      have hcongr : ∑ j ∈ S.erase i, ⟪W i, W j⟫_ℝ =
          ∑ _j ∈ S.erase i, -((S.card - 1 : ℕ) : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        exact hinner i hi j (Finset.mem_of_mem_erase hj) hji.symm
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul]
    rw [hrest]
    field_simp
    ring
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- The vertex set of an origin-centered regular simplex is linearly dependent, so its
cardinality cannot equal the dimension of its span. -/
theorem card_ne_finrank_of_originRegularSimplex {d n : ℕ} {S : Finset (Fin n)}
    {W : Fin n → EuclideanSpace ℝ (Fin d)} (hS : IsOriginRegularSimplex S W) :
    S.card ≠ Module.finrank ℝ (Submodule.span ℝ (W '' (S : Set (Fin n)))) := by
  classical
  have hcard := hS.1
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := hne
  have hsum : ∑ i ∈ S, W i = 0 := sum_eq_zero_of_originRegularSimplex hS
  have hwi₀ : W i₀ = ∑ i ∈ S.erase i₀, (-1 : ℝ) • W i := by
    rw [← Finset.add_sum_erase S W hi₀] at hsum
    have hneg : W i₀ = -(∑ i ∈ S.erase i₀, W i) := eq_neg_of_add_eq_zero_left hsum
    simpa [Finset.sum_neg_distrib] using hneg
  have hspan_le : Submodule.span ℝ (W '' (S : Set (Fin n))) ≤
      Submodule.span ℝ (W '' ((S.erase i₀ : Finset (Fin n)) : Set (Fin n))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    by_cases hii₀ : i = i₀
    · subst hii₀
      rw [hwi₀]
      exact Submodule.sum_mem _ fun j hj ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩)
    · exact Submodule.subset_span ⟨i, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hii₀, hi⟩), rfl⟩
  have hfin_le : Module.finrank ℝ (Submodule.span ℝ (W '' (S : Set (Fin n)))) ≤
      (S.erase i₀).card := by
    calc Module.finrank ℝ (Submodule.span ℝ (W '' (S : Set (Fin n))))
        ≤ Module.finrank ℝ
            (Submodule.span ℝ (W '' ((S.erase i₀ : Finset (Fin n)) : Set (Fin n)))) :=
          Submodule.finrank_mono hspan_le
      _ ≤ (W '' ((S.erase i₀ : Finset (Fin n)) : Set (Fin n))).toFinset.card :=
          finrank_span_le_card _
      _ ≤ (S.erase i₀).card := by
          have himg_eq :
              (W '' ((S.erase i₀ : Finset (Fin n)) : Set (Fin n))).toFinset =
                (S.erase i₀).image W := by
            ext x
            simp
            tauto
          rw [himg_eq]
          exact Finset.card_image_le
  rw [Finset.card_erase_of_mem hi₀] at hfin_le
  omega

/-- Any `k` unit vectors in a `(k - 1)`-dimensional subspace `U` with pairwise inner products
`-1 / (k - 1)` span `U`. -/
theorem span_eq_of_originRegularSimplex {d k : ℕ} (hk : 2 ≤ k)
    {U : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hU : Module.finrank ℝ U = k - 1)
    {y : Fin k → EuclideanSpace ℝ (Fin d)} (hy_mem : ∀ i : Fin k, y i ∈ U)
    (hy_norm : ∀ i : Fin k, ‖y i‖ = 1)
    (hy_inner : ∀ i j : Fin k, i ≠ j → ⟪y i, y j⟫_ℝ = -((k - 1 : ℕ) : ℝ)⁻¹) :
    Submodule.span ℝ (Set.range y) = U := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let t : Finset (Fin k) := Finset.univ.erase i₀
  have ht_card : t.card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := hm1_pos.ne'
  have hlin : LinearIndependent ℝ (fun i : t ↦ y i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hnorm_sq : ‖∑ i : t, c i • y i.1‖ ^ 2 = 0 := by
      rw [hc, norm_zero]
      norm_num
    have hquad : ‖∑ i : t, c i • y i.1‖ ^ 2 =
        (1 + ((k - 1 : ℕ) : ℝ)⁻¹) * ∑ i : t, c i ^ 2 -
          ((k - 1 : ℕ) : ℝ)⁻¹ * (∑ i : t, c i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      have hrow : ∀ i : t, ⟪c i • y i.1, ∑ j : t, c j • y j.1⟫_ℝ =
          (1 + ((k - 1 : ℕ) : ℝ)⁻¹) * c i ^ 2 -
            ((k - 1 : ℕ) : ℝ)⁻¹ * (c i * ∑ j : t, c j) := by
        intro i
        rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, hy_norm i.1, one_pow, mul_one]
        have hoff : ∑ j ∈ Finset.univ.erase i, ⟪c i • y i.1, c j • y j.1⟫_ℝ =
            ∑ j ∈ Finset.univ.erase i, c i * c j * (-((k - 1 : ℕ) : ℝ)⁻¹) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hji : j.1 ≠ i.1 := fun h ↦ Finset.ne_of_mem_erase hj (Subtype.ext h)
          rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hy_inner i.1 j.1 hji.symm]
          ring
        rw [hoff, ← Finset.sum_mul]
        have hsum_j : ∑ j ∈ Finset.univ.erase i, c i * c j =
            c i * (∑ j : t, c j) - c i * c i := by
          rw [← Finset.mul_sum, ← Finset.add_sum_erase Finset.univ c (Finset.mem_univ i)]
          ring
        rw [hsum_j]
        ring
      simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [← Finset.sum_mul]
      ring
    have hcs : (∑ i : t, c i) ^ 2 ≤ ((k - 1 : ℕ) : ℝ) * ∑ i : t, c i ^ 2 := by
      have hnonneg : 0 ≤ ∑ i : t, ∑ j : t, (c i - c j) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      have hid : ∑ i : t, ∑ j : t, (c i - c j) ^ 2 =
          2 * (((k - 1 : ℕ) : ℝ) * ∑ i : t, c i ^ 2 - (∑ i : t, c i) ^ 2) := by
        have hexp : ∀ i : t, ∑ j : t, (c i - c j) ^ 2 =
            ((k - 1 : ℕ) : ℝ) * c i ^ 2 - 2 * c i * (∑ j : t, c j) + ∑ j : t, c j ^ 2 := by
          intro i
          have hterm : ∀ j : t, (c i - c j) ^ 2 = c i ^ 2 - 2 * c i * c j + c j ^ 2 :=
            fun j ↦ by ring
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_coe, ht_card, nsmul_eq_mul, ← Finset.mul_sum]
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_coe, ht_card, nsmul_eq_mul]
        have hmid : (∑ i : t, 2 * c i * ∑ j : t, c j) = 2 * (∑ i : t, c i) ^ 2 := by
          rw [← Finset.sum_mul]
          have h2 : (∑ i : t, 2 * c i) = 2 * ∑ i : t, c i :=
            (Finset.mul_sum Finset.univ c 2).symm
          rw [h2]
          ring
        rw [hmid]
        ring
      linarith
    have hsum_sq_le : ((k - 1 : ℕ) : ℝ)⁻¹ * ∑ i : t, c i ^ 2 ≤ 0 := by
      have hmul : ((k - 1 : ℕ) : ℝ)⁻¹ * (∑ i : t, c i) ^ 2 ≤ ∑ i : t, c i ^ 2 := by
        calc ((k - 1 : ℕ) : ℝ)⁻¹ * (∑ i : t, c i) ^ 2
            ≤ ((k - 1 : ℕ) : ℝ)⁻¹ * (((k - 1 : ℕ) : ℝ) * ∑ i : t, c i ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hm1_pos.le)
          _ = ∑ i : t, c i ^ 2 := by field_simp
      linarith
    have hsum_sq_eq : ∑ i : t, c i ^ 2 = 0 := by
      have hnonneg : 0 ≤ ∑ i : t, c i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)
      nlinarith [inv_pos.mpr hm1_pos]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (c i)] at hsum_sq_eq
    intro i
    exact sq_eq_zero_iff.mp (hsum_sq_eq i (Finset.mem_univ i))
  have hle_U : Submodule.span ℝ (Set.range y) ≤ U := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hy_mem i
  have hfin_ge : k - 1 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range y)) := by
    have hsub : Submodule.span ℝ (Set.range (fun i : t ↦ y i.1)) ≤
        Submodule.span ℝ (Set.range y) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨i.1, rfl⟩
    calc k - 1 = Fintype.card t := by rw [Fintype.card_coe, ht_card]
      _ = Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : t ↦ y i.1))) :=
          (finrank_span_eq_card hlin).symm
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range y)) := Submodule.finrank_mono hsub
  have hfin_le := Submodule.finrank_mono hle_U
  exact Submodule.eq_of_le_of_finrank_eq hle_U (by omega)

/-! ### 2. Lemma 13: Reduced Batch Objective Minimizers -/

private noncomputable def outerLogExp (c a b t : ℝ) : ℝ :=
  Real.log (c + a * Real.exp (b * t))

private lemma strictConvexOn_outerLogExp {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    StrictConvexOn ℝ Set.univ (outerLogExp c a b) := by
  let g : ℝ → ℝ := fun t ↦ c + a * Real.exp (b * t)
  let g' : ℝ → ℝ := fun t ↦ a * b * Real.exp (b * t)
  let g'' : ℝ → ℝ := fun t ↦ a * b ^ 2 * Real.exp (b * t)
  have hg_pos : ∀ t : ℝ, 0 < g t := fun t ↦ by
    dsimp only [g]
    positivity
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ b * s) b t := by
      simpa using (hasDerivAt_id' t).const_mul b
    have h2 : HasDerivAt (fun s : ℝ ↦ c + a * Real.exp (b * s)) (a * (Real.exp (b * t) * b)) t :=
      (h1.exp.const_mul a).const_add c
    convert h2 using 1
    dsimp only [g']
    ring
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (g'' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ b * s) b t := by
      simpa using (hasDerivAt_id' t).const_mul b
    have h2 : HasDerivAt (fun s : ℝ ↦ a * b * Real.exp (b * s))
        ((a * b) * (Real.exp (b * t) * b)) t :=
      h1.exp.const_mul (a * b)
    convert h2 using 1
    dsimp only [g'']
    ring
  have hf_deriv : ∀ t : ℝ, HasDerivAt (outerLogExp c a b) (g' t / g t) t := by
    intro t
    exact (hg_deriv t).log (hg_pos t).ne'
  have hf'_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ g' s / g s) ((g'' t * g t - g' t * g' t) / g t ^ 2) t := by
    intro t
    exact (hg'_deriv t).div (hg_deriv t) (hg_pos t).ne'
  have hcont : ContinuousOn (outerLogExp c a b) Set.univ :=
    fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt
  refine strictConvexOn_of_deriv2_pos convex_univ hcont fun t _ ↦ ?_
  have hev : deriv (outerLogExp c a b) =ᶠ[nhds t] fun s : ℝ ↦ g' s / g s :=
    Filter.Eventually.of_forall fun s ↦ (hf_deriv s).deriv
  have hd2 : HasDerivAt (deriv (outerLogExp c a b))
      ((g'' t * g t - g' t * g' t) / g t ^ 2) t :=
    (hf'_deriv t).congr_of_eventuallyEq hev
  have hd2_eq : (deriv^[2] (outerLogExp c a b)) t =
      (g'' t * g t - g' t * g' t) / g t ^ 2 := by
    simpa [Function.iterate_succ_apply'] using hd2.deriv
  rw [hd2_eq]
  have hnum_id : g'' t * g t - g' t * g' t = c * a * b ^ 2 * Real.exp (b * t) := by
    dsimp only [g, g', g'']
    ring
  rw [hnum_id]
  have hnum_pos : 0 < c * a * b ^ 2 * Real.exp (b * t) := by positivity
  exact div_pos hnum_pos (sq_pos_of_pos (hg_pos t))

private lemma outerLogExp_step1_le {d n : ℕ} (hn : 2 ≤ n) {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : IsSphericalConfig X) (k : Fin n) :
    let m : ℝ := (n : ℝ) - 1
    let b : ℝ := (1 / τ) / m
    let a : ℝ := m * Real.exp (-b)
    outerLogExp c a b ⟪∑ i : Fin n, X i, X k⟫_ℝ ≤
      Real.log (c + ∑ j ∈ Finset.univ.erase k, Real.exp (⟪X j, X k⟫_ℝ / τ)) := by
  intro m b a
  have hm_cast : ((n - 1 : ℕ) : ℝ) = m := by
    dsimp only [m]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hm_pos : 0 < m := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    dsimp only [m]
    linarith
  have hβ_pos : 0 < 1 / τ := one_div_pos.mpr hτ
  have hb_pos : 0 < b := div_pos hβ_pos hm_pos
  have ha_pos : 0 < a := mul_pos hm_pos (Real.exp_pos _)
  set s : EuclideanSpace ℝ (Fin d) := ∑ i : Fin n, X i
  let t : Finset (Fin n) := Finset.univ.erase k
  have ht_card : ((t.card : ℕ) : ℝ) = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin, hm_cast]
  let w : Fin n → ℝ := fun _ ↦ m⁻¹
  have hw_nonneg : ∀ j ∈ t, 0 ≤ w j := fun _ _ ↦ inv_nonneg.mpr hm_pos.le
  have hw_sum : ∑ j ∈ t, w j = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, ht_card, mul_inv_cancel₀ hm_pos.ne']
  have havg : ∑ j ∈ t, w j • (⟪X j, X k⟫_ℝ / τ) = b * (⟪s, X k⟫_ℝ - 1) := by
    have hinner_sum : ∑ j ∈ t, ⟪X j, X k⟫_ℝ = ⟪s, X k⟫_ℝ - 1 := by
      have htot : ∑ j : Fin n, ⟪X j, X k⟫_ℝ = ⟪s, X k⟫_ℝ := (sum_inner Finset.univ X (X k)).symm
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
        hX.inner_self_eq_one k] at htot
      linarith
    simp only [w, smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div, hinner_sum, b]
    field_simp
  have hjensen := strictConvexOn_exp.convexOn.map_sum_le (p := fun j ↦ ⟪X j, X k⟫_ℝ / τ)
    hw_nonneg hw_sum (fun _ _ ↦ Set.mem_univ _)
  rw [havg] at hjensen
  have hexp_mul : m * Real.exp (b * (⟪s, X k⟫_ℝ - 1)) ≤
      ∑ j ∈ t, Real.exp (⟪X j, X k⟫_ℝ / τ) := by
    have hmul := mul_le_mul_of_nonneg_left hjensen hm_pos.le
    simp only [w, smul_eq_mul, Finset.mul_sum] at hmul
    have hcancel : ∀ j ∈ t, m * (m⁻¹ * Real.exp (⟪X j, X k⟫_ℝ / τ)) =
        Real.exp (⟪X j, X k⟫_ℝ / τ) := by
      intro j _
      field_simp [hm_pos.ne']
    rwa [Finset.sum_congr rfl hcancel] at hmul
  have ha_id : c + a * Real.exp (b * ⟪s, X k⟫_ℝ) =
      c + m * Real.exp (b * (⟪s, X k⟫_ℝ - 1)) := by
    dsimp only [a]
    rw [mul_assoc, ← Real.exp_add]
    congr 3
    ring
  dsimp only [outerLogExp]
  rw [ha_id]
  exact Real.log_le_log (by positivity) (by linarith)

/-- **Lemma 13 (`\label{lem.simplex batches}`, lower bound)**: for `2 ≤ n` and `τ, c > 0`, every
`n`-point spherical configuration $X$ in $S^{d-1}$ satisfies
$\mathcal{L}_{\tau,c}(X) \ge n \log(c + (n - 1) e^{-1 / (\tau (n - 1))})$. -/
theorem batchLoss_ge_regularSimplex {d n : ℕ} (hn : 2 ≤ n) {τ c : ℝ}
    (hτ : 0 < τ) (hc : 0 < c)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : IsSphericalConfig X) :
    (n : ℝ) * Real.log (c + ((n : ℝ) - 1) * Real.exp (-1 / (τ * ((n : ℝ) - 1)))) ≤
      batchLoss τ c X := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  set b : ℝ := (1 / τ) / ((n : ℝ) - 1)
  have hb_pos : 0 < b := div_pos (one_div_pos.mpr hτ) hm_pos
  set a : ℝ := ((n : ℝ) - 1) * Real.exp (-b)
  have ha_pos : 0 < a := mul_pos hm_pos (Real.exp_pos _)
  set s : EuclideanSpace ℝ (Fin d) := ∑ i : Fin n, X i
  have hconv_outer := (strictConvexOn_outerLogExp hc ha_pos hb_pos).convexOn
  have hw_univ_sum : ∑ _k : Fin n, (n : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
  have havg_s : ∑ k : Fin n, (n : ℝ)⁻¹ • ⟪s, X k⟫_ℝ = ‖s‖ ^ 2 / (n : ℝ) := by
    simp only [smul_eq_mul, ← Finset.mul_sum, ← inner_sum]
    change (n : ℝ)⁻¹ * ⟪s, s⟫_ℝ = ‖s‖ ^ 2 / (n : ℝ)
    rw [real_inner_self_eq_norm_sq]
    ring
  have hstep2 : outerLogExp c a b (‖s‖ ^ 2 / (n : ℝ)) ≤
      ∑ k : Fin n, (n : ℝ)⁻¹ * outerLogExp c a b ⟪s, X k⟫_ℝ := by
    have h := hconv_outer.map_sum_le (p := fun k ↦ ⟪s, X k⟫_ℝ)
      (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) hw_univ_sum (fun _ _ ↦ Set.mem_univ _)
    rw [havg_s] at h
    simpa [smul_eq_mul] using h
  have hstep3 : outerLogExp c a b 0 ≤ outerLogExp c a b (‖s‖ ^ 2 / (n : ℝ)) := by
    dsimp only [outerLogExp]
    refine Real.log_le_log (by positivity) ?_
    have hexp_ge : 1 ≤ Real.exp (b * (‖s‖ ^ 2 / (n : ℝ))) := Real.one_le_exp (by positivity)
    simp only [mul_zero, Real.exp_zero, mul_one]
    nlinarith
  have harg_eq : c + ((n : ℝ) - 1) * Real.exp (-1 / (τ * ((n : ℝ) - 1))) = c + a := by
    dsimp only [a, b]
    congr 2
    field_simp
  rw [harg_eq, batchLoss_def]
  have houter0 : outerLogExp c a b 0 = Real.log (c + a) := by
    simp [outerLogExp]
  have hmul_n : (n : ℝ) * outerLogExp c a b 0 ≤ ∑ k : Fin n, outerLogExp c a b ⟪s, X k⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left (hstep3.trans hstep2) hn_pos.le
    rw [Finset.mul_sum] at hmul
    have hcancel : ∀ k : Fin n, (n : ℝ) * ((n : ℝ)⁻¹ * outerLogExp c a b ⟪s, X k⟫_ℝ) =
        outerLogExp c a b ⟪s, X k⟫_ℝ := by
      intro k
      field_simp [hn_pos.ne']
    rwa [Finset.sum_congr rfl fun k _ ↦ hcancel k] at hmul
  rw [← houter0]
  exact hmul_n.trans (Finset.sum_le_sum fun k _ ↦ outerLogExp_step1_le hn hτ hc hX k)

/-- **Lemma 13 (`\label{lem.simplex batches}`, equality characterization)**: for `2 ≤ n` and
`τ, c > 0`, an `n`-point spherical configuration $X$ in $S^{d-1}$ achieves equality in the regular
simplex lower bound if and only if $\sum_{i=1}^n x_i = 0$ and $\langle x_i, x_j \rangle =
-1 / (n - 1)$ for all $i \neq j$. -/
theorem batchLoss_eq_regularSimplex_iff {d n : ℕ} (hn : 2 ≤ n) {τ c : ℝ}
    (hτ : 0 < τ) (hc : 0 < c)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : IsSphericalConfig X) :
    batchLoss τ c X =
        (n : ℝ) * Real.log (c + ((n : ℝ) - 1) * Real.exp (-1 / (τ * ((n : ℝ) - 1)))) ↔
      (∑ i : Fin n, X i = 0) ∧
        ∀ i j : Fin n, i ≠ j → ⟪X i, X j⟫_ℝ = -((n - 1 : ℕ) : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hm_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  set b : ℝ := (1 / τ) / ((n : ℝ) - 1)
  have hb_pos : 0 < b := div_pos (one_div_pos.mpr hτ) hm_pos
  set a : ℝ := ((n : ℝ) - 1) * Real.exp (-b)
  have ha_pos : 0 < a := mul_pos hm_pos (Real.exp_pos _)
  have harg_eq : c + ((n : ℝ) - 1) * Real.exp (-1 / (τ * ((n : ℝ) - 1))) = c + a := by
    dsimp only [a, b]
    congr 2
    field_simp
  rw [harg_eq]
  refine ⟨fun heq ↦ ?_, fun ⟨_, hinner⟩ ↦ ?_⟩
  · set s : EuclideanSpace ℝ (Fin d) := ∑ i : Fin n, X i
    have hstep1 : ∀ k : Fin n,
        outerLogExp c a b ⟪s, X k⟫_ℝ ≤
          Real.log (c + ∑ j ∈ Finset.univ.erase k, Real.exp (⟪X j, X k⟫_ℝ / τ)) :=
      fun k ↦ outerLogExp_step1_le hn hτ hc hX k
    have hconv_outer := (strictConvexOn_outerLogExp hc ha_pos hb_pos).convexOn
    have hw_univ_sum : ∑ _k : Fin n, (n : ℝ)⁻¹ = 1 := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
    have havg_s : ∑ k : Fin n, (n : ℝ)⁻¹ • ⟪s, X k⟫_ℝ = ‖s‖ ^ 2 / (n : ℝ) := by
      simp only [smul_eq_mul, ← Finset.mul_sum, ← inner_sum]
      change (n : ℝ)⁻¹ * ⟪s, s⟫_ℝ = ‖s‖ ^ 2 / (n : ℝ)
      rw [real_inner_self_eq_norm_sq]
      ring
    have hstep2 : outerLogExp c a b (‖s‖ ^ 2 / (n : ℝ)) ≤
        ∑ k : Fin n, (n : ℝ)⁻¹ * outerLogExp c a b ⟪s, X k⟫_ℝ := by
      have h := hconv_outer.map_sum_le (p := fun k ↦ ⟪s, X k⟫_ℝ)
        (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) hw_univ_sum (fun _ _ ↦ Set.mem_univ _)
      rw [havg_s] at h
      simpa [smul_eq_mul] using h
    have hstep3 : outerLogExp c a b 0 ≤ outerLogExp c a b (‖s‖ ^ 2 / (n : ℝ)) := by
      dsimp only [outerLogExp]
      refine Real.log_le_log (by positivity) ?_
      have hexp_ge : 1 ≤ Real.exp (b * (‖s‖ ^ 2 / (n : ℝ))) := Real.one_le_exp (by positivity)
      simp only [mul_zero, Real.exp_zero, mul_one]
      nlinarith
    have hmul_n : (n : ℝ) * outerLogExp c a b (‖s‖ ^ 2 / (n : ℝ)) ≤
        ∑ k : Fin n, outerLogExp c a b ⟪s, X k⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left hstep2 hn_pos.le
      rw [Finset.mul_sum] at hmul
      have hcancel : ∀ k : Fin n, (n : ℝ) * ((n : ℝ)⁻¹ * outerLogExp c a b ⟪s, X k⟫_ℝ) =
          outerLogExp c a b ⟪s, X k⟫_ℝ := by
        intro k
        field_simp [hn_pos.ne']
      rwa [Finset.sum_congr rfl fun k _ ↦ hcancel k] at hmul
    have hsum_le : ∑ k : Fin n, outerLogExp c a b ⟪s, X k⟫_ℝ ≤ batchLoss τ c X := by
      rw [batchLoss_def]
      exact Finset.sum_le_sum fun k _ ↦ hstep1 k
    have houter0 : outerLogExp c a b 0 = Real.log (c + a) := by simp [outerLogExp]
    rw [← houter0] at heq
    have heq_step3 : outerLogExp c a b 0 = outerLogExp c a b (‖s‖ ^ 2 / (n : ℝ)) := by
      have hle : (n : ℝ) * outerLogExp c a b (‖s‖ ^ 2 / (n : ℝ)) ≤
          (n : ℝ) * outerLogExp c a b 0 := by
        linarith
      exact le_antisymm hstep3 (le_of_mul_le_mul_left hle hn_pos)
    have hs_zero : s = 0 := by
      have hlog_inj := Real.log_injOn_pos (by positivity : (0 : ℝ) < c + a * Real.exp (b * 0))
        (by positivity : (0 : ℝ) < c + a * Real.exp (b * (‖s‖ ^ 2 / (n : ℝ)))) heq_step3
      have hexp_eq : Real.exp (b * (‖s‖ ^ 2 / (n : ℝ))) = 1 := by
        simp only [mul_zero, Real.exp_zero, mul_one] at hlog_inj
        nlinarith [ha_pos]
      have harg0 : b * (‖s‖ ^ 2 / (n : ℝ)) = 0 := Real.exp_injective (by simpa using hexp_eq)
      have hsq0 : ‖s‖ ^ 2 = 0 := by
        have h1 : ‖s‖ ^ 2 / (n : ℝ) = 0 := (mul_eq_zero.mp harg0).resolve_left hb_pos.ne'
        exact (div_eq_zero_iff.mp h1).resolve_right hn_pos.ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    refine ⟨hs_zero, fun i j hij ↦ ?_⟩
    have hsum_eq : ∑ k : Fin n, outerLogExp c a b ⟪s, X k⟫_ℝ =
        ∑ k : Fin n, Real.log (c + ∑ j' ∈ Finset.univ.erase k, Real.exp (⟪X j', X k⟫_ℝ / τ)) := by
      rw [← batchLoss_def, heq]
      have hconst_sum : ∑ k : Fin n, outerLogExp c a b ⟪s, X k⟫_ℝ =
          (n : ℝ) * outerLogExp c a b 0 := by
        simp [hs_zero, Finset.sum_const, nsmul_eq_mul]
      linarith
    have hpoint_eq := (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hstep1 k).mp hsum_eq
    have hk_eq := hpoint_eq j (Finset.mem_univ j)
    let t : Finset (Fin n) := Finset.univ.erase j
    have ht_card : ((t.card : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, hm_cast]
    let w : Fin n → ℝ := fun _ ↦ ((n : ℝ) - 1)⁻¹
    have hw_sum : ∑ i' ∈ t, w i' = 1 := by
      simp [w, Finset.sum_const, nsmul_eq_mul, ht_card, mul_inv_cancel₀ hm_pos.ne']
    have havg_j : ∑ i' ∈ t, w i' • (⟪X i', X j⟫_ℝ / τ) = -b := by
      have hinner_sum : ∑ i' ∈ t, ⟪X i', X j⟫_ℝ = -1 := by
        have htot : ∑ i' : Fin n, ⟪X i', X j⟫_ℝ = ⟪s, X j⟫_ℝ := (sum_inner Finset.univ X (X j)).symm
        rw [hs_zero, inner_zero_left, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
          hX.inner_self_eq_one j] at htot
        linarith
      simp only [w, smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div, hinner_sum, b]
      field_simp
    have hpos_lhs : 0 < c + a * Real.exp (b * ⟪s, X j⟫_ℝ) := by positivity
    have hpos_rhs : 0 < c + ∑ i' ∈ t, Real.exp (⟪X i', X j⟫_ℝ / τ) :=
      lt_of_lt_of_le hc (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))
    have hlog_arg_j : c + a * Real.exp (b * ⟪s, X j⟫_ℝ) =
        c + ∑ i' ∈ t, Real.exp (⟪X i', X j⟫_ℝ / τ) :=
      Real.log_injOn_pos hpos_lhs hpos_rhs hk_eq
    have hjensen_eq : Real.exp (∑ i' ∈ t, w i' • (⟪X i', X j⟫_ℝ / τ)) =
        ∑ i' ∈ t, w i' • Real.exp (⟪X i', X j⟫_ℝ / τ) := by
      rw [havg_j]
      have ha_j : a * Real.exp (b * ⟪s, X j⟫_ℝ) = ((n : ℝ) - 1) * Real.exp (-b) := by
        simp [hs_zero, a]
      have hsum_j : ∑ i' ∈ t, Real.exp (⟪X i', X j⟫_ℝ / τ) = ((n : ℝ) - 1) * Real.exp (-b) := by
        linarith
      simp only [w, smul_eq_mul, ← Finset.mul_sum, hsum_j]
      field_simp [hm_pos.ne']
    have hall_const := (strictConvexOn_exp.map_sum_eq_iff_of_pos
      (p := fun i' ↦ ⟪X i', X j⟫_ℝ / τ)
      (fun _ _ ↦ inv_pos.mpr hm_pos) hw_sum (fun _ _ ↦ Set.mem_univ _)).mp hjensen_eq
    have hi_mem : i ∈ t := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have hinner_const : ∀ i' ∈ t, ⟪X i', X j⟫_ℝ = ⟪X i, X j⟫_ℝ := by
      intro i' hi'
      have hdiv := hall_const hi' hi_mem
      exact (div_left_inj₀ hτ.ne').mp hdiv
    have htot0 : 1 + ∑ i' ∈ t, ⟪X i', X j⟫_ℝ = 0 := by
      have htot : ∑ i' : Fin n, ⟪X i', X j⟫_ℝ = ⟪s, X j⟫_ℝ := (sum_inner Finset.univ X (X j)).symm
      rw [hs_zero, inner_zero_left, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        hX.inner_self_eq_one j] at htot
      exact htot
    have hsum_t : ∑ i' ∈ t, ⟪X i', X j⟫_ℝ = ((n - 1 : ℕ) : ℝ) * ⟪X i, X j⟫_ℝ := by
      rw [Finset.sum_congr rfl hinner_const, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsum_t, hm_cast] at htot0
    rw [hm_cast]
    have hsolve : ⟪X i, X j⟫_ℝ = -((n : ℝ) - 1)⁻¹ := by
      have : ((n : ℝ) - 1) * ⟪X i, X j⟫_ℝ = -1 := by linarith
      calc ⟪X i, X j⟫_ℝ = (((n : ℝ) - 1)⁻¹) * (((n : ℝ) - 1) * ⟪X i, X j⟫_ℝ) := by
            field_simp [hm_pos.ne']
        _ = -((n : ℝ) - 1)⁻¹ := by rw [this]; ring
    exact hsolve
  · rw [batchLoss_def]
    have hterm : ∀ k : Fin n,
        Real.log (c + ∑ j ∈ Finset.univ.erase k, Real.exp (⟪X j, X k⟫_ℝ / τ)) =
          Real.log (c + a) := by
      intro k
      congr 1
      have hcongr : ∑ j ∈ Finset.univ.erase k, Real.exp (⟪X j, X k⟫_ℝ / τ) =
          ∑ _j ∈ Finset.univ.erase k, Real.exp (-b) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≠ k := Finset.ne_of_mem_erase hj
        rw [hinner j k hjk, hm_cast]
        congr 1
        dsimp only [b]
        field_simp
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm_cast]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]

/-- **Lemma 13 (`\label{lem.simplex batches}`, minimizer characterization)**: for `2 ≤ n ≤ d + 1`
and `τ, c > 0`, any spherical configuration $X$ in $S^{d-1}$ globally minimizing
$\mathcal{L}_{\tau,c}(X)$ is the vertex set of an origin-centered regular simplex. -/
theorem batchLoss_minimizer_regularSimplex {d n : ℕ} (hn_lo : 2 ≤ n) (hn_hi : n ≤ d + 1)
    {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : IsSphericalConfig X)
    (hmin : ∀ Y : Fin n → EuclideanSpace ℝ (Fin d),
      IsSphericalConfig Y → batchLoss τ c X ≤ batchLoss τ c Y) :
    (∑ i : Fin n, X i = 0) ∧
      ∀ i j : Fin n, i ≠ j → ⟪X i, X j⟫_ℝ = -((n - 1 : ℕ) : ℝ)⁻¹ := by
  have htop : n ≤ Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) + 1 := by
    rw [finrank_top, finrank_euclideanSpace_fin]
    exact hn_hi
  obtain ⟨Y, _, hY_norm, hY_inner⟩ :=
    exists_originRegularSimplex_in_subspace hn_lo (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) htop
  have hY_simp : IsOriginRegularSimplex Finset.univ Y := by
    refine ⟨by simpa using hn_lo, fun i _ ↦ hY_norm i, fun i _ j _ hij ↦ ?_⟩
    simpa using hY_inner i j hij
  have hY_sum : ∑ i : Fin n, Y i = 0 := sum_eq_zero_of_originRegularSimplex hY_simp
  have hY_eq := (batchLoss_eq_regularSimplex_iff hn_lo hτ hc hY_norm).mpr ⟨hY_sum, hY_inner⟩
  have hX_le : batchLoss τ c X ≤
      (n : ℝ) * Real.log (c + ((n : ℝ) - 1) * Real.exp (-1 / (τ * ((n : ℝ) - 1)))) :=
    hY_eq ▸ hmin Y hY_norm
  have hX_ge := batchLoss_ge_regularSimplex hn_lo hτ hc hX
  exact (batchLoss_eq_regularSimplex_iff hn_lo hτ hc hX).mp (le_antisymm hX_le hX_ge)

/-- Unconditional non-degenerate intended-domain witness for Lemma 13: for `(d, n) = (2, 3)` and
`(τ, c) = (1, 1)`, there exists a spherical configuration `X` globally minimizing
`batchLoss 1 1`. -/
theorem exists_batchLoss_minimizer :
    ∃ X : Fin 3 → EuclideanSpace ℝ (Fin 2),
      IsSphericalConfig X ∧
        ∀ Y : Fin 3 → EuclideanSpace ℝ (Fin 2),
          IsSphericalConfig Y → batchLoss 1 1 X ≤ batchLoss 1 1 Y := by
  have htop : (3 : ℕ) ≤ Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) + 1 := by
    rw [finrank_top, finrank_euclideanSpace_fin]
  obtain ⟨X, _, hX_norm, hX_inner⟩ :=
    exists_originRegularSimplex_in_subspace (by decide : 2 ≤ 3)
      (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) htop
  have hX_simp : IsOriginRegularSimplex Finset.univ X := by
    refine ⟨by decide, fun i _ ↦ hX_norm i, fun i _ j _ hij ↦ ?_⟩
    simpa using hX_inner i j hij
  have hX_sum : ∑ i : Fin 3, X i = 0 := sum_eq_zero_of_originRegularSimplex hX_simp
  have hX_eq := (batchLoss_eq_regularSimplex_iff (by decide : 2 ≤ 3)
    zero_lt_one zero_lt_one hX_norm).mpr ⟨hX_sum, hX_inner⟩
  refine ⟨X, hX_norm, fun Y hY ↦ ?_⟩
  rw [hX_eq]
  exact batchLoss_ge_regularSimplex (by decide : 2 ≤ 3) zero_lt_one zero_lt_one hY

/-! ### 3. Finset-Indexed Batch Objective and Orthogonal Block Decomposition -/

/-- The reduced batch objective $\mathcal{L}_{\tau, c}$ restricted to a finite index subset
$B \subseteq [n]$. -/
@[expose] noncomputable def finsetBatchLoss {d n : ℕ} (τ c : ℝ) (B : Finset (Fin n))
    (W : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k ∈ B, Real.log (c + ∑ j ∈ B.erase k, Real.exp (⟪W j, W k⟫_ℝ / τ))

theorem finsetBatchLoss_def {d n : ℕ} (τ c : ℝ) (B : Finset (Fin n))
    (W : Fin n → EuclideanSpace ℝ (Fin d)) :
    finsetBatchLoss τ c B W =
      ∑ k ∈ B, Real.log (c + ∑ j ∈ B.erase k, Real.exp (⟪W j, W k⟫_ℝ / τ)) :=
  rfl

private lemma finsetBatchLoss_eq_batchLoss_equiv {d n m : ℕ} (τ c : ℝ)
    {B : Finset (Fin n)} (e : Fin m ≃ B)
    (W : Fin n → EuclideanSpace ℝ (Fin d)) :
    finsetBatchLoss τ c B W = batchLoss τ c (fun i : Fin m ↦ W (e i).1) := by
  classical
  rw [finsetBatchLoss_def, batchLoss_def]
  symm
  refine Finset.sum_bij (fun i _ ↦ (e i).1) (fun i _ ↦ (e i).2) ?_ ?_ ?_
  · intro i₁ _ i₂ _ h
    exact e.injective (Subtype.ext h)
  · intro k hk
    exact ⟨e.symm ⟨k, hk⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨k, hk⟩)⟩
  · intro i _
    congr 2
    refine Finset.sum_bij (fun j _ ↦ (e j).1) ?_ ?_ ?_ ?_
    · intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      exact Finset.mem_erase.mpr ⟨fun h ↦ hji (e.injective (Subtype.ext h)), (e j).2⟩
    · intro j₁ _ j₂ _ h
      exact e.injective (Subtype.ext h)
    · intro k hk
      obtain ⟨hki, hkB⟩ := Finset.mem_erase.mp hk
      refine ⟨e.symm ⟨k, hkB⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
        congrArg Subtype.val (e.apply_symm_apply ⟨k, hkB⟩)⟩
      intro heq
      apply hki
      exact congrArg Subtype.val (e.symm_apply_eq.mp heq)
    · intro _ _
      rfl

/-- Lower bound on `finsetBatchLoss` over any block `B` of size at least 2. -/
theorem finsetBatchLoss_ge_regularSimplex {d n : ℕ} {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    {B : Finset (Fin n)} (hB : 2 ≤ B.card)
    {W : Fin n → EuclideanSpace ℝ (Fin d)} (hW : IsSphericalConfig W) :
    (B.card : ℝ) * Real.log (c + ((B.card : ℝ) - 1) * Real.exp (-1 / (τ * ((B.card : ℝ) - 1)))) ≤
      finsetBatchLoss τ c B W := by
  let e : Fin B.card ≃ B := B.equivFin.symm
  rw [finsetBatchLoss_eq_batchLoss_equiv τ c e W]
  exact batchLoss_ge_regularSimplex hB hτ hc fun i ↦ hW (e i).1

/-- Equality characterization for `finsetBatchLoss`: equality holds if and only if `B` indexes
the vertices of an origin-centered regular simplex. -/
theorem finsetBatchLoss_eq_regularSimplex_iff {d n : ℕ} {τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    {B : Finset (Fin n)} (hB : 2 ≤ B.card)
    {W : Fin n → EuclideanSpace ℝ (Fin d)} (hW : IsSphericalConfig W) :
    finsetBatchLoss τ c B W =
        (B.card : ℝ) *
          Real.log (c + ((B.card : ℝ) - 1) * Real.exp (-1 / (τ * ((B.card : ℝ) - 1)))) ↔
      IsOriginRegularSimplex B W := by
  let e : Fin B.card ≃ B := B.equivFin.symm
  let X : Fin B.card → EuclideanSpace ℝ (Fin d) := fun i ↦ W (e i).1
  have hX : IsSphericalConfig X := fun i ↦ hW (e i).1
  rw [finsetBatchLoss_eq_batchLoss_equiv τ c e W, batchLoss_eq_regularSimplex_iff hB hτ hc hX]
  refine ⟨fun ⟨_, hinner⟩ ↦ ?_, fun hsimp ↦ ?_⟩
  · refine ⟨hB, fun i _ ↦ hW i, fun i hi j hj hij ↦ ?_⟩
    let ei : Fin B.card := e.symm ⟨i, hi⟩
    let ej : Fin B.card := e.symm ⟨j, hj⟩
    have heij : ei ≠ ej := by
      intro h
      apply hij
      have hsub := congrArg e h
      simp only [ei, ej, Equiv.apply_symm_apply] at hsub
      exact congrArg Subtype.val hsub
    have h1 := hinner ei ej heij
    have hvi : (e ei).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
    have hvj : (e ej).1 = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
    simpa [X, hvi, hvj] using h1
  · have hX_simp : IsOriginRegularSimplex Finset.univ X := by
      refine ⟨by simpa using hB, fun i _ ↦ hW (e i).1, fun i _ j _ hij ↦ ?_⟩
      have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
      simpa [X] using hsimp.2.2 (e i).1 (e i).2 (e j).1 (e j).2 hne
    exact ⟨sum_eq_zero_of_originRegularSimplex hX_simp, fun i j hij ↦ by
      have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
      simpa [X] using hsimp.2.2 (e i).1 (e i).2 (e j).1 (e j).2 hne⟩

/-- On a regular-simplex batch `B` of cardinality `m + 1`, `finsetBatchLoss` evaluates to the
scalar objective `scalarBatchObj n τ m`. -/
theorem finsetBatchLoss_eq_scalarBatchObj {d n m : ℕ} (hmn : m + 1 ≤ n)
    {τ : ℝ} (hτ : 0 < τ) {B : Finset (Fin n)} (hB_card : B.card = m + 1)
    {W : Fin n → EuclideanSpace ℝ (Fin d)} (hW : IsSphericalConfig W)
    (hsimp : IsOriginRegularSimplex B W) :
    finsetBatchLoss τ (((n - (m + 1) : ℕ) : ℝ) + Real.exp (1 / τ)) B W =
      scalarBatchObj n τ (m : ℝ) := by
  have hm1 : 1 ≤ m := by
    have := hsimp.1
    omega
  have hc : 0 < ((n - (m + 1) : ℕ) : ℝ) + Real.exp (1 / τ) := by positivity
  have hB2 : 2 ≤ B.card := by
    rw [hB_card]
    exact Nat.succ_le_succ hm1
  rw [(finsetBatchLoss_eq_regularSimplex_iff hτ hc hB2 hW).mpr hsimp, scalarBatchObj_def]
  have hcard_cast : (B.card : ℝ) = (m : ℝ) + 1 := by
    rw [hB_card]
    push_cast
    ring
  have hsub_cast : ((n - (m + 1) : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - 1 := by
    rw [Nat.cast_sub hmn]
    push_cast
    ring
  rw [hcard_cast, hsub_cast]
  congr 2
  have hm1_eq : (m : ℝ) + 1 - 1 = (m : ℝ) := by ring
  rw [hm1_eq]

/-- Decomposition of self-dual cross-entropy loss $\mathcal{L}_{\mathrm{CE}}^{(\tau)}(W, W)$
into reduced batch objectives over mutually orthogonal index blocks. -/
theorem selfCrossEntropyLoss_eq_sum_finsetBatchLoss {d n M : ℕ} (hn : 0 < n) {τ : ℝ}
    {W : Fin n → EuclideanSpace ℝ (Fin d)} (hW : IsSphericalConfig W)
    {B : Fin M → Finset (Fin n)}
    (hdisj : ∀ a b : Fin M, a ≠ b → Disjoint (B a) (B b))
    (hcov : Finset.univ.biUnion B = Finset.univ)
    (horth : ∀ a b : Fin M, a ≠ b →
      Submodule.span ℝ (W '' (B a : Set (Fin n))) ⟂
        Submodule.span ℝ (W '' (B b : Set (Fin n)))) :
    selfCrossEntropyLoss τ W =
      (n : ℝ)⁻¹ * (∑ a : Fin M,
        finsetBatchLoss τ (((n - (B a).card : ℕ) : ℝ) + Real.exp (1 / τ)) (B a) W) - 1 / τ := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let D : Fin n → ℝ := fun k ↦ ∑ j : Fin n, Real.exp (⟪W j, W k⟫_ℝ / τ)
  have hD_pos : ∀ k : Fin n, 0 < D k := by
    intro k
    have : Nonempty (Fin n) := ⟨k⟩
    exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hterm : ∀ k : Fin n,
      -Real.log (Real.exp (⟪W k, W k⟫_ℝ / τ) / ∑ j : Fin n, Real.exp (⟪W j, W k⟫_ℝ / τ)) =
        Real.log (D k) - 1 / τ := by
    intro k
    change -Real.log (Real.exp (⟪W k, W k⟫_ℝ / τ) / D k) = Real.log (D k) - 1 / τ
    rw [hW.inner_self_eq_one k, Real.log_div (Real.exp_ne_zero _) (hD_pos k).ne', Real.log_exp]
    ring
  rw [selfCrossEntropyLoss_def]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hsub_id : (n : ℝ)⁻¹ * ((∑ x : Fin n, Real.log (D x)) - (n : ℝ) * (1 / τ)) =
      (n : ℝ)⁻¹ * (∑ x : Fin n, Real.log (D x)) - 1 / τ := by
    field_simp
  rw [hsub_id]
  congr 2
  have hsum_biUnion : ∑ k : Fin n, Real.log (D k) = ∑ a : Fin M, ∑ k ∈ B a, Real.log (D k) := by
    conv_lhs => rw [← hcov]
    exact Finset.sum_biUnion fun a _ b _ hab ↦ hdisj a b hab
  rw [hsum_biUnion]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [finsetBatchLoss_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  congr 1
  dsimp only [D]
  rw [← Finset.sum_sdiff (Finset.subset_univ (B a))]
  have hout : ∑ j ∈ Finset.univ \ B a, Real.exp (⟪W j, W k⟫_ℝ / τ) =
      ((n - (B a).card : ℕ) : ℝ) := by
    have hcongr : ∑ j ∈ Finset.univ \ B a, Real.exp (⟪W j, W k⟫_ℝ / τ) =
        ∑ _j ∈ Finset.univ \ B a, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_sdiff] at hj
      have hj_cov : j ∈ Finset.univ.biUnion B := by
        rw [hcov]
        exact Finset.mem_univ j
      rw [Finset.mem_biUnion] at hj_cov
      rcases hj_cov with ⟨b, _, hjb⟩
      have hba : b ≠ a := fun h ↦ hj.2 (h ▸ hjb)
      have hinner0 : ⟪W j, W k⟫_ℝ = 0 :=
        (horth b a hba).inner_eq
          (Submodule.subset_span ⟨j, Finset.mem_coe.mpr hjb, rfl⟩)
          (Submodule.subset_span ⟨k, Finset.mem_coe.mpr hk, rfl⟩)
      simp [hinner0]
    rw [hcongr, Finset.sum_const, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hin : ∑ j ∈ B a, Real.exp (⟪W j, W k⟫_ℝ / τ) =
      Real.exp (1 / τ) + ∑ j ∈ (B a).erase k, Real.exp (⟪W j, W k⟫_ℝ / τ) := by
    rw [← Finset.add_sum_erase (B a) _ hk, hW.inner_self_eq_one k]
  linarith

end

end Papers.arxiv_2603_20587
