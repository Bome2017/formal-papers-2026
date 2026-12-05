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
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Softmax Codes in the Orthoplex Regime

This module formalizes Rankin's orthoplex bound and the equivalence between softmax codes and
spherical codes in the orthoplex regime $d + 2 \le n \le 2d$ from `arXiv:2603.20587v1`.

## Main declarations

- `rankin_orthoplex_bound`: for $d \ge 2$ and $n \ge d + 2$, every spherical configuration $X$ of
  $n$ points in $S^{d-1}$ has $\alpha(X) \ge 0$, with equality achievable if and only if
  $n \le 2d$.
- `convex_inter_avoids_zero_imp_softmaxSep_lt_one`: if a partition $[n] = A \sqcup A^c$ has
  nonempty intersection $K = \mathrm{conv}\{x_i\}_{i \in A} \cap \mathrm{conv}\{x_i\}_{i \in A^c}$
  avoiding $0$, then $\delta(X) < 1$.
- `pos_sphericalMaxInner_imp_softmaxSep_lt_one`: for $d \ge 2$ and $n \ge d + 2$, $\alpha(X) > 0$
  implies $\delta(X) < 1$.
- `softmaxSep_le_one` and `softmaxSep_eq_one_iff`: in the regime $d \ge 2$ and $n \ge d + 2$,
  every spherical configuration satisfies $\delta(X) \le 1$, with $\delta(X) = 1$ if and only if
  $\alpha(X) = 0$.
- `isSoftmaxCode_iff_isSphericalCodeMin`: in the orthoplex regime $d \ge 2$ and
  $d + 2 \le n \le 2d$, softmax codes coincide with spherical codes.
- `crossPolytope_subset_isSoftmaxCode`: in the orthoplex regime $d \ge 2$ and
  $d + 2 \le n \le 2d$, any $n$ of the $2d$ orthoplex points $\pm e_1, \dots, \pm e_d$ form a
  softmax code.
- `exists_witness_convex_inter_avoids_zero`, `exists_witness_pos_sphericalMaxInner`,
  `crossPolytopeCode_isSoftmaxCode_and_isSphericalCodeMin`, and
  `exists_softmaxCode_and_sphericalCodeMin`: unconditional non-degenerate intended-domain
  witnesses for the Section 2 theorems.

## Source correspondence

- `nc_submitted_version.tex`, Section 1 (any $n$ of the $2d$ points $\pm e_1, \dots, \pm e_d$
  form a softmax code) and Section 2 (`\ref{prop.rankin orthoplex bound}`,
  `\ref{lem.K avoids 0}`, `\ref{lem: acute angle implies short distance}`, and
  `\ref{thm.softmax codes in orthoplex regime}`).
-/

namespace Papers.arxiv_2603_20587

open scoped InnerProductSpace
open Finset Set

public section

/-! ### 1. Rankin's Orthoplex Bound -/

private lemma card_le_succ_of_neg_inner :
    ∀ {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E],
      Module.finrank ℝ E ≤ d →
      ∀ {m : ℕ} (x : Fin m → E),
        (∀ i : Fin m, ‖x i‖ = 1) →
        (∀ i j : Fin m, i ≠ j → ⟪x i, x j⟫_ℝ < 0) →
        m ≤ d + 1
  | 0, E, _, _, _, hfin, m, x, hnorm, _ => by
    have hzero : Module.finrank ℝ E = 0 := Nat.eq_zero_of_le_zero hfin
    have hsub : Subsingleton E := (Module.finrank_zero_iff (R := ℝ)).mp hzero
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Nat.zero_le 1
    · exfalso
      have h0 : x ⟨0, hm⟩ = 0 := Subsingleton.elim _ _
      have hn := hnorm ⟨0, hm⟩
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
  | d + 1, E, _, _, _, hfin, m, x, hnorm, hneg => by
    by_cases hm2 : m ≤ 2
    · omega
    · have hm3 : 3 ≤ m := by omega
      let i₀ : Fin m := ⟨0, by omega⟩
      let idx : Fin (m - 1) → Fin m := fun k ↦ ⟨k.1 + 1, by omega⟩
      have hidx_ne : ∀ k : Fin (m - 1), idx k ≠ i₀ := by
        intro k h
        have hv := congrArg Fin.val h
        dsimp [idx, i₀] at hv
        omega
      have hidx_inj : Function.Injective idx := by
        intro k₁ k₂ h
        have hv := congrArg Fin.val h
        dsimp [idx] at hv
        exact Fin.ext (by omega)
      have hinner_gt : ∀ k : Fin (m - 1), -1 < ⟪x (idx k), x i₀⟫_ℝ := by
        intro k
        have habs : |⟪x (idx k), x i₀⟫_ℝ| ≤ 1 := by
          simpa [hnorm (idx k), hnorm i₀] using abs_real_inner_le_norm (x (idx k)) (x i₀)
        have hge : -1 ≤ ⟪x (idx k), x i₀⟫_ℝ := (abs_le.mp habs).1
        refine lt_of_le_of_ne hge fun heq ↦ ?_
        have hsum_sq : ‖x (idx k) + x i₀‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, hnorm (idx k), hnorm i₀, ← heq]
          ring
        have hsum_zero : x (idx k) + x i₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsum_sq)
        have hanti : x (idx k) = -x i₀ := eq_neg_of_add_eq_zero_left hsum_zero
        let j : Fin m := if (idx k).1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
        have hji₀ : j ≠ i₀ := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [j, i₀] at hv
          split_ifs at hv
        have hjidx : j ≠ idx k := by
          intro h
          have hv : j.1 = (idx k).1 := congrArg Fin.val h
          by_cases h1 : (idx k).1 = 1
          · simp [j, h1] at hv
          · simp [j, h1] at hv
            exact h1 hv.symm
        have h1 : ⟪x j, x i₀⟫_ℝ < 0 := hneg j i₀ hji₀
        have h2 : ⟪x j, x (idx k)⟫_ℝ < 0 := hneg j (idx k) hjidx
        rw [hanti, inner_neg_right] at h2
        linarith
      let L : Submodule ℝ E := Submodule.span ℝ {x i₀}
      let F : Submodule ℝ E := Lᗮ
      have hxi₀_ne : x i₀ ≠ 0 := by
        intro h0
        have hn := hnorm i₀
        rw [h0, norm_zero] at hn
        exact zero_ne_one hn
      have hfin_L : Module.finrank ℝ L = 1 := finrank_span_singleton hxi₀_ne
      have hfin_sum : Module.finrank ℝ L + Module.finrank ℝ F = Module.finrank ℝ E :=
        Submodule.finrank_add_finrank_orthogonal L
      have hfin_F : Module.finrank ℝ F ≤ d := by omega
      let y : Fin (m - 1) → E := fun k ↦ x (idx k) - ⟪x (idx k), x i₀⟫_ℝ • x i₀
      have hy_mem : ∀ k : Fin (m - 1), y k ∈ F := by
        intro k
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        dsimp [y]
        rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hnorm i₀]
        simp
      have hy_norm_sq : ∀ k : Fin (m - 1), ‖y k‖ ^ 2 = 1 - ⟪x (idx k), x i₀⟫_ℝ ^ 2 := by
        intro k
        dsimp [y]
        rw [norm_sub_sq_real, hnorm (idx k), inner_smul_right, norm_smul, hnorm i₀,
          Real.norm_eq_abs]
        simp [sq_abs]
        ring
      have hy_norm_pos : ∀ k : Fin (m - 1), 0 < ‖y k‖ := by
        intro k
        have hlt0 : ⟪x (idx k), x i₀⟫_ℝ < 0 := hneg (idx k) i₀ (hidx_ne k)
        have hgt1 : -1 < ⟪x (idx k), x i₀⟫_ℝ := hinner_gt k
        have hsq_pos : 0 < ‖y k‖ ^ 2 := by
          rw [hy_norm_sq k]
          nlinarith
        exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp hsq_pos))
      let z : Fin (m - 1) → F := fun k ↦ ⟨‖y k‖⁻¹ • y k, F.smul_mem _ (hy_mem k)⟩
      have hz_norm : ∀ k : Fin (m - 1), ‖z k‖ = 1 := by
        intro k
        change ‖‖y k‖⁻¹ • y k‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (hy_norm_pos k).ne']
      have hz_neg : ∀ k₁ k₂ : Fin (m - 1), k₁ ≠ k₂ → ⟪z k₁, z k₂⟫_ℝ < 0 := by
        intro k₁ k₂ hk
        change ⟪‖y k₁‖⁻¹ • y k₁, ‖y k₂‖⁻¹ • y k₂⟫_ℝ < 0
        rw [inner_smul_left, inner_smul_right]
        simp only [conj_trivial]
        have hy_inner : ⟪y k₁, y k₂⟫_ℝ =
            ⟪x (idx k₁), x (idx k₂)⟫_ℝ - ⟪x (idx k₁), x i₀⟫_ℝ * ⟪x (idx k₂), x i₀⟫_ℝ := by
          dsimp [y]
          rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hnorm i₀,
            real_inner_comm (x i₀) (x (idx k₂))]
          simp only [conj_trivial, one_pow, mul_one]
          ring
        have h12 : ⟪x (idx k₁), x (idx k₂)⟫_ℝ < 0 :=
          hneg (idx k₁) (idx k₂) (hidx_inj.ne hk)
        have h10 : ⟪x (idx k₁), x i₀⟫_ℝ < 0 := hneg (idx k₁) i₀ (hidx_ne k₁)
        have h20 : ⟪x (idx k₂), x i₀⟫_ℝ < 0 := hneg (idx k₂) i₀ (hidx_ne k₂)
        have hy_lt : ⟪y k₁, y k₂⟫_ℝ < 0 := by
          rw [hy_inner]
          nlinarith
        exact mul_neg_of_pos_of_neg (inv_pos.mpr (hy_norm_pos k₁))
          (mul_neg_of_pos_of_neg (inv_pos.mpr (hy_norm_pos k₂)) hy_lt)
      have hrec := card_le_succ_of_neg_inner hfin_F z hz_norm hz_neg
      omega

/-- **Rankin's orthoplex bound**: for `d ≥ 2` and `n ≥ d + 2`, every `n`-point spherical
configuration $X$ in $S^{d-1}$ has $\alpha(X) \ge 0$, and equality $\alpha(X) = 0$ is achievable
if and only if $n \le 2d$. -/
theorem rankin_orthoplex_bound {d n : ℕ} (hd : 2 ≤ d) (hn : d + 2 ≤ n) :
    (∀ X : Fin n → EuclideanSpace ℝ (Fin d), IsSphericalConfig X → 0 ≤ sphericalMaxInner X) ∧
      ((∃ X : Fin n → EuclideanSpace ℝ (Fin d),
        IsSphericalConfig X ∧ sphericalMaxInner X = 0) ↔ n ≤ 2 * d) := by
  have hn2 : 2 ≤ n := by omega
  have hnonneg : ∀ X : Fin n → EuclideanSpace ℝ (Fin d),
      IsSphericalConfig X → 0 ≤ sphericalMaxInner X := by
    intro X hX
    by_contra hlt
    push Not at hlt
    have hneg : ∀ i j : Fin n, i ≠ j → ⟪X i, X j⟫_ℝ < 0 := fun i j hij ↦
      (inner_le_sphericalMaxInner X hij).trans_lt hlt
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≤ d := by
      rw [finrank_euclideanSpace_fin]
    have hcard := card_le_succ_of_neg_inner hfin X hX hneg
    omega
  refine ⟨hnonneg, ⟨?_, ?_⟩⟩
  · rintro ⟨X, hX, h0⟩
    have hcode : InnerProductGeometry.IsSphericalCode (Real.pi / 2) X := by
      rw [← sphericalMaxInner_le_cos_iff_isSphericalCode hn2 hX, h0, Real.cos_pi_div_two]
    have hcos_lt : Real.cos (Real.pi / 2) < 1 := by
      rw [Real.cos_pi_div_two]
      norm_num
    have hle := InnerProductGeometry.le_sphericalCodeMax_of_cos_lt_one hcos_lt ⟨X, hcode⟩
    rwa [InnerProductGeometry.sphericalCodeMax_pi_div_two hd] at hle
  · intro hn2d
    let X : Fin n → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ InnerProductGeometry.crossPolytopeCode d (Fin.castLE hn2d i)
    have hcp := InnerProductGeometry.isSphericalCode_crossPolytopeCode d
    have hX : IsSphericalConfig X := fun i ↦ hcp.norm_eq_one (Fin.castLE hn2d i)
    have hcode : InnerProductGeometry.IsSphericalCode (Real.pi / 2) X := by
      refine ⟨hX, fun i j hij ↦ ?_⟩
      exact hcp.inner_le_cos ((Fin.castLE_injective hn2d).ne hij)
    have hle0 : sphericalMaxInner X ≤ 0 := by
      have hle := (sphericalMaxInner_le_cos_iff_isSphericalCode hn2 hX (Real.pi / 2)).mpr hcode
      rwa [Real.cos_pi_div_two] at hle
    exact ⟨X, hX, le_antisymm hle0 (hnonneg X hX)⟩

/-! ### 2. Partition-Intersection Bounds on Softmax Separation -/

private lemma convexHull_sub_compl_mem {d n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (A : Set (Fin n)) (j : Fin n)
    {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ convexHull ℝ (X '' A) ∩ convexHull ℝ (X '' Aᶜ)) :
    v ∈ convexHull ℝ (X '' {i | i ≠ j}) := by
  by_cases hj : j ∈ A
  · have hsub : Aᶜ ⊆ {i | i ≠ j} := fun i hi hji ↦ hi (hji ▸ hj)
    exact convexHull_mono (Set.image_mono hsub) hv.2
  · have hsub : A ⊆ {i | i ≠ j} := fun i hi hji ↦ hj (hji ▸ hi)
    exact convexHull_mono (Set.image_mono hsub) hv.1

/-- If a partition $[n] = A \sqcup A^c$ has nonempty convex-hull intersection
$K = \mathrm{conv}\{x_i\}_{i \in A} \cap \mathrm{conv}\{x_i\}_{i \in A^c}$ with $0 \notin K$,
then $\delta(X) < 1$. -/
theorem convex_inter_avoids_zero_imp_softmaxSep_lt_one {d n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : IsSphericalConfig X)
    {A : Set (Fin n)}
    (hK_ne : (convexHull ℝ (X '' A) ∩ convexHull ℝ (X '' Aᶜ)).Nonempty)
    (hK_zero : (0 : EuclideanSpace ℝ (Fin d)) ∉
      convexHull ℝ (X '' A) ∩ convexHull ℝ (X '' Aᶜ)) :
    softmaxSep X < 1 := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (X '' A) ∩ convexHull ℝ (X '' Aᶜ)
  have hK_comp : IsComplete K := by
    have h1 : IsClosed (convexHull ℝ (X '' A)) :=
      (((Set.toFinite A).image X).isCompact_convexHull (𝕜 := ℝ)).isClosed
    have h2 : IsClosed (convexHull ℝ (X '' Aᶜ)) :=
      (((Set.toFinite Aᶜ).image X).isCompact_convexHull (𝕜 := ℝ)).isClosed
    exact (h1.inter h2).isComplete
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ _).inter (convex_convexHull ℝ _)
  obtain ⟨v, hvK, _⟩ := exists_norm_eq_iInf_of_complete_convex hK_ne hK_comp hK_conv 0
  have hv_ne : v ≠ 0 := fun hv0 ↦ hK_zero (hv0 ▸ hvK)
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv_ne)
  have hv_hull : v ∈ convexHull ℝ (↑(Finset.univ.image X) : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact convexHull_mono (Set.image_subset_range X A) hvK.1
  rw [Finset.mem_convexHull] at hv_hull
  obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := hv_hull
  let s : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image X
  have hw_sum' : ∑ y ∈ s, w y = 1 := hw_sum
  have hw_eq' : ∑ y ∈ s, w y • y = v := by
    simpa [s, Finset.centerMass, hw_sum'] using hw_eq
  have hex_y : ∃ y ∈ s, ‖v‖ ^ 2 ≤ ⟪y, v⟫_ℝ := by
    by_contra h_all
    push Not at h_all
    have hs_ne : s.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hw_sum'
    have hsum_lt : ∑ y ∈ s, w y * ⟪y, v⟫_ℝ < ∑ y ∈ s, w y * ‖v‖ ^ 2 := by
      refine Finset.sum_lt_sum
        (fun y hy ↦ mul_le_mul_of_nonneg_left (h_all y hy).le (hw_nonneg y hy)) ?_
      obtain ⟨y₀, hy₀, hw_pos⟩ : ∃ y₀ ∈ s, 0 < w y₀ := by
        by_contra h0
        push Not at h0
        have hzero : ∑ y ∈ s, w y = 0 := Finset.sum_eq_zero fun y hy ↦
          le_antisymm (h0 y hy) (hw_nonneg y hy)
        linarith
      exact ⟨y₀, hy₀, mul_lt_mul_of_pos_left (h_all y₀ hy₀) hw_pos⟩
    have hv_inner : ‖v‖ ^ 2 = ∑ y ∈ s, w y * ⟪y, v⟫_ℝ := by
      calc ‖v‖ ^ 2 = ⟪v, v⟫_ℝ := (real_inner_self_eq_norm_sq v).symm
        _ = ⟪∑ y ∈ s, w y • y, v⟫_ℝ := by rw [hw_eq']
        _ = ∑ y ∈ s, w y * ⟪y, v⟫_ℝ := by
          rw [sum_inner]
          exact Finset.sum_congr rfl fun y _ ↦ real_inner_smul_left y v (w y)
    rw [← Finset.sum_mul, hw_sum', one_mul] at hsum_lt
    linarith
  obtain ⟨y, hy_mem, hy_inner⟩ := hex_y
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy_mem
  have hdist_sq : ‖X j - v‖ ^ 2 < 1 := by
    rw [norm_sub_sq_real, hX.norm_eq_one j]
    linarith
  have hdist_lt : ‖X j - v‖ < 1 := by
    nlinarith [norm_nonneg (X j - v)]
  have hv_off : v ∈ convexHull ℝ (X '' {i | i ≠ j}) := convexHull_sub_compl_mem X A j hvK
  calc softmaxSep X
      ≤ Metric.infDist (X j) (convexHull ℝ (X '' {i | i ≠ j})) := softmaxSep_le_infDist X j
    _ ≤ dist (X j) v := Metric.infDist_le_dist_of_mem hv_off
    _ = ‖X j - v‖ := dist_eq_norm (X j) v
    _ < 1 := hdist_lt

private lemma exists_radon_partition_of_card_gt {d n : ℕ} (hn : d + 2 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ A : Set (Fin n),
      A.Nonempty ∧ Aᶜ.Nonempty ∧ (convexHull ℝ (X '' A) ∩ convexHull ℝ (X '' Aᶜ)).Nonempty := by
  have hnot_aff : ¬ AffineIndependent ℝ X := by
    intro haff
    have hcard := haff.card_le_finrank_succ
    have hfin := Submodule.finrank_le (vectorSpan ℝ (Set.range X))
    rw [Fintype.card_fin] at hcard
    rw [finrank_euclideanSpace_fin] at hfin
    omega
  obtain ⟨A, hK_ne⟩ := Convex.radon_partition hnot_aff
  refine ⟨A, ?_, ?_, hK_ne⟩
  · by_contra hA
    rw [Set.not_nonempty_iff_eq_empty] at hA
    simp [hA] at hK_ne
  · by_contra hAc
    rw [Set.not_nonempty_iff_eq_empty] at hAc
    simp [hAc] at hK_ne

/-- For `d ≥ 2` and `n ≥ d + 2`, if a spherical configuration $X$ has $\alpha(X) > 0$, then
$\delta(X) < 1$. -/
theorem pos_sphericalMaxInner_imp_softmaxSep_lt_one {d n : ℕ} (hd : 2 ≤ d) (hn : d + 2 ≤ n)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : IsSphericalConfig X)
    (hpos : 0 < sphericalMaxInner X) :
    softmaxSep X < 1 := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨A, _, _, hK_ne⟩ := exists_radon_partition_of_card_gt hn X
  by_cases h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (X '' A) ∩ convexHull ℝ (X '' Aᶜ)
  · obtain ⟨j, k, hjk, heq⟩ := exists_eq_sphericalMaxInner hn2 X
    let t : ℝ := ⟪X j, X k⟫_ℝ
    have ht_pos : 0 < t := by
      dsimp [t]
      linarith
    have ht_le : t ≤ 1 := hX.inner_le_one j k
    have h0_off : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (X '' {i | i ≠ j}) :=
      convexHull_sub_compl_mem X A j h0
    have hxk_off : X k ∈ convexHull ℝ (X '' {i | i ≠ j}) :=
      subset_convexHull ℝ _ ⟨k, hjk.symm, rfl⟩
    have hseg : t • X k ∈ convexHull ℝ (X '' {i | i ≠ j}) := by
      have hcomb := (convex_convexHull ℝ (X '' {i | i ≠ j})) h0_off hxk_off
        (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
      simpa using hcomb
    have hnorm_sq : ‖X j - t • X k‖ ^ 2 < 1 := by
      rw [norm_sub_sq_real, hX.norm_eq_one j, inner_smul_right, norm_smul, hX.norm_eq_one k,
        Real.norm_of_nonneg ht_pos.le]
      dsimp [t]
      nlinarith
    have hnorm_lt : ‖X j - t • X k‖ < 1 := by
      nlinarith [norm_nonneg (X j - t • X k)]
    calc softmaxSep X
        ≤ Metric.infDist (X j) (convexHull ℝ (X '' {i | i ≠ j})) := softmaxSep_le_infDist X j
      _ ≤ dist (X j) (t • X k) := Metric.infDist_le_dist_of_mem hseg
      _ = ‖X j - t • X k‖ := dist_eq_norm (X j) (t • X k)
      _ < 1 := hnorm_lt
  · exact convex_inter_avoids_zero_imp_softmaxSep_lt_one hX hK_ne h0

/-! ### 3. Softmax Codes Equal Spherical Codes in the Orthoplex Regime -/

/-- For `n ≥ d + 2`, every spherical configuration $X$ in $S^{d-1}$ satisfies $\delta(X) \le 1$. -/
theorem softmaxSep_le_one {d n : ℕ} (hn : d + 2 ≤ n)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : IsSphericalConfig X) :
    softmaxSep X ≤ 1 := by
  obtain ⟨A, hA, _, hK_ne⟩ := exists_radon_partition_of_card_gt hn X
  by_cases h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (X '' A) ∩ convexHull ℝ (X '' Aᶜ)
  · obtain ⟨j, _⟩ := hA
    have h0_off : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (X '' {i | i ≠ j}) :=
      convexHull_sub_compl_mem X A j h0
    calc softmaxSep X
        ≤ Metric.infDist (X j) (convexHull ℝ (X '' {i | i ≠ j})) := softmaxSep_le_infDist X j
      _ ≤ dist (X j) 0 := Metric.infDist_le_dist_of_mem h0_off
      _ = ‖X j‖ := by simp [dist_eq_norm]
      _ = 1 := hX.norm_eq_one j
  · exact (convex_inter_avoids_zero_imp_softmaxSep_lt_one hX hK_ne h0).le

/-- For `d ≥ 2` and `n ≥ d + 2`, a spherical configuration $X$ achieves $\delta(X) = 1$ if and
only if $\alpha(X) = 0$. -/
theorem softmaxSep_eq_one_iff {d n : ℕ} (hd : 2 ≤ d) (hn : d + 2 ≤ n)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : IsSphericalConfig X) :
    softmaxSep X = 1 ↔ sphericalMaxInner X = 0 := by
  have hn2 : 2 ≤ n := by omega
  refine ⟨fun hsep ↦ ?_, fun hα ↦ ?_⟩
  · have hnonneg := (rankin_orthoplex_bound hd hn).1 X hX
    refine le_antisymm ?_ hnonneg
    by_contra hpos
    push Not at hpos
    have hlt := pos_sphericalMaxInner_imp_softmaxSep_lt_one hd hn hX hpos
    linarith
  · refine le_antisymm (softmaxSep_le_one hn hX) ?_
    rw [le_softmaxSep_iff (by omega) X 1]
    intro j
    have hne : (convexHull ℝ (X '' {i | i ≠ j})).Nonempty := by
      let i₀ : Fin n := if j = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hi₀ : i₀ ≠ j := by
        dsimp [i₀]
        split_ifs with hj
        · subst hj
          simp [Fin.ext_iff]
        · exact Ne.symm hj
      exact ⟨X i₀, subset_convexHull ℝ _ ⟨i₀, hi₀, rfl⟩⟩
    rw [Metric.le_infDist hne]
    intro y hy
    let H : Set (EuclideanSpace ℝ (Fin d)) := {z | ⟪z, X j⟫_ℝ ≤ 0}
    have hH_conv : Convex ℝ H := by
      intro u hu v hv a b ha hb hab
      change ⟪a • u + b • v, X j⟫_ℝ ≤ 0
      rw [inner_add_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hu) (mul_nonpos_of_nonneg_of_nonpos hb hv)
    have hy_H : y ∈ H := by
      refine convexHull_min ?_ hH_conv hy
      rintro _ ⟨i, hij, rfl⟩
      change ⟪X i, X j⟫_ℝ ≤ 0
      rw [← hα]
      exact inner_le_sphericalMaxInner X hij
    have hy_inner : ⟪y, X j⟫_ℝ ≤ 0 := hy_H
    have h1_le : 1 ≤ ‖X j - y‖ := by
      calc (1 : ℝ)
          = ⟪X j, X j⟫_ℝ := (hX.inner_self_eq_one j).symm
        _ ≤ ⟪X j, X j⟫_ℝ - ⟪y, X j⟫_ℝ := by linarith
        _ = ⟪X j - y, X j⟫_ℝ := (inner_sub_left (X j) y (X j)).symm
        _ ≤ ‖X j - y‖ * ‖X j‖ := real_inner_le_norm (X j - y) (X j)
        _ = ‖X j - y‖ := by rw [hX.norm_eq_one j, mul_one]
    rwa [dist_eq_norm]

/-- **Softmax codes in the orthoplex regime**: for `d ≥ 2` and `d + 2 ≤ n ≤ 2d`, a spherical
configuration $X$ is a softmax code if and only if it is a spherical code. -/
theorem isSoftmaxCode_iff_isSphericalCodeMin {d n : ℕ} (hd : 2 ≤ d)
    (hn_lo : d + 2 ≤ n) (hn_hi : n ≤ 2 * d)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsSoftmaxCode X ↔ IsSphericalCodeMin X := by
  obtain ⟨Y₀, hY₀_cfg, hY₀_α⟩ := (rankin_orthoplex_bound hd hn_lo).2.mpr hn_hi
  have hY₀_δ : softmaxSep Y₀ = 1 := (softmaxSep_eq_one_iff hd hn_lo hY₀_cfg).mpr hY₀_α
  refine ⟨fun hX ↦ ⟨hX.1, fun Y hY ↦ ?_⟩, fun hX ↦ ⟨hX.1, fun Y hY ↦ ?_⟩⟩
  · have hδ_ge : 1 ≤ softmaxSep X := hY₀_δ ▸ hX.2 Y₀ hY₀_cfg
    have hδ_eq : softmaxSep X = 1 := le_antisymm (softmaxSep_le_one hn_lo hX.1) hδ_ge
    have hα_eq : sphericalMaxInner X = 0 := (softmaxSep_eq_one_iff hd hn_lo hX.1).mp hδ_eq
    rw [hα_eq]
    exact (rankin_orthoplex_bound hd hn_lo).1 Y hY
  · have hα_le : sphericalMaxInner X ≤ 0 := hY₀_α ▸ hX.2 Y₀ hY₀_cfg
    have hα_eq : sphericalMaxInner X = 0 :=
      le_antisymm hα_le ((rankin_orthoplex_bound hd hn_lo).1 X hX.1)
    have hδ_eq : softmaxSep X = 1 := (softmaxSep_eq_one_iff hd hn_lo hX.1).mpr hα_eq
    rw [hδ_eq]
    exact softmaxSep_le_one hn_lo hY

/-- In the orthoplex regime `d ≥ 2` and `d + 2 ≤ n ≤ 2 * d`, any `n` distinct points chosen from
the `2 * d` orthoplex vertices $\pm e_1, \dots, \pm e_d$
(`InnerProductGeometry.crossPolytopeCode d`) form a softmax code. -/
theorem crossPolytope_subset_isSoftmaxCode {d n : ℕ} (hd : 2 ≤ d)
    (hn_lo : d + 2 ≤ n) (hn_hi : n ≤ 2 * d) (ι : Fin n ↪ Fin (2 * d)) :
    IsSoftmaxCode (InnerProductGeometry.crossPolytopeCode d ∘ ι) := by
  let X := InnerProductGeometry.crossPolytopeCode d ∘ ι
  have hcp := InnerProductGeometry.isSphericalCode_crossPolytopeCode d
  have hX : IsSphericalConfig X := fun j ↦ hcp.norm_eq_one (ι j)
  have hcode : InnerProductGeometry.IsSphericalCode (Real.pi / 2) X :=
    ⟨hX, fun _ _ hij ↦ hcp.inner_le_cos (ι.injective.ne hij)⟩
  have hle0 : sphericalMaxInner X ≤ 0 := by
    have hle :=
      (sphericalMaxInner_le_cos_iff_isSphericalCode (by omega) hX (Real.pi / 2)).mpr hcode
    rwa [Real.cos_pi_div_two] at hle
  have hα0 : sphericalMaxInner X = 0 :=
    le_antisymm hle0 ((rankin_orthoplex_bound hd hn_lo).1 X hX)
  have hmin : IsSphericalCodeMin X := ⟨hX, fun Y hY ↦ by
    rw [hα0]
    exact (rankin_orthoplex_bound hd hn_lo).1 Y hY⟩
  exact (isSoftmaxCode_iff_isSphericalCodeMin hd hn_lo hn_hi X).mpr hmin

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

/-- Unconditional non-degenerate witness for `convex_inter_avoids_zero_imp_softmaxSep_lt_one` in
$(d, n) = (2, 4)$: the unit-circle points $x_0 = (1, 0)$, $x_1 = (0, 1)$,
$x_2 = (-3/5, 4/5)$, $x_3 = (0, -1)$ with partition $A = \{0, 2\}$ satisfy
$(3/8) x_0 + (5/8) x_2 = (0, 1/2) = (3/4) x_1 + (1/4) x_3 \in
\mathrm{conv}\{x_i\}_{i \in A} \cap \mathrm{conv}\{x_i\}_{i \in A^c}$, while
$\langle z, e_0 + e_1 \rangle \ge 1/5$ on $\mathrm{conv}\{x_i\}_{i \in A}$ separates $0$ from
the intersection, yielding $\delta(X) < 1$. -/
theorem exists_witness_convex_inter_avoids_zero :
    ∃ (X : Fin 4 → EuclideanSpace ℝ (Fin 2)) (A : Set (Fin 4)),
      IsSphericalConfig X ∧ A.Nonempty ∧ Aᶜ.Nonempty ∧
        (convexHull ℝ (X '' A) ∩ convexHull ℝ (X '' Aᶜ)).Nonempty ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∉ convexHull ℝ (X '' A) ∩ convexHull ℝ (X '' Aᶜ) ∧
        softmaxSep X < 1 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let X : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![e0, e1, (-3 / 5 : ℝ) • e0 + (4 / 5 : ℝ) • e1, -e1]
  let A : Set (Fin 4) := {0, 2}
  have he00 : ⟪e0, e0⟫_ℝ = 1 := by
    simp [e0]
  have he11 : ⟪e1, e1⟫_ℝ = 1 := by
    simp [e1]
  have he01 : ⟪e0, e1⟫_ℝ = 0 := by
    simp [e0, e1, EuclideanSpace.inner_single_left]
  have he10 : ⟪e1, e0⟫_ℝ = 0 := by
    simp [e0, e1, EuclideanSpace.inner_single_left]
  have hX : IsSphericalConfig X := by
    intro i
    have hsq : ‖X i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      fin_cases i
      · change ⟪e0, e0⟫_ℝ = 1
        exact he00
      · change ⟪e1, e1⟫_ℝ = 1
        exact he11
      · change ⟪(-3 / 5 : ℝ) • e0 + (4 / 5 : ℝ) • e1,
          (-3 / 5 : ℝ) • e0 + (4 / 5 : ℝ) • e1⟫_ℝ = 1
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
        rw [he00, he01, he10, he11]
        norm_num
      · change ⟪-e1, -e1⟫_ℝ = 1
        rw [inner_neg_left, inner_neg_right, neg_neg]
        exact he11
    nlinarith [norm_nonneg (X i)]
  have hA_ne : A.Nonempty := ⟨0, Set.mem_insert 0 {2}⟩
  have hAc_ne : Aᶜ.Nonempty := ⟨1, by simp [A]⟩
  let p : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e1
  have hp_eq_A : (3 / 8 : ℝ) • X 0 + (5 / 8 : ℝ) • X 2 = p := by
    change (3 / 8 : ℝ) • e0 + (5 / 8 : ℝ) • ((-3 / 5 : ℝ) • e0 + (4 / 5 : ℝ) • e1) =
      (1 / 2 : ℝ) • e1
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    norm_num
  have hp_A : p ∈ convexHull ℝ (X '' A) := by
    rw [← hp_eq_A]
    exact (convex_convexHull ℝ (X '' A))
      (subset_convexHull ℝ _ ⟨0, Set.mem_insert 0 {2}, rfl⟩)
      (subset_convexHull ℝ _ ⟨2, Set.mem_insert_of_mem 0 rfl, rfl⟩)
      (by norm_num) (by norm_num) (by norm_num)
  have hp_eq_Ac : (3 / 4 : ℝ) • X 1 + (1 / 4 : ℝ) • X 3 = p := by
    change (3 / 4 : ℝ) • e1 + (1 / 4 : ℝ) • (-e1) = (1 / 2 : ℝ) • e1
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
    norm_num
  have hp_Ac : p ∈ convexHull ℝ (X '' Aᶜ) := by
    rw [← hp_eq_Ac]
    exact (convex_convexHull ℝ (X '' Aᶜ))
      (subset_convexHull ℝ _ ⟨1, by simp [A], rfl⟩)
      (subset_convexHull ℝ _ ⟨3, by simp [A], rfl⟩)
      (by norm_num) (by norm_num) (by norm_num)
  have hK_ne : (convexHull ℝ (X '' A) ∩ convexHull ℝ (X '' Aᶜ)).Nonempty := ⟨p, hp_A, hp_Ac⟩
  let H : Set (EuclideanSpace ℝ (Fin 2)) := {z | (1 / 5 : ℝ) ≤ ⟪z, e0 + e1⟫_ℝ}
  have hH_conv : Convex ℝ H := by
    intro u hu v hv a b ha hb hab
    change (1 / 5 : ℝ) ≤ ⟪a • u + b • v, e0 + e1⟫_ℝ
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    have hu' : (1 / 5 : ℝ) ≤ ⟪u, e0 + e1⟫_ℝ := hu
    have hv' : (1 / 5 : ℝ) ≤ ⟪v, e0 + e1⟫_ℝ := hv
    nlinarith
  have hXA_sub : convexHull ℝ (X '' A) ⊆ H := by
    refine convexHull_min ?_ hH_conv
    rintro _ ⟨i, hi, rfl⟩
    change (1 / 5 : ℝ) ≤ ⟪X i, e0 + e1⟫_ℝ
    simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl
    · change (1 / 5 : ℝ) ≤ ⟪e0, e0 + e1⟫_ℝ
      rw [inner_add_right, he00, he01]
      norm_num
    · change (1 / 5 : ℝ) ≤ ⟪(-3 / 5 : ℝ) • e0 + (4 / 5 : ℝ) • e1, e0 + e1⟫_ℝ
      simp only [inner_add_left, inner_add_right, inner_smul_left, conj_trivial,
        he00, he01, he10, he11]
      norm_num
  have hK_zero : (0 : EuclideanSpace ℝ (Fin 2)) ∉
      convexHull ℝ (X '' A) ∩ convexHull ℝ (X '' Aᶜ) := by
    rintro ⟨h0A, _⟩
    have h0H : (1 / 5 : ℝ) ≤ ⟪(0 : EuclideanSpace ℝ (Fin 2)), e0 + e1⟫_ℝ := hXA_sub h0A
    rw [inner_zero_left] at h0H
    norm_num at h0H
  exact ⟨X, A, hX, hA_ne, hAc_ne, hK_ne, hK_zero,
    convex_inter_avoids_zero_imp_softmaxSep_lt_one hX hK_ne hK_zero⟩

/-- Unconditional non-degenerate witness for `pos_sphericalMaxInner_imp_softmaxSep_lt_one` in
$(d, n) = (2, 4)$: a 4-point spherical configuration on $S^1 \subset \mathbb{R}^2$ with
$\alpha(X) > 0$ and $\delta(X) < 1$. -/
theorem exists_witness_pos_sphericalMaxInner :
    ∃ X : Fin 4 → EuclideanSpace ℝ (Fin 2),
      IsSphericalConfig X ∧ 0 < sphericalMaxInner X ∧ softmaxSep X < 1 := by
  obtain ⟨X, _, hX, _, _, _, _, hsep⟩ := exists_witness_convex_inter_avoids_zero
  have hnonneg : 0 ≤ sphericalMaxInner X :=
    (rankin_orthoplex_bound (by norm_num : 2 ≤ 2) (by norm_num : 2 + 2 ≤ 4)).1 X hX
  have hne : sphericalMaxInner X ≠ 0 := by
    intro h0
    have h1 : softmaxSep X = 1 :=
      (softmaxSep_eq_one_iff (by norm_num : 2 ≤ 2) (by norm_num : 2 + 2 ≤ 4) hX).mpr h0
    linarith
  exact ⟨X, hX, lt_of_le_of_ne hnonneg hne.symm, hsep⟩

/-- For every integer `2 ≤ d`, the `2d`-vertex cross-polytope configuration
`InnerProductGeometry.crossPolytopeCode d` is both a softmax code and a spherical code. -/
theorem crossPolytopeCode_isSoftmaxCode_and_isSphericalCodeMin {d : ℕ} (hd : 2 ≤ d) :
    IsSoftmaxCode (InnerProductGeometry.crossPolytopeCode d) ∧
      IsSphericalCodeMin (InnerProductGeometry.crossPolytopeCode d) := by
  let X := InnerProductGeometry.crossPolytopeCode d
  have hcp := InnerProductGeometry.isSphericalCode_crossPolytopeCode d
  have hX : IsSphericalConfig X := fun j ↦ hcp.norm_eq_one j
  have hle0 : sphericalMaxInner X ≤ 0 := by
    have hle :=
      (sphericalMaxInner_le_cos_iff_isSphericalCode (by omega) hX (Real.pi / 2)).mpr hcp
    rwa [Real.cos_pi_div_two] at hle
  have hα0 : sphericalMaxInner X = 0 :=
    le_antisymm hle0 ((rankin_orthoplex_bound hd (by omega)).1 X hX)
  have hmin : IsSphericalCodeMin X := ⟨hX, fun Y hY ↦ by
    rw [hα0]
    exact (rankin_orthoplex_bound hd (by omega)).1 Y hY⟩
  exact ⟨(isSoftmaxCode_iff_isSphericalCodeMin hd (by omega) le_rfl X).mpr hmin, hmin⟩

/-- Unconditional non-degenerate witness for `isSoftmaxCode_iff_isSphericalCodeMin` in
$(d, n) = (2, 4)$: the 4-vertex cross-polytope `InnerProductGeometry.crossPolytopeCode 2` on $S^1$
is simultaneously a softmax code and a spherical code. -/
theorem exists_softmaxCode_and_sphericalCodeMin :
    ∃ X : Fin 4 → EuclideanSpace ℝ (Fin 2),
      IsSoftmaxCode X ∧ IsSphericalCodeMin X :=
  ⟨InnerProductGeometry.crossPolytopeCode 2,
    crossPolytopeCode_isSoftmaxCode_and_isSphericalCodeMin (by norm_num)⟩

end

end Papers.arxiv_2603_20587
