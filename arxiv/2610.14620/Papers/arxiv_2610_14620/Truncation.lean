module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Hajlasz, Christopher Musco,
   Jonathan Weare, Robert J. Webber, "Dimension-independent eigenvalue approximation for sparse
   matrices", arXiv:2610.14620, https://arxiv.org/abs/2610.14620. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Optimization.FirstOrder.HardThresholding.Basic
public import Papers.arxiv_2610_14620.Defs

/-!
# Hard-Thresholding Truncation and Best $k$-Term $\ell^2$ Approximation

Hard-thresholding operator `ψ_m`, predicate `IsTopKTruncation` (built on
`Matrix.IsTopMagnitudeSupport` from `PaperLib`), deterministic realization `topKTruncate`,
best $k$-term $\ell^2$ squared approximation error `bestSparseApproxSq`, and the minimum
compressibility index `minCompressibilityIndex` used in `arXiv:2610.14620`.

## Main declarations

- `IsTopKTruncation`, `isTopKTruncation_def`, `topKTruncate`, `isTopKTruncation_topKTruncate`.
- `IsTopKTruncation.eq_self_of_card_le`, `IsTopKTruncation.vecNnz_le`,
  `IsTopKTruncation.ne_zero_of_norm_eq_one`, `IsTopKTruncation.smul_pos`.
- `bestSparseApproxSq`, `bestSparseApproxSq_def`,
  `bestSparseApproxSq_eq_norm_sub_sq_of_isTopKTruncation`, `exists_min_bestSparseApproxSq`.
- `minCompressibilityIndex`, `bestSparseApproxSq_minCompressibilityIndex_le`,
  `one_le_minCompressibilityIndex`.
- Real-case `PaperLib` bridges: `isTopKTruncation_real_iff`, `bestSparseApproxSq_real_eq`.

## Source correspondence

- `paper.tex` (`arXiv:2610.14620`):
  - Section 2.2 (`eq:deterministic`, `thm:main_thm`, L265--294) and Section 5 (`Step 1`, L875--962).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_14620

open scoped InnerProductSpace

section Truncation

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- `z` is a valid `m`-sparse hard-thresholding truncation `ψ_m(y)` of `y`: it retains `min m n`
entries of `y` of largest magnitude (breaking ties arbitrarily) and sets the rest to zero. -/
def IsTopKTruncation (m : ℕ) (y z : EuclideanSpace 𝕜 ι) : Prop :=
  ∃ S : Finset ι, Matrix.IsTopMagnitudeSupport m (fun i ↦ ‖y.ofLp i‖) S ∧
    (∀ i ∈ S, z.ofLp i = y.ofLp i) ∧
    (∀ i ∉ S, z.ofLp i = 0)

/-- Definitional expansion of `IsTopKTruncation`. -/
theorem isTopKTruncation_def (m : ℕ) (y z : EuclideanSpace 𝕜 ι) :
    IsTopKTruncation m y z ↔
      ∃ S : Finset ι, S.card = min m (Fintype.card ι) ∧
        (∀ i ∈ S, ∀ j ∉ S, ‖y.ofLp j‖ ≤ ‖y.ofLp i‖) ∧
        (∀ i ∈ S, z.ofLp i = y.ofLp i) ∧
        (∀ i ∉ S, z.ofLp i = 0) := by
  simp only [IsTopKTruncation, Matrix.isTopMagnitudeSupport_iff, abs_norm, and_assoc]

/-- Concrete deterministic realization of `ψ_m(y)` keeping the `min m n` largest-magnitude
coordinates of `y` (breaking ties using the canonical `Tuple.sort` permutation). -/
noncomputable def topKTruncate [DecidableEq ι] (m : ℕ) (y : EuclideanSpace 𝕜 ι) :
    EuclideanSpace 𝕜 ι :=
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f : Fin (Fintype.card ι) → ℝ := fun k ↦ -‖y.ofLp (e k)‖
  let σ := Tuple.sort f
  let kept : Finset ι :=
    (Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ (k : ℕ) < m).image fun k ↦ e (σ k)
  WithLp.toLp 2 fun i : ι ↦ if i ∈ kept then y.ofLp i else 0

/-- Any `IsTopKTruncation` leaves `y` unchanged when `Fintype.card ι ≤ m`. -/
theorem IsTopKTruncation.eq_self_of_card_le {m : ℕ} {y z : EuclideanSpace 𝕜 ι}
    (hz : IsTopKTruncation m y z) (hm : Fintype.card ι ≤ m) : z = y := by
  rw [isTopKTruncation_def] at hz
  rcases hz with ⟨S, hcard, -, hmem, -⟩
  rw [min_eq_right hm] at hcard
  have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S hcard
  ext i
  exact hmem i (hSuniv ▸ Finset.mem_univ i)

/-- The canonical `topKTruncate m y` satisfies `IsTopKTruncation m y (topKTruncate m y)`. -/
theorem isTopKTruncation_topKTruncate [DecidableEq ι] (m : ℕ) (y : EuclideanSpace 𝕜 ι) :
    IsTopKTruncation m y (topKTruncate m y) := by
  classical
  rw [isTopKTruncation_def]
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f : Fin (Fintype.card ι) → ℝ := fun k ↦ -‖y.ofLp (e k)‖
  let σ := Tuple.sort f
  let K : Finset (Fin (Fintype.card ι)) :=
    Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ (k : ℕ) < m
  let kept : Finset ι := K.image fun k ↦ e (σ k)
  have hinj : Function.Injective (fun k ↦ e (σ k)) := e.injective.comp σ.injective
  refine ⟨kept, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    have hbi : K.card = (Finset.univ.filter (fun k : Fin (Fintype.card ι) ↦
        (k : ℕ) < min m (Fintype.card ι))).card := by
      congr 1; ext k; simp [K, lt_min_iff]
    rw [hbi]
    let g : Fin (min m (Fintype.card ι)) → Fin (Fintype.card ι) := Fin.castLE (min_le_right _ _)
    have himg : Finset.univ.filter (fun k : Fin (Fintype.card ι) ↦
        (k : ℕ) < min m (Fintype.card ι)) = Finset.univ.image g := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hk ↦ ⟨⟨k.1, hk⟩, rfl⟩, ?_⟩
      rintro ⟨r, hr⟩
      exact hr ▸ r.2
    rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]
  · intro i hi j hj
    rcases Finset.mem_image.mp hi with ⟨ki, hki, rfl⟩
    have hj_pre : ∃ kj : Fin (Fintype.card ι), e (σ kj) = j :=
      ⟨σ.symm (e.symm j), by simp⟩
    rcases hj_pre with ⟨kj, rfl⟩
    have hki_lt : (ki : ℕ) < m := (Finset.mem_filter.mp hki).2
    have hkj_not : ¬ (kj : ℕ) < m := fun hlt ↦
      hj (Finset.mem_image.mpr ⟨kj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
    have hle : ki ≤ kj := Fin.le_def.mpr (by omega)
    have hmono := Tuple.monotone_sort f hle
    simp only [Function.comp_apply, f] at hmono
    exact neg_le_neg_iff.mp hmono
  · intro i hi
    change (if i ∈ kept then y.ofLp i else 0) = y.ofLp i
    simp [hi]
  · intro i hi
    change (if i ∈ kept then y.ofLp i else 0) = 0
    simp [hi]

/-- Any `m`-truncation has at most `m` nonzero entries. -/
theorem IsTopKTruncation.vecNnz_le {m : ℕ} {y z : EuclideanSpace 𝕜 ι}
    (hz : IsTopKTruncation m y z) : vecNnz z ≤ m := by
  rw [isTopKTruncation_def] at hz
  rcases hz with ⟨S, hcard, -, -, hnot⟩
  have hsub : vecSupport z ⊆ S := by
    intro i hi
    by_contra hnot_i
    rw [mem_vecSupport_iff, hnot i hnot_i] at hi
    exact hi rfl
  rw [vecNnz_def]
  exact (Finset.card_le_card hsub).trans (hcard ▸ min_le_left _ _)

/-- A unit vector truncated with `1 ≤ m` remains nonzero. -/
theorem IsTopKTruncation.ne_zero_of_norm_eq_one {m : ℕ} (hm : 1 ≤ m)
    {y z : EuclideanSpace 𝕜 ι} (hy : ‖y‖ = 1) (hz : IsTopKTruncation m y z) : z ≠ 0 := by
  rw [isTopKTruncation_def] at hz
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hy
    exact zero_ne_one hy
  have hne_coord : ∃ j : ι, y.ofLp j ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hy_ne (WithLp.ofLp_injective 2 (funext hnone))
  rcases hne_coord with ⟨j, hj⟩
  rcases hz with ⟨S, hcard, hmax, hmem, -⟩
  have hpos_card : 0 < S.card := by
    rw [hcard]
    have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
    exact lt_min hm hcard_pos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos_card
  intro hz0
  have hzi : z.ofLp i = 0 := by simp [hz0]
  have hyi : y.ofLp i = 0 := (hmem i hi).symm.trans hzi
  by_cases hjS : j ∈ S
  · have hzj : z.ofLp j = 0 := by simp [hz0]
    exact hj ((hmem j hjS).symm.trans hzj)
  · have hle := hmax i hi j hjS
    rw [hyi, norm_zero] at hle
    exact hj (norm_le_zero_iff.mp hle)

/-- Positive scaling preserves `IsTopKTruncation`. -/
theorem IsTopKTruncation.smul_pos {m : ℕ} {c : ℝ} (hc : 0 < c) {y z : EuclideanSpace 𝕜 ι}
    (hz : IsTopKTruncation m y z) :
    IsTopKTruncation m ((c : 𝕜) • y) ((c : 𝕜) • z) := by
  rw [isTopKTruncation_def] at hz ⊢
  rcases hz with ⟨S, hcard, hmax, hmem, hnot⟩
  refine ⟨S, hcard, ?_, ?_, ?_⟩
  · intro i hi j hj
    simp only [PiLp.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (hmax i hi j hj) hc.le
  · intro i hi
    simp [hmem i hi]
  · intro i hi
    simp [hnot i hi]

/-- The best `k`-term `ℓ²` approximation error squared `min_{nnz(w) ≤ k} ‖v - w‖^2`. -/
noncomputable def bestSparseApproxSq (v : EuclideanSpace 𝕜 ι) (k : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ w : EuclideanSpace 𝕜 ι, vecNnz w ≤ k ∧ r = ‖v - w‖ ^ 2}

/-- Definitional expansion of `bestSparseApproxSq`. -/
theorem bestSparseApproxSq_def (v : EuclideanSpace 𝕜 ι) (k : ℕ) :
    bestSparseApproxSq v k =
      sInf {r : ℝ | ∃ w : EuclideanSpace 𝕜 ι, vecNnz w ≤ k ∧ r = ‖v - w‖ ^ 2} := by
  rfl

/-- Any `k`-sparse vector gives an upper bound on `bestSparseApproxSq`. -/
theorem bestSparseApproxSq_le_norm_sub_sq {v w : EuclideanSpace 𝕜 ι} {k : ℕ}
    (hw : vecNnz w ≤ k) : bestSparseApproxSq v k ≤ ‖v - w‖ ^ 2 :=
  csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ sq_nonneg _⟩ ⟨w, hw, rfl⟩

/-- `0 ≤ bestSparseApproxSq v k`. -/
theorem bestSparseApproxSq_nonneg (v : EuclideanSpace 𝕜 ι) (k : ℕ) :
    0 ≤ bestSparseApproxSq v k :=
  le_csInf ⟨‖v‖ ^ 2, ⟨0, by simp⟩⟩ fun _ ⟨_, _, hr⟩ ↦ hr ▸ sq_nonneg _

/-- `bestSparseApproxSq v 0 = ‖v‖ ^ 2`. -/
@[simp, grind =]
theorem bestSparseApproxSq_zero (v : EuclideanSpace 𝕜 ι) :
    bestSparseApproxSq v 0 = ‖v‖ ^ 2 := by
  refine le_antisymm ?_ ?_
  · simpa using bestSparseApproxSq_le_norm_sub_sq (v := v) (w := 0) (k := 0) (by simp)
  · refine le_csInf ⟨‖v‖ ^ 2, ⟨0, by simp⟩⟩ ?_
    rintro r ⟨w, hw0, rfl⟩
    have hw : w = 0 := (vecNnz_eq_zero_iff w).mp (Nat.eq_zero_of_le_zero hw0)
    simp [hw]

/-- `bestSparseApproxSq v k = 0` whenever `Fintype.card ι ≤ k`. -/
theorem bestSparseApproxSq_eq_zero_of_card_le (v : EuclideanSpace 𝕜 ι) {k : ℕ}
    (hk : Fintype.card ι ≤ k) : bestSparseApproxSq v k = 0 := by
  refine le_antisymm ?_ (bestSparseApproxSq_nonneg v k)
  calc
    bestSparseApproxSq v k ≤ ‖v - v‖ ^ 2 :=
      bestSparseApproxSq_le_norm_sub_sq ((vecNnz_le_card v).trans hk)
    _ = 0 := by simp

/-- `bestSparseApproxSq v` is antitone in `k`. -/
theorem bestSparseApproxSq_antitone (v : EuclideanSpace 𝕜 ι) :
    Antitone (bestSparseApproxSq v) := by
  intro k₁ k₂ hk
  refine le_csInf ⟨‖v‖ ^ 2, ⟨0, by simp⟩⟩ ?_
  rintro r ⟨w, hw, rfl⟩
  exact bestSparseApproxSq_le_norm_sub_sq (hw.trans hk)

/-- Any `k`-truncation achieves the minimum `bestSparseApproxSq v k`. -/
theorem bestSparseApproxSq_eq_norm_sub_sq_of_isTopKTruncation {v z : EuclideanSpace 𝕜 ι}
    {k : ℕ} (hz : IsTopKTruncation k v z) : bestSparseApproxSq v k = ‖v - z‖ ^ 2 := by
  classical
  refine le_antisymm (bestSparseApproxSq_le_norm_sub_sq hz.vecNnz_le) ?_
  rw [isTopKTruncation_def] at hz
  rcases hz with ⟨S, hcard, hmax, hmem, hnot⟩
  refine le_csInf ⟨‖v‖ ^ 2, ⟨0, by simp⟩⟩ ?_
  rintro r ⟨w, hw, rfl⟩
  rw [vecNnz_def] at hw
  let T : Finset ι := vecSupport w
  have hTcard : T.card ≤ k := hw
  have hnorm_vz : ‖v - z‖ ^ 2 = ∑ i ∈ Sᶜ, ‖v.ofLp i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_add_sum_compl S]
    have hzS : ∑ i ∈ S, ‖(v - z).ofLp i‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp [hmem i hi]
    have hzSc : ∑ i ∈ Sᶜ, ‖(v - z).ofLp i‖ ^ 2 = ∑ i ∈ Sᶜ, ‖v.ofLp i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiS : i ∉ S := Finset.mem_compl.mp hi
      simp [hnot i hiS]
    rw [hzS, zero_add, hzSc]
  have hnorm_vw : ∑ i ∈ Tᶜ, ‖v.ofLp i‖ ^ 2 ≤ ‖v - w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_sum_compl T]
    have hTc : ∑ i ∈ Tᶜ, ‖(v - w).ofLp i‖ ^ 2 = ∑ i ∈ Tᶜ, ‖v.ofLp i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiT : i ∉ T := Finset.mem_compl.mp hi
      have hwi : w.ofLp i = 0 := by
        by_contra hne
        exact hiT ((mem_vecSupport_iff w i).mpr hne)
      simp [hwi]
    rw [hTc]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  suffices hsum : ∑ i ∈ T, ‖v.ofLp i‖ ^ 2 ≤ ∑ i ∈ S, ‖v.ofLp i‖ ^ 2 by
    have hv_splitS : ∑ i : ι, ‖v.ofLp i‖ ^ 2 =
        ∑ i ∈ S, ‖v.ofLp i‖ ^ 2 + ∑ i ∈ Sᶜ, ‖v.ofLp i‖ ^ 2 :=
      (Finset.sum_add_sum_compl S _).symm
    have hv_splitT : ∑ i : ι, ‖v.ofLp i‖ ^ 2 =
        ∑ i ∈ T, ‖v.ofLp i‖ ^ 2 + ∑ i ∈ Tᶜ, ‖v.ofLp i‖ ^ 2 :=
      (Finset.sum_add_sum_compl T _).symm
    linarith
  by_cases hk : Fintype.card ι ≤ k
  · rw [min_eq_right hk] at hcard
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S hcard
    rw [hSuniv]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  · have hlt : k < Fintype.card ι := Nat.lt_of_not_le hk
    rw [min_eq_left hlt.le] at hcard
    by_cases hST : (S \ T).Nonempty
    · have hcard_le : (T \ S).card ≤ (S \ T).card := by
        have h1 : (T \ S).card + (T ∩ S).card = T.card := Finset.card_sdiff_add_card_inter T S
        have h2 : (S \ T).card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
        have hinter : (T ∩ S).card = (S ∩ T).card := by rw [Finset.inter_comm]
        omega
      obtain ⟨i₀, hi₀S_notT, hi₀min⟩ :=
        Finset.exists_min_image (S \ T) (fun i ↦ ‖v.ofLp i‖ ^ 2) hST
      have hi₀S : i₀ ∈ S := (Finset.mem_sdiff.mp hi₀S_notT).1
      have hTS_le : ∑ j ∈ T \ S, ‖v.ofLp j‖ ^ 2 ≤ (T \ S).card • (‖v.ofLp i₀‖ ^ 2) := by
        refine Finset.sum_le_card_nsmul _ _ _ fun j hj ↦ ?_
        have hjnotS : j ∉ S := (Finset.mem_sdiff.mp hj).2
        exact sq_le_sq' (by linarith [norm_nonneg (v.ofLp i₀), norm_nonneg (v.ofLp j)])
          (hmax i₀ hi₀S j hjnotS)
      have hST_ge : (S \ T).card • (‖v.ofLp i₀‖ ^ 2) ≤ ∑ i ∈ S \ T, ‖v.ofLp i‖ ^ 2 :=
        Finset.card_nsmul_le_sum _ _ _ fun i hi ↦ hi₀min i hi
      have hTS_ST : ∑ j ∈ T \ S, ‖v.ofLp j‖ ^ 2 ≤ ∑ i ∈ S \ T, ‖v.ofLp i‖ ^ 2 :=
        hTS_le.trans ((nsmul_le_nsmul_left (sq_nonneg _) hcard_le).trans hST_ge)
      have hsplitT : ∑ i ∈ T, ‖v.ofLp i‖ ^ 2 =
          ∑ i ∈ T ∩ S, ‖v.ofLp i‖ ^ 2 + ∑ i ∈ T \ S, ‖v.ofLp i‖ ^ 2 := by
        have hdisj : Disjoint (T ∩ S) (T \ S) := Finset.disjoint_left.mpr fun _ hx hy ↦
          (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).2
        have hun : T = (T ∩ S) ∪ (T \ S) := by ext x; simp
        conv_lhs => rw [hun]
        exact Finset.sum_union hdisj
      have hsplitS : ∑ i ∈ S, ‖v.ofLp i‖ ^ 2 =
          ∑ i ∈ S ∩ T, ‖v.ofLp i‖ ^ 2 + ∑ i ∈ S \ T, ‖v.ofLp i‖ ^ 2 := by
        have hdisj : Disjoint (S ∩ T) (S \ T) := Finset.disjoint_left.mpr fun _ hx hy ↦
          (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).2
        have hun : S = (S ∩ T) ∪ (S \ T) := by ext x; simp
        conv_lhs => rw [hun]
        exact Finset.sum_union hdisj
      rw [hsplitT, hsplitS, Finset.inter_comm T S]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hST
      have hSTeq : S = T := Finset.eq_of_subset_of_card_le hST (by omega)
      rw [hSTeq]

/-- The smallest integer `k` such that `bestSparseApproxSq v k ≤ δ`. -/
noncomputable def minCompressibilityIndex (v : EuclideanSpace 𝕜 ι) (δ : ℝ) : ℕ :=
  sInf {k : ℕ | bestSparseApproxSq v k ≤ δ}

/-- Definitional expansion of `minCompressibilityIndex`. -/
theorem minCompressibilityIndex_def (v : EuclideanSpace 𝕜 ι) (δ : ℝ) :
    minCompressibilityIndex v δ = sInf {k : ℕ | bestSparseApproxSq v k ≤ δ} := by
  rfl

/-- When `0 ≤ δ`, `minCompressibilityIndex v δ ≤ Fintype.card ι` and achieves `≤ δ`. -/
theorem bestSparseApproxSq_minCompressibilityIndex_le (v : EuclideanSpace 𝕜 ι) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    bestSparseApproxSq v (minCompressibilityIndex v δ) ≤ δ ∧
      minCompressibilityIndex v δ ≤ Fintype.card ι := by
  have hmem : Fintype.card ι ∈ {k : ℕ | bestSparseApproxSq v k ≤ δ} := by
    simp [bestSparseApproxSq_eq_zero_of_card_le v le_rfl, hδ]
  exact ⟨Nat.sInf_mem ⟨Fintype.card ι, hmem⟩, Nat.sInf_le hmem⟩

/-- If `‖v‖ = 1` and `δ < 1`, then `1 ≤ minCompressibilityIndex v δ`. -/
theorem one_le_minCompressibilityIndex {v : EuclideanSpace 𝕜 ι} (hv : ‖v‖ = 1) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) : 1 ≤ minCompressibilityIndex v δ := by
  by_contra hlt
  have hzero : minCompressibilityIndex v δ = 0 := by omega
  have hle := (bestSparseApproxSq_minCompressibilityIndex_le v hδ0).1
  rw [hzero, bestSparseApproxSq_zero, hv, one_pow] at hle
  linarith

/-- The infimum defining `bestSparseApproxSq v k` is attained by a `k`-sparse minimizer. -/
theorem exists_min_bestSparseApproxSq (v : EuclideanSpace 𝕜 ι) (k : ℕ) :
    ∃ w : EuclideanSpace 𝕜 ι, vecNnz w ≤ k ∧ bestSparseApproxSq v k = ‖v - w‖ ^ 2 ∧
      ∀ w' : EuclideanSpace 𝕜 ι, vecNnz w' ≤ k → ‖v - w‖ ^ 2 ≤ ‖v - w'‖ ^ 2 := by
  classical
  let w := topKTruncate k v
  have hw := isTopKTruncation_topKTruncate k v
  have heq := bestSparseApproxSq_eq_norm_sub_sq_of_isTopKTruncation hw
  refine ⟨w, hw.vecNnz_le, heq, fun w' hw' ↦ ?_⟩
  rw [← heq]
  exact bestSparseApproxSq_le_norm_sub_sq hw'

/-- Real-case bridge to `PaperLib`: `IsTopKTruncation m y z` holds iff `z` restricts `y` to a
top-magnitude support `S` (`Matrix.IsTopMagnitudeSupport`). -/
theorem isTopKTruncation_real_iff [DecidableEq ι] (m : ℕ) (y z : EuclideanSpace ℝ ι) :
    IsTopKTruncation m y z ↔
      ∃ S : Finset ι, Matrix.IsTopMagnitudeSupport m y.ofLp S ∧
        z.ofLp = Matrix.vecRestrict S y.ofLp := by
  constructor
  · rintro ⟨S, hS, hmem, hnot⟩
    refine ⟨S, ?_, ?_⟩
    · simpa [Real.norm_eq_abs] using hS
    · ext i
      rw [Matrix.vecRestrict_apply]
      by_cases hi : i ∈ S
      · simp [hi, hmem i hi]
      · simp [hi, hnot i hi]
  · rintro ⟨S, hS, hz⟩
    refine ⟨S, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simpa [Real.norm_eq_abs] using hS
    · simp [hz, Matrix.vecRestrict_apply, hi]
    · simp [hz, Matrix.vecRestrict_apply, hi]

/-- Real-case bridge to `PaperLib`: `bestSparseApproxSq v k` equals the squared `ℓ²` error of
`Matrix.bestSparseApprox k v.ofLp`. -/
theorem bestSparseApproxSq_real_eq [DecidableEq ι] (v : EuclideanSpace ℝ ι) (k : ℕ) :
    bestSparseApproxSq v k =
      Matrix.vecL2Norm (v.ofLp - Matrix.bestSparseApprox k v.ofLp) ^ 2 := by
  have hS := Classical.choose_spec (Matrix.exists_isTopMagnitudeSupport k v.ofLp)
  let S := Classical.choose (Matrix.exists_isTopMagnitudeSupport k v.ofLp)
  let z : EuclideanSpace ℝ ι := WithLp.toLp 2 (Matrix.bestSparseApprox k v.ofLp)
  have hz_trunc : IsTopKTruncation k v z := by
    rw [isTopKTruncation_real_iff]
    exact ⟨S, hS, Matrix.bestSparseApprox_def k v.ofLp⟩
  rw [bestSparseApproxSq_eq_norm_sub_sq_of_isTopKTruncation hz_trunc, Matrix.sq_vecL2Norm,
    EuclideanSpace.norm_sq_eq]
  simp [z, PaperLib.Matrix.vecL2NormSq, Real.norm_eq_abs, pow_two]

end Truncation

end Papers.arxiv_2610_14620
