module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Schachermayer, Josef Teichmann,
   Valentin Tissot-Daguette, "An Elementary Proof of the Hambly-Lyons Uniqueness Theorem",
   arXiv:2609.12283, https://arxiv.org/abs/2609.12283. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12283.SubintervalTree
public import Papers.arxiv_2609_12283.TreeLikeSignature

/-!
# Hambly–Lyons Uniqueness Theorem, Tree-Like Equivalence, and Benchmarks

This module formalizes Section 5 (`Hambly-Lyons uniqueness theorem`) of Schachermayer, Teichmann,
and Tissot-Daguette (`arXiv:2609.12283`), establishing the full equivalence between trivial total
signature and tree-likeness (`pathSignature_eq_one_iff_isTreeLikePath`), path concatenation and
reversal algebra (`pathConcat`, `pathReverse`), separation of based continuous bounded-variation
paths up to tree-like equivalence (`AreTreeLikeEquiv`, `pathSignature_eq_iff_areTreeLikeEquiv`),
and concrete non-degenerate positive and negative benchmarks in `ℝ²`.

## Main declarations

- `pathSignature_eq_one_iff_isTreeLikePath` (Theorem 5.1): for every continuous
  bounded-variation path `γ : [0, 1] → ℝ^d`, `Sig_{0, 1}(γ) = 1 ↔ IsTreeLikePath γ`.
- `pathConcat`, `pathReverse`, `isContBV_pathConcat`, `isContBV_pathReverse`,
  `pathSignature_pathConcat`, `pathSignature_pathReverse_mul`, `pathSignature_mul_pathReverse`:
  concatenation and time-reversal operations on `unitInterval` paths and their multiplicative
  Chen and inverse laws in `T((ℝ^d))`.
- `AreTreeLikeEquiv`, `pathSignature_eq_iff_areTreeLikeEquiv` (Theorem 5.1 separation corollary):
  two continuous bounded-variation paths `γ₁, γ₂ : [0, 1] → ℝ^d` with `γ₁(0) = γ₂(0)` have
  `Sig_{0, 1}(γ₁) = Sig_{0, 1}(γ₂)` if and only if they are tree-like equivalent.
- `tentSegmentPath`, `unitSquareLoop`, `lineSegmentPath`,
  `areTreeLikeEquiv_lineSegment_concat_tent`: explicit non-degenerate planar bounded-variation paths
  verifying joint hypothesis satisfiability, nontrivial tree-like excursions with trivial signature,
  and non-tree-like loops with nonzero Lévy area.

## Source correspondence

Citing Walter Schachermayer, Josef Teichmann, and Valentin Tissot-Daguette, *An Elementary Proof of
the Hambly--Lyons Uniqueness Theorem* (`arXiv:2609.12283`,
`hambly_lyons_20260528.tex`):
- Section 5, Theorem `\label{thm:main}` (Hambly--Lyons uniqueness and tree-like separation):
  `pathSignature_eq_one_iff_isTreeLikePath`, `pathConcat`, `pathReverse`, `AreTreeLikeEquiv`,
  `pathSignature_eq_iff_areTreeLikeEquiv`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2609_12283

/-! ### Theorem 5.1: Hambly–Lyons uniqueness -/

/-- **Hambly–Lyons uniqueness theorem** (Theorem 5.1): for every continuous
bounded-variation path `γ : [0, 1] → ℝ^d`, the total signature `Sig_{0, 1}(γ) ∈ T((ℝ^d))` equals
the multiplicative unit `1` if and only if `γ` is tree-like. -/
theorem pathSignature_eq_one_iff_isTreeLikePath {d : ℕ}
    {γ : I → EuclideanSpace ℝ (Fin d)} (hγ : IsContBV γ) :
    pathSignature γ 0 1 = 1 ↔ IsTreeLikePath γ :=
  ⟨isTreeLikePath_of_pathSignature_eq_one hγ, pathSignature_eq_one_of_isTreeLikePath hγ⟩

/-! ### Path concatenation, time-reversal, and Chen multiplication -/

/-- Concatenation `γ₁ * γ₂` of two paths on `unitInterval`, traversing `γ₁` on `[0, 1/2]` at
double speed and `γ₂` on `[1/2, 1]` at double speed. -/
noncomputable def pathConcat {E : Type*} (γ₁ γ₂ : I → E) (t : I) : E :=
  if (t : ℝ) ≤ (1 / 2 : ℝ) then
    γ₁ ⟨min (2 * (t : ℝ)) 1, le_min (mul_nonneg zero_le_two t.2.1) zero_le_one, min_le_right _ _⟩
  else
    γ₂ ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩

private lemma pathConcat_of_le {E : Type*} (γ₁ γ₂ : I → E) {t : I}
    (ht : (t : ℝ) ≤ (1 / 2 : ℝ)) :
    pathConcat γ₁ γ₂ t =
      γ₁ ⟨min (2 * (t : ℝ)) 1, le_min (mul_nonneg zero_le_two t.2.1) zero_le_one,
        min_le_right _ _⟩ :=
  ite_eq_left ht

private lemma pathConcat_of_gt {E : Type*} (γ₁ γ₂ : I → E) {t : I}
    (ht : ¬ ((t : ℝ) ≤ (1 / 2 : ℝ))) :
    pathConcat γ₁ γ₂ t =
      γ₂ ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _,
        max_le (by linarith [t.2.2]) zero_le_one⟩ :=
  ite_eq_right ht

/-- Time-reversal `t ↦ γ(1 - t)` of a path on `unitInterval`. -/
def pathReverse {E : Type*} (γ : I → E) (t : I) : E :=
  γ (σ t)

@[simp]
theorem pathConcat_zero {E : Type*} (γ₁ γ₂ : I → E) :
    pathConcat γ₁ γ₂ 0 = γ₁ 0 := by
  rw [pathConcat_of_le γ₁ γ₂ (by norm_num : ((0 : I) : ℝ) ≤ (1 / 2 : ℝ))]
  congr 1; ext; norm_num

@[simp]
theorem pathConcat_one {E : Type*} (γ₁ γ₂ : I → E) :
    pathConcat γ₁ γ₂ 1 = γ₂ 1 := by
  rw [pathConcat_of_gt γ₁ γ₂ (by norm_num : ¬ (((1 : I) : ℝ) ≤ (1 / 2 : ℝ)))]
  congr 1; ext; norm_num

@[simp]
theorem pathReverse_zero {E : Type*} (γ : I → E) :
    pathReverse γ 0 = γ 1 := by
  simp [pathReverse]

@[simp]
theorem pathReverse_one {E : Type*} (γ : I → E) :
    pathReverse γ 1 = γ 0 := by
  simp [pathReverse]

@[simp]
theorem pathReverse_pathReverse {E : Type*} (γ : I → E) :
    pathReverse (pathReverse γ) = γ := by
  funext t
  simp [pathReverse]

@[continuity, fun_prop]
theorem continuous_pathReverse {E : Type*} [TopologicalSpace E] {γ : I → E}
    (hγ : Continuous γ) :
    Continuous (pathReverse γ) :=
  hγ.comp (Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _)

@[continuity, fun_prop]
theorem continuous_pathConcat {E : Type*} [TopologicalSpace E] {γ₁ γ₂ : I → E}
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hjoin : γ₁ 1 = γ₂ 0) :
    Continuous (pathConcat γ₁ γ₂) := by
  let f₁ : I → I := fun t ↦
    ⟨min (2 * (t : ℝ)) 1, le_min (mul_nonneg zero_le_two t.2.1) zero_le_one, min_le_right _ _⟩
  let f₂ : I → I := fun t ↦
    ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩
  have hf₁ : Continuous f₁ := Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val).min continuous_const) _
  have hf₂ : Continuous f₂ := Continuous.subtype_mk
    (((continuous_const.mul continuous_subtype_val).sub continuous_const).max continuous_const) _
  refine Continuous.if_le (hγ₁.comp hf₁) (hγ₂.comp hf₂) continuous_subtype_val continuous_const ?_
  intro t ht
  have h1 : f₁ t = 1 := by ext; simp [f₁, ht]
  have h2 : f₂ t = 0 := by ext; simp [f₂, ht]
  change γ₁ (f₁ t) = γ₂ (f₂ t)
  rw [h1, h2, hjoin]

theorem isContBV_pathReverse {E : Type*} [TopologicalSpace E] [WeakPseudoEMetricSpace E]
    {γ : I → E} (hγ : IsContBV γ) :
    IsContBV (pathReverse γ) := by
  rw [isContBV_iff]
  refine ⟨continuous_pathReverse hγ.continuous, ne_top_of_le_ne_top hγ.boundedVariationOn ?_⟩
  refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
  let v : ℕ → I := fun k ↦ σ (u (n - k))
  have hv : Monotone v := fun j k hjk ↦
    Subtype.mk_le_mk.mpr
      (sub_le_sub_left (Subtype.coe_le_coe.mpr (hu (Nat.sub_le_sub_left hjk n))) 1)
  have hsum :
      ∑ k ∈ Finset.range n, edist (pathReverse γ (u (k + 1))) (pathReverse γ (u k)) =
        ∑ k ∈ Finset.range n, edist (γ (v (k + 1))) (γ (v k)) := by
    rw [← Finset.sum_range_reflect (fun k ↦ edist (pathReverse γ (u (k + 1)))
      (pathReverse γ (u k))) n]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < n := Finset.mem_range.mp hk
    have hidx1 : n - 1 - k + 1 = n - k := by omega
    have hidx2 : n - 1 - k = n - (k + 1) := by omega
    dsimp [v, pathReverse]
    rw [hidx1, hidx2, edist_comm]
  rw [hsum]
  exact eVariationOn.sum_le (f := γ) hv fun _ ↦ Set.mem_univ _

private noncomputable def halfUnit : I := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def leftHalfParam (u : I) : I :=
  ⟨(u : ℝ) / 2, div_nonneg u.2.1 zero_le_two, by linarith [u.2.2]⟩

private noncomputable def rightHalfParam (u : I) : I :=
  ⟨1 / 2 + (u : ℝ) / 2,
    add_nonneg (by norm_num) (div_nonneg u.2.1 zero_le_two), by linarith [u.2.2]⟩

private lemma pathConcat_comp_leftHalfParam {E : Type*} (γ₁ γ₂ : I → E) (u : I) :
    pathConcat γ₁ γ₂ (leftHalfParam u) = γ₁ u := by
  have hle : ((leftHalfParam u : I) : ℝ) ≤ (1 / 2 : ℝ) := by
    dsimp [leftHalfParam]; linarith [u.2.2]
  rw [pathConcat_of_le γ₁ γ₂ hle]
  congr 1; ext
  dsimp [leftHalfParam]
  have h2u : 2 * ((u : ℝ) / 2) = (u : ℝ) := by ring
  rw [h2u, min_eq_left u.2.2]

private lemma pathConcat_comp_rightHalfParam {E : Type*} {γ₁ γ₂ : I → E}
    (hjoin : γ₁ 1 = γ₂ 0) (u : I) :
    pathConcat γ₁ γ₂ (rightHalfParam u) = γ₂ u := by
  by_cases hu0 : (u : ℝ) = 0
  · have hu : u = 0 := Subtype.ext hu0
    subst hu
    have hle : ((rightHalfParam 0 : I) : ℝ) ≤ (1 / 2 : ℝ) := by
      dsimp [rightHalfParam]; norm_num
    rw [pathConcat_of_le γ₁ γ₂ hle]
    have h1 :
        (⟨min (2 * ((rightHalfParam 0 : I) : ℝ)) 1,
          le_min (mul_nonneg zero_le_two (rightHalfParam 0).2.1) zero_le_one,
          min_le_right _ _⟩ : I) = 1 := by
      ext; dsimp [rightHalfParam]; norm_num
    rw [h1, hjoin]
  · have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu0)
    have hgt : ¬ (((rightHalfParam u : I) : ℝ) ≤ (1 / 2 : ℝ)) := by
      dsimp [rightHalfParam]; linarith
    rw [pathConcat_of_gt γ₁ γ₂ hgt]
    congr 1; ext
    dsimp [rightHalfParam]
    have h2u : 2 * (1 / 2 + (u : ℝ) / 2) - 1 = (u : ℝ) := by ring
    rw [h2u, max_eq_left u.2.1]

theorem isContBV_pathConcat {E : Type*} [TopologicalSpace E] [WeakPseudoEMetricSpace E]
    {γ₁ γ₂ : I → E} (hγ₁ : IsContBV γ₁) (hγ₂ : IsContBV γ₂) (hjoin : γ₁ 1 = γ₂ 0) :
    IsContBV (pathConcat γ₁ γ₂) := by
  rw [isContBV_iff]
  refine ⟨continuous_pathConcat hγ₁.continuous hγ₂.continuous hjoin, ?_⟩
  let η : ℝ → E := Set.IccExtend zero_le_one (pathConcat γ₁ γ₂)
  have hη_left : BoundedVariationOn η (Set.Icc 0 (1 / 2)) := by
    refine ne_top_of_le_ne_top hγ₁.boundedVariationOn (iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_)
    let v : ℕ → I := fun k ↦ ⟨min (2 * u k) 1,
      le_min (mul_nonneg zero_le_two (hus k).1) zero_le_one, min_le_right _ _⟩
    have hv : Monotone v := fun j k hjk ↦
      Subtype.mk_le_mk.mpr (min_le_min_right 1 (mul_le_mul_of_nonneg_left (hu hjk) zero_le_two))
    have hsum : ∑ k ∈ Finset.range n, edist (η (u (k + 1))) (η (u k)) =
        ∑ k ∈ Finset.range n, edist (γ₁ (v (k + 1))) (γ₁ (v k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : u (k + 1) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(hus (k + 1)).1, (hus (k + 1)).2.trans (by norm_num)⟩
      have hk0 : u k ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(hus k).1, (hus k).2.trans (by norm_num)⟩
      dsimp [η]
      rw [Set.IccExtend_of_mem zero_le_one _ hk1, Set.IccExtend_of_mem zero_le_one _ hk0]
      exact congrArg₂ edist
        (pathConcat_of_le γ₁ γ₂ (hus (k + 1)).2)
        (pathConcat_of_le γ₁ γ₂ (hus k).2)
    rw [hsum]
    exact eVariationOn.sum_le (f := γ₁) hv fun _ ↦ Set.mem_univ _
  have hη_right : BoundedVariationOn η (Set.Icc (1 / 2) 1) := by
    refine ne_top_of_le_ne_top hγ₂.boundedVariationOn (iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_)
    let v : ℕ → I := fun k ↦ ⟨max (2 * u k - 1) 0, le_max_right _ _,
      max_le (by linarith [(hus k).2]) zero_le_one⟩
    have hv : Monotone v := fun j k hjk ↦
      Subtype.mk_le_mk.mpr (max_le_max_right 0
        (sub_le_sub_right (mul_le_mul_of_nonneg_left (hu hjk) zero_le_two) 1))
    have hsum : ∑ k ∈ Finset.range n, edist (η (u (k + 1))) (η (u k)) =
        ∑ k ∈ Finset.range n, edist (γ₂ (v (k + 1))) (γ₂ (v k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : u (k + 1) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(by linarith [(hus (k + 1)).1]), (hus (k + 1)).2⟩
      have hk0 : u k ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(by linarith [(hus k).1]), (hus k).2⟩
      dsimp [η]
      rw [Set.IccExtend_of_mem zero_le_one _ hk1, Set.IccExtend_of_mem zero_le_one _ hk0]
      have heq1 : pathConcat γ₁ γ₂ ⟨u (k + 1), hk1⟩ = γ₂ (v (k + 1)) := by
        by_cases hhalf : u (k + 1) ≤ 1 / 2
        · have heq_half : u (k + 1) = 1 / 2 := le_antisymm hhalf (hus (k + 1)).1
          rw [pathConcat_of_le γ₁ γ₂ hhalf]
          have h1 :
              (⟨min (2 * u (k + 1)) 1,
                le_min (mul_nonneg zero_le_two hk1.1) zero_le_one,
                min_le_right _ _⟩ : I) = 1 := by
            ext; simp [heq_half]
          have hv0 : v (k + 1) = 0 := by ext; simp [v, heq_half]
          rw [h1, hv0, hjoin]
        · exact pathConcat_of_gt γ₁ γ₂ hhalf
      have heq0 : pathConcat γ₁ γ₂ ⟨u k, hk0⟩ = γ₂ (v k) := by
        by_cases hhalf : u k ≤ 1 / 2
        · have heq_half : u k = 1 / 2 := le_antisymm hhalf (hus k).1
          rw [pathConcat_of_le γ₁ γ₂ hhalf]
          have h1 :
              (⟨min (2 * u k) 1,
                le_min (mul_nonneg zero_le_two hk0.1) zero_le_one,
                min_le_right _ _⟩ : I) = 1 := by
            ext; simp [heq_half]
          have hv0 : v k = 0 := by ext; simp [v, heq_half]
          rw [h1, hv0, hjoin]
        · exact pathConcat_of_gt γ₁ γ₂ hhalf
      rw [heq1, heq0]
    rw [hsum]
    exact eVariationOn.sum_le (f := γ₂) hv fun _ ↦ Set.mem_univ _
  have hη_tot : BoundedVariationOn η (Set.Icc 0 1) := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hη_left, hη_right⟩)
      (iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_)
    let uL : ℕ → ℝ := fun k ↦ min (u k) (1 / 2)
    let uR : ℕ → ℝ := fun k ↦ max (u k) (1 / 2)
    have huL_mono : Monotone uL := fun _ _ hjk ↦ min_le_min_right _ (hu hjk)
    have huR_mono : Monotone uR := fun _ _ hjk ↦ max_le_max_right _ (hu hjk)
    have huL_mem : ∀ k, uL k ∈ Set.Icc (0 : ℝ) (1 / 2) := fun k ↦
      ⟨le_min (hus k).1 (by norm_num), min_le_right _ _⟩
    have huR_mem : ∀ k, uR k ∈ Set.Icc (1 / 2) 1 := fun k ↦
      ⟨le_max_right _ _, max_le (hus k).2 (by norm_num)⟩
    have hsplit_step : ∀ k : ℕ,
        edist (η (u (k + 1))) (η (u k)) ≤
          edist (η (uL (k + 1))) (η (uL k)) + edist (η (uR (k + 1))) (η (uR k)) := fun k ↦ by
      have hle : u k ≤ u (k + 1) := hu (Nat.le_succ k)
      by_cases h1 : u (k + 1) ≤ 1 / 2
      · have h0 : u k ≤ 1 / 2 := hle.trans h1
        dsimp only [uL, uR]
        rw [min_eq_left h1, min_eq_left h0, max_eq_right h1, max_eq_right h0, edist_self,
          add_zero]
      · by_cases h0 : 1 / 2 ≤ u k
        · have h1' : 1 / 2 ≤ u (k + 1) := h0.trans hle
          dsimp only [uL, uR]
          rw [min_eq_right h1', min_eq_right h0, max_eq_left h1', max_eq_left h0, edist_self,
            zero_add]
        · have h0' : u k ≤ 1 / 2 := le_of_not_ge h0
          have h1' : 1 / 2 ≤ u (k + 1) := le_of_not_ge h1
          dsimp only [uL, uR]
          rw [min_eq_right h1', min_eq_left h0', max_eq_left h1', max_eq_right h0']
          exact (edist_triangle (η (u (k + 1))) (η (1 / 2)) (η (u k))).trans_eq (add_comm _ _)
    calc ∑ k ∈ Finset.range n, edist (η (u (k + 1))) (η (u k))
      ≤ ∑ k ∈ Finset.range n,
          (edist (η (uL (k + 1))) (η (uL k)) + edist (η (uR (k + 1))) (η (uR k))) :=
          Finset.sum_le_sum fun k _ ↦ hsplit_step k
      _ = (∑ k ∈ Finset.range n, edist (η (uL (k + 1))) (η (uL k))) +
            (∑ k ∈ Finset.range n, edist (η (uR (k + 1))) (η (uR k))) :=
          Finset.sum_add_distrib
      _ ≤ eVariationOn η (Set.Icc 0 (1 / 2)) + eVariationOn η (Set.Icc (1 / 2) 1) :=
          add_le_add (eVariationOn.sum_le huL_mono huL_mem) (eVariationOn.sum_le huR_mono huR_mem)
  refine ne_top_of_le_ne_top hη_tot (iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_)
  have hsum : ∑ k ∈ Finset.range n, edist (pathConcat γ₁ γ₂ (u (k + 1))) (pathConcat γ₁ γ₂ (u k)) =
      ∑ k ∈ Finset.range n, edist (η (u (k + 1))) (η (u k)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      dsimp [η]
      rw [Set.IccExtend_of_mem zero_le_one _ (u (k + 1)).2,
        Set.IccExtend_of_mem zero_le_one _ (u k).2]
  rw [hsum]
  exact eVariationOn.sum_le (f := η) (fun _ _ hij ↦ Subtype.coe_le_coe.mpr (hu hij))
    fun k ↦ (u k).2

/-- **Concatenation multiplicativity of path signatures**: for `γ₁, γ₂` continuous of bounded
variation with `γ₁(1) = γ₂(0)`, `Sig_{0, 1}(γ₁ * γ₂) = Sig_{0, 1}(γ₁) * Sig_{0, 1}(γ₂)`. -/
theorem pathSignature_pathConcat {d : ℕ} {γ₁ γ₂ : I → EuclideanSpace ℝ (Fin d)}
    (hγ₁ : IsContBV γ₁) (hγ₂ : IsContBV γ₂) (hjoin : γ₁ 1 = γ₂ 0) :
    pathSignature (pathConcat γ₁ γ₂) 0 1 =
      pathSignature γ₁ 0 1 * pathSignature γ₂ 0 1 := by
  have hcat := isContBV_pathConcat hγ₁ hγ₂ hjoin
  rw [pathSignature_mul hcat 0 halfUnit 1]
  have hleft : pathSignature (pathConcat γ₁ γ₂) 0 halfUnit = pathSignature γ₁ 0 1 := by
    have h0 : (0 : I) ≤ halfUnit := Subtype.mk_le_mk.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hreparam := pathSignature_comp_reparam hcat h0
      (Continuous.subtype_mk (continuous_subtype_val.div_const 2) _ : Continuous leftHalfParam)
      (fun _ _ hab ↦ Subtype.mk_le_mk.mpr
        (div_le_div_of_nonneg_right (Subtype.coe_le_coe.mpr hab) zero_le_two))
      (by ext; dsimp [leftHalfParam]; norm_num)
      (by ext; dsimp [leftHalfParam, halfUnit])
    have heq : (pathConcat γ₁ γ₂ ∘ fun x : I ↦
        (⟨(x : ℝ) / 2, div_nonneg x.2.1 zero_le_two, by linarith [x.2.2]⟩ : I)) = γ₁ :=
      funext (pathConcat_comp_leftHalfParam γ₁ γ₂)
    rw [← hreparam, heq]
  have hright : pathSignature (pathConcat γ₁ γ₂) halfUnit 1 = pathSignature γ₂ 0 1 := by
    have h1 : halfUnit ≤ (1 : I) := Subtype.mk_le_mk.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1)
    let fR : I → I := fun x ↦
      ⟨1 / 2 + (x : ℝ) / 2, add_nonneg (by norm_num) (div_nonneg x.2.1 zero_le_two),
        by linarith [x.2.2]⟩
    have hfR : Continuous fR :=
      Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.div_const 2)) _
    have hmonoR : Monotone fR := fun a b hab ↦
      Subtype.mk_le_mk.mpr
        (add_le_add_right
          (div_le_div_of_nonneg_right (Subtype.coe_le_coe.mpr hab) zero_le_two) (1 / 2 : ℝ))
    have hreparam := pathSignature_comp_reparam hcat h1 hfR hmonoR
      (by ext; dsimp [fR, halfUnit]; norm_num)
      (by ext; dsimp [fR]; norm_num)
    have heq : pathConcat γ₁ γ₂ ∘ fR = γ₂ :=
      funext (pathConcat_comp_rightHalfParam hjoin)
    rw [← hreparam, heq]
  rw [hleft, hright]

private lemma coe_unitIntervalTent_of_le {t : I} (ht : (t : ℝ) ≤ (1 / 2 : ℝ)) :
    (unitIntervalTent t : ℝ) = 2 * (t : ℝ) := by
  rw [coe_unitIntervalTent]
  exact min_eq_left (by linarith)

private lemma coe_unitIntervalTent_of_gt {t : I} (ht : ¬ ((t : ℝ) ≤ (1 / 2 : ℝ))) :
    (unitIntervalTent t : ℝ) = 2 - 2 * (t : ℝ) := by
  rw [coe_unitIntervalTent]
  exact min_eq_right (by linarith)

/-- Concatenating any continuous path `γ` with its time-reversal `pathReverse γ` yields a
tree-like loop `γ ∘ unitIntervalTent`. -/
theorem isTreeLikePath_pathConcat_pathReverse {E : Type*} [TopologicalSpace E] {γ : I → E}
    (hγ : Continuous γ) :
    IsTreeLikePath (pathConcat γ (pathReverse γ)) := by
  have heq : pathConcat γ (pathReverse γ) = γ ∘ unitIntervalTent := by
    funext t
    dsimp [Function.comp_apply]
    by_cases ht : (t : ℝ) ≤ (1 / 2 : ℝ)
    · rw [pathConcat_of_le γ (pathReverse γ) ht]
      congr 1; ext; dsimp only; rw [coe_unitIntervalTent_of_le ht, min_eq_left (by linarith)]
    · rw [pathConcat_of_gt γ (pathReverse γ) ht, pathReverse]
      congr 1; ext
      rw [unitInterval.coe_symm_eq]; dsimp only
      rw [coe_unitIntervalTent_of_gt ht, max_eq_left (by linarith [t.2.2])]
      ring
  rw [heq]
  exact isTreeLikePath_comp_unitIntervalTent hγ

/-- Left inverse property of `pathReverse` for total path signatures:
`Sig_{0, 1}(γ̄) * Sig_{0, 1}(γ) = 1`. -/
theorem pathSignature_pathReverse_mul {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)}
    (hγ : IsContBV γ) :
    pathSignature (pathReverse γ) 0 1 * pathSignature γ 0 1 = 1 := by
  have hrev := isContBV_pathReverse hγ
  have hjoin : pathReverse γ 1 = γ 0 := pathReverse_one γ
  rw [← pathSignature_pathConcat hrev hγ hjoin]
  have htree : IsTreeLikePath (pathConcat (pathReverse γ) γ) := by
    simpa only [pathReverse_pathReverse] using isTreeLikePath_pathConcat_pathReverse hrev.continuous
  exact pathSignature_eq_one_of_isTreeLikePath (isContBV_pathConcat hrev hγ hjoin) htree

/-- Right inverse property of `pathReverse` for total path signatures:
`Sig_{0, 1}(γ) * Sig_{0, 1}(γ̄) = 1`. -/
theorem pathSignature_mul_pathReverse {d : ℕ} {γ : I → EuclideanSpace ℝ (Fin d)}
    (hγ : IsContBV γ) :
    pathSignature γ 0 1 * pathSignature (pathReverse γ) 0 1 = 1 := by
  have hrev := isContBV_pathReverse hγ
  have hjoin : γ 1 = pathReverse γ 0 := (pathReverse_zero γ).symm
  rw [← pathSignature_pathConcat hγ hrev hjoin]
  exact pathSignature_eq_one_of_isTreeLikePath (isContBV_pathConcat hγ hrev hjoin)
    (isTreeLikePath_pathConcat_pathReverse hγ.continuous)

/-! ### Tree-like equivalence and signature separation (Theorem 5.1 corollary) -/

/-- Two paths `γ₁, γ₂ : [0, 1] → E` are *tree-like equivalent* if they share both endpoints and
the closed loop `γ₁ * γ₂̄` obtained by traversing `γ₁` forward and `γ₂` backward is tree-like. -/
def AreTreeLikeEquiv {E : Type*} [TopologicalSpace E] (γ₁ γ₂ : I → E) : Prop :=
  γ₁ 0 = γ₂ 0 ∧ γ₁ 1 = γ₂ 1 ∧ IsTreeLikePath (pathConcat γ₁ (pathReverse γ₂))

theorem areTreeLikeEquiv_iff {E : Type*} [TopologicalSpace E] (γ₁ γ₂ : I → E) :
    AreTreeLikeEquiv γ₁ γ₂ ↔
      γ₁ 0 = γ₂ 0 ∧ γ₁ 1 = γ₂ 1 ∧ IsTreeLikePath (pathConcat γ₁ (pathReverse γ₂)) :=
  Iff.rfl

theorem AreTreeLikeEquiv.refl {E : Type*} [TopologicalSpace E] {γ : I → E}
    (hγ : Continuous γ) :
    AreTreeLikeEquiv γ γ :=
  ⟨rfl, rfl, isTreeLikePath_pathConcat_pathReverse hγ⟩

theorem AreTreeLikeEquiv.symm {E : Type*} [TopologicalSpace E] {γ₁ γ₂ : I → E}
    (h : AreTreeLikeEquiv γ₁ γ₂) :
    AreTreeLikeEquiv γ₂ γ₁ := by
  refine ⟨h.1.symm, h.2.1.symm, ?_⟩
  have hrev_eq : pathReverse (pathConcat γ₁ (pathReverse γ₂)) = pathConcat γ₂ (pathReverse γ₁) := by
    funext t
    dsimp [pathReverse]
    by_cases ht : (t : ℝ) = (1 / 2 : ℝ)
    · have hst : ((σ t : I) : ℝ) = (1 / 2 : ℝ) := by rw [unitInterval.coe_symm_eq, ht]; ring
      rw [pathConcat_of_le γ₁ (pathReverse γ₂) (le_of_eq hst),
        pathConcat_of_le γ₂ (pathReverse γ₁) (le_of_eq ht)]
      have h1 :
          (⟨min (2 * ((σ t : I) : ℝ)) 1,
            le_min (mul_nonneg zero_le_two (σ t).2.1) zero_le_one,
            min_le_right _ _⟩ : I) = 1 := by
        ext; dsimp only; rw [hst]; norm_num
      have h2 :
          (⟨min (2 * (t : ℝ)) 1,
            le_min (mul_nonneg zero_le_two t.2.1) zero_le_one,
            min_le_right _ _⟩ : I) = 1 := by
        ext; dsimp only; rw [ht]; norm_num
      rw [h1, h2, h.2.1]
    · by_cases hlt : (t : ℝ) < (1 / 2 : ℝ)
      · have hgt : ¬ (((σ t : I) : ℝ) ≤ (1 / 2 : ℝ)) := by
          rw [unitInterval.coe_symm_eq]; linarith
        rw [pathConcat_of_gt γ₁ (pathReverse γ₂) hgt,
          pathConcat_of_le γ₂ (pathReverse γ₁) hlt.le, pathReverse]
        congr 1; ext
        rw [unitInterval.coe_symm_eq]; dsimp only
        rw [unitInterval.coe_symm_eq, max_eq_left (by linarith [t.2.1]), min_eq_left (by linarith)]
        ring
      · have hgt_t : ¬ ((t : ℝ) ≤ (1 / 2 : ℝ)) := fun hle ↦ hlt (lt_of_le_of_ne hle ht)
        have hle_st : ((σ t : I) : ℝ) ≤ (1 / 2 : ℝ) := by
          rw [unitInterval.coe_symm_eq]; linarith [not_lt.mp hlt]
        rw [pathConcat_of_le γ₁ (pathReverse γ₂) hle_st,
          pathConcat_of_gt γ₂ (pathReverse γ₁) hgt_t, pathReverse]
        congr 1; ext
        dsimp only
        rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]; dsimp only
        rw [min_eq_left (by linarith [t.2.2]), max_eq_left (by linarith [not_lt.mp hlt])]
        ring
  rw [← hrev_eq]
  exact h.2.2.symm

/-- **Signature separation modulo tree-like equivalence** (Corollary of Theorem 5.1): two
continuous bounded-variation paths `γ₁, γ₂ : [0, 1] → ℝ^d` with the
same starting point `γ₁(0) = γ₂(0)` have identical total signatures
`Sig_{0, 1}(γ₁) = Sig_{0, 1}(γ₂)` if and only if they are tree-like equivalent. -/
theorem pathSignature_eq_iff_areTreeLikeEquiv {d : ℕ}
    {γ₁ γ₂ : I → EuclideanSpace ℝ (Fin d)}
    (hγ₁ : IsContBV γ₁) (hγ₂ : IsContBV γ₂) (h0 : γ₁ 0 = γ₂ 0) :
    pathSignature γ₁ 0 1 = pathSignature γ₂ 0 1 ↔ AreTreeLikeEquiv γ₁ γ₂ := by
  let b := EuclideanSpace.stdBasis d
  have hrev₂ := isContBV_pathReverse hγ₂
  constructor
  · intro hsig
    have h1 : γ₁ 1 = γ₂ 1 := by
      ext i
      have hc := congrArg (ExtendedTensorAlgebra.wordCoordLinearMap b [i]) hsig
      rw [pathSignature_of_le γ₁ zero_le_one, pathSignature_of_le γ₂ zero_le_one,
        wordCoordLinearMap_pathSignatureLe, wordCoordLinearMap_pathSignatureLe] at hc
      change sigWordLe γ₁ [i] 0 1 = sigWordLe γ₂ [i] 0 1 at hc
      rw [sigWordLe_singleton hγ₁ i zero_le_one, sigWordLe_singleton hγ₂ i zero_le_one,
        coordPath_apply_Icc γ₁ i (Set.right_mem_Icc.mpr zero_le_one),
        coordPath_apply_Icc γ₁ i (Set.left_mem_Icc.mpr zero_le_one),
        coordPath_apply_Icc γ₂ i (Set.right_mem_Icc.mpr zero_le_one),
        coordPath_apply_Icc γ₂ i (Set.left_mem_Icc.mpr zero_le_one)] at hc
      change γ₁ 1 i - γ₁ 0 i = γ₂ 1 i - γ₂ 0 i at hc
      have h0i : γ₁ 0 i = γ₂ 0 i := congrArg (fun p : EuclideanSpace ℝ (Fin d) ↦ p i) h0
      linarith
    have hjoin : γ₁ 1 = pathReverse γ₂ 0 := by rw [pathReverse_zero, h1]
    refine ⟨h0, h1, (pathSignature_eq_one_iff_isTreeLikePath
      (isContBV_pathConcat hγ₁ hrev₂ hjoin)).mp ?_⟩
    rw [pathSignature_pathConcat hγ₁ hrev₂ hjoin, hsig, pathSignature_mul_pathReverse hγ₂]
  · rintro ⟨_, h1, htree⟩
    have hjoin : γ₁ 1 = pathReverse γ₂ 0 := by rw [pathReverse_zero, h1]
    have hcat1 : pathSignature (pathConcat γ₁ (pathReverse γ₂)) 0 1 = 1 :=
      pathSignature_eq_one_of_isTreeLikePath (isContBV_pathConcat hγ₁ hrev₂ hjoin) htree
    rw [pathSignature_pathConcat hγ₁ hrev₂ hjoin] at hcat1
    calc
      pathSignature γ₁ 0 1
        = (pathSignature γ₁ 0 1 * pathSignature (pathReverse γ₂) 0 1) * pathSignature γ₂ 0 1 := by
          rw [mul_assoc, pathSignature_pathReverse_mul hγ₂, mul_one]
      _ = pathSignature γ₂ 0 1 := by rw [hcat1, one_mul]

theorem AreTreeLikeEquiv.trans {d : ℕ} {γ₁ γ₂ γ₃ : I → EuclideanSpace ℝ (Fin d)}
    (hγ₁ : IsContBV γ₁) (hγ₂ : IsContBV γ₂) (hγ₃ : IsContBV γ₃)
    (h12 : AreTreeLikeEquiv γ₁ γ₂) (h23 : AreTreeLikeEquiv γ₂ γ₃) :
    AreTreeLikeEquiv γ₁ γ₃ :=
  (pathSignature_eq_iff_areTreeLikeEquiv hγ₁ hγ₃ (h12.1.trans h23.1)).mp
    (((pathSignature_eq_iff_areTreeLikeEquiv hγ₁ hγ₂ h12.1).mpr h12).trans
      ((pathSignature_eq_iff_areTreeLikeEquiv hγ₂ hγ₃ h23.1).mpr h23))

/-! ### Intended-domain non-vacuity and positive / negative planar benchmarks -/

/-- Straight planar segment `t ↦ (t, 0)` from `(0, 0)` to `(1, 0)`. -/
noncomputable def lineSegmentPath (t : I) : EuclideanSpace ℝ (Fin 2) :=
  ofComplex ⟨(t : ℝ), 0⟩

/-- Non-constant folded tent excursion `t ↦ (unitIntervalTent t, 0)` from `(0, 0)` to `(1, 0)`
and back to `(0, 0)`. -/
noncomputable def tentSegmentPath : I → EuclideanSpace ℝ (Fin 2) :=
  lineSegmentPath ∘ unitIntervalTent

theorem isContBV_lineSegmentPath : IsContBV lineSegmentPath := by
  let ext : ℝ → EuclideanSpace ℝ (Fin 2) := Set.IccExtend zero_le_one lineSegmentPath
  have hext_eq : (fun t : I ↦ ext t) = lineSegmentPath :=
    funext fun t ↦ Set.IccExtend_of_mem zero_le_one lineSegmentPath t.2
  rw [← hext_eq]
  refine IsContBV.of_isContBVOn_Icc (isContBVOn_euclidean_iff.mpr fun i ↦ ?_)
  fin_cases i
  · refine (IsContBVOn.of_lipschitzOnWith LipschitzWith.id.lipschitzOnWith).congr fun t ht ↦ ?_
    dsimp [ext]
    rw [Set.IccExtend_of_mem zero_le_one lineSegmentPath ht]
    simp [lineSegmentPath]
  · refine (IsContBVOn.const (0 : ℝ) 0 1).congr fun t ht ↦ ?_
    dsimp [ext]
    rw [Set.IccExtend_of_mem zero_le_one lineSegmentPath ht]
    simp [lineSegmentPath]

theorem isTreeLikePath_tentSegmentPath : IsTreeLikePath tentSegmentPath :=
  isTreeLikePath_comp_unitIntervalTent
    (continuous_ofComplex.comp (Complex.continuous_ofReal.comp continuous_subtype_val))

theorem isContBV_tentSegmentPath : IsContBV tentSegmentPath := by
  have heq : tentSegmentPath = pathConcat lineSegmentPath (pathReverse lineSegmentPath) := by
    funext t
    dsimp [tentSegmentPath, Function.comp_apply]
    by_cases ht : (t : ℝ) ≤ (1 / 2 : ℝ)
    · rw [pathConcat_of_le lineSegmentPath (pathReverse lineSegmentPath) ht]
      congr 1; ext; dsimp only; rw [coe_unitIntervalTent_of_le ht, min_eq_left (by linarith)]
    · rw [pathConcat_of_gt lineSegmentPath (pathReverse lineSegmentPath) ht, pathReverse]
      congr 1; ext
      rw [unitInterval.coe_symm_eq]; dsimp only
      rw [coe_unitIntervalTent_of_gt ht, max_eq_left (by linarith [t.2.2])]
      ring
  rw [heq]
  exact isContBV_pathConcat isContBV_lineSegmentPath (isContBV_pathReverse isContBV_lineSegmentPath)
    (pathReverse_zero lineSegmentPath).symm

/-- Positive benchmark: `tentSegmentPath` is a non-constant continuous bounded-variation planar
tree-like path whose total signature is `1`. -/
theorem pathSignature_tentSegmentPath_eq_one :
    tentSegmentPath 0 ≠ tentSegmentPath ⟨1 / 2, by norm_num, by norm_num⟩ ∧
    pathSignature tentSegmentPath 0 1 = 1 := by
  refine ⟨fun h ↦ ?_,
    (pathSignature_eq_one_iff_isTreeLikePath isContBV_tentSegmentPath).mpr
      isTreeLikePath_tentSegmentPath⟩
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  simp [tentSegmentPath, lineSegmentPath, coe_unitIntervalTent] at h0
  norm_num at h0

private noncomputable def unitSquareVert : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => ofComplex ⟨0, 0⟩
  | 1 => ofComplex ⟨1, 0⟩
  | 2 => ofComplex ⟨1, 1⟩
  | 3 => ofComplex ⟨0, 1⟩
  | _ => ofComplex ⟨0, 0⟩

/-- Closed counterclockwise unit-square loop `(0,0) → (1,0) → (1,1) → (0,1) → (0,0)`. -/
noncomputable def unitSquareLoop : I → EuclideanSpace ℝ (Fin 2) :=
  polyPath unitSquareVert 4

theorem isContBV_unitSquareLoop : IsContBV unitSquareLoop :=
  isContBV_polyPath unitSquareVert 4

theorem unitSquareLoop_closed : unitSquareLoop 0 = unitSquareLoop 1 := by
  simp [unitSquareLoop, polyPath_zero, polyPath_one, unitSquareVert]

theorem levyArea_unitSquareLoop : levyArea unitSquareLoop = 1 := by
  rw [unitSquareLoop, levyArea_polyPath unitSquareVert (by decide : 1 ≤ 4),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  simp [unitSquareVert]
  norm_num

/-- Negative benchmark: `unitSquareLoop` is a closed continuous bounded-variation planar loop
with Lévy area `1`, hence nontrivial signature and not tree-like. -/
theorem not_isTreeLikePath_unitSquareLoop :
    pathSignature unitSquareLoop 0 1 ≠ 1 ∧ ¬ IsTreeLikePath unitSquareLoop := by
  have hnot_tree : ¬ IsTreeLikePath unitSquareLoop := fun htree ↦ by
    have h0 := levyArea_eq_zero_of_isTreeLikePath isContBV_unitSquareLoop htree
    rw [levyArea_unitSquareLoop] at h0
    norm_num at h0
  exact ⟨fun h1 ↦
      hnot_tree ((pathSignature_eq_one_iff_isTreeLikePath isContBV_unitSquareLoop).mp h1),
    hnot_tree⟩

/-- Tree-like equivalence benchmark: attaching a backtrack excursion `(1, 0) → (0, 0) → (1, 0)` at
the endpoint of `lineSegmentPath` produces a distinct path with the exact same total signature. -/
theorem areTreeLikeEquiv_lineSegment_concat_tent :
    let γ₂ := pathConcat lineSegmentPath (pathConcat (pathReverse lineSegmentPath) lineSegmentPath)
    lineSegmentPath ≠ γ₂ ∧
    AreTreeLikeEquiv lineSegmentPath γ₂ ∧
    pathSignature lineSegmentPath 0 1 = pathSignature γ₂ 0 1 := by
  let backtrack := pathConcat (pathReverse lineSegmentPath) lineSegmentPath
  let γ₂ := pathConcat lineSegmentPath backtrack
  have hrev_bv : IsContBV (pathReverse lineSegmentPath) :=
    isContBV_pathReverse isContBV_lineSegmentPath
  have hbt_bv : IsContBV backtrack :=
    isContBV_pathConcat hrev_bv isContBV_lineSegmentPath (pathReverse_one lineSegmentPath)
  have hjoin : lineSegmentPath 1 = backtrack 0 := by
    dsimp [backtrack]
    rw [pathConcat_zero, pathReverse_zero]
  have hγ₂_bv : IsContBV γ₂ :=
    isContBV_pathConcat isContBV_lineSegmentPath hbt_bv hjoin
  have hbt_sig : pathSignature backtrack 0 1 = 1 := by
    dsimp [backtrack]
    rw [pathSignature_pathConcat hrev_bv isContBV_lineSegmentPath (pathReverse_one lineSegmentPath),
      pathSignature_pathReverse_mul isContBV_lineSegmentPath]
  have hsig : pathSignature lineSegmentPath 0 1 = pathSignature γ₂ 0 1 := by
    dsimp [γ₂]
    rw [pathSignature_pathConcat isContBV_lineSegmentPath hbt_bv hjoin, hbt_sig, mul_one]
  have hequiv : AreTreeLikeEquiv lineSegmentPath γ₂ :=
    (pathSignature_eq_iff_areTreeLikeEquiv isContBV_lineSegmentPath hγ₂_bv
      (by dsimp [γ₂]; rw [pathConcat_zero])).mp hsig
  have hne : lineSegmentPath ≠ γ₂ := fun heq ↦ by
    have hval := congrFun heq ⟨1 / 2, by norm_num, by norm_num⟩
    have hv0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hval
    have hhalf : ((⟨1 / 2, by norm_num, by norm_num⟩ : I) : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
    dsimp [γ₂] at hv0
    rw [pathConcat_of_le lineSegmentPath backtrack hhalf] at hv0
    simp [lineSegmentPath] at hv0
  exact ⟨hne, hequiv, hsig⟩

end Papers.arxiv_2609_12283
