module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Grozev, Nikolai Nikolov, "On
   Ulam's Segment Motion Problem", arXiv:2606.23268, https://arxiv.org/abs/2606.23268. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2606_23268.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2606_23268.MinPathLemma

/-!
# Characterization of Extremal Angular Motions (Theorem 3)

This module formalizes Section 3 and the associated remarks of Dragomir Grozev and Nikolai
Nikolov, *"On Ulam's Segment Motion Problem"* (`arXiv:2606.23268`), under standard Lean axioms:

1. **Planarity and necessity** (`extremalAngularMotion_is_planar`,
   `extremalAngularMotion_imp_bounds`): every extremal angular motion remains in a 2-plane,
   the four endpoints $A_0, B_0, A_1, B_1$ are coplanar, and $\|B_1 - A_0\| \le 1$,
   $\|B_0 - A_1\| \le 1$.
2. **Planar rotations and single-rotation characterization** (`planarRotVec`, `planarRotate`,
   `planarRotationMotion`, `planarRotationMotion_totalLength`,
   `planarRotationMotion_isExtremal_of_mem_segment`, `single_rotation_extremal_iff`): a planar
   rotation through angle $\theta \in (0, \pi]$ about $O$ is extremal iff
   $O \in A_0 B_0 \cap A_1 B_1$ with $\|A_0 - O\| = \|A_1 - O\|$.
3. **Two-rotation sufficiency and Theorem 3** (`exists_two_rotation_extremalAngularMotion`,
   `exists_extremalAngularMotion_iff`): coplanarity together with $\|B_1 - A_0\| \le 1$ and
   $\|B_0 - A_1\| \le 1$ suffices to construct an extremal angular motion consisting of at most
   two rotations in the same direction, with the first centered at $A_0$ or $B_0$.
4. **Sharpness at $\theta = \pi$** (`angularHeightLowerBound_pi_sharp_iff`): the lower bound
   $G(\pi, h) = \pi$ is sharp if and only if $0 \le h \le 1$.
-/

namespace Papers.arxiv_2606_23268

open Set MeasureTheory Metric InnerProductGeometry AffineSubspace
open scoped ENNReal NNReal RealInnerProductSpace Affine

public section

/-! ### Elementary Helpers, Swap, and Concatenation -/

private lemma inner_eq_cos_angle_of_unit {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ⟪u, v⟫ = Real.cos (angle u v) := by
  have h := cos_angle u v; rw [hu, hv, mul_one, div_one] at h; exact h.symm

private lemma intervalIntegrable_mono_Icc {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : IntervalIntegrable f volume a b) (hab : a ≤ b) (hcd : c ≤ d)
    (hac : a ≤ c) (hdb : d ≤ b) : IntervalIntegrable f volume c d :=
  hf.mono_set (by rw [uIcc_of_le hcd, uIcc_of_le hab]; exact Icc_subset_Icc hac hdb)

private lemma trajectoryLength_eq_zero_imp_const {d : ℕ} {X : ℝ → EuclideanSpace ℝ (Fin d)}
    (hX : ∃ K : ℝ≥0, LipschitzOnWith K X (Icc (0 : ℝ) 1))
    (h0 : trajectoryLength X = 0) : ∀ t ∈ Icc (0 : ℝ) 1, X t = X 0 := by
  have hbv : BoundedVariationOn X (Icc (0 : ℝ) 1) := boundedVariationOn_of_lipschitz hX
  have hvar0 : eVariationOn X (Icc (0 : ℝ) 1) = 0 := by
    rw [trajectoryLength_def] at h0
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hbv
  intro t ht
  have hed : edist (X 0) (X t) ≤ eVariationOn X (Icc (0 : ℝ) 1) :=
    eVariationOn.edist_le X ⟨le_rfl, zero_le_one⟩ ht
  rw [hvar0, nonpos_iff_eq_zero] at hed
  exact (edist_eq_zero.mp hed).symm

private lemma triangle_eq_sub_imp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : E} (h : ‖a‖ + ‖b‖ = ‖b - a‖) :
    let k : ℝ := if ‖b - a‖ = 0 then 0 else ‖b‖ / ‖b - a‖
    0 ≤ k ∧ k ≤ 1 ∧ b = k • (b - a) ∧ a = -(1 - k) • (b - a) := by
  intro k
  by_cases hba : ‖b - a‖ = 0
  · have ha0 : ‖a‖ = 0 := by linarith [norm_nonneg a, norm_nonneg b]
    have hb0 : ‖b‖ = 0 := by linarith [norm_nonneg a, norm_nonneg b]
    simp [k, norm_eq_zero.mp ha0, norm_eq_zero.mp hb0]
  · have hpos : 0 < ‖b - a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hba)
    have hk_eq : k = ‖b‖ / ‖b - a‖ := ite_eq_right_iff.mpr fun hc ↦ absurd hc hba
    have hk0 : 0 ≤ k := by rw [hk_eq]; exact div_nonneg (norm_nonneg _) hpos.le
    have hk1 : k ≤ 1 := by rw [hk_eq, div_le_one hpos]; linarith [norm_nonneg a]
    have hinner : ⟪a, b⟫ = -(‖a‖ * ‖b‖) := by
      have hsq : (‖a‖ + ‖b‖) ^ 2 = ‖b - a‖ ^ 2 := by rw [h]
      rw [norm_sub_sq_real, real_inner_comm a b] at hsq; linarith
    have hcomb0 : ‖b‖ • a + ‖a‖ • b = 0 := by
      apply norm_eq_zero.mp
      have hsq : ‖‖b‖ • a + ‖a‖ • b‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, norm_smul, norm_smul,
          Real.norm_of_nonneg (norm_nonneg b), Real.norm_of_nonneg (norm_nonneg a),
          real_inner_smul_left, real_inner_smul_right, hinner]; ring
      nlinarith only [hsq, norm_nonneg (‖b‖ • a + ‖a‖ • b)]
    have hba_eq : ‖b - a‖ • b = ‖b‖ • (b - a) := by
      rw [← h, add_smul, smul_sub, eq_neg_of_add_eq_zero_right hcomb0]; module
    have hb_eq : b = k • (b - a) := by
      rw [hk_eq, div_eq_inv_mul, mul_smul, ← hba_eq, inv_smul_smul₀ hpos.ne']
    have ha_eq : a = -(1 - k) • (b - a) := by
      calc a = b - (b - a) := by abel
        _ = k • (b - a) - (b - a) := congrArg (· - (b - a)) hb_eq
        _ = -(1 - k) • (b - a) := by module
    exact ⟨hk0, hk1, hb_eq, ha_eq⟩

private lemma mem_segment_iff_norm_sub_add {d : ℕ} {A B O : EuclideanSpace ℝ (Fin d)} :
    O ∈ segment ℝ A B ↔ ‖A - O‖ + ‖B - O‖ = ‖B - A‖ := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have hAO : A - (a • A + b • B) = b • (A - B) := by
      have ha' : a = 1 - b := by linarith
      rw [ha']; module
    have hBO : B - (a • A + b • B) = a • (B - A) := by
      have hb' : b = 1 - a := by linarith
      rw [hb']; module
    rw [hAO, hBO, norm_smul, norm_smul, Real.norm_of_nonneg hb, Real.norm_of_nonneg ha,
      norm_sub_rev A B, ← add_mul, add_comm b a, hab, one_mul]
  · intro h
    have hba : (B - O) - (A - O) = B - A := by abel
    obtain ⟨hk0, hk1, _, ha_eq⟩ := triangle_eq_sub_imp (hba.symm ▸ h)
    set k : ℝ := if ‖(B - O) - (A - O)‖ = 0 then 0 else ‖B - O‖ / ‖(B - O) - (A - O)‖
    refine ⟨k, 1 - k, hk0, by linarith, by ring, ?_⟩
    rw [hba] at ha_eq
    calc k • A + (1 - k) • B = A - (-(1 - k) • (B - A)) := by module
      _ = O := by rw [← ha_eq]; abel

private lemma inner_orthonormal_comb {d : ℕ} {e₁ e₂ : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0) (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪a₁ • e₁ + b₁ • e₂, a₂ • e₁ + b₂ • e₂⟫ = a₁ * a₂ + b₁ * b₂ := by
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁, he₂,
    real_inner_comm e₁ e₂, horth]; ring

private lemma mem_span_orthonormal_pair_eq {d : ℕ} {e₁ e₂ v : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0)
    (hv : v ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d)))) :
    v = ⟪v, e₁⟫ • e₁ + ⟪v, e₂⟫ • e₂ := by
  rw [Submodule.mem_span_pair] at hv
  rcases hv with ⟨c₁, c₂, rfl⟩
  have h1 : ⟪c₁ • e₁ + c₂ • e₂, e₁⟫ = c₁ := by
    simpa using inner_orthonormal_comb he₁ he₂ horth c₁ c₂ 1 0
  have h2 : ⟪c₁ • e₁ + c₂ • e₂, e₂⟫ = c₂ := by
    simpa using inner_orthonormal_comb he₁ he₂ horth c₁ c₂ 0 1
  rw [h1, h2]

private lemma norm_sq_of_orthonormal_comb {d : ℕ} {e₁ e₂ : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0) (a b : ℝ) :
    ‖a • e₁ + b • e₂‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_orthonormal_comb he₁ he₂ horth]; ring

private lemma finrank_span_pair_le_two {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin d)))) ≤ 2 := by
  classical
  calc Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin d))))
      ≤ ({u, v} : Set (EuclideanSpace ℝ (Fin d))).toFinset.card := finrank_span_le_card _
    _ ≤ 2 := by simpa using Finset.card_insert_le u {v}

private lemma span_pair_neg_right {d : ℕ} (e₁ e₂ : EuclideanSpace ℝ (Fin d)) :
    Submodule.span ℝ ({e₁, -e₂} : Set (EuclideanSpace ℝ (Fin d))) =
    Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d))) := by
  apply le_antisymm <;> rw [Submodule.span_le] <;> intro x hx <;> rcases hx with rfl | rfl
  · exact Submodule.subset_span (by simp)
  · exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
  · exact Submodule.subset_span (by simp)
  · rw [← neg_neg x]; exact Submodule.neg_mem _ (Submodule.subset_span (by simp))

private lemma exists_orthonormal_pair_of_finrank_le_two {d : ℕ} (hd : 2 ≤ d)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hW : Module.finrank ℝ W ≤ 2)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (hvW : v ∈ W) :
    ∃ e₂ : EuclideanSpace ℝ (Fin d),
      ‖e₂‖ = 1 ∧ ⟪v, e₂⟫ = 0 ∧
      W ≤ Submodule.span ℝ ({v, e₂} : Set (EuclideanSpace ℝ (Fin d))) := by
  set V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ ({v} : Set _)
  by_cases hWV : W ≤ V
  · have hV_eq : Module.finrank ℝ V = 1 :=
      finrank_span_singleton (show v ≠ 0 by intro h0; simp [h0] at hv)
    have hVorth : 0 < Module.finrank ℝ Vᗮ := by
      have hsum := Submodule.finrank_add_finrank_orthogonal V
      rw [finrank_euclideanSpace_fin] at hsum; omega
    obtain ⟨w, hw_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hVorth
    have hnw : 0 < ‖(w : EuclideanSpace ℝ (Fin d))‖ :=
      norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hw_ne)
    have hw_orth : ⟪v, (w : EuclideanSpace ℝ (Fin d))⟫ = 0 :=
      (Submodule.mem_orthogonal V _).mp w.2 v (Submodule.subset_span (by simp))
    refine ⟨‖(w : EuclideanSpace ℝ (Fin d))‖⁻¹ • (w : EuclideanSpace ℝ (Fin d)), ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnw.le), inv_mul_cancel₀ hnw.ne']
    · rw [real_inner_smul_right, hw_orth, mul_zero]
    · exact hWV.trans (Submodule.span_mono (by simp))
  · rw [IsConcreteLE.not_le_iff_exists] at hWV
    rcases hWV with ⟨w, hwW, hwV⟩
    set r : EuclideanSpace ℝ (Fin d) := w - ⟪v, w⟫ • v
    have hrW : r ∈ W := W.sub_mem hwW (W.smul_mem _ hvW)
    have hr_orth : ⟪v, r⟫ = 0 := by
      dsimp [r]; rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]; ring
    have hr_ne : r ≠ 0 := fun hr0 ↦ hwV <| by
      rw [sub_eq_zero.mp hr0]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    have hnr : 0 < ‖r‖ := norm_pos_iff.mpr hr_ne
    set e₂ : EuclideanSpace ℝ (Fin d) := ‖r‖⁻¹ • r
    have he₂ : ‖e₂‖ = 1 := by
      dsimp [e₂]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnr.le), inv_mul_cancel₀ hnr.ne']
    have he₂_orth : ⟪v, e₂⟫ = 0 := by dsimp [e₂]; rw [real_inner_smul_right, hr_orth, mul_zero]
    set S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ ({v, e₂} : Set _)
    have hSW : S ≤ W := Submodule.span_le.mpr fun x hx ↦ by
      rcases hx with rfl | rfl; exacts [hvW, W.smul_mem _ hrW]
    have hS_finrank : Module.finrank ℝ S = 2 := by
      have hli : LinearIndependent ℝ ![v, e₂] := by
        rw [Fintype.linearIndependent_iff]; intro g hg i
        have hcomb : g 0 • v + g 1 • e₂ = 0 := by simpa [Fin.sum_univ_two] using hg
        have hsq : g 0 ^ 2 + g 1 ^ 2 = 0 := by
          rw [← norm_sq_of_orthonormal_comb hv he₂ he₂_orth, hcomb, norm_zero, zero_pow two_ne_zero]
        have h0 : g 0 = 0 := sq_eq_zero_iff.mp (by nlinarith only [hsq, sq_nonneg (g 1)])
        have h1 : g 1 = 0 := sq_eq_zero_iff.mp (by nlinarith only [hsq, sq_nonneg (g 0)])
        fin_cases i; exacts [h0, h1]
      have hrange : Set.range ![v, e₂] = ({v, e₂} : Set _) := by
        ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_insert_iff, Set.mem_singleton_iff]
        tauto
      have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range ![v, e₂])) = 2 := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      exact (congrArg (fun s : Set _ ↦ Module.finrank ℝ (Submodule.span ℝ s)) hrange).symm.trans
        hcard
    have hSW_eq : S = W := Submodule.eq_of_le_of_finrank_eq hSW
      (le_antisymm (hS_finrank.symm ▸ Submodule.finrank_mono hSW) (by omega))
    exact ⟨e₂, he₂, he₂_orth, hSW_eq.symm.le⟩

private lemma eVariationOn_congr {d : ℕ} {f g : ℝ → EuclideanSpace ℝ (Fin d)} {s : Set ℝ}
    (h : Set.EqOn f g s) : eVariationOn f s = eVariationOn g s := by
  simp only [eVariationOn]; congr 1; ext ⟨n, u, hu, hus⟩
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h (hus (i + 1)), h (hus i)]

namespace SegmentMotion

variable {d : ℕ}

/-- Swapping the two endpoints $A$ and $B$ of a segment motion. -/
def swap {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)} (M : SegmentMotion A₀ B₀ A₁ B₁) :
    SegmentMotion B₀ A₀ B₁ A₁ :=
  ⟨M.B, M.A, M.B_zero, M.B_one, M.A_zero, M.A_one,
    fun t ht ↦ by rw [norm_sub_rev]; exact M.unit_dist t ht, M.lipschitz_B, M.lipschitz_A⟩

@[simp]
theorem swap_totalLength {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (M : SegmentMotion A₀ B₀ A₁ B₁) : M.swap.totalLength = M.totalLength := by
  rw [totalLength_def, totalLength_def]; exact add_comm _ _

theorem swap_isExtremalAngularMotion {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    {M : SegmentMotion A₀ B₀ A₁ B₁} (hM : IsExtremalAngularMotion M) :
    IsExtremalAngularMotion M.swap := by
  rw [isExtremalAngularMotion_iff, swap_totalLength,
    show A₀ - B₀ = -(B₀ - A₀) by abel, show A₁ - B₁ = -(B₁ - A₁) by abel, angle_neg_neg]
  exact isExtremalAngularMotion_iff.mp hM

private noncomputable def concatCurve (X₁ X₂ : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  if t ≤ (1 : ℝ) / 2 then X₁ (2 * t) else X₂ (2 * t - 1)

private lemma lipschitzOn_concatCurve {X₁ X₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hjoin : X₁ 1 = X₂ 0)
    (h₁ : ∃ K : ℝ≥0, LipschitzOnWith K X₁ (Icc (0 : ℝ) 1))
    (h₂ : ∃ K : ℝ≥0, LipschitzOnWith K X₂ (Icc (0 : ℝ) 1)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (concatCurve X₁ X₂) (Icc (0 : ℝ) 1) := by
  rcases h₁ with ⟨K₁, hK₁⟩; rcases h₂ with ⟨K₂, hK₂⟩
  set K : ℝ≥0 := 2 * max K₁ K₂
  refine ⟨K, ?_⟩
  have hle : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y →
      dist (concatCurve X₁ X₂ x) (concatCurve X₁ X₂ y) ≤ (K : ℝ) * (y - x) := by
    intro x hx y hy hxy
    have hK₁_le : (K₁ : ℝ) ≤ (max K₁ K₂ : ℝ≥0) := by exact_mod_cast le_max_left K₁ K₂
    have hK₂_le : (K₂ : ℝ) ≤ (max K₁ K₂ : ℝ≥0) := by exact_mod_cast le_max_right K₁ K₂
    have hK_val : (K : ℝ) = 2 * ((max K₁ K₂ : ℝ≥0) : ℝ) := by simp [K]
    by_cases hyh : y ≤ 1 / 2
    · have hxh : x ≤ 1 / 2 := hxy.trans hyh
      simp only [concatCurve, hxh, hyh, ite_true]
      have hd := hK₁.dist_le_mul (2 * x) ⟨by linarith [hx.1], by linarith⟩
        (2 * y) ⟨by linarith [hy.1], by linarith⟩
      rw [Real.dist_eq, abs_of_nonpos (by linarith)] at hd
      nlinarith only [hd, hK₁_le, hK_val, hxy]
    · by_cases hxh : x ≤ 1 / 2
      · simp only [concatCurve, hxh, hyh, ite_true, ite_false]
        have hd1 := hK₁.dist_le_mul (2 * x) ⟨by linarith [hx.1], by linarith⟩
          1 ⟨zero_le_one, le_rfl⟩
        have hd2 := hK₂.dist_le_mul 0 ⟨le_rfl, zero_le_one⟩
          (2 * y - 1) ⟨by linarith, by linarith [hy.2]⟩
        rw [Real.dist_eq, abs_of_nonpos (by linarith)] at hd1 hd2
        have htri : dist (X₁ (2 * x)) (X₂ (2 * y - 1)) ≤
            dist (X₁ (2 * x)) (X₁ 1) + dist (X₂ 0) (X₂ (2 * y - 1)) := by
          rw [hjoin]; exact dist_triangle _ _ _
        nlinarith only [hd1, hd2, htri, hK₁_le, hK₂_le, hK_val, hxh, hyh]
      · simp only [concatCurve, hxh, hyh, ite_false]
        have hd := hK₂.dist_le_mul (2 * x - 1) ⟨by linarith, by linarith [hx.2]⟩
          (2 * y - 1) ⟨by linarith, by linarith [hy.2]⟩
        rw [Real.dist_eq, abs_of_nonpos (by linarith)] at hd
        nlinarith only [hd, hK₂_le, hK_val, hxy]
  intro x hx y hy
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total x y with hxy | hyx
  · rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith [hle x hx y hy hxy]
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [hle y hy x hx hyx]

private lemma trajectoryLength_concatCurve {X₁ X₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hjoin : X₁ 1 = X₂ 0)
    (h₁ : ∃ K : ℝ≥0, LipschitzOnWith K X₁ (Icc (0 : ℝ) 1))
    (h₂ : ∃ K : ℝ≥0, LipschitzOnWith K X₂ (Icc (0 : ℝ) 1)) :
    trajectoryLength (concatCurve X₁ X₂) = trajectoryLength X₁ + trajectoryLength X₂ := by
  have hbv₁ := boundedVariationOn_of_lipschitz h₁
  have hbv₂ := boundedVariationOn_of_lipschitz h₂
  have hev_split : eVariationOn (concatCurve X₁ X₂) (Icc (0 : ℝ) 1) =
      eVariationOn (concatCurve X₁ X₂) (Icc (0 : ℝ) (1 / 2)) +
      eVariationOn (concatCurve X₁ X₂) (Icc (1 / 2 : ℝ) 1) := by
    rw [(Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).symm]
    exact eVariationOn.union _ (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
  have hleft : eVariationOn (concatCurve X₁ X₂) (Icc (0 : ℝ) (1 / 2)) =
      eVariationOn X₁ (Icc (0 : ℝ) 1) := by
    have hcongr : Set.EqOn (concatCurve X₁ X₂) (X₁ ∘ fun t ↦ 2 * t) (Icc (0 : ℝ) (1 / 2)) :=
      fun t ht ↦ by dsimp [concatCurve]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
    rw [eVariationOn_congr hcongr,
      eVariationOn.comp_eq_of_monotoneOn X₁ _ (fun _ _ _ _ h ↦ by linarith)]
    congr 1; ext s; simp only [mem_image, mem_Icc]
    exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      fun hs ↦ ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by ring⟩⟩
  have hright : eVariationOn (concatCurve X₁ X₂) (Icc (1 / 2 : ℝ) 1) =
      eVariationOn X₂ (Icc (0 : ℝ) 1) := by
    have hcongr : Set.EqOn (concatCurve X₁ X₂) (X₂ ∘ fun t ↦ 2 * t - 1) (Icc (1 / 2 : ℝ) 1) := by
      intro t ht; dsimp [concatCurve]; split_ifs with h
      · rw [le_antisymm h ht.1]; norm_num [hjoin]
      · rfl
    rw [eVariationOn_congr hcongr,
      eVariationOn.comp_eq_of_monotoneOn X₂ _ (fun _ _ _ _ h ↦ by linarith)]
    congr 1; ext s; simp only [mem_image, mem_Icc]
    exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      fun hs ↦ ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by ring⟩⟩
  rw [trajectoryLength_def, trajectoryLength_def, trajectoryLength_def,
    hev_split, hleft, hright, ENNReal.toReal_add hbv₁ hbv₂]

/-- Concatenation of two consecutive segment motions. -/
noncomputable def trans {A₀ B₀ A' B' A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (M₁ : SegmentMotion A₀ B₀ A' B') (M₂ : SegmentMotion A' B' A₁ B₁) :
    SegmentMotion A₀ B₀ A₁ B₁ where
  A := concatCurve M₁.A M₂.A
  B := concatCurve M₁.B M₂.B
  A_zero := by dsimp [concatCurve]; rw [ite_eq_left_iff.mpr (by norm_num)]; norm_num [M₁.A_zero]
  A_one := by dsimp [concatCurve]; rw [ite_eq_right_iff.mpr (by norm_num)]; norm_num [M₂.A_one]
  B_zero := by dsimp [concatCurve]; rw [ite_eq_left_iff.mpr (by norm_num)]; norm_num [M₁.B_zero]
  B_one := by dsimp [concatCurve]; rw [ite_eq_right_iff.mpr (by norm_num)]; norm_num [M₂.B_one]
  unit_dist t ht := by
    dsimp [concatCurve]; split_ifs with h
    · exact M₁.unit_dist (2 * t) ⟨by linarith [ht.1], by linarith⟩
    · exact M₂.unit_dist (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
  lipschitz_A :=
    lipschitzOn_concatCurve (by rw [M₁.A_one, M₂.A_zero]) M₁.lipschitz_A M₂.lipschitz_A
  lipschitz_B :=
    lipschitzOn_concatCurve (by rw [M₁.B_one, M₂.B_zero]) M₁.lipschitz_B M₂.lipschitz_B

theorem trans_totalLength {A₀ B₀ A' B' A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (M₁ : SegmentMotion A₀ B₀ A' B') (M₂ : SegmentMotion A' B' A₁ B₁) :
    (M₁.trans M₂).totalLength = M₁.totalLength + M₂.totalLength := by
  rw [totalLength_def, totalLength_def, totalLength_def]
  change trajectoryLength (concatCurve M₁.A M₂.A) + trajectoryLength (concatCurve M₁.B M₂.B) = _
  rw [trajectoryLength_concatCurve (by rw [M₁.A_one, M₂.A_zero]) M₁.lipschitz_A M₂.lipschitz_A,
    trajectoryLength_concatCurve (by rw [M₁.B_one, M₂.B_zero]) M₁.lipschitz_B M₂.lipschitz_B]
  ring

end SegmentMotion

/-! ### Necessity and Planarity of Extremal Angular Motions -/

private lemma mem_span_pair_of_angle_add_angle_eq {d : ℕ}
    {u₀ u₁ v : EuclideanSpace ℝ (Fin d)}
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hv : ‖v‖ = 1)
    (hlt : angle u₀ u₁ < Real.pi) (heq : angle u₀ v + angle v u₁ = angle u₀ u₁) :
    v ∈ Submodule.span ℝ ({u₀, u₁} : Set (EuclideanSpace ℝ (Fin d))) := by
  set W := Submodule.span ℝ ({u₀, u₁} : Set (EuclideanSpace ℝ (Fin d)))
  set r := v - W.starProjection v
  by_contra hvW
  have hr_ne : r ≠ 0 := fun hr0 ↦ hvW <| by
    rw [sub_eq_zero.mp hr0]; exact W.starProjection_apply_mem v
  have hnr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr_ne
  have hr_orth : ∀ w ∈ W, ⟪r, w⟫ = 0 := fun w hw ↦ W.starProjection_inner_eq_zero v w hw
  set ez := ‖r‖⁻¹ • r
  have hez : ‖ez‖ = 1 := by
    dsimp [ez]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnr_pos.le),
      inv_mul_cancel₀ hnr_pos.ne']
  have h0 : ⟪ez, u₀⟫ = 0 := by
    dsimp [ez]; rw [real_inner_smul_left, hr_orth u₀ (Submodule.subset_span (by simp)), mul_zero]
  have h1 : ⟪ez, u₁⟫ = 0 := by
    dsimp [ez]; rw [real_inner_smul_left, hr_orth u₁ (Submodule.subset_span (by simp)), mul_zero]
  have hinner_v : ⟪ez, v⟫ = ‖r‖ := by
    have hv_eq : v = r + W.starProjection v := by simp [r]
    dsimp [ez]
    rw [hv_eq, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      hr_orth _ (W.starProjection_apply_mem v), mul_zero, add_zero,
      real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ hnr_pos.ne', one_mul]
  have hbd := spherical_height_angle_sum_ge hez hu₀ hu₁ hv h0 h1
  rw [sphericalHeightBound_def, heq, hinner_v, abs_of_pos hnr_pos] at hbd
  have hnr_le1 : ‖r‖ ≤ 1 := by
    have h := abs_real_inner_le_norm ez v
    rwa [hez, hv, mul_one, hinner_v, abs_of_pos hnr_pos] at h
  have hcos_pos : 0 < Real.cos (angle u₀ u₁ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [angle_nonneg u₀ u₁, Real.pi_pos], by linarith⟩
  have hsqrt_lt : √(1 - ‖r‖ ^ 2) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; nlinarith
  have hlt_arg : √(1 - ‖r‖ ^ 2) * Real.cos (angle u₀ u₁ / 2) < Real.cos (angle u₀ u₁ / 2) := by
    nlinarith only [hsqrt_lt, hcos_pos]
  have harc_lt : Real.arccos (Real.cos (angle u₀ u₁ / 2)) <
      Real.arccos (√(1 - ‖r‖ ^ 2) * Real.cos (angle u₀ u₁ / 2)) :=
    Real.strictAntiOn_arccos
      ⟨by nlinarith [Real.sqrt_nonneg (1 - ‖r‖ ^ 2), hcos_pos],
        by linarith [Real.cos_le_one (angle u₀ u₁ / 2)]⟩
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ hlt_arg
  rw [Real.arccos_cos (by linarith [angle_nonneg u₀ u₁]) (by linarith [Real.pi_pos])] at harc_lt
  linarith

private lemma sub_mem_submodule_of_ae_deriv_mem {d : ℕ}
    {X : ℝ → EuclideanSpace ℝ (Fin d)} (hX : AbsolutelyContinuousOnInterval X 0 1)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hderiv : ∀ᵐ t, t ∈ Ioc (0 : ℝ) 1 → deriv X t ∈ W)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : X t - X 0 ∈ W := by
  rw [← W.orthogonal_orthogonal, Submodule.mem_orthogonal]
  intro w hw
  have hXt : AbsolutelyContinuousOnInterval X 0 t :=
    hX.mono (by rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2)
  have hint := hXt.intervalIntegrable_deriv_of_finiteDimensional
  rw [← hXt.integral_deriv_eq_sub_of_finiteDimensional]
  have hcomm : ⟪w, ∫ s in (0 : ℝ)..t, deriv X s⟫ = ∫ s in (0 : ℝ)..t, ⟪w, deriv X s⟫ :=
    ((innerSL ℝ w).intervalIntegral_comp_comm hint).symm
  rw [hcomm]
  have hzero : ∫ s in (0 : ℝ)..t, ⟪w, deriv X s⟫ = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hderiv] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal W w).mp hw (deriv X s) (hs ⟨hst.1, hst.2.trans ht.2⟩)
  rw [hzero, intervalIntegral.integral_zero]

private lemma deriv_nonneg_of_monotoneOn {φ : ℝ → ℝ} {t : ℝ}
    (hmono : MonotoneOn φ (Icc (0 : ℝ) 1)) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hd : DifferentiableAt ℝ φ t) : 0 ≤ deriv φ t := by
  refine ge_of_tendsto hd.hasDerivAt.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with h hh
  have hmem : t + h ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩
  exact smul_nonneg (inv_nonneg.mpr hh.1.le)
    (sub_nonneg.mpr <| hmono (Ioo_subset_Icc_self ht) hmem (by linarith [hh.1]))

private lemma intervalIntegral_abs_sin_sub_eq_two (α : ℝ) :
    ∫ s in (0 : ℝ)..Real.pi, |Real.sin (s - α)| = 2 := by
  have hper : Function.Periodic (fun x : ℝ ↦ |Real.sin x|) Real.pi := fun x ↦ by
    simp [Real.sin_add_pi]
  have hshift : ∫ s in (0 : ℝ)..Real.pi, |Real.sin (s - α)| =
      ∫ s in (-α)..(-α + Real.pi), |Real.sin s| := by
    have h := intervalIntegral.integral_comp_sub_right
      (a := (0 : ℝ)) (b := Real.pi) (fun x ↦ |Real.sin x|) α
    simpa [sub_eq_add_neg, add_comm] using h
  rw [hshift, hper.intervalIntegral_add_eq (-α) 0, zero_add]
  have hpos : ∫ s in (0 : ℝ)..Real.pi, |Real.sin s| = ∫ s in (0 : ℝ)..Real.pi, Real.sin s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le Real.pi_pos.le] at hs
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2)
  rw [hpos, integral_sin, Real.cos_zero, Real.cos_pi]; norm_num

private lemma extremalAngularMotion_dirVec_repr {d : ℕ}
    {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (M : SegmentMotion A₀ B₀ A₁ B₁) (hM : IsExtremalAngularMotion M)
    (hθ_pos : 0 < angle (B₀ - A₀) (B₁ - A₁)) :
    let u := M.dirVec
    let φ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ‖deriv u s‖
    ∃ e₂ : EuclideanSpace ℝ (Fin d),
      ‖e₂‖ = 1 ∧ ⟪B₀ - A₀, e₂⟫ = 0 ∧
      AbsolutelyContinuousOnInterval φ 0 1 ∧
      MonotoneOn φ (Icc (0 : ℝ) 1) ∧
      φ 0 = 0 ∧ φ 1 = angle (B₀ - A₀) (B₁ - A₁) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, u t = Real.cos (φ t) • (B₀ - A₀) + Real.sin (φ t) • e₂) ∧
      (∀ᵐ t, t ∈ Ioc (0 : ℝ) 1 → deriv u t = deriv M.B t - deriv M.A t) ∧
      (∀ᵐ t, t ∈ Ioc (0 : ℝ) 1 →
        ‖deriv M.A t‖ + ‖deriv M.B t‖ = ‖deriv M.B t - deriv M.A t‖) := by
  intro u φ
  set u₀ := B₀ - A₀; set u₁ := B₁ - A₁; set θ := angle u₀ u₁
  have hM' : M.totalLength = θ := isExtremalAngularMotion_iff.mp hM
  have hu₀ : ‖u₀‖ = 1 := M.isUnitSegment_left.norm_sub
  have hu₁ : ‖u₁‖ = 1 := M.isUnitSegment_right.norm_sub
  have hθ_le : θ ≤ Real.pi := angle_le_pi u₀ u₁
  have hint_A :=
    M.absolutelyContinuousOnInterval_A.intervalIntegrable_deriv_of_finiteDimensional.norm
  have hint_B :=
    M.absolutelyContinuousOnInterval_B.intervalIntegrable_deriv_of_finiteDimensional.norm
  have hint_u :=
    M.absolutelyContinuousOnInterval_dirVec.intervalIntegrable_deriv_of_finiteDimensional.norm
  have hu_int_eq : ∫ t in (0 : ℝ)..1, ‖deriv u t‖ = θ := le_antisymm
    (by calc ∫ t in (0 : ℝ)..1, ‖deriv u t‖
        = trajectoryLength u := (trajectoryLength_eq_integral_norm_deriv M.lipschitz_dirVec).symm
      _ ≤ M.totalLength := M.trajectoryLength_dirVec_le_totalLength
      _ = θ := hM')
    (by
      have h := angle_le_integral_norm_deriv_of_unit zero_le_one M.lipschitz_dirVec
        (fun _ ht ↦ M.norm_dirVec ht)
      simpa [u, u₀, u₁, θ] using h)
  have hae_deriv_u : ∀ᵐ t, t ∈ Ioc (0 : ℝ) 1 → deriv u t = deriv M.B t - deriv M.A t := by
    have hbvA : BoundedVariationOn M.A (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; exact M.boundedVariationOn_A
    have hbvB : BoundedVariationOn M.B (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; exact M.boundedVariationOn_B
    filter_upwards [hbvA.ae_differentiableAt_of_mem_uIcc,
      hbvB.ae_differentiableAt_of_mem_uIcc] with t hdA hdB ht
    have ht' : t ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self ht
    have hd := (hdB ht').hasDerivAt.sub (hdA ht').hasDerivAt
    have hu_eq : u = fun s ↦ M.B s - M.A s := M.dirVec_def
    rw [hu_eq]; exact hd.deriv
  have hae_tri : ∀ᵐ t, t ∈ Ioc (0 : ℝ) 1 →
      ‖deriv M.A t‖ + ‖deriv M.B t‖ = ‖deriv M.B t - deriv M.A t‖ := by
    have hdiff_int := (hint_A.add hint_B).sub hint_u
    have hdiff_zero : ∫ t in (0 : ℝ)..1, ((‖deriv M.A t‖ + ‖deriv M.B t‖) - ‖deriv u t‖) = 0 := by
      rw [intervalIntegral.integral_sub (hint_A.add hint_B) hint_u,
        ← M.totalLength_eq_integral_norm_deriv, hM', hu_int_eq, sub_self]
    have hdiff_nonneg : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        0 ≤ (‖deriv M.A t‖ + ‖deriv M.B t‖) - ‖deriv u t‖ := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hae_deriv_u] with t hdu ht
      rw [hdu ht, sub_nonneg, add_comm]; exact norm_sub_le (deriv M.B t) (deriv M.A t)
    have hdiff_eq0 : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        (‖deriv M.A t‖ + ‖deriv M.B t‖) - ‖deriv u t‖ = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one] at hdiff_zero
      exact (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int.1).mp hdiff_zero
    rw [ae_restrict_iff' measurableSet_Ioc] at hdiff_eq0
    filter_upwards [hae_deriv_u, hdiff_eq0] with t hdu heq ht
    rw [← hdu ht]; linarith [heq ht]
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 1 :=
    hint_u.absolutelyContinuousOnInterval_intervalIntegral' (by simp)
  have hφ_add : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s ≤ t →
      φ s + ∫ τ in s..t, ‖deriv u τ‖ = φ t := fun hs ht hst ↦
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mono_Icc hint_u zero_le_one hs.1 le_rfl hs.2)
      (intervalIntegrable_mono_Icc hint_u zero_le_one hst hs.1 ht.2)
  have hφ_mono : MonotoneOn φ (Icc (0 : ℝ) 1) := fun s hs t ht hst ↦ by
    have hnn : 0 ≤ ∫ τ in s..t, ‖deriv u τ‖ :=
      intervalIntegral.integral_nonneg hst fun _ _ ↦ norm_nonneg _
    linarith [hφ_add hs ht hst]
  have hang_le : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s ≤ t →
      angle (u s) (u t) ≤ ∫ τ in s..t, ‖deriv u τ‖ := fun hs ht hst ↦ by
    rcases M.lipschitz_dirVec with ⟨Ku, hKu⟩
    exact angle_le_integral_norm_deriv_of_unit hst ⟨Ku, hKu.mono (Icc_subset_Icc hs.1 ht.2)⟩
      fun τ hτ ↦ M.norm_dirVec ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩
  have hφ_eq : ∀ t ∈ Icc (0 : ℝ) 1, angle u₀ (u t) = φ t ∧ angle (u t) u₁ = θ - φ t := fun t ht ↦ by
    have hleft : angle u₀ (u t) ≤ φ t := by
      simpa [u, u₀, φ] using hang_le ⟨le_rfl, zero_le_one⟩ ht ht.1
    have hright : angle (u t) u₁ ≤ ∫ s in t..1, ‖deriv u s‖ := by
      simpa [u, u₁] using hang_le ht ⟨zero_le_one, le_rfl⟩ ht.2
    have htri := angle_le_angle_add_angle u₀ (u t) u₁
    have hsum : φ t + ∫ s in t..1, ‖deriv u s‖ = θ := by
      simpa [φ, hu_int_eq] using hφ_add ht ⟨zero_le_one, le_rfl⟩ ht.2
    exact ⟨by linarith, by linarith⟩
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = θ := hu_int_eq
  rcases lt_or_eq_of_le hθ_le with hθ_lt | hθ_pi
  · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    set v := u₁ - Real.cos θ • u₀
    have hv_orth : ⟪u₀, v⟫ = 0 := by
      dsimp [v]; rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hu₀, inner_eq_cos_angle_of_unit hu₀ hu₁]; ring
    have hv_norm : ‖v‖ = Real.sin θ := by
      have hsq : ‖v‖ ^ 2 = Real.sin θ ^ 2 := by
        dsimp [v]; rw [norm_sub_sq_real, hu₁, norm_smul, hu₀, mul_one, Real.norm_eq_abs, sq_abs,
          real_inner_smul_right, real_inner_comm u₀ u₁, inner_eq_cos_angle_of_unit hu₀ hu₁]
        nlinarith only [Real.sin_sq_add_cos_sq θ]
      nlinarith only [hsq, norm_nonneg v, hsin_pos]
    set e₂ := (Real.sin θ)⁻¹ • v
    have he₂ : ‖e₂‖ = 1 := by
      dsimp [e₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le),
        hv_norm, inv_mul_cancel₀ hsin_pos.ne']
    have horth : ⟪u₀, e₂⟫ = 0 := by dsimp [e₂]; rw [real_inner_smul_right, hv_orth, mul_zero]
    have hu₁_eq : u₁ = Real.cos θ • u₀ + Real.sin θ • e₂ := by
      dsimp [e₂, v]; rw [smul_inv_smul₀ hsin_pos.ne']; abel
    refine ⟨e₂, he₂, horth, hφ_ac, hφ_mono, hφ0, hφ1, fun t ht ↦ ?_, hae_deriv_u, hae_tri⟩
    have hut_mem : u t ∈ Submodule.span ℝ ({u₀, e₂} : Set _) := by
      refine Submodule.span_le.mpr (fun x hx ↦ ?_)
        (mem_span_pair_of_angle_add_angle_eq hu₀ hu₁ (M.norm_dirVec ht) hθ_lt
          (by linarith [(hφ_eq t ht).1, (hφ_eq t ht).2]))
      rcases hx with rfl | rfl
      · exact Submodule.subset_span (by simp)
      · rw [hu₁_eq]; exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hdecomp := mem_span_orthonormal_pair_eq hu₀ he₂ horth hut_mem
    have hc1 : ⟪u t, u₀⟫ = Real.cos (φ t) := by
      rw [real_inner_comm, inner_eq_cos_angle_of_unit hu₀ (M.norm_dirVec ht), (hφ_eq t ht).1]
    have hc2 : ⟪u t, e₂⟫ = Real.sin (φ t) := by
      have hin1 : ⟪u t, u₁⟫ = Real.cos (θ - φ t) := by
        rw [inner_eq_cos_angle_of_unit (M.norm_dirVec ht) hu₁, (hφ_eq t ht).2]
      have hin2 : ⟪u t, u₁⟫ = Real.cos θ * Real.cos (φ t) + Real.sin θ * ⟪u t, e₂⟫ := by
        rw [hu₁_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, hc1]
      rw [Real.cos_sub] at hin1; exact mul_left_cancel₀ hsin_pos.ne' (by linarith)
    rwa [hc1, hc2] at hdecomp
  · have hu₁_neg : u₁ = -u₀ := by
      have hsq : ‖u₁ + u₀‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hu₁, hu₀, real_inner_comm u₀ u₁,
          inner_eq_cos_angle_of_unit hu₀ hu₁, show angle u₀ u₁ = Real.pi from hθ_pi, Real.cos_pi]
        ring
      have h0 : u₁ + u₀ = 0 := norm_eq_zero.mp (by nlinarith only [hsq, norm_nonneg (u₁ + u₀)])
      exact eq_neg_of_add_eq_zero_left h0
    have hcont : ContinuousOn φ (Icc (0 : ℝ) 1) := by
      simpa [uIcc_of_le zero_le_one] using hφ_ac.continuousOn
    obtain ⟨tm, htm, hφ_tm⟩ := intermediate_value_Icc zero_le_one hcont
      (show Real.pi / 2 ∈ Icc (φ 0) (φ 1) by
        rw [hφ0, hφ1, hθ_pi]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    set e₂ := u tm; have he₂ : ‖e₂‖ = 1 := M.norm_dirVec htm
    have hang_u₀_e₂ : angle u₀ e₂ = Real.pi / 2 := by rw [(hφ_eq tm htm).1, hφ_tm]
    have hang_e₂_u₁ : angle e₂ u₁ = Real.pi / 2 := by rw [(hφ_eq tm htm).2, hφ_tm, hθ_pi]; ring
    have horth : ⟪u₀, e₂⟫ = 0 := by
      rw [inner_eq_cos_angle_of_unit hu₀ he₂, hang_u₀_e₂, Real.cos_pi_div_two]
    refine ⟨e₂, he₂, horth, hφ_ac, hφ_mono, hφ0, hφ1, fun t ht ↦ ?_, hae_deriv_u, hae_tri⟩
    have hc1 : ⟪u t, u₀⟫ = Real.cos (φ t) := by
      rw [real_inner_comm, inner_eq_cos_angle_of_unit hu₀ (M.norm_dirVec ht), (hφ_eq t ht).1]
    rcases le_total t tm with hle | hge
    · have hle_int := hang_le ht htm hle
      have hsum_tm := hφ_add ht htm hle
      have htri := angle_le_angle_add_angle u₀ (u t) e₂
      have hut_mem := mem_span_pair_of_angle_add_angle_eq hu₀ he₂ (M.norm_dirVec ht)
        (by rw [hang_u₀_e₂]; linarith [Real.pi_pos])
        (by linarith [(hφ_eq t ht).1, hang_u₀_e₂, hφ_tm])
      have hdecomp := mem_span_orthonormal_pair_eq hu₀ he₂ horth hut_mem
      have hc2 : ⟪u t, e₂⟫ = Real.sin (φ t) := by
        rw [inner_eq_cos_angle_of_unit (M.norm_dirVec ht) he₂,
          show angle (u t) e₂ = Real.pi / 2 - φ t by linarith [(hφ_eq t ht).1, hang_u₀_e₂, hφ_tm],
          Real.cos_pi_div_two_sub]
      rwa [hc1, hc2] at hdecomp
    · have hle_int := hang_le htm ht hge
      have hsum_t := hφ_add htm ht hge
      have htri := angle_le_angle_add_angle e₂ (u t) u₁
      have hut_mem : u t ∈ Submodule.span ℝ ({u₀, e₂} : Set _) := by
        refine Submodule.span_le.mpr (fun x hx ↦ ?_)
          (mem_span_pair_of_angle_add_angle_eq he₂ hu₁ (M.norm_dirVec ht)
            (by rw [hang_e₂_u₁]; linarith [Real.pi_pos])
            (by linarith [(hφ_eq t ht).2, hang_e₂_u₁, hθ_pi, hφ_tm]))
        rcases hx with rfl | rfl
        · exact Submodule.subset_span (by simp)
        · rw [hu₁_neg]; exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
      have hdecomp := mem_span_orthonormal_pair_eq hu₀ he₂ horth hut_mem
      have hc2 : ⟪u t, e₂⟫ = Real.sin (φ t) := by
        rw [real_inner_comm, inner_eq_cos_angle_of_unit he₂ (M.norm_dirVec ht),
          show angle e₂ (u t) = φ t - Real.pi / 2 by
            linarith [(hφ_eq t ht).2, hang_e₂_u₁, hθ_pi, hφ_tm], Real.cos_sub_pi_div_two]
      rwa [hc1, hc2] at hdecomp

private lemma extremalAngularMotion_planar_and_bound {d : ℕ}
    {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (M : SegmentMotion A₀ B₀ A₁ B₁) (hM : IsExtremalAngularMotion M)
    (hθ_pos : 0 < angle (B₀ - A₀) (B₁ - A₁)) :
    ∃ e₂ : EuclideanSpace ℝ (Fin d),
      ‖e₂‖ = 1 ∧ ⟪B₀ - A₀, e₂⟫ = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        M.A t - A₀ ∈ Submodule.span ℝ ({B₀ - A₀, e₂} : Set (EuclideanSpace ℝ (Fin d))) ∧
        M.B t - A₀ ∈ Submodule.span ℝ ({B₀ - A₀, e₂} : Set (EuclideanSpace ℝ (Fin d)))) ∧
      ‖B₁ - A₀‖ ≤ 1 := by
  set u := M.dirVec; set u₀ := B₀ - A₀; set θ := angle u₀ (B₁ - A₁)
  set φ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ‖deriv u s‖
  have hu₀ : ‖u₀‖ = 1 := M.isUnitSegment_left.norm_sub
  have hθ_le : θ ≤ Real.pi := angle_le_pi u₀ (B₁ - A₁)
  obtain ⟨e₂, he₂, horth, hφ_ac, hφ_mono, hφ0, hφ1, hu_formula, hae_deriv_u, hae_tri⟩ :=
    extremalAngularMotion_dirVec_repr M hM hθ_pos
  set W := Submodule.span ℝ ({u₀, e₂} : Set (EuclideanSpace ℝ (Fin d)))
  have hae_φ_diff : ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → DifferentiableAt ℝ φ t := by
    filter_upwards [hφ_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t hd ht
    exact hd (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht)
  have hae_u_deriv_formula : ∀ᵐ t, t ∈ Ioc (0 : ℝ) 1 →
      0 ≤ deriv φ t ∧
      deriv u t = deriv φ t • (-Real.sin (φ t) • u₀ + Real.cos (φ t) • e₂) := by
    filter_upwards [hae_φ_diff, (volume : Measure ℝ).ae_ne (1 : ℝ)] with t hdφ ht1 ht
    have ht_Ioo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
    have hdφ' := hdφ ht_Ioo
    refine ⟨deriv_nonneg_of_monotoneOn hφ_mono ht_Ioo hdφ', ?_⟩
    have heq_nhds : u =ᶠ[nhds t] fun s ↦ Real.cos (φ s) • u₀ + Real.sin (φ s) • e₂ := by
      filter_upwards [Icc_mem_nhds ht_Ioo.1 ht_Ioo.2] with s hs; exact hu_formula s hs
    have hd_rhs := (hdφ'.hasDerivAt.cos.smul_const u₀).add (hdφ'.hasDerivAt.sin.smul_const e₂)
    rw [(hd_rhs.congr_of_eventuallyEq heq_nhds).deriv]; module
  have hW_vec : ∀ s : ℝ, -Real.sin s • u₀ + Real.cos s • e₂ ∈ W := fun s ↦
    W.add_mem (W.smul_mem _ (Submodule.subset_span (by simp)))
      (W.smul_mem _ (Submodule.subset_span (by simp)))
  have hae_deriv_A_mem : ∀ᵐ t, t ∈ Ioc (0 : ℝ) 1 → deriv M.A t ∈ W := by
    filter_upwards [hae_deriv_u, hae_tri, hae_u_deriv_formula] with t hdu htri huf ht
    obtain ⟨_, _, _, ha_eq⟩ := triangle_eq_sub_imp (htri ht)
    rw [ha_eq, ← hdu ht, (huf ht).2]; exact W.smul_mem _ (W.smul_mem _ (hW_vec _))
  have hae_deriv_B_mem : ∀ᵐ t, t ∈ Ioc (0 : ℝ) 1 → deriv M.B t ∈ W := by
    filter_upwards [hae_deriv_u, hae_tri, hae_u_deriv_formula] with t hdu htri huf ht
    obtain ⟨_, _, hb_eq, _⟩ := triangle_eq_sub_imp (htri ht)
    rw [hb_eq, ← hdu ht, (huf ht).2]; exact W.smul_mem _ (W.smul_mem _ (hW_vec _))
  have hplanar : ∀ t ∈ Icc (0 : ℝ) 1, M.A t - A₀ ∈ W ∧ M.B t - A₀ ∈ W := fun t ht ↦ by
    have hA : M.A t - A₀ ∈ W := by
      simpa [M.A_zero] using sub_mem_submodule_of_ae_deriv_mem
        M.absolutelyContinuousOnInterval_A W hae_deriv_A_mem ht
    have hB : M.B t - B₀ ∈ W := by
      simpa [M.B_zero] using sub_mem_submodule_of_ae_deriv_mem
        M.absolutelyContinuousOnInterval_B W hae_deriv_B_mem ht
    have hBA : M.B t - A₀ = (M.B t - B₀) + u₀ := by dsimp [u₀]; abel
    exact ⟨hA, by rw [hBA]; exact W.add_mem hB (Submodule.subset_span (by simp))⟩
  have hproj_bound : ∀ α : ℝ, |⟪Real.cos α • u₀ + Real.sin α • e₂, B₁ - A₀⟫| ≤ 1 := by
    intro α
    set p : EuclideanSpace ℝ (Fin d) := Real.cos α • u₀ + Real.sin α • e₂
    have hpu₀ : ⟪p, u₀⟫ = Real.cos α := by
      simpa [p] using inner_orthonormal_comb hu₀ he₂ horth (Real.cos α) (Real.sin α) 1 0
    have hpe₂ : ⟪p, e₂⟫ = Real.sin α := by
      simpa [p] using inner_orthonormal_comb hu₀ he₂ horth (Real.cos α) (Real.sin α) 0 1
    have hint_B_deriv :=
      M.absolutelyContinuousOnInterval_B.intervalIntegrable_deriv_of_finiteDimensional
    have hftc_B : ⟪p, B₁ - B₀⟫ = ∫ t in (0 : ℝ)..1, ⟪p, deriv M.B t⟫ := by
      have h1 : ∫ t in (0 : ℝ)..1, deriv M.B t = B₁ - B₀ := by
        simpa [M.B_zero, M.B_one] using
          M.absolutelyContinuousOnInterval_B.integral_deriv_eq_sub_of_finiteDimensional
      rw [← h1]
      exact ((innerSL ℝ p).intervalIntegral_comp_comm hint_B_deriv).symm
    have hφ_ae_hasDeriv : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt φ (deriv φ t) t := by
      filter_upwards [hae_φ_diff, (volume : Measure ℝ).ae_ne (1 : ℝ)] with t hdφ ht1 ht
      rw [uIoc_of_le zero_le_one] at ht
      exact (hdφ ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩).hasDerivAt
    set Ψ₁ : ℝ → ℝ := fun x ↦ -Real.cos (x - α)
    have hΨ₁_hasDeriv : ∀ x : ℝ, HasDerivAt Ψ₁ (Real.sin (x - α)) x := fun x ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ Real.cos (y - α)) (-Real.sin (x - α)) x := by
        simpa using ((hasDerivAt_id x).sub_const α).cos
      simpa [Ψ₁] using h1.const_mul (-1 : ℝ)
    have hfderiv_eq : ∀ {F : ℝ → ℝ} {F' x : ℝ}, HasDerivAt F F' x →
        ∀ v : ℝ, fderiv ℝ F x v = F' * v := fun {F F' x} h v ↦ by
      have h1 : fderiv ℝ F x 1 = F' := h.deriv
      simpa [h1, mul_comm] using map_smul (fderiv ℝ F x) v (1 : ℝ)
    have hΨ₁_c1 : ContDiff ℝ 1 Ψ₁ := by dsimp [Ψ₁]; fun_prop
    have hftc_cos : ∫ t in (0 : ℝ)..1, Real.sin (φ t - α) * deriv φ t =
        Real.cos α - Real.cos (θ - α) := by
      have h := hφ_ac.integral_fderiv_apply_eq_sub hφ_ae_hasDeriv hΨ₁_c1
      dsimp only at hφ0 hφ1
      rw [show (fun t ↦ fderiv ℝ Ψ₁ (φ t) (deriv φ t)) = _ from
        funext fun t ↦ hfderiv_eq (hΨ₁_hasDeriv (φ t)) (deriv φ t), hφ1, hφ0] at h
      dsimp [Ψ₁, θ, u₀] at h ⊢; rw [zero_sub, Real.cos_neg] at h; linarith
    set Ψ₂ : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, |Real.sin (s - α)|
    have hcont_abssin : Continuous (fun s : ℝ ↦ |Real.sin (s - α)|) := by fun_prop
    have hΨ₂_hasDeriv : ∀ x : ℝ, HasDerivAt Ψ₂ |Real.sin (x - α)| x := fun x ↦
      intervalIntegral.integral_hasDerivAt_right (hcont_abssin.intervalIntegrable 0 x)
        (hcont_abssin.stronglyMeasurableAtFilter volume (nhds x)) hcont_abssin.continuousAt
    have hΨ₂_c1 : ContDiff ℝ 1 Ψ₂ :=
      contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hΨ₂_hasDeriv x).differentiableAt, by
        have : deriv Ψ₂ = fun x ↦ |Real.sin (x - α)| := funext fun x ↦ (hΨ₂_hasDeriv x).deriv
        rw [this]; exact hcont_abssin⟩
    have hftc_abssin : ∫ t in (0 : ℝ)..1, |Real.sin (φ t - α)| * deriv φ t =
        ∫ s in (0 : ℝ)..θ, |Real.sin (s - α)| := by
      have h := hφ_ac.integral_fderiv_apply_eq_sub hφ_ae_hasDeriv hΨ₂_c1
      dsimp only at hφ0 hφ1
      rw [show (fun t ↦ fderiv ℝ Ψ₂ (φ t) (deriv φ t)) = _ from
        funext fun t ↦ hfderiv_eq (hΨ₂_hasDeriv (φ t)) (deriv φ t), hφ1, hφ0] at h
      dsimp [Ψ₂, θ, u₀] at h ⊢; simpa using h
    have htail : ∫ s in θ..Real.pi, Real.sin (s - α) = Real.cos α + Real.cos (θ - α) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hΨ₁_hasDeriv x)
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.sin (s - α)).intervalIntegrable θ Real.pi)
      rw [h]; dsimp [Ψ₁]; rw [Real.cos_pi_sub]; ring
    have hint_pB : IntervalIntegrable (fun t ↦ ⟪p, deriv M.B t⟫) volume 0 1 :=
      ⟨(innerSL ℝ p).integrable_comp hint_B_deriv.1, (innerSL ℝ p).integrable_comp hint_B_deriv.2⟩
    have hint_φ : IntervalIntegrable (deriv φ) volume 0 1 := hφ_ac.intervalIntegrable_deriv
    have hcont_φ : ContinuousOn φ (Icc (0 : ℝ) 1) := by
      simpa [uIcc_of_le zero_le_one] using hφ_ac.continuousOn
    have hint_sin_dφ : IntervalIntegrable (fun t ↦ Real.sin (φ t - α) * deriv φ t) volume 0 1 :=
      hint_φ.continuousOn_mul (by
        rw [uIcc_of_le zero_le_one]
        exact ((by fun_prop : Continuous fun x ↦ Real.sin (x - α))).comp_continuousOn hcont_φ)
    have hint_abssin_dφ :
        IntervalIntegrable (fun t ↦ |Real.sin (φ t - α)| * deriv φ t) volume 0 1 :=
      hint_φ.continuousOn_mul (by
        rw [uIcc_of_le zero_le_one]
        exact hcont_abssin.comp_continuousOn hcont_φ)
    set g : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (Real.sin (φ t - α) * deriv φ t) + ⟪p, deriv M.B t⟫
    have hint_g : IntervalIntegrable g volume 0 1 := (hint_sin_dφ.const_mul (1 / 2)).add hint_pB
    have hdecomp_inner : ⟪p, B₁ - A₀⟫ =
        (1 / 2 : ℝ) * (∫ s in θ..Real.pi, Real.sin (s - α)) + ∫ t in (0 : ℝ)..1, g t := by
      have hBA : B₁ - A₀ = u₀ + (B₁ - B₀) := by dsimp [u₀]; abel
      rw [hBA, inner_add_right, hpu₀, hftc_B, htail]
      dsimp [g]
      rw [intervalIntegral.integral_add (hint_sin_dφ.const_mul (1 / 2)) hint_pB,
        intervalIntegral.integral_const_mul, hftc_cos]; ring
    have hae_g : (fun t ↦ ‖g t‖) ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        fun t ↦ (1 / 2 : ℝ) * (|Real.sin (φ t - α)| * deriv φ t) := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hae_deriv_u, hae_tri, hae_u_deriv_formula,
        (volume : Measure ℝ).ae_ne (0 : ℝ)] with t hdu htri huf ht0 ht_icc
      have ht : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht_icc.1 ht0.symm, ht_icc.2⟩
      obtain ⟨hk0, hk1, hb_eq, _⟩ := triangle_eq_sub_imp (htri ht)
      set k : ℝ := if ‖deriv M.B t - deriv M.A t‖ = 0 then 0 else
        ‖deriv M.B t‖ / ‖deriv M.B t - deriv M.A t‖
      have hp_deriv_B : ⟪p, deriv M.B t⟫ = -(k * Real.sin (φ t - α) * deriv φ t) := by
        rw [hb_eq, ← hdu ht, (huf ht).2, real_inner_smul_right, real_inner_smul_right,
          inner_add_right, real_inner_smul_right, real_inner_smul_right, hpu₀, hpe₂, Real.sin_sub]
        ring
      have hcomb : g t = (1 / 2 - k) * Real.sin (φ t - α) * deriv φ t := by
        dsimp [g]; rw [hp_deriv_B]; ring
      rw [Real.norm_eq_abs, hcomb, abs_mul, abs_mul, abs_of_nonneg (huf ht).1]
      have hk_abs : |1 / 2 - k| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |1 / 2 - k| * |Real.sin (φ t - α)| * deriv φ t
          ≤ (1 / 2) * |Real.sin (φ t - α)| * deriv φ t :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hk_abs (abs_nonneg _)) (huf ht).1
        _ = (1 / 2) * (|Real.sin (φ t - α)| * deriv φ t) := by ring
    have hbound1 : |∫ s in θ..Real.pi, Real.sin (s - α)| ≤
        ∫ s in θ..Real.pi, |Real.sin (s - α)| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (μ := volume) (f := fun s ↦ Real.sin (s - α)) hθ_le
    have hbound2 : |∫ t in (0 : ℝ)..1, g t| ≤
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..θ, |Real.sin (s - α)| := by
      have h1 : |∫ t in (0 : ℝ)..1, g t| ≤ ∫ t in (0 : ℝ)..1, ‖g t‖ := by
        rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
      have h2 := intervalIntegral.integral_mono_ae_restrict zero_le_one hint_g.norm
        (hint_abssin_dφ.const_mul (1 / 2)) hae_g
      rw [intervalIntegral.integral_const_mul, hftc_abssin] at h2
      exact h1.trans h2
    have hsum_abs : (∫ s in (0 : ℝ)..θ, |Real.sin (s - α)|) +
        (∫ s in θ..Real.pi, |Real.sin (s - α)|) = 2 := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hcont_abssin.intervalIntegrable 0 θ) (hcont_abssin.intervalIntegrable θ Real.pi)]
      exact intervalIntegral_abs_sin_sub_eq_two α
    rw [hdecomp_inner]
    calc |(1 / 2 : ℝ) * (∫ s in θ..Real.pi, Real.sin (s - α)) + ∫ t in (0 : ℝ)..1, g t|
        ≤ |(1 / 2 : ℝ) * (∫ s in θ..Real.pi, Real.sin (s - α))| + |∫ t in (0 : ℝ)..1, g t| :=
          abs_add_le _ _
      _ = (1 / 2 : ℝ) * |∫ s in θ..Real.pi, Real.sin (s - α)| + |∫ t in (0 : ℝ)..1, g t| := by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * (∫ s in θ..Real.pi, |Real.sin (s - α)|) +
          (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..θ, |Real.sin (s - α)|) := by linarith
      _ = 1 := by linarith
  have hnorm_le : ‖B₁ - A₀‖ ≤ 1 := by
    have hvW : B₁ - A₀ ∈ W := by simpa [M.B_one] using (hplanar 1 ⟨zero_le_one, le_rfl⟩).2
    by_cases hv0 : B₁ - A₀ = 0
    · rw [hv0, norm_zero]; exact zero_le_one
    · have hnv : 0 < ‖B₁ - A₀‖ := norm_pos_iff.mpr hv0
      have hdecomp := mem_span_orthonormal_pair_eq hu₀ he₂ horth hvW
      have hnsq : ‖B₁ - A₀‖ ^ 2 = ⟪B₁ - A₀, u₀⟫ ^ 2 + ⟪B₁ - A₀, e₂⟫ ^ 2 := by
        conv_lhs => rw [hdecomp]
        exact norm_sq_of_orthonormal_comb hu₀ he₂ horth _ _
      set c₁ : ℝ := ⟪B₁ - A₀, u₀⟫ / ‖B₁ - A₀‖; set c₂ : ℝ := ⟪B₁ - A₀, e₂⟫ / ‖B₁ - A₀‖
      have hcsq : c₁ ^ 2 + c₂ ^ 2 = 1 := by dsimp [c₁, c₂]; field_simp [hnv.ne']; linarith
      set α : ℝ := if 0 ≤ c₂ then Real.arccos c₁ else -Real.arccos c₁
      have hc1_le : -1 ≤ c₁ ∧ c₁ ≤ 1 := ⟨by nlinarith [sq_nonneg c₂], by nlinarith [sq_nonneg c₂]⟩
      have hcos_α : Real.cos α = c₁ := by
        dsimp [α]; split_ifs
        · exact Real.cos_arccos hc1_le.1 hc1_le.2
        · rw [Real.cos_neg]; exact Real.cos_arccos hc1_le.1 hc1_le.2
      have hsin_α : Real.sin α = c₂ := by
        have hsq_c2 : √(1 - c₁ ^ 2) = |c₂| := by
          rw [show 1 - c₁ ^ 2 = c₂ ^ 2 by linarith, Real.sqrt_sq_eq_abs]
        dsimp [α]; split_ifs with h
        · rw [Real.sin_arccos, hsq_c2, abs_of_nonneg h]
        · rw [Real.sin_neg, Real.sin_arccos, hsq_c2, abs_of_neg (lt_of_not_ge h), neg_neg]
      have hinner_eq : ⟪Real.cos α • u₀ + Real.sin α • e₂, B₁ - A₀⟫ = ‖B₁ - A₀‖ := by
        rw [hcos_α, hsin_α, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_comm (B₁ - A₀) u₀, real_inner_comm (B₁ - A₀) e₂]
        dsimp [c₁, c₂]; field_simp [hnv.ne']; linarith
      have hbd := hproj_bound α
      rwa [hinner_eq, abs_of_pos hnv] at hbd
  exact ⟨e₂, he₂, horth, hplanar, hnorm_le⟩

private lemma extremalAngularMotion_const_of_angle_zero {d : ℕ}
    {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)} (M : SegmentMotion A₀ B₀ A₁ B₁)
    (hM : IsExtremalAngularMotion M) (h0 : angle (B₀ - A₀) (B₁ - A₁) = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, M.A t = A₀ ∧ M.B t = B₀ := by
  have htot0 : M.totalLength = 0 := by rw [isExtremalAngularMotion_iff.mp hM, h0]
  have hA0 : trajectoryLength M.A = 0 := by
    linarith [trajectoryLength_nonneg M.A, trajectoryLength_nonneg M.B, M.totalLength_def]
  have hB0 : trajectoryLength M.B = 0 := by
    linarith [trajectoryLength_nonneg M.A, trajectoryLength_nonneg M.B, M.totalLength_def]
  exact fun t ht ↦
    ⟨by simpa [M.A_zero] using trajectoryLength_eq_zero_imp_const M.lipschitz_A hA0 t ht,
     by simpa [M.B_zero] using trajectoryLength_eq_zero_imp_const M.lipschitz_B hB0 t ht⟩

/-- Every extremal angular motion stays inside a single 2-plane containing $A_0$ and $B_0$. -/
theorem extremalAngularMotion_is_planar {d : ℕ} {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (M : SegmentMotion A₀ B₀ A₁ B₁) (hM : IsExtremalAngularMotion M) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
      Module.finrank ℝ W ≤ 2 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, M.A t - A₀ ∈ W ∧ M.B t - A₀ ∈ W := by
  rcases eq_or_lt_of_le (angle_nonneg (B₀ - A₀) (B₁ - A₁)) with h0 | hpos
  · refine ⟨Submodule.span ℝ ({B₀ - A₀} : Set _),
      (finrank_span_singleton M.isUnitSegment_left.sub_ne_zero).le.trans (by omega),
      fun t ht ↦ ?_⟩
    obtain ⟨hAt, hBt⟩ := extremalAngularMotion_const_of_angle_zero M hM h0.symm t ht
    rw [hAt, hBt, sub_self]; exact ⟨Submodule.zero_mem _, Submodule.subset_span (by simp)⟩
  · obtain ⟨e₂, _, _, hplanar, _⟩ := extremalAngularMotion_planar_and_bound M hM hpos
    exact ⟨Submodule.span ℝ ({B₀ - A₀, e₂} : Set _), finrank_span_pair_le_two _ _, hplanar⟩

/-- Necessity for extremal angular motions: any extremal angular motion forces the four endpoints
$A_0, B_0, A_1, B_1$ to be coplanar and satisfy $\|B_1 - A_0\| \le 1$ and $\|B_0 - A_1\| \le 1$. -/
theorem extremalAngularMotion_imp_bounds {d : ℕ} {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (M : SegmentMotion A₀ B₀ A₁ B₁) (hM : IsExtremalAngularMotion M) :
    Coplanar ℝ ({A₀, B₀, A₁, B₁} : Set (EuclideanSpace ℝ (Fin d))) ∧
    ‖B₁ - A₀‖ ≤ 1 ∧ ‖B₀ - A₁‖ ≤ 1 := by
  have hcop : Coplanar ℝ ({A₀, B₀, A₁, B₁} : Set (EuclideanSpace ℝ (Fin d))) := by
    obtain ⟨W, hW_le, hplanar⟩ := extremalAngularMotion_is_planar M hM
    rw [coplanar_iff_finrank_le_two]
    have hsub : vectorSpan ℝ ({A₀, B₀, A₁, B₁} : Set (EuclideanSpace ℝ (Fin d))) ≤ W := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (by simp : A₀ ∈ ({A₀, B₀, A₁, B₁} : Set _)),
        Submodule.span_le]
      rintro v ⟨x, hx, rfl⟩
      simp only [mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [W.zero_mem]
      · simpa [M.B_zero] using (hplanar 0 ⟨le_rfl, zero_le_one⟩).2
      · simpa [M.A_one] using (hplanar 1 ⟨zero_le_one, le_rfl⟩).1
      · simpa [M.B_one] using (hplanar 1 ⟨zero_le_one, le_rfl⟩).2
    exact (Submodule.finrank_mono hsub).trans hW_le
  rcases eq_or_lt_of_le (angle_nonneg (B₀ - A₀) (B₁ - A₁)) with h0 | hpos
  · obtain ⟨hA1, hB1⟩ :=
      extremalAngularMotion_const_of_angle_zero M hM h0.symm 1 ⟨zero_le_one, le_rfl⟩
    rw [M.A_one] at hA1; rw [M.B_one] at hB1
    exact ⟨hcop, by rw [hB1, M.isUnitSegment_left.norm_sub],
      by rw [hA1, M.isUnitSegment_left.norm_sub]⟩
  · obtain ⟨_, _, _, _, hB1A0⟩ := extremalAngularMotion_planar_and_bound M hM hpos
    have hpos_swap : 0 < angle (A₀ - B₀) (A₁ - B₁) := by
      rw [show A₀ - B₀ = -(B₀ - A₀) by abel, show A₁ - B₁ = -(B₁ - A₁) by abel, angle_neg_neg]
      exact hpos
    obtain ⟨_, _, _, _, hA1B0⟩ :=
      extremalAngularMotion_planar_and_bound M.swap (M.swap_isExtremalAngularMotion hM) hpos_swap
    rw [norm_sub_rev A₁ B₀] at hA1B0
    exact ⟨hcop, hB1A0, hA1B0⟩

/-! ### Planar Rotations and Single-Rotation Characterization -/

/-- Rotate a vector in the oriented 2-plane spanned by an orthonormal pair $(e_1, e_2)$ through
signed angle $\varphi$. -/
noncomputable def planarRotVec {d : ℕ} (e₁ e₂ : EuclideanSpace ℝ (Fin d)) (φ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (Real.cos φ * ⟪v, e₁⟫ - Real.sin φ * ⟪v, e₂⟫) • e₁ +
  (Real.sin φ * ⟪v, e₁⟫ + Real.cos φ * ⟪v, e₂⟫) • e₂

theorem planarRotVec_def {d : ℕ} (e₁ e₂ : EuclideanSpace ℝ (Fin d)) (φ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    planarRotVec e₁ e₂ φ v =
      (Real.cos φ * ⟪v, e₁⟫ - Real.sin φ * ⟪v, e₂⟫) • e₁ +
      (Real.sin φ * ⟪v, e₁⟫ + Real.cos φ * ⟪v, e₂⟫) • e₂ := by rfl

/-- Rotate a point $P$ about center $O$ in the oriented 2-plane spanned by $(e_1, e_2)$ through
signed angle $\varphi$. -/
noncomputable def planarRotate {d : ℕ} (e₁ e₂ O : EuclideanSpace ℝ (Fin d)) (φ : ℝ)
    (P : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  O + planarRotVec e₁ e₂ φ (P - O)

theorem planarRotate_def {d : ℕ} (e₁ e₂ O : EuclideanSpace ℝ (Fin d)) (φ : ℝ)
    (P : EuclideanSpace ℝ (Fin d)) :
    planarRotate e₁ e₂ O φ P = O + planarRotVec e₁ e₂ φ (P - O) := by rfl

private lemma planarRotVec_zero {d : ℕ} {e₁ e₂ v : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0)
    (hv : v ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d)))) :
    planarRotVec e₁ e₂ 0 v = v := by
  rw [planarRotVec_def, Real.cos_zero, Real.sin_zero]
  simp only [one_mul, zero_mul, sub_zero, zero_add]
  exact (mem_span_orthonormal_pair_eq he₁ he₂ horth hv).symm

private lemma planarRotVec_sub {d : ℕ} (e₁ e₂ : EuclideanSpace ℝ (Fin d)) (φ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    planarRotVec e₁ e₂ φ (u - v) = planarRotVec e₁ e₂ φ u - planarRotVec e₁ e₂ φ v := by
  simp only [planarRotVec_def, inner_sub_left]; module

private lemma norm_planarRotVec {d : ℕ} {e₁ e₂ v : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0)
    (hv : v ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d)))) (φ : ℝ) :
    ‖planarRotVec e₁ e₂ φ v‖ = ‖v‖ := by
  have hsq : ‖planarRotVec e₁ e₂ φ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [planarRotVec_def, norm_sq_of_orthonormal_comb he₁ he₂ horth]
    have hv_sq : ‖v‖ ^ 2 = ⟪v, e₁⟫ ^ 2 + ⟪v, e₂⟫ ^ 2 := by
      conv_lhs => rw [mem_span_orthonormal_pair_eq he₁ he₂ horth hv]
      exact norm_sq_of_orthonormal_comb he₁ he₂ horth _ _
    rw [hv_sq]; linear_combination (⟪v, e₁⟫ ^ 2 + ⟪v, e₂⟫ ^ 2) * Real.sin_sq_add_cos_sq φ
  nlinarith only [hsq, norm_nonneg (planarRotVec e₁ e₂ φ v), norm_nonneg v]

private lemma planarRotVec_cos_sin {d : ℕ} {e₁ e₂ : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0) (r α φ : ℝ) :
    planarRotVec e₁ e₂ φ (r • (Real.cos α • e₁ + Real.sin α • e₂)) =
      r • (Real.cos (α + φ) • e₁ + Real.sin (α + φ) • e₂) := by
  have h1 : ⟪r • (Real.cos α • e₁ + Real.sin α • e₂), e₁⟫ = r * Real.cos α := by
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he₁, real_inner_comm e₁ e₂, horth]; ring
  have h2 : ⟪r • (Real.cos α • e₁ + Real.sin α • e₂), e₂⟫ = r * Real.sin α := by
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he₂, horth]; ring
  rw [planarRotVec_def, h1, h2, Real.cos_add, Real.sin_add]; module

private lemma hasDerivAt_planarRotate_arc {d : ℕ} (e₁ e₂ O P : EuclideanSpace ℝ (Fin d))
    (φ t : ℝ) :
    HasDerivAt (fun s ↦ planarRotate e₁ e₂ O (s * φ) P)
      ((-(Real.sin (t * φ)) * φ * ⟪P - O, e₁⟫ - Real.cos (t * φ) * φ * ⟪P - O, e₂⟫) • e₁ +
       (Real.cos (t * φ) * φ * ⟪P - O, e₁⟫ - Real.sin (t * φ) * φ * ⟪P - O, e₂⟫) • e₂) t := by
  have hd_lin : HasDerivAt (fun s : ℝ ↦ s * φ) φ t := by
    simpa using (hasDerivAt_id t).mul_const φ
  have h1 := (hd_lin.cos.mul_const ⟪P - O, e₁⟫).sub (hd_lin.sin.mul_const ⟪P - O, e₂⟫)
  have h2 := (hd_lin.sin.mul_const ⟪P - O, e₁⟫).add (hd_lin.cos.mul_const ⟪P - O, e₂⟫)
  simpa [planarRotate_def, planarRotVec_def, sub_eq_add_neg, neg_mul] using
    ((h1.smul_const e₁).add (h2.smul_const e₂)).const_add O

private lemma norm_deriv_planarRotate_arc {d : ℕ} {e₁ e₂ O P : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0)
    (hP : P - O ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d)))) (φ t : ℝ) :
    ‖deriv (fun s ↦ planarRotate e₁ e₂ O (s * φ) P) t‖ = ‖P - O‖ * |φ| := by
  set w := (-(Real.sin (t * φ)) * φ * ⟪P - O, e₁⟫ - Real.cos (t * φ) * φ * ⟪P - O, e₂⟫) • e₁ +
    (Real.cos (t * φ) * φ * ⟪P - O, e₁⟫ - Real.sin (t * φ) * φ * ⟪P - O, e₂⟫) • e₂
  rw [(hasDerivAt_planarRotate_arc e₁ e₂ O P φ t).deriv]
  have hsq : ‖w‖ ^ 2 = (‖P - O‖ * |φ|) ^ 2 := by
    dsimp [w]; rw [norm_sq_of_orthonormal_comb he₁ he₂ horth, mul_pow, sq_abs]
    have hv_sq : ‖P - O‖ ^ 2 = ⟪P - O, e₁⟫ ^ 2 + ⟪P - O, e₂⟫ ^ 2 := by
      conv_lhs => rw [mem_span_orthonormal_pair_eq he₁ he₂ horth hP]
      exact norm_sq_of_orthonormal_comb he₁ he₂ horth _ _
    rw [hv_sq]
    linear_combination (⟪P - O, e₁⟫ ^ 2 + ⟪P - O, e₂⟫ ^ 2) * φ ^ 2 * Real.sin_sq_add_cos_sq (t * φ)
  nlinarith only [hsq, norm_nonneg w, mul_nonneg (norm_nonneg (P - O)) (abs_nonneg φ)]

private lemma lipschitz_planarRotate_arc {d : ℕ} {e₁ e₂ O P : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0)
    (hP : P - O ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d)))) (φ : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun s ↦ planarRotate e₁ e₂ O (s * φ) P) (Icc (0 : ℝ) 1) := by
  set K : ℝ≥0 := ⟨‖P - O‖ * |φ|, mul_nonneg (norm_nonneg _) (abs_nonneg _)⟩
  refine ⟨K, (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_deriv_le
    (fun t _ ↦ (hasDerivAt_planarRotate_arc e₁ e₂ O P φ t).differentiableAt) fun t _ ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, norm_deriv_planarRotate_arc he₁ he₂ horth hP φ t]
  exact le_rfl

private lemma trajectoryLength_planarRotate_arc {d : ℕ} {e₁ e₂ O P : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0)
    (hP : P - O ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d)))) (φ : ℝ) :
    trajectoryLength (fun s ↦ planarRotate e₁ e₂ O (s * φ) P) = ‖P - O‖ * |φ| := by
  rw [trajectoryLength_eq_integral_norm_deriv (lipschitz_planarRotate_arc he₁ he₂ horth hP φ)]
  simp_rw [norm_deriv_planarRotate_arc he₁ he₂ horth hP φ]; simp

private lemma planarRotate_sub {d : ℕ} (e₁ e₂ O : EuclideanSpace ℝ (Fin d)) (φ : ℝ)
    (A B : EuclideanSpace ℝ (Fin d)) :
    planarRotate e₁ e₂ O φ B - planarRotate e₁ e₂ O φ A = planarRotVec e₁ e₂ φ (B - A) := by
  rw [planarRotate_def, planarRotate_def, add_sub_add_left_eq_sub,
    ← planarRotVec_sub, show (B - O) - (A - O) = B - A by abel]

/-- A planar rotation motion of a unit segment $A_0 B_0$ about a center $O$ through signed angle
$\varphi$ in the 2-plane spanned by an orthonormal pair $(e_1, e_2)$. -/
noncomputable def planarRotationMotion {d : ℕ} (e₁ e₂ O : EuclideanSpace ℝ (Fin d)) (φ : ℝ)
    {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0)
    (hA₀ : A₀ - O ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d))))
    (hB₀ : B₀ - O ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d))))
    (hunit : IsUnitSegment A₀ B₀)
    (hA₁ : planarRotate e₁ e₂ O φ A₀ = A₁) (hB₁ : planarRotate e₁ e₂ O φ B₀ = B₁) :
    SegmentMotion A₀ B₀ A₁ B₁ where
  A s := planarRotate e₁ e₂ O (s * φ) A₀
  B s := planarRotate e₁ e₂ O (s * φ) B₀
  A_zero := by rw [zero_mul, planarRotate_def, planarRotVec_zero he₁ he₂ horth hA₀]; abel
  A_one := by rw [one_mul, hA₁]
  B_zero := by rw [zero_mul, planarRotate_def, planarRotVec_zero he₁ he₂ horth hB₀]; abel
  B_one := by rw [one_mul, hB₁]
  unit_dist s _ := by
    have hBA : B₀ - A₀ ∈ Submodule.span ℝ ({e₁, e₂} : Set _) := by
      rw [show B₀ - A₀ = (B₀ - O) - (A₀ - O) by abel]; exact Submodule.sub_mem _ hB₀ hA₀
    rw [planarRotate_sub, norm_planarRotVec he₁ he₂ horth hBA, hunit.norm_sub]
  lipschitz_A := lipschitz_planarRotate_arc he₁ he₂ horth hA₀ φ
  lipschitz_B := lipschitz_planarRotate_arc he₁ he₂ horth hB₀ φ

/-- The total length of a planar rotation about $O$ through angle $\varphi$ is
$\|A_0 - O\|\cdot|\varphi| + \|B_0 - O\|\cdot|\varphi|$. -/
theorem planarRotationMotion_totalLength {d : ℕ} (e₁ e₂ O : EuclideanSpace ℝ (Fin d)) (φ : ℝ)
    {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0)
    (hA₀ : A₀ - O ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d))))
    (hB₀ : B₀ - O ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d))))
    (hunit : IsUnitSegment A₀ B₀)
    (hA₁ : planarRotate e₁ e₂ O φ A₀ = A₁) (hB₁ : planarRotate e₁ e₂ O φ B₀ = B₁) :
    (planarRotationMotion e₁ e₂ O φ he₁ he₂ horth hA₀ hB₀ hunit hA₁ hB₁).totalLength =
      ‖A₀ - O‖ * |φ| + ‖B₀ - O‖ * |φ| := by
  rw [SegmentMotion.totalLength_def]
  exact congrArg₂ (· + ·) (trajectoryLength_planarRotate_arc he₁ he₂ horth hA₀ φ)
    (trajectoryLength_planarRotate_arc he₁ he₂ horth hB₀ φ)

private lemma angle_planarRotVec {d : ℕ} {e₁ e₂ v : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0)
    (hv : v ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d))))
    (hv1 : ‖v‖ = 1) {φ : ℝ} (hφ : |φ| ≤ Real.pi) :
    angle v (planarRotVec e₁ e₂ φ v) = |φ| := by
  have hv_rot : ‖planarRotVec e₁ e₂ φ v‖ = 1 := by rw [norm_planarRotVec he₁ he₂ horth hv, hv1]
  have hinner : ⟪v, planarRotVec e₁ e₂ φ v⟫ = Real.cos φ := by
    have hv_sq : ⟪v, e₁⟫ ^ 2 + ⟪v, e₂⟫ ^ 2 = 1 := by
      have h := norm_sq_of_orthonormal_comb he₁ he₂ horth ⟪v, e₁⟫ ⟪v, e₂⟫
      rw [← mem_span_orthonormal_pair_eq he₁ he₂ horth hv, hv1, one_pow] at h; exact h.symm
    rw [planarRotVec_def, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linear_combination Real.cos φ * hv_sq
  rw [angle, hinner, hv1, hv_rot, mul_one, div_one, ← Real.cos_abs,
    Real.arccos_cos (abs_nonneg φ) hφ]

/-- A planar rotation through signed angle $\varphi$ ($|\varphi| \le \pi$) about a center
$O \in A_0 B_0$ is an extremal angular motion. -/
theorem planarRotationMotion_isExtremal_of_mem_segment {d : ℕ}
    (e₁ e₂ O : EuclideanSpace ℝ (Fin d)) (φ : ℝ) {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0)
    (hA₀ : A₀ - O ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d))))
    (hB₀ : B₀ - O ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d))))
    (hunit : IsUnitSegment A₀ B₀)
    (hA₁ : planarRotate e₁ e₂ O φ A₀ = A₁) (hB₁ : planarRotate e₁ e₂ O φ B₀ = B₁)
    (hφ : |φ| ≤ Real.pi) (hO : O ∈ segment ℝ A₀ B₀) :
    IsExtremalAngularMotion
      (planarRotationMotion e₁ e₂ O φ he₁ he₂ horth hA₀ hB₀ hunit hA₁ hB₁) := by
  rw [isExtremalAngularMotion_iff, planarRotationMotion_totalLength]
  have hsum : ‖A₀ - O‖ + ‖B₀ - O‖ = 1 := by rw [mem_segment_iff_norm_sub_add.mp hO, hunit.norm_sub]
  have hBA : B₀ - A₀ ∈ Submodule.span ℝ ({e₁, e₂} : Set _) := by
    rw [show B₀ - A₀ = (B₀ - O) - (A₀ - O) by abel]; exact Submodule.sub_mem _ hB₀ hA₀
  rw [← hB₁, ← hA₁, planarRotate_sub, angle_planarRotVec he₁ he₂ horth hBA hunit.norm_sub hφ,
    ← add_mul, hsum, one_mul]

/-- Characterization of when a single planar rotation through nonzero angle $\varphi$
($0 < |\varphi| \le \pi$) is an extremal angular motion: its total length equals $|\varphi|$ if
and only if the center $O$ lies on both segments $A_0 B_0$ and $A_1 B_1$ with
$\|A_0 - O\| = \|A_1 - O\|$. -/
theorem single_rotation_extremal_iff {d : ℕ} (e₁ e₂ O : EuclideanSpace ℝ (Fin d)) (φ : ℝ)
    {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0)
    (hA₀ : A₀ - O ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d))))
    (hB₀ : B₀ - O ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d))))
    (hunit : IsUnitSegment A₀ B₀)
    (hA₁ : planarRotate e₁ e₂ O φ A₀ = A₁) (hB₁ : planarRotate e₁ e₂ O φ B₀ = B₁)
    (hφ0 : φ ≠ 0) (hφpi : |φ| ≤ Real.pi) :
    IsExtremalAngularMotion
        (planarRotationMotion e₁ e₂ O φ he₁ he₂ horth hA₀ hB₀ hunit hA₁ hB₁) ↔
      O ∈ segment ℝ A₀ B₀ ∧ O ∈ segment ℝ A₁ B₁ ∧ ‖A₀ - O‖ = ‖A₁ - O‖ := by
  have hA1_norm : ‖A₁ - O‖ = ‖A₀ - O‖ := by
    rw [← hA₁, planarRotate_def, add_sub_cancel_left, norm_planarRotVec he₁ he₂ horth hA₀]
  have hB1_norm : ‖B₁ - O‖ = ‖B₀ - O‖ := by
    rw [← hB₁, planarRotate_def, add_sub_cancel_left, norm_planarRotVec he₁ he₂ horth hB₀]
  have hBA : B₀ - A₀ ∈ Submodule.span ℝ ({e₁, e₂} : Set _) := by
    rw [show B₀ - A₀ = (B₀ - O) - (A₀ - O) by abel]; exact Submodule.sub_mem _ hB₀ hA₀
  have hunit1 : ‖B₁ - A₁‖ = 1 := by
    rw [← hB₁, ← hA₁, planarRotate_sub, norm_planarRotVec he₁ he₂ horth hBA, hunit.norm_sub]
  constructor
  · intro hM
    rw [isExtremalAngularMotion_iff, planarRotationMotion_totalLength, ← hB₁, ← hA₁,
      planarRotate_sub, angle_planarRotVec he₁ he₂ horth hBA hunit.norm_sub hφpi, ← add_mul] at hM
    have hsum : ‖A₀ - O‖ + ‖B₀ - O‖ = 1 := mul_right_cancel₀ (abs_ne_zero.mpr hφ0) (by linarith)
    exact ⟨mem_segment_iff_norm_sub_add.mpr (by rw [hsum, hunit.norm_sub]),
      mem_segment_iff_norm_sub_add.mpr (by rw [hA1_norm, hB1_norm, hsum, hunit1]), hA1_norm.symm⟩
  · rintro ⟨hO₀, _, _⟩
    exact planarRotationMotion_isExtremal_of_mem_segment e₁ e₂ O φ he₁ he₂ horth hA₀ hB₀
      hunit hA₁ hB₁ hφpi hO₀

/-! ### Two-Rotation Sufficiency, Theorem 3, and Sharpness at $\theta = \pi$ -/

private lemma exists_orthonormal_pair_nonneg_inner {d : ℕ} (hd : 2 ≤ d)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hW : Module.finrank ℝ W ≤ 2)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (hvW : v ∈ W)
    (w : EuclideanSpace ℝ (Fin d)) :
    ∃ e₂ : EuclideanSpace ℝ (Fin d), ‖e₂‖ = 1 ∧ ⟪v, e₂⟫ = 0 ∧ 0 ≤ ⟪w, e₂⟫ ∧
      W ≤ Submodule.span ℝ ({v, e₂} : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨e₂₀, he₂₀, horth₀, hW_le⟩ := exists_orthonormal_pair_of_finrank_le_two hd W hW hv hvW
  by_cases h : 0 ≤ ⟪w, e₂₀⟫
  · exact ⟨e₂₀, he₂₀, horth₀, h, hW_le⟩
  · refine ⟨-e₂₀, by simp [he₂₀], by simp [horth₀], by rw [inner_neg_right]; linarith, ?_⟩
    rwa [span_pair_neg_right]

private lemma exists_two_rotation_of_le {d : ℕ} (hd : 2 ≤ d)
    {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (h₀ : IsUnitSegment A₀ B₀) (h₁ : IsUnitSegment A₁ B₁)
    (hcop : Coplanar ℝ ({A₀, B₀, A₁, B₁} : Set (EuclideanSpace ℝ (Fin d))))
    (hB₁A₀ : ‖B₁ - A₀‖ ≤ 1) (hB₀A₁ : ‖B₀ - A₁‖ ≤ 1) (hle : ‖B₀ - A₁‖ ≤ ‖B₁ - A₀‖) :
    ∃ (e₁ e₂ A' B' O₂ : EuclideanSpace ℝ (Fin d)) (φ₁ φ₂ : ℝ)
      (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0)
      (hA₀ : A₀ - A₀ ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d))))
      (hB₀ : B₀ - A₀ ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d))))
      (hA' : A' - O₂ ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d))))
      (hB' : B' - O₂ ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d))))
      (hunit' : IsUnitSegment A' B')
      (hrot1A : planarRotate e₁ e₂ A₀ φ₁ A₀ = A') (hrot1B : planarRotate e₁ e₂ A₀ φ₁ B₀ = B')
      (hrot2A : planarRotate e₁ e₂ O₂ φ₂ A' = A₁) (hrot2B : planarRotate e₁ e₂ O₂ φ₂ B' = B₁),
      0 ≤ φ₁ ∧ 0 ≤ φ₂ ∧ φ₁ + φ₂ = angle (B₀ - A₀) (B₁ - A₁) ∧ O₂ ∈ segment ℝ A' B' ∧
      IsExtremalAngularMotion
        ((planarRotationMotion e₁ e₂ A₀ φ₁ he₁ he₂ horth hA₀ hB₀ h₀ hrot1A hrot1B).trans
          (planarRotationMotion e₁ e₂ O₂ φ₂ he₁ he₂ horth hA' hB' hunit' hrot2A hrot2B)) := by
  have hW_finrank : Module.finrank ℝ
      (vectorSpan ℝ ({A₀, B₀, A₁, B₁} : Set (EuclideanSpace ℝ (Fin d)))) ≤ 2 :=
    coplanar_iff_finrank_le_two.mp hcop
  set W₀ := vectorSpan ℝ ({A₀, B₀, A₁, B₁} : Set (EuclideanSpace ℝ (Fin d)))
  have hB0A0_W : B₀ - A₀ ∈ W₀ := vsub_mem_vectorSpan ℝ (by simp) (by simp)
  have hA1A0_W : A₁ - A₀ ∈ W₀ := vsub_mem_vectorSpan ℝ (by simp) (by simp)
  have hB1A1_W : B₁ - A₁ ∈ W₀ := vsub_mem_vectorSpan ℝ (by simp) (by simp)
  rcases eq_or_ne A₁ A₀ with rfl | hA_eq
  · set e₁ : EuclideanSpace ℝ (Fin d) := B₀ - A₁
    have he₁ : ‖e₁‖ = 1 := h₀.norm_sub
    obtain ⟨e₂, he₂, horth, hy_nn, hW₀_le⟩ :=
      exists_orthonormal_pair_nonneg_inner hd W₀ hW_finrank he₁ hB0A0_W (B₁ - A₁)
    have hB1_span : B₁ - A₁ ∈ Submodule.span ℝ ({e₁, e₂} : Set _) := hW₀_le hB1A1_W
    set θ := angle (B₀ - A₁) (B₁ - A₁); have hθ_nn : 0 ≤ θ := angle_nonneg _ _
    have hc1 : ⟪B₁ - A₁, e₁⟫ = Real.cos θ := by
      rw [real_inner_comm, inner_eq_cos_angle_of_unit he₁ h₁.norm_sub]
    have hc2 : ⟪B₁ - A₁, e₂⟫ = Real.sin θ := by
      have hsq : ⟪B₁ - A₁, e₁⟫ ^ 2 + ⟪B₁ - A₁, e₂⟫ ^ 2 = 1 := by
        have h := norm_sq_of_orthonormal_comb he₁ he₂ horth ⟪B₁ - A₁, e₁⟫ ⟪B₁ - A₁, e₂⟫
        rw [← mem_span_orthonormal_pair_eq he₁ he₂ horth hB1_span, h₁.norm_sub, one_pow] at h
        exact h.symm
      rw [hc1] at hsq
      have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn (angle_le_pi _ _)
      nlinarith only [hsq, Real.sin_sq_add_cos_sq θ, hy_nn, hsin_nn]
    have hB1_eq : B₁ - A₁ = Real.cos θ • e₁ + Real.sin θ • e₂ := by
      rw [← hc1, ← hc2]; exact mem_span_orthonormal_pair_eq he₁ he₂ horth hB1_span
    have hrot1A : planarRotate e₁ e₂ A₁ θ A₁ = A₁ := by simp [planarRotate_def, planarRotVec_def]
    have hrot1B : planarRotate e₁ e₂ A₁ θ B₀ = B₁ := by
      rw [planarRotate_def, planarRotVec_def, show B₀ - A₁ = e₁ from rfl,
        real_inner_self_eq_norm_sq, he₁, horth]
      simp only [one_pow, mul_one, mul_zero, sub_zero, add_zero]; rw [← hB1_eq]; abel
    have hA0_mem : A₁ - A₁ ∈ Submodule.span ℝ ({e₁, e₂} : Set _) := by
      rw [sub_self]; exact Submodule.zero_mem _
    have hB0_mem : B₀ - A₁ ∈ Submodule.span ℝ ({e₁, e₂} : Set _) :=
      Submodule.subset_span (by simp [e₁])
    have hrot2A : planarRotate e₁ e₂ A₁ 0 A₁ = A₁ := by simp [planarRotate_def, planarRotVec_def]
    have hrot2B : planarRotate e₁ e₂ A₁ 0 B₁ = B₁ := by
      rw [planarRotate_def, planarRotVec_zero he₁ he₂ horth hB1_span]; abel
    refine ⟨e₁, e₂, A₁, B₁, A₁, θ, 0, he₁, he₂, horth, hA0_mem, hB0_mem, hA0_mem, hB1_span,
      h₁, hrot1A, hrot1B, hrot2A, hrot2B, hθ_nn, le_rfl, add_zero θ, left_mem_segment ℝ A₁ B₁, ?_⟩
    rw [isExtremalAngularMotion_iff, SegmentMotion.trans_totalLength,
      planarRotationMotion_totalLength, planarRotationMotion_totalLength]
    simp [h₀.norm_sub, abs_of_nonneg hθ_nn, θ]
  · have ha_pos : 0 < ‖A₁ - A₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hA_eq)
    set a : ℝ := ‖A₁ - A₀‖; set e₁ : EuclideanSpace ℝ (Fin d) := a⁻¹ • (A₁ - A₀)
    have he₁ : ‖e₁‖ = 1 := by
      dsimp [e₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le),
        inv_mul_cancel₀ ha_pos.ne']
    obtain ⟨e₂, he₂, horth, hy₁_nn, hW₀_le⟩ :=
      exists_orthonormal_pair_nonneg_inner hd W₀ hW_finrank he₁ (W₀.smul_mem _ hA1A0_W) (B₁ - A₁)
    have hB0_span : B₀ - A₀ ∈ Submodule.span ℝ ({e₁, e₂} : Set _) := hW₀_le hB0A0_W
    have hB1_span : B₁ - A₁ ∈ Submodule.span ℝ ({e₁, e₂} : Set _) := hW₀_le hB1A1_W
    have hA1_eq : A₁ - A₀ = a • e₁ := by dsimp [e₁]; rw [smul_inv_smul₀ ha_pos.ne']
    set x₀ : ℝ := ⟪B₀ - A₀, e₁⟫; set y₀ : ℝ := ⟪B₀ - A₀, e₂⟫
    set x₁ : ℝ := a + ⟪B₁ - A₁, e₁⟫; set y₁ : ℝ := ⟪B₁ - A₁, e₂⟫
    have hB0_coord : B₀ - A₀ = x₀ • e₁ + y₀ • e₂ :=
      mem_span_orthonormal_pair_eq he₁ he₂ horth hB0_span
    have hB1_coord : B₁ - A₁ = (x₁ - a) • e₁ + y₁ • e₂ := by
      simpa [x₁, y₁] using mem_span_orthonormal_pair_eq he₁ he₂ horth hB1_span
    have hB0_sq : x₀ ^ 2 + y₀ ^ 2 = 1 := by
      have h := norm_sq_of_orthonormal_comb he₁ he₂ horth x₀ y₀
      rw [← hB0_coord, h₀.norm_sub, one_pow] at h; exact h.symm
    have hB1_sq : (a - x₁) ^ 2 + y₁ ^ 2 = 1 := by
      have h := norm_sq_of_orthonormal_comb he₁ he₂ horth (x₁ - a) y₁
      rw [← hB1_coord, h₁.norm_sub, one_pow] at h; linarith
    have hB0A1_sq : ‖B₀ - A₁‖ ^ 2 = 1 + a ^ 2 - 2 * a * x₀ := by
      have hdiff : B₀ - A₁ = (x₀ - a) • e₁ + y₀ • e₂ := by
        rw [show B₀ - A₁ = (B₀ - A₀) - (A₁ - A₀) by abel, hB0_coord, hA1_eq]; module
      rw [hdiff, norm_sq_of_orthonormal_comb he₁ he₂ horth]; linarith
    have hB1A0_sq : ‖B₁ - A₀‖ ^ 2 = 1 + a ^ 2 - 2 * a * (a - x₁) := by
      have hdiff : B₁ - A₀ = x₁ • e₁ + y₁ • e₂ := by
        rw [show B₁ - A₀ = (B₁ - A₁) + (A₁ - A₀) by abel, hB1_coord, hA1_eq]; module
      rw [hdiff, norm_sq_of_orthonormal_comb he₁ he₂ horth]; linarith
    have hx₀_ge : a / 2 ≤ x₀ := by
      nlinarith only [hB0A1_sq, hB₀A₁, norm_nonneg (B₀ - A₁), ha_pos]
    have hax₁_ge : a / 2 ≤ a - x₁ := by
      nlinarith only [hB1A0_sq, hB₁A₀, norm_nonneg (B₁ - A₀), ha_pos]
    have hx₀_ge_ax₁ : a - x₁ ≤ x₀ := by
      nlinarith only [hB0A1_sq, hB1A0_sq, hle, norm_nonneg (B₀ - A₁), norm_nonneg (B₁ - A₀), ha_pos]
    have hx₀_pos : 0 < x₀ := by linarith
    have hax₁_pos : 0 < a - x₁ := by linarith
    have hy₀_le : |y₀| ≤ y₁ := by
      have h1 : |y₀| ^ 2 ≤ y₁ ^ 2 := by
        rw [sq_abs]; nlinarith only [hB0_sq, hB1_sq, hx₀_ge_ax₁, hx₀_pos, hax₁_pos]
      nlinarith only [h1, abs_nonneg y₀, hy₁_nn]
    set α₀ : ℝ := Real.arcsin y₀; set α₁ : ℝ := Real.arcsin y₁
    have hy₁_lt1 : y₁ < 1 := by nlinarith only [hB1_sq, sq_pos_of_pos hax₁_pos]
    have hy₀_bd : -1 ≤ y₀ ∧ y₀ ≤ 1 :=
      ⟨by nlinarith only [hB0_sq, sq_nonneg x₀], by nlinarith only [hB0_sq, sq_nonneg x₀]⟩
    have hsin_α₀ : Real.sin α₀ = y₀ := Real.sin_arcsin hy₀_bd.1 hy₀_bd.2
    have hcos_α₀ : Real.cos α₀ = x₀ := by
      rw [Real.cos_arcsin, show 1 - y₀ ^ 2 = x₀ ^ 2 by linarith, Real.sqrt_sq hx₀_pos.le]
    have hsin_α₁ : Real.sin α₁ = y₁ := Real.sin_arcsin (by linarith) hy₁_lt1.le
    have hcos_α₁ : Real.cos α₁ = a - x₁ := by
      rw [Real.cos_arcsin, show 1 - y₁ ^ 2 = (a - x₁) ^ 2 by linarith, Real.sqrt_sq hax₁_pos.le]
    have hα₁_lt : α₁ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hy₁_lt1
    have hα₀_le : α₀ ≤ α₁ := Real.arcsin_le_arcsin ((le_abs_self y₀).trans hy₀_le)
    have hneg_α₁_le : -α₁ ≤ α₀ := by
      rw [← Real.arcsin_neg]; exact Real.arcsin_le_arcsin (by linarith [(abs_le.mp hy₀_le).1])
    set φ₁ : ℝ := α₁ - α₀; set φ₂ : ℝ := Real.pi - 2 * α₁
    set t₁ : ℝ := (a / 2) / (a - x₁)
    set u' : EuclideanSpace ℝ (Fin d) := Real.cos α₁ • e₁ + Real.sin α₁ • e₂
    set B' : EuclideanSpace ℝ (Fin d) := A₀ + u'
    set X₁ : EuclideanSpace ℝ (Fin d) := A₀ + t₁ • u'
    have ht₁_pos : 0 < t₁ := div_pos (by linarith) hax₁_pos
    have ht₁_le1 : t₁ ≤ 1 := (div_le_one hax₁_pos).mpr hax₁_ge
    have hu'_norm : ‖u'‖ = 1 := by
      have hsq : ‖u'‖ ^ 2 = 1 := by
        dsimp [u']; rw [norm_sq_of_orthonormal_comb he₁ he₂ horth, Real.cos_sq_add_sin_sq]
      nlinarith only [hsq, norm_nonneg u']
    have hunit' : IsUnitSegment A₀ B' := by rw [isUnitSegment_iff]; simpa [B'] using hu'_norm
    have hφ₁_nn : 0 ≤ φ₁ := by linarith
    have hφ₂_nn : 0 ≤ φ₂ := by linarith
    have hrot1A : planarRotate e₁ e₂ A₀ φ₁ A₀ = A₀ := by simp [planarRotate_def, planarRotVec_def]
    have hrot1B : planarRotate e₁ e₂ A₀ φ₁ B₀ = B' := by
      rw [planarRotate_def,
        show B₀ - A₀ = (1 : ℝ) • (Real.cos α₀ • e₁ + Real.sin α₀ • e₂) by
          rw [one_smul, hcos_α₀, hsin_α₀]; exact hB0_coord,
        planarRotVec_cos_sin he₁ he₂ horth 1 α₀ φ₁, one_smul,
        show α₀ + φ₁ = α₁ by dsimp [φ₁]; ring]
    have ht1_mul : t₁ * (a - x₁) = a / 2 := div_mul_cancel₀ (a / 2) hax₁_pos.ne'
    have hX1_A1 : X₁ - A₁ = t₁ • (B₁ - A₁) := by
      have h1 : X₁ - A₁ = t₁ • u' - (A₁ - A₀) := by dsimp [X₁]; abel
      rw [h1, hA1_eq, hB1_coord]; dsimp [u']; rw [hcos_α₁, hsin_α₁]
      have hcoeff : t₁ * (a - x₁) - a = t₁ * (x₁ - a) := by linarith
      calc t₁ • ((a - x₁) • e₁ + y₁ • e₂) - a • e₁
          = (t₁ * (a - x₁) - a) • e₁ + (t₁ * y₁) • e₂ := by module
        _ = (t₁ * (x₁ - a)) • e₁ + (t₁ * y₁) • e₂ := by rw [hcoeff]
        _ = t₁ • ((x₁ - a) • e₁ + y₁ • e₂) := by module
    have hrot2A : planarRotate e₁ e₂ X₁ φ₂ A₀ = A₁ := by
      rw [planarRotate_def,
        show A₀ - X₁ = (-t₁) • (Real.cos α₁ • e₁ + Real.sin α₁ • e₂) by dsimp [X₁, u']; module,
        planarRotVec_cos_sin he₁ he₂ horth (-t₁) α₁ φ₂,
        show α₁ + φ₂ = Real.pi - α₁ by dsimp [φ₂]; ring, Real.cos_pi_sub, Real.sin_pi_sub]
      refine (sub_left_inj (a := A₀)).mp ?_
      rw [hA1_eq]; dsimp [X₁, u']; rw [hcos_α₁, hsin_α₁]
      calc A₀ + t₁ • ((a - x₁) • e₁ + y₁ • e₂) + (-t₁) • (-(a - x₁) • e₁ + y₁ • e₂) - A₀
          = (t₁ * (a - x₁) + t₁ * (a - x₁)) • e₁ := by module
        _ = a • e₁ := by rw [show t₁ * (a - x₁) + t₁ * (a - x₁) = a by linarith]
    have hrot2B : planarRotate e₁ e₂ X₁ φ₂ B' = B₁ := by
      rw [planarRotate_def,
        show B' - X₁ = (1 - t₁) • (Real.cos α₁ • e₁ + Real.sin α₁ • e₂) by
          dsimp [B', X₁, u']; module,
        planarRotVec_cos_sin he₁ he₂ horth (1 - t₁) α₁ φ₂,
        show α₁ + φ₂ = Real.pi - α₁ by dsimp [φ₂]; ring, Real.cos_pi_sub, Real.sin_pi_sub,
        show -Real.cos α₁ • e₁ + Real.sin α₁ • e₂ = B₁ - A₁ by
          rw [hB1_coord, hcos_α₁, hsin_α₁]; module,
        eq_add_of_sub_eq hX1_A1]; module
    have hang_eq : φ₁ + φ₂ = angle (B₀ - A₀) (B₁ - A₁) := by
      have hsum_val : φ₁ + φ₂ = Real.pi - α₁ - α₀ := by dsimp [φ₁, φ₂]; ring
      have hinner : ⟪B₀ - A₀, B₁ - A₁⟫ = Real.cos (φ₁ + φ₂) := by
        rw [hB0_coord, hB1_coord, ← hcos_α₀, ← hsin_α₀,
          show x₁ - a = -Real.cos α₁ by linarith [hcos_α₁], ← hsin_α₁,
          inner_orthonormal_comb he₁ he₂ horth, hsum_val,
          Real.cos_sub, Real.cos_pi_sub, Real.sin_pi_sub]; ring
      rw [angle, hinner, h₀.norm_sub, h₁.norm_sub, mul_one, div_one,
        Real.arccos_cos (by linarith) (by linarith)]
    have hA0_mem : A₀ - A₀ ∈ Submodule.span ℝ ({e₁, e₂} : Set _) := by
      rw [sub_self]; exact Submodule.zero_mem _
    have hu'_mem : u' ∈ Submodule.span ℝ ({e₁, e₂} : Set _) :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hA'_mem : A₀ - X₁ ∈ Submodule.span ℝ ({e₁, e₂} : Set _) := by
      rw [show A₀ - X₁ = (-t₁) • u' by dsimp [X₁]; module]; exact Submodule.smul_mem _ _ hu'_mem
    have hB'_mem : B' - X₁ ∈ Submodule.span ℝ ({e₁, e₂} : Set _) := by
      rw [show B' - X₁ = (1 - t₁) • u' by dsimp [B', X₁]; module]
      exact Submodule.smul_mem _ _ hu'_mem
    have hX1_seg : X₁ ∈ segment ℝ A₀ B' :=
      ⟨1 - t₁, t₁, by linarith, ht₁_pos.le, by ring, by dsimp [B', X₁]; module⟩
    refine ⟨e₁, e₂, A₀, B', X₁, φ₁, φ₂, he₁, he₂, horth, hA0_mem, hB0_span, hA'_mem, hB'_mem,
      hunit', hrot1A, hrot1B, hrot2A, hrot2B, hφ₁_nn, hφ₂_nn, hang_eq, hX1_seg, ?_⟩
    rw [isExtremalAngularMotion_iff, SegmentMotion.trans_totalLength,
      planarRotationMotion_totalLength, planarRotationMotion_totalLength,
      ← hang_eq, sub_self, norm_zero, zero_mul, zero_add, h₀.norm_sub, one_mul,
      abs_of_nonneg hφ₁_nn, abs_of_nonneg hφ₂_nn, ← add_mul,
      mem_segment_iff_norm_sub_add.mp hX1_seg, hunit'.norm_sub, one_mul]

/-- Two-rotation sufficiency for extremal angular motions: whenever $A_0, B_0, A_1, B_1$ are
coplanar in $\mathbb{R}^d$ ($d \ge 2$) and satisfy $\|B_1 - A_0\| \le 1$ and $\|B_0 - A_1\| \le 1$,
there exists an extremal angular motion consisting of two planar rotations in the same direction,
with the first rotation centered at $A_0$ or $B_0$. -/
theorem exists_two_rotation_extremalAngularMotion {d : ℕ} (hd : 2 ≤ d)
    {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)} (h₀ : IsUnitSegment A₀ B₀) (h₁ : IsUnitSegment A₁ B₁)
    (hcop : Coplanar ℝ ({A₀, B₀, A₁, B₁} : Set (EuclideanSpace ℝ (Fin d))))
    (hB₁A₀ : ‖B₁ - A₀‖ ≤ 1) (hB₀A₁ : ‖B₀ - A₁‖ ≤ 1) :
    ∃ (e₁ e₂ A' B' O₁ O₂ : EuclideanSpace ℝ (Fin d)) (φ₁ φ₂ : ℝ)
      (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0)
      (hA₀ : A₀ - O₁ ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d))))
      (hB₀ : B₀ - O₁ ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d))))
      (hA' : A' - O₂ ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d))))
      (hB' : B' - O₂ ∈ Submodule.span ℝ ({e₁, e₂} : Set (EuclideanSpace ℝ (Fin d))))
      (hunit' : IsUnitSegment A' B')
      (hrot1A : planarRotate e₁ e₂ O₁ φ₁ A₀ = A') (hrot1B : planarRotate e₁ e₂ O₁ φ₁ B₀ = B')
      (hrot2A : planarRotate e₁ e₂ O₂ φ₂ A' = A₁) (hrot2B : planarRotate e₁ e₂ O₂ φ₂ B' = B₁),
      (O₁ = A₀ ∨ O₁ = B₀) ∧ 0 ≤ φ₁ ∧ 0 ≤ φ₂ ∧ φ₁ + φ₂ = angle (B₀ - A₀) (B₁ - A₁) ∧
      O₁ ∈ segment ℝ A₀ B₀ ∧ O₂ ∈ segment ℝ A' B' ∧
      IsExtremalAngularMotion
        ((planarRotationMotion e₁ e₂ O₁ φ₁ he₁ he₂ horth hA₀ hB₀ h₀ hrot1A hrot1B).trans
          (planarRotationMotion e₁ e₂ O₂ φ₂ he₁ he₂ horth hA' hB' hunit' hrot2A hrot2B)) := by
  rcases le_total ‖B₀ - A₁‖ ‖B₁ - A₀‖ with hle | hge
  · obtain ⟨e₁, e₂, A', B', O₂, φ₁, φ₂, he₁, he₂, horth, hA₀, hB₀, hA', hB', hunit',
      hrot1A, hrot1B, hrot2A, hrot2B, hφ₁, hφ₂, hang, hO₂, hM⟩ :=
      exists_two_rotation_of_le hd h₀ h₁ hcop hB₁A₀ hB₀A₁ hle
    exact ⟨e₁, e₂, A', B', A₀, O₂, φ₁, φ₂, he₁, he₂, horth, hA₀, hB₀, hA', hB', hunit',
      hrot1A, hrot1B, hrot2A, hrot2B, Or.inl rfl, hφ₁, hφ₂, hang,
      left_mem_segment ℝ A₀ B₀, hO₂, hM⟩
  · have hcop_swap : Coplanar ℝ ({B₀, A₀, B₁, A₁} : Set (EuclideanSpace ℝ (Fin d))) := by
      have hset : ({B₀, A₀, B₁, A₁} : Set (EuclideanSpace ℝ (Fin d))) = {A₀, B₀, A₁, B₁} := by
        ext x; simp only [mem_insert_iff, Set.mem_singleton_iff]; tauto
      rwa [hset]
    obtain ⟨e₁, e₂, B', A', O₂, φ₁, φ₂, he₁, he₂, horth, hB₀, hA₀, hB', hA', hunit',
      hrot1B, hrot1A, hrot2B, hrot2A, hφ₁, hφ₂, hang, hO₂, _⟩ :=
      exists_two_rotation_of_le hd h₀.symm h₁.symm hcop_swap
        (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])
        (by rwa [norm_sub_rev A₀ B₁, norm_sub_rev A₁ B₀])
    have hang' : φ₁ + φ₂ = angle (B₀ - A₀) (B₁ - A₁) := by
      rw [hang, show A₀ - B₀ = -(B₀ - A₀) by abel, show A₁ - B₁ = -(B₁ - A₁) by abel,
        angle_neg_neg]
    have hO₂' : O₂ ∈ segment ℝ A' B' := by rwa [segment_symm]
    refine ⟨e₁, e₂, A', B', B₀, O₂, φ₁, φ₂, he₁, he₂, horth, hA₀, hB₀, hA', hB', hunit'.symm,
      hrot1A, hrot1B, hrot2A, hrot2B, Or.inr rfl, hφ₁, hφ₂, hang',
      right_mem_segment ℝ A₀ B₀, hO₂', ?_⟩
    rw [isExtremalAngularMotion_iff, SegmentMotion.trans_totalLength,
      planarRotationMotion_totalLength, planarRotationMotion_totalLength, ← hang',
      sub_self, norm_zero, zero_mul, add_zero, norm_sub_rev A₀ B₀, h₀.norm_sub, one_mul,
      abs_of_nonneg hφ₁, abs_of_nonneg hφ₂, ← add_mul,
      mem_segment_iff_norm_sub_add.mp hO₂', hunit'.symm.norm_sub, one_mul]

/-- Characterization of extremal angular motions: for unit segments $A_0 B_0$ and $A_1 B_1$ in
$\mathbb{R}^d$ ($d \ge 2$), there exists an extremal angular motion from $A_0 B_0$ to $A_1 B_1$ if
and only if $A_0, B_0, A_1, B_1$ are coplanar and $\|B_1 - A_0\| \le 1$, $\|B_0 - A_1\| \le 1$. -/
theorem exists_extremalAngularMotion_iff {d : ℕ} (hd : 2 ≤ d)
    {A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d)}
    (h₀ : IsUnitSegment A₀ B₀) (h₁ : IsUnitSegment A₁ B₁) :
    (∃ M : SegmentMotion A₀ B₀ A₁ B₁, IsExtremalAngularMotion M) ↔
      Coplanar ℝ ({A₀, B₀, A₁, B₁} : Set (EuclideanSpace ℝ (Fin d))) ∧
      ‖B₁ - A₀‖ ≤ 1 ∧ ‖B₀ - A₁‖ ≤ 1 := by
  constructor
  · rintro ⟨M, hM⟩; exact extremalAngularMotion_imp_bounds M hM
  · rintro ⟨hcop, hB₁A₀, hB₀A₁⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hM⟩ :=
      exists_two_rotation_extremalAngularMotion hd h₀ h₁ hcop hB₁A₀ hB₀A₁
    exact ⟨_, hM⟩

/-- Sharpness of the lower bound $G(\theta, h)$ at $\theta = \pi$: in $\mathbb{R}^d$ ($d \ge 2$),
for $h \ge 0$, there exist unit segments $A_0 B_0$ and $A_1 B_1$ with opposite directions,
line distance $h$, and a segment motion of length $G(\pi, h) = \pi$ if and only if $h \le 1$. -/
theorem angularHeightLowerBound_pi_sharp_iff {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh : 0 ≤ h) :
    (∃ A₀ B₀ A₁ B₁ : EuclideanSpace ℝ (Fin d),
      IsUnitSegment A₀ B₀ ∧ IsUnitSegment A₁ B₁ ∧
      angle (B₀ - A₀) (B₁ - A₁) = Real.pi ∧
      lineDist A₀ B₀ A₁ B₁ = h ∧
      ∃ M : SegmentMotion A₀ B₀ A₁ B₁, M.totalLength = angularHeightLowerBound Real.pi h) ↔
      h ≤ 1 := by
  have hG_pi : angularHeightLowerBound Real.pi h = Real.pi := by
    rw [angularHeightLowerBound_def, Real.cos_pi_div_two]; simp [Real.sqrt_sq Real.pi_pos.le]
  constructor
  · rintro ⟨A₀, B₀, A₁, B₁, _, _, hang, hdist, M, hlen⟩
    obtain ⟨_, hB₁A₀, _⟩ := extremalAngularMotion_imp_bounds M
      (by rw [isExtremalAngularMotion_iff, hlen, hG_pi, hang])
    have hle := lineDist_le_dist
      (left_mem_affineSpan_pair ℝ A₀ B₀) (right_mem_affineSpan_pair ℝ A₁ B₁)
    rw [hdist, dist_comm, dist_eq_norm] at hle; exact hle.trans hB₁A₀
  · intro hh1
    set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    set e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have horth : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
    have hdiff : h • e₁ - (e₀ + h • e₁) = -e₀ := by abel
    have hu0 : IsUnitSegment (0 : EuclideanSpace ℝ (Fin d)) e₀ := by
      rw [isUnitSegment_iff, sub_zero, he₀]
    have hu1 : IsUnitSegment (e₀ + h • e₁) (h • e₁) := by
      rw [isUnitSegment_iff, hdiff, norm_neg, he₀]
    have hang : angle (e₀ - 0) (h • e₁ - (e₀ + h • e₁)) = Real.pi := by
      rw [sub_zero, hdiff, angle_self_neg_of_ne_zero (fun h0 ↦ by simp [h0] at he₀)]
    have hnh : ‖h • e₁‖ = h := by rw [norm_smul, he₁, mul_one, Real.norm_of_nonneg hh]
    refine ⟨0, e₀, e₀ + h • e₁, h • e₁, hu0, hu1, hang, ?_, ?_⟩
    · rw [lineDist_eq_norm_sub_starProjection, sub_zero, sub_zero, hdiff]
      set W := Submodule.span ℝ ({e₀, -e₀} : Set (EuclideanSpace ℝ (Fin d)))
      have he₁_orth : h • e₁ ∈ Wᗮ := by
        rw [Submodule.mem_orthogonal]; intro w hw; rw [Submodule.mem_span_pair] at hw
        rcases hw with ⟨c₁, c₂, rfl⟩
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_neg_left,
          real_inner_smul_right, horth]; ring
      have hproj0 : W.starProjection (h • e₁) = 0 := by
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        have hmem := W.starProjection_apply_mem (h • e₁)
        have h1 := W.starProjection_inner_eq_zero (h • e₁) _ hmem
        rw [inner_sub_left, real_inner_comm _ (h • e₁),
          (Submodule.mem_orthogonal W _).mp he₁_orth _ hmem, zero_sub, neg_eq_zero] at h1
        exact h1
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (by simp)),
        hproj0, add_zero, add_sub_cancel_left, hnh]
    · set S : Set (EuclideanSpace ℝ (Fin d)) := {0, e₀, e₀ + h • e₁, h • e₁}
      have hcop : Coplanar ℝ S := by
        rw [coplanar_iff_finrank_le_two]
        have hsub : vectorSpan ℝ S ≤ Submodule.span ℝ ({e₀, e₁} : Set _) := by
          rw [vectorSpan_eq_span_vsub_set_right ℝ (by simp [S] : (0 : _) ∈ S), Submodule.span_le]
          rintro v ⟨x, hx, rfl⟩
          simp only [S, mem_insert_iff, Set.mem_singleton_iff, vsub_eq_sub, sub_zero] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl
          · exact Submodule.zero_mem _
          · exact Submodule.subset_span (by simp)
          · exact Submodule.add_mem _ (Submodule.subset_span (by simp))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        exact (Submodule.finrank_mono hsub).trans (finrank_span_pair_le_two e₀ e₁)
      obtain ⟨M, hM⟩ := (exists_extremalAngularMotion_iff hd hu0 hu1).mpr
        ⟨hcop, by rw [sub_zero, hnh]; exact hh1,
          by rw [show e₀ - (e₀ + h • e₁) = -(h • e₁) by abel, norm_neg, hnh]; exact hh1⟩
      exact ⟨M, by rw [hG_pi, isExtremalAngularMotion_iff.mp hM, hang]⟩

end

end Papers.arxiv_2606_23268
