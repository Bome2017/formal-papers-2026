module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Taghavi, "Zero-divisor graphs and
   zero-divisor real rank of $C^*$-algebras", arXiv:2610.15160,
   https://arxiv.org/abs/2610.15160. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Dimension.SphereExtension
public import PaperLib.Topology.Dimension.TotallyNormal
public import PaperLib.Topology.Separation.AlmostPSpace
public import Papers.arxiv_2610_15160.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.UrysohnsLemma

/-!
# Separable Spaces, Almost-$P$-Spaces, and Zero-Divisor Real Rank of $C(X)$

This module formalizes Proposition 3.1, the Brown--Pedersen classical formula $RR(C(X)) = \dim X$,
Theorem 3.1, and Lemma 3.1 from Section 3 of Ali Taghavi, *"Zero-divisor graphs and zero-divisor
real rank of $C^*$-algebras"* (`arXiv:2610.15160`, `Positive_Graph-ZDRR.tex`, lines 844--965):

1. **Proposition 3.1 (, lines 862--876)**:
   - `hasZeroDivisorRealRankLE_zero_continuousMap_of_separableSpace`,
     `zeroDivisorRealRank_continuousMap_eq_zero_of_separableSpace`:
     if $X$ is a separable compact Hausdorff space, then $ZDRR(C(X)) = 0$.
2. **Brown--Pedersen classical formula $RR(C(X)) = \dim X$ (lines 910--922)**:
   - `hasRealRankLE_continuousMap_iff_hasCoveringDimLE`,
     `realRank_continuousMap_eq_coveringDim`:
     for every compact Hausdorff space $X$, $RR(C(X)) \le n \iff \dim X \le n$, and for nonempty
     $X$, $RR(C(X)) = \dim X$.
3. **Theorem 3.1 (, lines 881--912)**:
   - `isNonZeroDivisor_continuousMap_iff_isUnit_of_isAlmostPSpace`:
     on a compact Hausdorff almost-$P$-space $X$, an element of $C(X)$ is a non-zero-divisor if and
     only if it is invertible.
   - `hasZeroDivisorRealRankLE_continuousMap_iff_hasRealRankLE_of_isAlmostPSpace`,
     `hasZeroDivisorRealRankLE_continuousMap_iff_hasCoveringDimLE_of_isAlmostPSpace`,
     `zeroDivisorRealRank_continuousMap_eq_realRank_of_isAlmostPSpace`,
     `zeroDivisorRealRank_continuousMap_eq_coveringDim_of_isAlmostPSpace`,
     `zeroDivisorRealRank_eq_realRank_and_coveringDim_of_isAlmostPSpace`:
     for a compact Hausdorff almost-$P$-space $X$, $ZDRR(C(X)) = RR(C(X)) = \dim X$.
4. **Lemma 3.1 (, lines 947--965)**:
   - `isAlmostPSpace_prod`, `isAlmostPSpace_pi_fin`:
     the almost-$P$-space property is preserved under binary products $X_1 \times X_2$ and finite
     powers $X^n$.
-/

public section

namespace Papers.arxiv_2610_15160

open Filter Function Metric Set Topology
open scoped CStarAlgebra ENNReal NNReal

/-! ### Helper Lemmas on Self-Adjoint and Nonvanishing Elements of $C(X, \mathbb{C})$ -/

section ContinuousMapHelpers

variable {X : Type*} [TopologicalSpace X]

private lemma isSelfAdjoint_continuousMap_apply_re {g : C(X, ℂ)} (hg : IsSelfAdjoint g) (x : X) :
    ((g x).re : ℂ) = g x := by
  have hx : star (g x) = g x := congrFun (congrArg DFunLike.coe hg.star_eq) x
  exact Complex.conj_eq_iff_re.mp hx

private lemma isSelfAdjoint_continuousMap_ofReal (h : C(X, ℝ)) :
    IsSelfAdjoint
      (⟨fun x ↦ (h x : ℂ), Complex.continuous_ofReal.comp h.continuous⟩ : C(X, ℂ)) := by
  rw [IsSelfAdjoint]
  ext x
  exact Complex.conj_ofReal (h x)

private lemma isUnit_continuousMap_iff_forall_ne_zero (f : C(X, ℂ)) :
    IsUnit f ↔ ∀ x : X, f x ≠ 0 := by
  refine ⟨fun hf x hx ↦ ?_, fun hf ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := hf
    have h1 : u.1 x * (↑u⁻¹ : C(X, ℂ)) x = 1 :=
      congrFun (congrArg DFunLike.coe (Units.mul_inv u)) x
    rw [hx, zero_mul] at h1
    exact zero_ne_one h1
  · let g : C(X, ℂ) := ⟨fun x ↦ (f x)⁻¹, f.continuous.inv₀ hf⟩
    refine ⟨⟨f, g, ?_, ?_⟩, rfl⟩
    · ext x; exact mul_inv_cancel₀ (hf x)
    · ext x; exact inv_mul_cancel₀ (hf x)

end ContinuousMapHelpers

/-! ### Proposition 3.1: Separable Compact Hausdorff Spaces Have $ZDRR(C(X)) = 0$ -/

section Proposition3_1

variable {X : Type*} [TopologicalSpace X]

private lemma countable_nonempty_interior_fiber [TopologicalSpace.SeparableSpace X]
    (f : C(X, ℝ)) :
    {y : ℝ | (interior {x : X | f x = y}).Nonempty}.Countable := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
  let S : Set ℝ := {y : ℝ | (interior {x : X | f x = y}).Nonempty}
  have hmeet : ∀ y : S, (interior {x : X | f x = y.1} ∩ D).Nonempty := fun y ↦
    hD_dense.inter_open_nonempty _ isOpen_interior y.2
  choose φ hφ_int hφ_D using fun y : S ↦ hmeet y
  have : Countable D := hD_count.to_subtype
  have hinj : Injective (fun y : S ↦ (⟨φ y, hφ_D y⟩ : D)) := by
    intro y₁ y₂ heq
    have hφ_eq : φ y₁ = φ y₂ := congrArg Subtype.val heq
    have hx₁ : f (φ y₁) = y₁.1 := interior_subset (hφ_int y₁)
    have hx₂ : f (φ y₁) = y₂.1 := hφ_eq ▸ interior_subset (hφ_int y₂)
    exact Subtype.ext (hx₁.symm.trans hx₂)
  exact Set.countable_coe_iff.mp hinj.countable

private lemma exists_mem_Ioo_interior_fiber_eq_empty [TopologicalSpace.SeparableSpace X]
    (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Set.Ioo (0 : ℝ) ε, interior {x : X | f x = t} = ∅ := by
  have h_uncount : ¬ (Set.Ioo (0 : ℝ) ε).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff]
    exact not_le.mpr hε
  have h_count : {y : ℝ | (interior {x : X | f x = y}).Nonempty}.Countable :=
    countable_nonempty_interior_fiber f
  have h_not_sub : ¬ Set.Ioo (0 : ℝ) ε ⊆ {y : ℝ | (interior {x : X | f x = y}).Nonempty} :=
    fun hsub ↦ h_uncount (h_count.mono hsub)
  rw [Set.not_subset] at h_not_sub
  obtain ⟨t, ht_mem, ht_not⟩ := h_not_sub
  exact ⟨t, ht_mem, Set.not_nonempty_iff_eq_empty.mp ht_not⟩

/-- **Proposition 3.1** (, `Positive_Graph-ZDRR.tex`, lines 862--876, inequality
form): if $X$ is a separable compact Hausdorff space, then $ZDRR(C(X)) \le 0$. -/
theorem hasZeroDivisorRealRankLE_zero_continuousMap_of_separableSpace
    [CompactSpace X] [T2Space X] [TopologicalSpace.SeparableSpace X] :
    HasZeroDivisorRealRankLE C(X, ℂ) 0 := by
  rw [hasZeroDivisorRealRankLE_iff]
  intro a ha ε hε
  let f : C(X, ℝ) := ⟨fun x ↦ (a 0 x).re, Complex.continuous_re.comp (a 0).continuous⟩
  obtain ⟨t, ⟨ht_pos, ht_lt⟩, ht_int⟩ := exists_mem_Ioo_interior_fiber_eq_empty f hε
  let b₀ : C(X, ℂ) :=
    ⟨fun x ↦ ((f x - t : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (f.continuous.sub continuous_const)⟩
  refine ⟨fun _ ↦ b₀, fun _ ↦ isSelfAdjoint_continuousMap_ofReal
    ⟨fun x ↦ f x - t, f.continuous.sub continuous_const⟩, Fin.forall_fin_one.mpr ?_, ?_⟩
  · refine lt_of_le_of_lt ((ContinuousMap.norm_le _ ht_pos.le).mpr fun x ↦ ?_) ht_lt
    have hsub : (a 0 - b₀) x = (t : ℂ) := by
      change a 0 x - ((f x - t : ℝ) : ℂ) = (t : ℂ)
      rw [← isSelfAdjoint_continuousMap_apply_re (ha 0) x]
      change (((a 0 x).re : ℝ) : ℂ) - (((a 0 x).re - t : ℝ) : ℂ) = (t : ℂ)
      push_cast
      ring
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  · rw [Fin.sum_univ_one, isNonZeroDivisor_continuousMap_iff_interior_zeroSet_eq_empty]
    have hzero : {x : X | (b₀ ^ 2) x = 0} = {x : X | f x = t} := by
      ext x
      change (b₀ x) ^ 2 = 0 ↔ f x = t
      rw [sq_eq_zero_iff]
      change ((f x - t : ℝ) : ℂ) = 0 ↔ f x = t
      rw [Complex.ofReal_eq_zero, sub_eq_zero]
    rw [hzero, ht_int]

/-- **Proposition 3.1** (, `Positive_Graph-ZDRR.tex`, lines 862--876):
if $X$ is a separable compact Hausdorff space, then $ZDRR(C(X)) = 0$. -/
theorem zeroDivisorRealRank_continuousMap_eq_zero_of_separableSpace
    [CompactSpace X] [T2Space X] [TopologicalSpace.SeparableSpace X] :
    zeroDivisorRealRank C(X, ℂ) = 0 :=
  zeroDivisorRealRank_eq_zero_iff.mpr
    hasZeroDivisorRealRankLE_zero_continuousMap_of_separableSpace

end Proposition3_1

/-! ### Brown--Pedersen Classical Formula $RR(C(X)) = \dim X$ -/

section BrownPedersenRealRank

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

private theorem hasRealRankLE_continuousMap_of_hasCoveringDimLE {n : ℕ}
    (hX : HasCoveringDimLE X n) : HasRealRankLE C(X, ℂ) n := by
  rw [hasRealRankLE_iff]
  intro a ha ε hε
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let g : X → E := fun x ↦ (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (fun i ↦ (a i x).re)
  have hg_cont : Continuous g :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ Complex.continuous_re.comp (a i).continuous)
  have hg_apply (x : X) (i : Fin (n + 1)) : g x i = (a i x).re := rfl
  let δ : ℝ := ε / 3
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let s : Set X := {x : X | δ ≤ ‖g x‖}
  have hs_closed : IsClosed s := isClosed_le continuous_const hg_cont.norm
  have hs_norm_ne (x : s) : ‖g x.1‖ ≠ 0 := by
    have hx : δ ≤ ‖g x.1‖ := x.2
    linarith
  let f : s → sphere (0 : E) 1 := fun x ↦
    ⟨‖g x.1‖⁻¹ • g x.1, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (hs_norm_ne x)])⟩
  have hf_cont : Continuous f :=
    (((hg_cont.comp continuous_subtype_val).norm.inv₀ hs_norm_ne).smul
      (hg_cont.comp continuous_subtype_val)).subtype_mk _
  obtain ⟨F, hF_cont, hF_eq⟩ := hX.exists_continuous_sphere_extension hs_closed hf_cont
  let h₀ : X → E := fun x ↦ max ‖g x‖ δ • (F x).1
  have hh₀_cont : Continuous h₀ :=
    (hg_cont.norm.max continuous_const).smul (continuous_subtype_val.comp hF_cont)
  have hh₀_dist (x : X) : ‖h₀ x - g x‖ ≤ 2 * δ := by
    by_cases hx : x ∈ s
    · have hmax : max ‖g x‖ δ = ‖g x‖ := max_eq_left hx
      have hFx : (F x).1 = ‖g x‖⁻¹ • g x := congrArg Subtype.val (hF_eq ⟨x, hx⟩)
      have hh₀_eq : h₀ x = g x := by
        dsimp [h₀]
        rw [hmax, hFx, smul_smul, mul_inv_cancel₀ (hs_norm_ne ⟨x, hx⟩), one_smul]
      rw [hh₀_eq, sub_self, norm_zero]
      linarith
    · have hlt : ‖g x‖ < δ := not_le.mp hx
      have hmax : max ‖g x‖ δ = δ := max_eq_right hlt.le
      have hh₀_norm : ‖h₀ x‖ = δ := by
        dsimp [h₀]
        rw [hmax, norm_smul, Real.norm_of_nonneg hδ_pos.le, norm_eq_of_mem_sphere (F x), mul_one]
      calc ‖h₀ x - g x‖ ≤ ‖h₀ x‖ + ‖g x‖ := norm_sub_le _ _
        _ ≤ δ + δ := add_le_add (le_of_eq hh₀_norm) hlt.le
        _ = 2 * δ := by ring
  let b : Fin (n + 1) → C(X, ℂ) := fun i ↦
    ⟨fun x ↦ ((h₀ x i : ℝ) : ℂ),
      Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i).comp hh₀_cont)⟩
  refine ⟨b, fun i ↦ isSelfAdjoint_continuousMap_ofReal
    ⟨fun x ↦ h₀ x i, (PiLp.continuous_apply 2 _ i).comp hh₀_cont⟩, fun i ↦ ?_, ?_⟩
  · refine lt_of_le_of_lt
      ((ContinuousMap.norm_le (a i - b i) (by linarith : (0 : ℝ) ≤ 2 * δ)).mpr fun x ↦ ?_)
      (by dsimp [δ]; linarith)
    have hsub : (a i - b i) x = ((g x i - h₀ x i : ℝ) : ℂ) := by
      change a i x - ((h₀ x i : ℝ) : ℂ) = ((g x i - h₀ x i : ℝ) : ℂ)
      rw [← isSelfAdjoint_continuousMap_apply_re (ha i) x, ← hg_apply x i]
      push_cast
      ring
    rw [hsub, Complex.norm_real]
    change ‖(g x - h₀ x) i‖ ≤ 2 * δ
    exact (PiLp.norm_apply_le (g x - h₀ x) i).trans
      (by rw [norm_sub_rev]; exact hh₀_dist x)
  · rw [isUnit_continuousMap_iff_forall_ne_zero]
    intro x
    have hsum_eq : (∑ i : Fin (n + 1), b i ^ 2) x =
        ((∑ i : Fin (n + 1), (h₀ x i) ^ 2 : ℝ) : ℂ) := by
      simp [b]
    rw [hsum_eq, Ne, Complex.ofReal_eq_zero]
    have hnorm_h₀ : δ ≤ ‖h₀ x‖ := by
      dsimp [h₀]
      rw [norm_smul, Real.norm_of_nonneg (le_trans hδ_pos.le (le_max_right _ _)),
        norm_eq_of_mem_sphere (F x), mul_one]
      exact le_max_right _ _
    have hnorm_sq : ‖h₀ x‖ ^ 2 = ∑ i : Fin (n + 1), (h₀ x i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    have hpos : 0 < ∑ i : Fin (n + 1), (h₀ x i) ^ 2 := by
      rw [← hnorm_sq]
      exact sq_pos_of_pos (lt_of_lt_of_le hδ_pos hnorm_h₀)
    exact hpos.ne'

private lemma exists_shrinking_inter_eq_empty_of_hasRealRankLE {n k : ℕ}
    (hRR : HasRealRankLE C(X, ℂ) n) {V : Fin k → Set X} (hV_open : ∀ j, IsOpen (V j))
    (hV_cov : (⋃ j, V j) = univ) {S : Finset (Fin k)} (hS : S.card = n + 2) :
    ∃ V' : Fin k → Set X, (∀ j, IsOpen (V' j)) ∧ (∀ j, V' j ⊆ V j) ∧
      (⋃ j, V' j) = univ ∧ (⋂ j ∈ S, V' j) = ∅ := by
  classical
  let e : Fin (n + 2) ≃ S := (S.equivFin.trans (finCongr hS)).symm
  obtain ⟨W, hW_open, -, hW_cov, hW_sub, hW_cl⟩ :=
    exists_pointFinite_open_closure_subset hV_open (pointFinite_of_finite V) hV_cov
  choose ψ hψ_zero hψ_one _ using fun i : Fin (n + 1) ↦
    exists_continuous_zero_one_of_isClosed
      (hV_open (e i.castSucc).1).isClosed_compl isClosed_closure
      (disjoint_compl_left_iff_subset.mpr (hW_cl (e i.castSucc).1))
  let a : Fin (n + 1) → C(X, ℂ) := fun i ↦
    ⟨fun x ↦ ((2 * ψ i x - 1 : ℝ) : ℂ),
      Complex.continuous_ofReal.comp
        ((continuous_const.mul (ψ i).continuous).sub continuous_const)⟩
  have ha_sa (i : Fin (n + 1)) : IsSelfAdjoint (a i) :=
    isSelfAdjoint_continuousMap_ofReal
      ⟨fun x ↦ 2 * ψ i x - 1, (continuous_const.mul (ψ i).continuous).sub continuous_const⟩
  obtain ⟨b, hb_sa, hb_dist, hb_unit⟩ :=
    (hasRealRankLE_iff.mp hRR) a ha_sa (1 / 2) (by norm_num)
  let g : Fin (n + 1) → X → ℝ := fun i x ↦ (b i x).re
  have hg_cont (i : Fin (n + 1)) : Continuous (g i) :=
    Complex.continuous_re.comp (b i).continuous
  have hg_dist (i : Fin (n + 1)) (x : X) : |(2 * ψ i x - 1) - g i x| < 1 / 2 := by
    have hsub : (a i - b i) x = (((2 * ψ i x - 1) - g i x : ℝ) : ℂ) := by
      change ((2 * ψ i x - 1 : ℝ) : ℂ) - b i x = (((2 * ψ i x - 1) - g i x : ℝ) : ℂ)
      rw [← isSelfAdjoint_continuousMap_apply_re (hb_sa i) x]
      push_cast
      ring
    have hle : ‖(a i - b i) x‖ ≤ ‖a i - b i‖ := ContinuousMap.norm_coe_le_norm (a i - b i) x
    rw [hsub, Complex.norm_real, Real.norm_eq_abs] at hle
    exact lt_of_le_of_lt hle (hb_dist i)
  have hg_pos_mem_V {i : Fin (n + 1)} {x : X} (hpos : 0 < g i x) : x ∈ V (e i.castSucc).1 := by
    by_contra hxV
    have hψ0 : ψ i x = 0 := hψ_zero i hxV
    have hlt := hg_dist i x
    rw [hψ0, mul_zero, zero_sub, abs_lt] at hlt
    linarith
  have hg_pos_of_mem_W {i : Fin (n + 1)} {x : X} (hxW : x ∈ W (e i.castSucc).1) : 0 < g i x := by
    have hψ1 : ψ i x = 1 := hψ_one i (subset_closure hxW)
    have hlt := hg_dist i x
    rw [hψ1, mul_one, show (2 : ℝ) - 1 = 1 by ring, abs_lt] at hlt
    linarith
  have hg_exists_ne_zero (x : X) : ∃ i : Fin (n + 1), g i x ≠ 0 := by
    by_contra! hall
    have hne : (∑ i : Fin (n + 1), b i ^ 2) x ≠ 0 :=
      (isUnit_continuousMap_iff_forall_ne_zero _).mp hb_unit x
    apply hne
    have hbx (i : Fin (n + 1)) : b i x = 0 := by
      have hre : (b i x).re = 0 := hall i
      rw [← isSelfAdjoint_continuousMap_apply_re (hb_sa i) x, hre, Complex.ofReal_zero]
    simp [hbx]
  let shrinkSet : Fin (n + 2) → Set X :=
    Fin.lastCases (⋃ i : Fin (n + 1), {x : X | g i x < 0})
      (fun i : Fin (n + 1) ↦ {x : X | 0 < g i x})
  have hshrink_open (r : Fin (n + 2)) : IsOpen (shrinkSet r) := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) r
    · simp only [shrinkSet, Fin.lastCases_last]
      exact isOpen_iUnion fun i ↦ isOpen_lt (hg_cont i) continuous_const
    · simp only [shrinkSet, Fin.lastCases_castSucc]
      exact isOpen_lt continuous_const (hg_cont i)
  let V' : Fin k → Set X := fun j ↦
    if hj : j ∈ S then V j ∩ shrinkSet (e.symm ⟨j, hj⟩) else V j
  have hV'_apply (r : Fin (n + 2)) : V' (e r).1 = V (e r).1 ∩ shrinkSet r := by
    simp [V', (e r).2]
  refine ⟨V', fun j ↦ ?_, fun j ↦ ?_, eq_univ_of_forall fun x ↦ ?_,
    eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  · dsimp [V']
    split_ifs with hj
    · exact (hV_open j).inter (hshrink_open _)
    · exact hV_open j
  · dsimp [V']
    split_ifs
    · exact inter_subset_left
    · exact Subset.rfl
  · by_cases hpos : ∃ i : Fin (n + 1), 0 < g i x
    · obtain ⟨i, hi⟩ := hpos
      refine mem_iUnion.mpr ⟨(e i.castSucc).1, ?_⟩
      rw [hV'_apply i.castSucc]
      exact ⟨hg_pos_mem_V hi, by simpa [shrinkSet] using hi⟩
    · push Not at hpos
      obtain ⟨i₀, hi₀_ne⟩ := hg_exists_ne_zero x
      have hi₀_lt : g i₀ x < 0 := lt_of_le_of_ne (hpos i₀) hi₀_ne
      obtain ⟨j, hxjW⟩ := mem_iUnion.mp (hW_cov ▸ mem_univ x)
      refine mem_iUnion.mpr ⟨j, ?_⟩
      dsimp [V']
      split_ifs with hjS
      · refine ⟨hW_sub j hxjW, ?_⟩
        cases hr : e.symm ⟨j, hjS⟩ using Fin.lastCases with
        | last =>
          simp only [shrinkSet, Fin.lastCases_last]
          exact mem_iUnion.mpr ⟨i₀, hi₀_lt⟩
        | cast i =>
          have he_i : e i.castSucc = ⟨j, hjS⟩ := (e.eq_symm_apply).mp hr.symm
          have hjeq : (e i.castSucc).1 = j := congrArg Subtype.val he_i
          have hpos_i : 0 < g i x := hg_pos_of_mem_W (hjeq.symm ▸ hxjW)
          exact False.elim (not_lt_of_ge (hpos i) hpos_i)
      · exact hW_sub j hxjW
  · have hx_last : x ∈ V' (e (Fin.last (n + 1))).1 :=
      mem_iInter₂.mp hx (e (Fin.last (n + 1))).1 (e (Fin.last (n + 1))).2
    rw [hV'_apply (Fin.last (n + 1))] at hx_last
    simp only [shrinkSet, Fin.lastCases_last] at hx_last
    obtain ⟨i, hi_lt⟩ := mem_iUnion.mp hx_last.2
    have hx_i : x ∈ V' (e i.castSucc).1 :=
      mem_iInter₂.mp hx (e i.castSucc).1 (e i.castSucc).2
    rw [hV'_apply i.castSucc] at hx_i
    simp only [shrinkSet, Fin.lastCases_castSucc] at hx_i
    have hlt : g i x < 0 := hi_lt
    have hgt : 0 < g i x := hx_i.2
    exact not_lt_of_gt hlt hgt

private theorem hasCoveringDimLE_of_hasRealRankLE_continuousMap {n : ℕ}
    (hRR : HasRealRankLE C(X, ℂ) n) : HasCoveringDimLE X n := by
  classical
  intro k U hU_open hU_cov
  have hstep (𝒞 : Finset (Finset (Fin k))) (h𝒞 : ∀ S ∈ 𝒞, S.card = n + 2) :
      ∃ V : Fin k → Set X, (∀ j, IsOpen (V j)) ∧ (∀ j, V j ⊆ U j) ∧
        (⋃ j, V j) = univ ∧ ∀ S ∈ 𝒞, (⋂ j ∈ S, V j) = ∅ := by
    induction 𝒞 using Finset.induction_on with
    | empty =>
      exact ⟨U, hU_open, fun _ ↦ Subset.rfl, hU_cov, by simp⟩
    | @insert S₀ 𝒞 hS₀_notMem ih =>
      obtain ⟨V, hVo, hVU, hVc, hV_empty⟩ :=
        ih (fun S hS ↦ h𝒞 S (Finset.mem_insert_of_mem hS))
      obtain ⟨V', hV'o, hV'V, hV'c, hV'_S₀⟩ :=
        exists_shrinking_inter_eq_empty_of_hasRealRankLE hRR hVo hVc
          (h𝒞 S₀ (Finset.mem_insert_self S₀ 𝒞))
      refine ⟨V', hV'o, fun j ↦ (hV'V j).trans (hVU j), hV'c, fun S hS ↦ ?_⟩
      rcases Finset.mem_insert.mp hS with rfl | hS_mem
      · exact hV'_S₀
      · refine subset_empty_iff.mp ((?_: (⋂ j ∈ S, V' j) ⊆ ⋂ j ∈ S, V j).trans
          (hV_empty S hS_mem).subset)
        exact iInter₂_mono fun j _ ↦ hV'V j
  obtain ⟨V, hVo, hVU, hVc, hV_empty⟩ :=
    hstep (Finset.powersetCard (n + 2) Finset.univ)
      (fun S hS ↦ (Finset.mem_powersetCard.mp hS).2)
  refine ⟨V, hVo, hVU, hVc, hasCoverOrderLE_iff_forall_ncard_le.mp fun S hS ↦ ?_⟩
  obtain ⟨T, hTS, hT_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hS)
  have hT_mem : T ∈ Finset.powersetCard (n + 2) Finset.univ :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT_card⟩
  refine subset_empty_iff.mp ((?_: (⋂ j ∈ S, V j) ⊆ ⋂ j ∈ T, V j).trans
    (hV_empty T hT_mem).subset)
  exact fun x hx ↦ mem_iInter₂.mpr fun j hjT ↦ mem_iInter₂.mp hx j (hTS hjT)

/-- **Brown--Pedersen classical formula** (`Positive_Graph-ZDRR.tex`, lines 910--922, threshold
form): for any compact Hausdorff space $X$ and $n \in \mathbb{N}$,
$RR(C(X)) \le n \iff \dim X \le n$. -/
theorem hasRealRankLE_continuousMap_iff_hasCoveringDimLE {n : ℕ} :
    HasRealRankLE C(X, ℂ) n ↔ HasCoveringDimLE X n :=
  ⟨hasCoveringDimLE_of_hasRealRankLE_continuousMap,
    hasRealRankLE_continuousMap_of_hasCoveringDimLE⟩

/-- **Brown--Pedersen classical formula** (`Positive_Graph-ZDRR.tex`, lines 910--922):
for any nonempty compact Hausdorff space $X$, $RR(C(X)) = \dim X$. -/
theorem realRank_continuousMap_eq_coveringDim [Nonempty X] :
    (realRank C(X, ℂ) : WithBot ℕ∞) = coveringDim X := by
  have hle_iff (n : ℕ) :
      realRank C(X, ℂ) ≤ (n : ℕ∞) ↔ coveringDim X ≤ (n : WithBot ℕ∞) := by
    rw [realRank_le_iff, coveringDim_le_iff, hasRealRankLE_continuousMap_iff_hasCoveringDimLE]
  have hne_bot : coveringDim X ≠ ⊥ :=
    coveringDim_eq_bot_iff.not.mpr (not_isEmpty_of_nonempty X)
  rcases hd : coveringDim X with _ | d
  · exact False.elim (hne_bot hd)
  · congr 1
    cases d using ENat.recTopCoe with
    | top =>
      cases hRR : realRank C(X, ℂ) using ENat.recTopCoe with
      | top => rfl
      | coe n =>
        have hdim_le : coveringDim X ≤ (n : WithBot ℕ∞) := (hle_iff n).mp hRR.le
        rw [hd] at hdim_le
        exact False.elim (not_top_lt (lt_of_le_of_lt (WithBot.coe_le_coe.mp hdim_le)
          (ENat.natCast_lt_top n)))
    | coe n =>
      apply le_antisymm
      · exact (hle_iff n).mpr hd.le
      · cases hRR : realRank C(X, ℂ) using ENat.recTopCoe with
        | top => exact le_top
        | coe m =>
          have hdim_le : coveringDim X ≤ (m : WithBot ℕ∞) := (hle_iff m).mp hRR.le
          rw [hd] at hdim_le
          exact WithBot.coe_le_coe.mp hdim_le

end BrownPedersenRealRank

/-! ### Theorem 3.1: Compact Hausdorff Almost-$P$-Spaces Satisfy $ZDRR(C(X)) = RR(C(X)) = \dim X$ -/

section Theorem3_1

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace.IsAlmostPSpace X]

/-- In $C(X, \mathbb{C})$ for a compact Hausdorff almost-$P$-space $X$, a continuous function
$f \in C(X, \mathbb{C})$ is a non-zero-divisor if and only if it is invertible
(`Positive_Graph-ZDRR.tex`, Theorem 3.1 proof, lines 896--902). -/
theorem isNonZeroDivisor_continuousMap_iff_isUnit_of_isAlmostPSpace (f : C(X, ℂ)) :
    IsNonZeroDivisor f ↔ IsUnit f := by
  refine ⟨fun hf ↦ ?_, IsUnit.isNonZeroDivisor⟩
  rw [isNonZeroDivisor_continuousMap_iff_interior_zeroSet_eq_empty] at hf
  rw [isUnit_continuousMap_iff_forall_ne_zero]
  intro x hfx
  let nf : C(X, ℝ) := ⟨fun y ↦ ‖f y‖, f.continuous.norm⟩
  have hzero_eq : nf.zeroSet = {y : X | f y = 0} := by
    ext y
    change ‖f y‖ = 0 ↔ f y = 0
    exact norm_eq_zero
  have hne : (interior nf.zeroSet).Nonempty :=
    TopologicalSpace.IsAlmostPSpace.nonempty_interior_zeroSet nf
      (hzero_eq.symm ▸ ⟨x, hfx⟩)
  rw [hzero_eq, hf] at hne
  exact Set.not_nonempty_empty hne

/-- On a compact Hausdorff almost-$P$-space $X$, $ZDRR(C(X)) \le n$ if and only if
$RR(C(X)) \le n$ (`Positive_Graph-ZDRR.tex`, Theorem 3.1, lines 904--909). -/
theorem hasZeroDivisorRealRankLE_continuousMap_iff_hasRealRankLE_of_isAlmostPSpace {n : ℕ} :
    HasZeroDivisorRealRankLE C(X, ℂ) n ↔ HasRealRankLE C(X, ℂ) n := by
  simp_rw [hasZeroDivisorRealRankLE_iff, hasRealRankLE_iff,
    isNonZeroDivisor_continuousMap_iff_isUnit_of_isAlmostPSpace]

/-- On a compact Hausdorff almost-$P$-space $X$, $ZDRR(C(X)) \le n$ if and only if $\dim X \le n$
(`Positive_Graph-ZDRR.tex`, Theorem 3.1, lines 881--912). -/
theorem hasZeroDivisorRealRankLE_continuousMap_iff_hasCoveringDimLE_of_isAlmostPSpace {n : ℕ} :
    HasZeroDivisorRealRankLE C(X, ℂ) n ↔ HasCoveringDimLE X n :=
  hasZeroDivisorRealRankLE_continuousMap_iff_hasRealRankLE_of_isAlmostPSpace.trans
    hasRealRankLE_continuousMap_iff_hasCoveringDimLE

/-- **Theorem 3.1** (, `Positive_Graph-ZDRR.tex`, lines 881--909, first
equality): for any compact Hausdorff almost-$P$-space $X$, $ZDRR(C(X)) = RR(C(X))$. -/
theorem zeroDivisorRealRank_continuousMap_eq_realRank_of_isAlmostPSpace :
    zeroDivisorRealRank C(X, ℂ) = realRank C(X, ℂ) := by
  simp_rw [zeroDivisorRealRank_def, realRank_def,
    hasZeroDivisorRealRankLE_continuousMap_iff_hasRealRankLE_of_isAlmostPSpace]

/-- **Theorem 3.1** (, `Positive_Graph-ZDRR.tex`, lines 881--912, covering
dimension equality): for any nonempty compact Hausdorff almost-$P$-space $X$,
$ZDRR(C(X)) = \dim X$. -/
theorem zeroDivisorRealRank_continuousMap_eq_coveringDim_of_isAlmostPSpace [Nonempty X] :
    (zeroDivisorRealRank C(X, ℂ) : WithBot ℕ∞) = coveringDim X := by
  rw [zeroDivisorRealRank_continuousMap_eq_realRank_of_isAlmostPSpace,
    realRank_continuousMap_eq_coveringDim]

/-- **Theorem 3.1** (, `Positive_Graph-ZDRR.tex`, lines 881--912):
for any nonempty compact Hausdorff almost-$P$-space $X$,
$ZDRR(C(X)) = RR(C(X)) = \dim X$. -/
theorem zeroDivisorRealRank_eq_realRank_and_coveringDim_of_isAlmostPSpace [Nonempty X] :
    (zeroDivisorRealRank C(X, ℂ) : WithBot ℕ∞) = (realRank C(X, ℂ) : WithBot ℕ∞) ∧
      (realRank C(X, ℂ) : WithBot ℕ∞) = coveringDim X :=
  ⟨congrArg WithBot.some zeroDivisorRealRank_continuousMap_eq_realRank_of_isAlmostPSpace,
    realRank_continuousMap_eq_coveringDim⟩

end Theorem3_1

/-! ### Lemma 3.1: Products and Finite Powers of Almost-$P$-Spaces -/

section Lemma3_1

/-- **Lemma 3.1** (, `Positive_Graph-ZDRR.tex`, lines 947--959):
if $X_1$ and $X_2$ are almost-$P$-spaces, then $X_1 \times X_2$ is an almost-$P$-space. -/
theorem isAlmostPSpace_prod {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace.IsAlmostPSpace X₁] [TopologicalSpace.IsAlmostPSpace X₂] :
    TopologicalSpace.IsAlmostPSpace (X₁ × X₂) := by
  refine ⟨fun G hG ⟨⟨x₁, x₂⟩, hxG⟩ ↦ ?_⟩
  obtain ⟨U, hUo, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hG
  have hprod (k : ℕ) :
      ∃ (A : Set X₁) (B : Set X₂), IsOpen A ∧ IsOpen B ∧ x₁ ∈ A ∧ x₂ ∈ B ∧ A ×ˢ B ⊆ U k :=
    isOpen_prod_iff.mp (hUo k) x₁ x₂ (mem_iInter.mp hxG k)
  choose A B hAo hBo hx₁A hx₂B hAB using hprod
  have hAG : IsGδ (⋂ k : ℕ, A k) := isGδ_iff_eq_iInter_nat.mpr ⟨A, hAo, rfl⟩
  have hBG : IsGδ (⋂ k : ℕ, B k) := isGδ_iff_eq_iInter_nat.mpr ⟨B, hBo, rfl⟩
  have hW₁ : (interior (⋂ k : ℕ, A k)).Nonempty :=
    TopologicalSpace.IsAlmostPSpace.nonempty_interior_of_isGδ hAG
      ⟨x₁, mem_iInter.mpr hx₁A⟩
  have hW₂ : (interior (⋂ k : ℕ, B k)).Nonempty :=
    TopologicalSpace.IsAlmostPSpace.nonempty_interior_of_isGδ hBG
      ⟨x₂, mem_iInter.mpr hx₂B⟩
  have hW_open : IsOpen (interior (⋂ k : ℕ, A k) ×ˢ interior (⋂ k : ℕ, B k)) :=
    isOpen_interior.prod isOpen_interior
  have hW_sub : interior (⋂ k : ℕ, A k) ×ˢ interior (⋂ k : ℕ, B k) ⊆ ⋂ k : ℕ, U k := by
    rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
    refine mem_iInter.mpr fun k ↦ hAB k ⟨?_, ?_⟩
    · exact mem_iInter.mp (interior_subset hy₁) k
    · exact mem_iInter.mp (interior_subset hy₂) k
  exact (hW₁.prod hW₂).mono (interior_maximal hW_sub hW_open)

private lemma isAlmostPSpace_of_subsingleton {Y : Type*} [TopologicalSpace Y] [Subsingleton Y] :
    TopologicalSpace.IsAlmostPSpace Y :=
  let _ : DiscreteTopology Y := Subsingleton.discreteTopology
  inferInstance

private def piFinSuccHomeomorph (X : Type*) [TopologicalSpace X] (m : ℕ) :
    (Fin (m + 1) → X) ≃ₜ X × (Fin m → X) where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
  right_inv p := by
    rcases p with ⟨x, g⟩
    ext <;> rfl
  continuous_toFun :=
    (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
  continuous_invFun := continuous_pi fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact continuous_fst
    · exact (continuous_apply j).comp continuous_snd

/-- If $X$ is an almost-$P$-space, then every finite power $X^n$ (`Fin n → X`) is an
almost-$P$-space (`Positive_Graph-ZDRR.tex`, lines 961--965). -/
theorem isAlmostPSpace_pi_fin {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.IsAlmostPSpace X] (n : ℕ) :
    TopologicalSpace.IsAlmostPSpace (Fin n → X) := by
  induction n with
  | zero => exact isAlmostPSpace_of_subsingleton
  | succ m ih =>
    have : TopologicalSpace.IsAlmostPSpace (Fin m → X) := ih
    have : TopologicalSpace.IsAlmostPSpace (X × (Fin m → X)) := isAlmostPSpace_prod
    exact (piFinSuccHomeomorph X m).isAlmostPSpace_iff.mpr inferInstance

end Lemma3_1

end Papers.arxiv_2610_15160
