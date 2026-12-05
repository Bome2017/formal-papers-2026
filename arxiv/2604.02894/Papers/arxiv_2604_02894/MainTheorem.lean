module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Sofia Zotova, "Large
   sum-free sets in finite vector spaces II", arXiv:2604.02894,
   https://arxiv.org/abs/2604.02894. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.MaximalSumFree
public import PaperLib.Combinatorics.Additive.SumFree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2604_02894.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic
import Papers.arxiv_2604_02894.AcceptableClassification
import Papers.arxiv_2604_02894.AcceptableDefs
import Papers.arxiv_2604_02894.FishyClassification
import Papers.arxiv_2604_02894.FishySetup
import Papers.arxiv_2604_02894.FishySmallMax
import Papers.arxiv_2604_02894.KneserPlanes
import Papers.arxiv_2604_02894.PlanarSumFree
import Papers.arxiv_2604_02894.ProjectionFishy
import Papers.arxiv_2604_02894.SubspaceAveraging
import Papers.arxiv_2604_02894.VLProjections

/-!
# Main Theorem: First Sum-Free Numbers and Structure in $\mathbb{F}_5^n$

This module completes the formalization of Christian Reiher and Sofia Zotova, *"Large sum-free
sets in finite vector spaces II"* (`arXiv:2604.02894`), under standard Lean axioms, assembling the
fishy classification, acceptable-function theorem, Kneser hyperplane/projection machinery, and
subspace averaging reduction into the main theorem:

1. **Dense codimension-two affine fiber (`prop_0133`)**: If $n \ge 3$, $A \subseteq \mathbb{F}_5^n$
   is sum-free with $|A| \ge 28 \cdot 5^{n - 3}$, and some codimension-$2$ affine subspace $T$
   satisfies $|A \cap T| > 3 \cdot 5^{n - 3}$, then $A$ is normal or a $\mathrm{VL}$-set.
2. **Dense antipodal codimension-two pair (`prop_0135`)**: Under the same hypotheses with
   $|A \cap T| + |A \cap (-T)| > 28 \cdot 5^{n - 4}$, $A$ is normal or a $\mathrm{VL}$-set.
3. **Inductive structure theorem and first sum-free number (`main_structure_of_ge_two`,
   `sfNumber_one`, `thm_main`, `aperiodicMaxSumFreeCard_fin_three`)**: For every $n \ge 3$,
   $\mathfrak{s}_1(\mathbb{F}_5^n) = 28 \cdot 5^{n - 3}$, every sum-free set
   $A \subseteq \mathbb{F}_5^n$ with $|A| \ge 28 \cdot 5^{n - 3}$ is either normal or a
   $\mathrm{VL}$-set, and consequently Lev's invariant in dimension $3$ satisfies
   $t(\mathbb{F}_5^3) = 28$.
4. **Source-discrepancy verification theorems**: Explicit disproofs and counterexamples under
   standard Lean axioms for the dimension typo in `thm:main` (`sfNumber_fin_sub_three_one_lt`,
   `sfNumber_fin_sub_three_one_ne`, `no_subset_fin_sub_three_ncard_ge`), the Section 6 remark
   $t(\mathbb{F}_5) = 0$ (`aperiodicMaxSumFreeCard_fin_one_ne_zero`,
   `aperiodicMaxSumFreeCard_zmod_five_ne_zero`), and the Section 4 line typo
   (`vec3_zero_one_neg_two_notMem_printed_line_2710`).

## Source correspondence

- `VL-configurations.tex`:
  - `\label{prop:0133}` (lines 692–697, proof lines 3186–3199): `prop_0133`
  - `\label{prop:0135}` (lines 741–746, proof lines 3201–3267): `prop_0135`
  - `\label{thm:main}` (lines 450–454, proof lines 750–802): `main_structure_of_ge_two`,
    `sfNumber_one`, `thm_main`
  - Section `\label{sec:conclude}` (line 3326): `aperiodicMaxSumFreeCard_fin_three`

## Formalization notes

- Lines 447 and 452: print $\mathbb{F}_5^{n - 3}$ for $\mathbb{F}_5^n$
  (`no_subset_fin_sub_three_ncard_ge`, `sfNumber_fin_sub_three_one_lt`,
  `sfNumber_fin_sub_three_one_ne`).
- Line 2710 (`\label{prop:klein}` proof): prints $(0, 1, 2) + \langle (1, -1, 1) \rangle$ for
  $(0, 1, -2) + \langle (1, -1, 1) \rangle$ (`vec3_zero_one_neg_two_notMem_printed_line_2710`).
- Line 3325: prints $t(\mathbb{F}_5) = 0$, whereas $t(\mathbb{F}_5) = 2$
  (`aperiodicMaxSumFreeCard_fin_one_ne_zero`, `aperiodicMaxSumFreeCard_zmod_five_ne_zero`).
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2604_02894

/-! ### 1. Projection Constructions, Covering Pullbacks, and Uniqueness Helpers -/

section Helpers

private lemma prime_five : Nat.Prime 5 := by decide

private lemma zpow_five_sub_three {n : ℕ} (hn : 3 ≤ n) :
    (5 : ℝ) ^ ((n : ℤ) - 3) = ((5 ^ (n - 3) : ℕ) : ℝ) := by
  rw [show ((n : ℤ) - 3) = ((n - 3 : ℕ) : ℤ) by omega, zpow_natCast]
  push_cast; rfl

private lemma five_zpow_pos (k : ℤ) : (0 : ℝ) < (5 : ℝ) ^ k :=
  zpow_pos (by norm_num) k

private lemma real_twenty_eight_le_of_nat {n k : ℕ} (hn : 3 ≤ n) (h : 28 * 5 ^ (n - 3) ≤ k) :
    28 * (5 : ℝ) ^ ((n : ℤ) - 3) ≤ (k : ℝ) := by
  rw [zpow_five_sub_three hn]
  exact_mod_cast h

private lemma exists_surjective_fin2_ker_eq {n : ℕ} (hn : 2 ≤ n)
    (T : AffineSubspace (ZMod 5) (Fin n → ZMod 5))
    (hT_ne : (T : Set (Fin n → ZMod 5)).Nonempty)
    (hT_dim : Module.finrank (ZMod 5) T.direction = n - 2) :
    ∃ (φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)) (P : Fin 2 → ZMod 5),
      Function.Surjective φ ∧ LinearMap.ker φ = T.direction ∧
        (T : Set (Fin n → ZMod 5)) = φ ⁻¹' {P} ∧
        -(T : Set (Fin n → ZMod 5)) = φ ⁻¹' {-P} := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  have hq_dim : Module.finrank (ZMod 5) ((Fin n → ZMod 5) ⧸ T.direction) = 2 := by
    have h := Submodule.finrank_quotient_add_finrank T.direction
    rw [Module.finrank_fin_fun (ZMod 5), hT_dim] at h
    omega
  have hq_dim' : Module.finrank (ZMod 5) ((Fin n → ZMod 5) ⧸ T.direction) =
      Module.finrank (ZMod 5) (Fin 2 → ZMod 5) := by
    rw [hq_dim, Module.finrank_fin_fun]
  let e : ((Fin n → ZMod 5) ⧸ T.direction) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5) :=
    LinearEquiv.ofFinrankEq ((Fin n → ZMod 5) ⧸ T.direction) (Fin 2 → ZMod 5) hq_dim'
  let φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5) :=
    e.toLinearMap.comp T.direction.mkQ
  have hφ : Function.Surjective φ := e.surjective.comp (Submodule.mkQ_surjective T.direction)
  have hker : LinearMap.ker φ = T.direction := by
    ext v
    simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      EmbeddingLike.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero T.direction
  obtain ⟨p, hp⟩ := hT_ne
  have hT_pre : (T : Set (Fin n → ZMod 5)) = φ ⁻¹' {φ p} := by
    ext x
    rw [SetLike.mem_coe, ← AffineSubspace.vsub_right_mem_direction_iff_mem hp x, vsub_eq_sub,
      ← hker, LinearMap.mem_ker, map_sub, sub_eq_zero]
    rfl
  have hnegT_pre : -(T : Set (Fin n → ZMod 5)) = φ ⁻¹' {-φ p} := by
    ext x
    rw [Set.mem_neg, hT_pre, Set.mem_preimage, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_singleton_iff, map_neg, neg_eq_iff_eq_neg]
  exact ⟨φ, φ p, hφ, hker, hT_pre, hnegT_pre⟩

private lemma isNormalSumFree_of_covered_projWeight {n : ℕ} (hn : 2 ≤ n)
    {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree)
    (hcard : 28 * (5 : ℝ) ^ ((n : ℤ) - 3) ≤ (A.ncard : ℝ))
    {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)} (hφ : Function.Surjective φ)
    (hcov : CoveredByThreeParallelLines (Function.support (projWeight A φ))) :
    IsNormalSumFree A := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  obtain ⟨η, hη, c₁, c₂, c₃, hc⟩ :=
    (coveredByThreeParallelLines_iff_exists_linearMap _).mp hcov
  let π : (Fin n → ZMod 5) →ₗ[ZMod 5] ZMod 5 := η.comp φ
  have hπ : Function.Surjective π := hη.comp hφ
  let H : Submodule (ZMod 5) (Fin n → ZMod 5) := LinearMap.ker π
  have hH : Module.finrank (ZMod 5) H + 1 = n := by
    have hrk := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at hrk
    change 1 + Module.finrank (ZMod 5) H = n at hrk
    omega
  obtain ⟨v₁, hv₁⟩ := hπ c₁
  obtain ⟨v₂, hv₂⟩ := hπ c₂
  obtain ⟨v₃, hv₃⟩ := hπ c₃
  have hsub : A ⊆ (v₁ +ᵥ (H : Set _)) ∪ (v₂ +ᵥ (H : Set _)) ∪ (v₃ +ᵥ (H : Set _)) := by
    intro x hx
    have hne0 : projWeight A φ (φ x) ≠ 0 := by
      have hpos : 0 < (fiberSet A φ (φ x)).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, mem_fiberSet_iff.mpr ⟨hx, rfl⟩⟩
      rw [projWeight_apply]
      exact (div_pos (Nat.cast_pos.mpr hpos) (five_zpow_pos _)).ne'
    have hsupp : φ x ∈ Function.support (projWeight A φ) := hne0
    have hmem : π x = c₁ ∨ π x = c₂ ∨ π x = c₃ := hc (φ x) hsupp
    have hvadd : ∀ v : Fin n → ZMod 5, π x = π v → x ∈ v +ᵥ (H : Set (Fin n → ZMod 5)) := by
      intro v hv
      refine ⟨x - v, ?_, by simp [vadd_eq_add]⟩
      change x - v ∈ H
      rw [LinearMap.mem_ker, map_sub, hv, sub_self]
    rcases hmem with h1 | h2 | h3
    · exact Or.inl (Or.inl (hvadd v₁ (h1.trans hv₁.symm)))
    · exact Or.inl (Or.inr (hvadd v₂ (h2.trans hv₂.symm)))
    · exact Or.inr (hvadd v₃ (h3.trans hv₃.symm))
  exact lem_3planes hn hA hcard H hH v₁ v₂ v₃ hsub

private lemma ncard_coset_inter_le {n : ℕ}
    (K K' : Submodule (ZMod 5) (Fin n → ZMod 5)) (v u : Fin n → ZMod 5) :
    ((v +ᵥ (K : Set (Fin n → ZMod 5))) ∩ (u +ᵥ (K' : Set (Fin n → ZMod 5)))).ncard ≤
      5 ^ Module.finrank (ZMod 5) (K ⊓ K' : Submodule (ZMod 5) (Fin n → ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  by_cases hne :
      ((v +ᵥ (K : Set (Fin n → ZMod 5))) ∩ (u +ᵥ (K' : Set (Fin n → ZMod 5)))).Nonempty
  · obtain ⟨w₀, hw₀⟩ := hne
    have hsub : (v +ᵥ (K : Set (Fin n → ZMod 5))) ∩ (u +ᵥ (K' : Set (Fin n → ZMod 5))) ⊆
        w₀ +ᵥ ((K ⊓ K' : Submodule (ZMod 5) (Fin n → ZMod 5)) : Set (Fin n → ZMod 5)) := by
      intro x hx
      obtain ⟨k₁, hk₁, hxv⟩ := Set.mem_vadd_set.mp hx.1
      obtain ⟨k₂, hk₂, hxu⟩ := Set.mem_vadd_set.mp hx.2
      obtain ⟨j₁, hj₁, hwv⟩ := Set.mem_vadd_set.mp hw₀.1
      obtain ⟨j₂, hj₂, hwu⟩ := Set.mem_vadd_set.mp hw₀.2
      refine Set.mem_vadd_set.mpr ⟨x - w₀, ⟨?_, ?_⟩, add_sub_cancel w₀ x⟩
      · change x - w₀ ∈ K
        have heq : x - w₀ = k₁ - j₁ := by rw [← hxv, ← hwv]; simp [vadd_eq_add]
        exact heq ▸ K.sub_mem hk₁ hj₁
      · change x - w₀ ∈ K'
        have heq : x - w₀ = k₂ - j₂ := by rw [← hxu, ← hwu]; simp [vadd_eq_add]
        exact heq ▸ K'.sub_mem hk₂ hj₂
    have hnc : (w₀ +ᵥ ((K ⊓ K' : Submodule (ZMod 5) (Fin n → ZMod 5)) :
        Set (Fin n → ZMod 5))).ncard = 5 ^ Module.finrank (ZMod 5) (K ⊓ K' :
          Submodule (ZMod 5) (Fin n → ZMod 5)) := by
      rw [← Set.image_vadd,
        Set.ncard_image_of_injective _ (fun x y (h : w₀ +ᵥ x = w₀ +ᵥ y) ↦ by
          simpa [vadd_eq_add] using h),
        ← Nat.card_coe_set_eq]
      change Nat.card (K ⊓ K' : Submodule (ZMod 5) (Fin n → ZMod 5)) = _
      rw [Module.natCard_eq_pow_finrank (K := ZMod 5), Nat.card_zmod]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq hnc
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    exact Nat.zero_le _

private lemma ncard_union_three_le {α : Type*} (S₁ S₂ S₃ : Set α) :
    (S₁ ∪ S₂ ∪ S₃).ncard ≤ S₁.ncard + S₂.ncard + S₃.ncard :=
  (Set.ncard_union_le (S₁ ∪ S₂) S₃).trans (Nat.add_le_add_right (Set.ncard_union_le S₁ S₂) _)

private lemma unique_covering_subspace {n : ℕ} (hn : 3 ≤ n)
    {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)}
    {A : Set (Fin n → ZMod 5)} {Pstar : Fin 2 → ZMod 5}
    (hPstar : 2.8 < projWeight A φ Pstar)
    {K K' : Submodule (ZMod 5) (Fin n → ZMod 5)}
    (hK_dim : Module.finrank (ZMod 5) K = n - 3)
    (hK'_dim : Module.finrank (ZMod 5) K' = n - 3)
    {v₁ v₂ v₃ u₁ u₂ u₃ : Fin n → ZMod 5}
    (hcov : fiberSet A φ Pstar ⊆
      (v₁ +ᵥ (K : Set _)) ∪ (v₂ +ᵥ (K : Set _)) ∪ (v₃ +ᵥ (K : Set _)))
    (hcov' : fiberSet A φ Pstar ⊆
      (u₁ +ᵥ (K' : Set _)) ∪ (u₂ +ᵥ (K' : Set _)) ∪ (u₃ +ᵥ (K' : Set _))) :
    K' = K := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  by_contra hne
  have hlt_sub : K ⊓ K' < K := lt_of_le_of_ne inf_le_left fun heq ↦ by
    have hle : K ≤ K' := heq ▸ inf_le_right
    exact hne (Submodule.eq_of_le_of_finrank_eq hle (hK_dim.trans hK'_dim.symm)).symm
  have hdim_lt : Module.finrank (ZMod 5) (K ⊓ K' : Submodule (ZMod 5) (Fin n → ZMod 5)) < n - 3 :=
    (Submodule.finrank_lt_finrank_of_lt hlt_sub).trans_eq hK_dim
  by_cases hn3 : n = 3
  · omega
  · have hdim_le : Module.finrank (ZMod 5) (K ⊓ K' : Submodule (ZMod 5) (Fin n → ZMod 5)) ≤
        n - 4 := by omega
    let Ks : Set (Fin n → ZMod 5) := (K : Set (Fin n → ZMod 5))
    let K's : Set (Fin n → ZMod 5) := (K' : Set (Fin n → ZMod 5))
    let U' : Set (Fin n → ZMod 5) := (u₁ +ᵥ K's) ∪ (u₂ +ᵥ K's) ∪ (u₃ +ᵥ K's)
    have hrow : ∀ v : Fin n → ZMod 5, ((v +ᵥ Ks) ∩ U').ncard ≤ 3 * 5 ^ (n - 4) := by
      intro v
      have hsub_u : (v +ᵥ Ks) ∩ U' ⊆
          ((v +ᵥ Ks) ∩ (u₁ +ᵥ K's)) ∪
          ((v +ᵥ Ks) ∩ (u₂ +ᵥ K's)) ∪
          ((v +ᵥ Ks) ∩ (u₃ +ᵥ K's)) := by
        intro x ⟨hxK, hxU⟩
        change x ∈ (u₁ +ᵥ K's) ∪ (u₂ +ᵥ K's) ∪ (u₃ +ᵥ K's) at hxU
        rcases hxU with (h1 | h2) | h3
        · exact Or.inl (Or.inl ⟨hxK, h1⟩)
        · exact Or.inl (Or.inr ⟨hxK, h2⟩)
        · exact Or.inr ⟨hxK, h3⟩
      have hc : ∀ u : Fin n → ZMod 5,
          ((v +ᵥ Ks) ∩ (u +ᵥ K's)).ncard ≤ 5 ^ (n - 4) := fun u ↦
        (ncard_coset_inter_le K K' v u).trans (Nat.pow_le_pow_right (by norm_num) hdim_le)
      have h1 := (Set.ncard_le_ncard hsub_u (Set.toFinite _)).trans (ncard_union_three_le _ _ _)
      have h2 := Nat.add_le_add (Nat.add_le_add (hc u₁) (hc u₂)) (hc u₃)
      omega
    have hsub_inter : fiberSet A φ Pstar ⊆
        ((v₁ +ᵥ Ks) ∩ U') ∪ ((v₂ +ᵥ Ks) ∩ U') ∪ ((v₃ +ᵥ Ks) ∩ U') := by
      intro x hx
      have h2 := hcov' hx
      rcases hcov hx with (h1 | h1') | h1''
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inl (Or.inr ⟨h1', h2⟩)
      · exact Or.inr ⟨h1'', h2⟩
    have hfib_le : (fiberSet A φ Pstar).ncard ≤ 9 * 5 ^ (n - 4) := by
      have h1 := (Set.ncard_le_ncard hsub_inter (Set.toFinite _)).trans
        (ncard_union_three_le _ _ _)
      have h2 := Nat.add_le_add (Nat.add_le_add (hrow v₁) (hrow v₂)) (hrow v₃)
      omega
    have hfib_gt : 14 * 5 ^ (n - 4) < (fiberSet A φ Pstar).ncard := by
      rw [projWeight_apply, zpow_five_sub_three hn, lt_div_iff₀ (by positivity)] at hPstar
      have hpow : 5 ^ (n - 3) = 5 * 5 ^ (n - 4) := by
        rw [show n - 3 = (n - 4) + 1 by omega, pow_succ']
      have hreal : ((14 * 5 ^ (n - 4) : ℕ) : ℝ) < ((fiberSet A φ Pstar).ncard : ℝ) := by
        calc ((14 * 5 ^ (n - 4) : ℕ) : ℝ)
            = 2.8 * (5 * (5 : ℝ) ^ (n - 4)) := by push_cast; ring
          _ = 2.8 * ((5 ^ (n - 3) : ℕ) : ℝ) := by rw [hpow]; push_cast; ring
          _ < ((fiberSet A φ Pstar).ncard : ℝ) := hPstar
      exact_mod_cast hreal
    omega

private lemma exists_lift_fin3_of_ker {n : ℕ} (hn : 3 ≤ n)
    {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)} (hφ : Function.Surjective φ)
    {K : Submodule (ZMod 5) (Fin n → ZMod 5)} (hK_le : K ≤ LinearMap.ker φ)
    (hK_dim : Module.finrank (ZMod 5) K = n - 3) :
    ∃ ψ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 3 → ZMod 5),
      Function.Surjective ψ ∧ LinearMap.ker ψ = K ∧
        ∀ x : Fin n → ZMod 5, projXY (ψ x) = φ x := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  let V := Fin n → ZMod 5
  obtain ⟨u₀, hu₀⟩ := hφ (vec2 1 0)
  obtain ⟨u₁, hu₁⟩ := hφ (vec2 0 1)
  let projKer : V →ₗ[ZMod 5] LinearMap.ker φ :=
    { toFun := fun x ↦ ⟨x - φ x 0 • u₀ - φ x 1 • u₁, by
        rw [LinearMap.mem_ker, map_sub, map_sub, map_smul, map_smul, hu₀, hu₁]
        ext i; fin_cases i <;> simp⟩
      map_add' := fun x y ↦ Subtype.ext (by
        change (x + y) - φ (x + y) 0 • u₀ - φ (x + y) 1 • u₁ =
          (x - φ x 0 • u₀ - φ x 1 • u₁) + (y - φ y 0 • u₀ - φ y 1 • u₁)
        rw [map_add, Pi.add_apply, Pi.add_apply, add_smul, add_smul]
        abel)
      map_smul' := fun r x ↦ Subtype.ext (by
        change r • x - φ (r • x) 0 • u₀ - φ (r • x) 1 • u₁ =
          r • (x - φ x 0 • u₀ - φ x 1 • u₁)
        rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_smul, mul_smul,
          smul_sub, smul_sub]) }
  let K' : Submodule (ZMod 5) (LinearMap.ker φ) := K.submoduleOf (LinearMap.ker φ)
  let eK : K' ≃ₗ[ZMod 5] K :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hK_le y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hK'_dim : Module.finrank (ZMod 5) K' = n - 3 := eK.finrank_eq.trans hK_dim
  have hker_dim : Module.finrank (ZMod 5) (LinearMap.ker φ) = n - 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrk
    omega
  have hq_dim : Module.finrank (ZMod 5) ((LinearMap.ker φ) ⧸ K') = 1 := by
    have h := Submodule.finrank_quotient_add_finrank K'
    rw [hK'_dim, hker_dim] at h
    omega
  let eQ : ((LinearMap.ker φ) ⧸ K') ≃ₗ[ZMod 5] ZMod 5 :=
    LinearEquiv.ofFinrankEq _ _ (hq_dim.trans (Module.finrank_self (ZMod 5)).symm)
  let η₀ : LinearMap.ker φ →ₗ[ZMod 5] ZMod 5 := eQ.toLinearMap.comp K'.mkQ
  have hη₀_surj : Function.Surjective η₀ := eQ.surjective.comp (Submodule.mkQ_surjective K')
  have hη₀_ker : LinearMap.ker η₀ = K' := by
    ext z
    simp only [η₀, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      EmbeddingLike.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero K'
  let η : V →ₗ[ZMod 5] ZMod 5 := η₀.comp projKer
  let ψ : V →ₗ[ZMod 5] (Fin 3 → ZMod 5) :=
    { toFun := fun x ↦ vec3 (φ x 0) (φ x 1) (η x)
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [map_add]
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [map_smul] }
  have hproj : ∀ x : V, projXY (ψ x) = φ x := fun x ↦ by ext i; fin_cases i <;> simp [ψ]
  have hker_eq : LinearMap.ker ψ = K := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro hψx
      have hφx : φ x = 0 := by rw [← hproj x, hψx, map_zero]
      have hx_ker : x ∈ LinearMap.ker φ := LinearMap.mem_ker.mpr hφx
      have hpk : projKer x = ⟨x, hx_ker⟩ := Subtype.ext (by simp [projKer, hφx])
      have hη0 : η₀ ⟨x, hx_ker⟩ = 0 := by
        have h2 := congr_fun hψx 2
        simpa [ψ, η, hpk] using h2
      have hmem : (⟨x, hx_ker⟩ : LinearMap.ker φ) ∈ K' := by rw [← hη₀_ker]; exact hη0
      exact hmem
    · intro hxK
      have hx_ker : x ∈ LinearMap.ker φ := hK_le hxK
      have hφx : φ x = 0 := LinearMap.mem_ker.mp hx_ker
      have hpk : projKer x = ⟨x, hx_ker⟩ := Subtype.ext (by simp [projKer, hφx])
      have hη0 : η₀ ⟨x, hx_ker⟩ = 0 := by rw [← LinearMap.mem_ker, hη₀_ker]; exact hxK
      ext i
      fin_cases i
      · simp [ψ, hφx]
      · simp [ψ, hφx]
      · simp [ψ, η, hpk, hη0]
  have hsurj : Function.Surjective ψ := fun w ↦ by
    obtain ⟨⟨z, hz⟩, hzw⟩ := hη₀_surj (w 2)
    let x : V := w 0 • u₀ + w 1 • u₁ + z
    have hφx : φ x = vec2 (w 0) (w 1) := by
      simp only [x, map_add, map_smul, hu₀, hu₁, LinearMap.mem_ker.mp hz, add_zero]
      ext i; fin_cases i <;> simp
    have hpk : projKer x = ⟨z, hz⟩ := Subtype.ext (by
      change x - φ x 0 • u₀ - φ x 1 • u₁ = z
      rw [hφx, vec2_zero, vec2_one]
      dsimp only [x]
      abel)
    refine ⟨x, ?_⟩
    ext i
    fin_cases i
    · simp [ψ, hφx]
    · simp [ψ, hφx]
    · simp [ψ, η, hpk, hzw]
  exact ⟨ψ, hsurj, hker_eq, hproj⟩

private lemma projWeight_fin3_le_one_and_stdProj {n : ℕ} (hn : 3 ≤ n)
    (A : Set (Fin n → ZMod 5))
    {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)}
    {ψ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 3 → ZMod 5)} (hψ : Function.Surjective ψ)
    {K : Submodule (ZMod 5) (Fin n → ZMod 5)} (hker : LinearMap.ker ψ = K)
    (hK_dim : Module.finrank (ZMod 5) K = n - 3)
    (hproj : ∀ x : Fin n → ZMod 5, projXY (ψ x) = φ x) :
    (∀ v : Fin 3 → ZMod 5, projWeight A ψ v ≤ 1) ∧
      stdProj (projWeight A ψ) = projWeight A φ := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  have hK_card : (K : Set (Fin n → ZMod 5)).ncard = 5 ^ (n - 3) := by
    rw [← Nat.card_coe_set_eq]
    change Nat.card K = _
    rw [Module.natCard_eq_pow_finrank (K := ZMod 5), Nat.card_zmod, hK_dim]
  have hpre_card : ∀ v : Fin 3 → ZMod 5, (ψ ⁻¹' {v}).ncard = 5 ^ (n - 3) := fun v ↦ by
    obtain ⟨u, hu⟩ := hψ v
    have heq : ψ ⁻¹' {v} = u +ᵥ (K : Set (Fin n → ZMod 5)) := by
      ext x
      rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_vadd_set]
      refine ⟨fun hx ↦ ⟨x - u, ?_, add_sub_cancel u x⟩, ?_⟩
      · change x - u ∈ K
        rw [← hker, LinearMap.mem_ker, map_sub, hx, hu, sub_self]
      · rintro ⟨k, hk, rfl⟩
        have hk0 : ψ k = 0 := LinearMap.mem_ker.mp (hker.symm ▸ hk)
        rw [vadd_eq_add, map_add, hk0, add_zero, hu]
    rw [heq, ← Set.image_vadd,
      Set.ncard_image_of_injective _ (fun x y (h : u +ᵥ x = u +ᵥ y) ↦ by
        simpa [vadd_eq_add] using h),
      hK_card]
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [projWeight_apply, fiberSet_def, zpow_five_sub_three hn, div_le_one (by positivity)]
    exact_mod_cast (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans_eq
      (hpre_card v)
  · ext P
    rw [stdProj_apply, projWeight_apply]
    simp_rw [projWeight_apply, ← Finset.sum_div, ← Nat.cast_sum]
    congr 1
    congr 1
    classical
    let Af : Finset (Fin n → ZMod 5) := (fiberSet A φ P).toFinset
    have hAf : (Af : Set (Fin n → ZMod 5)) = fiberSet A φ P := Set.coe_toFinset _
    have hcard_eq : Af.card = ∑ z : ZMod 5, (Af.filter fun x ↦ (ψ x) 2 = z).card := by
      simpa using Finset.card_eq_sum_card_fiberwise
        (f := fun x : Fin n → ZMod 5 ↦ (ψ x) 2) (s := Af) (t := Finset.univ)
        fun _ _ ↦ Finset.mem_univ _
    have hterm : ∀ z : ZMod 5,
        (Af.filter fun x ↦ (ψ x) 2 = z).card = (fiberSet A ψ (vec3 (P 0) (P 1) z)).ncard := by
      intro z
      rw [← Set.ncard_coe_finset]
      congr 1
      ext x
      simp only [Af, Finset.mem_coe, Finset.mem_filter, Set.mem_toFinset, mem_fiberSet_iff]
      constructor
      · rintro ⟨⟨hxA, hφx⟩, hz⟩
        refine ⟨hxA, ?_⟩
        have hxy : projXY (ψ x) = P := (hproj x).trans hφx
        ext i; fin_cases i
        · simpa using congr_fun hxy 0
        · simpa using congr_fun hxy 1
        · simpa using hz
      · rintro ⟨hxA, hψx⟩
        refine ⟨⟨hxA, ?_⟩, ?_⟩
        · rw [← hproj x, hψx, projXY_vec3]; ext i; fin_cases i <;> simp
        · simpa using congr_fun hψx 2
    rw [← hAf, Set.ncard_coe_finset, hcard_eq]
    exact Finset.sum_congr rfl fun z _ ↦ (hterm z).symm

private lemma projWeight_fin3_add_le_one {n : ℕ} (hn : 3 ≤ n)
    {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree)
    {ψ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 3 → ZMod 5)} (hψ : Function.Surjective ψ)
    {K : Submodule (ZMod 5) (Fin n → ZMod 5)} (hker : LinearMap.ker ψ = K)
    (hK_dim : Module.finrank (ZMod 5) K = n - 3)
    {u v : Fin 3 → ZMod 5} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (huv : u + ε • v ∈ Function.support (projWeight A ψ)) :
    projWeight A ψ u + projWeight A ψ v ≤ 1 := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  by_contra hgt; push Not at hgt
  rw [Function.mem_support, projWeight_apply] at huv
  have hfib_ne : (fiberSet A ψ (u + ε • v)).Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero fun h0 ↦ huv ?_
    rw [h0]; simp
  obtain ⟨w, hw⟩ := hfib_ne
  rw [mem_fiberSet_iff] at hw
  obtain ⟨hwA, hwψ⟩ := hw
  obtain ⟨xu, hxu⟩ := hψ u
  obtain ⟨xv, hxv⟩ := hψ v
  have hK_card : Nat.card K = 5 ^ (n - 3) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 5), Nat.card_zmod, hK_dim]
  have hsum_gt : Nat.card K < (fiberSet A ψ u).ncard + (fiberSet A ψ v).ncard := by
    rw [projWeight_apply, projWeight_apply, zpow_five_sub_three hn, ← add_div,
      lt_div_iff₀ (by positivity), one_mul] at hgt
    rw [hK_card]
    exact_mod_cast hgt
  let T₁ : Set K := {k | xu + (k : Fin n → ZMod 5) ∈ A}
  have hT₁_card : T₁.ncard = (fiberSet A ψ u).ncard := by
    let f : T₁ → fiberSet A ψ u := fun k ↦
      ⟨xu + (k.1 : Fin n → ZMod 5), mem_fiberSet_iff.mpr ⟨k.2, by
        rw [map_add, hxu, LinearMap.mem_ker.mp (hker.symm ▸ k.1.2), add_zero]⟩⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun k₁ k₂ h ↦ Subtype.ext (Subtype.ext (add_left_cancel (Subtype.ext_iff.mp h))),
        fun x ↦ ?_⟩
      have hx_mem := mem_fiberSet_iff.mp x.2
      have hxk : x.1 - xu ∈ K := by
        rw [← hker, LinearMap.mem_ker, map_sub, hx_mem.2, hxu, sub_self]
      refine ⟨⟨⟨x.1 - xu, hxk⟩, by simpa [T₁, add_sub_cancel] using hx_mem.1⟩,
        Subtype.ext (add_sub_cancel xu x.1)⟩
    rw [← Nat.card_coe_set_eq T₁, Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_coe_set_eq]
  rcases hε with rfl | rfl
  · let T₂ : Set K := {k | xv + (k : Fin n → ZMod 5) ∈ A}
    have hT₂_card : T₂.ncard = (fiberSet A ψ v).ncard := by
      let f : T₂ → fiberSet A ψ v := fun k ↦
        ⟨xv + (k.1 : Fin n → ZMod 5), mem_fiberSet_iff.mpr ⟨k.2, by
          rw [map_add, hxv, LinearMap.mem_ker.mp (hker.symm ▸ k.1.2), add_zero]⟩⟩
      have hbij : Function.Bijective f := by
        refine ⟨fun k₁ k₂ h ↦ Subtype.ext (Subtype.ext (add_left_cancel (Subtype.ext_iff.mp h))),
          fun x ↦ ?_⟩
        have hx_mem := mem_fiberSet_iff.mp x.2
        have hxk : x.1 - xv ∈ K := by
          rw [← hker, LinearMap.mem_ker, map_sub, hx_mem.2, hxv, sub_self]
        refine ⟨⟨⟨x.1 - xv, hxk⟩, by simpa [T₂, add_sub_cancel] using hx_mem.1⟩,
          Subtype.ext (add_sub_cancel xv x.1)⟩
      rw [← Nat.card_coe_set_eq T₂, Nat.card_congr (Equiv.ofBijective f hbij),
        Nat.card_coe_set_eq]
    have huniv : T₁ + T₂ = Set.univ :=
      add_eq_univ_of_ncard_add_ncard_gt (hT₁_card ▸ hT₂_card ▸ hsum_gt)
    have hwk : w - (xu + xv) ∈ K := by
      rw [← hker, LinearMap.mem_ker, map_sub, map_add, hxu, hxv, hwψ, one_smul, sub_self]
    have hmem : (⟨w - (xu + xv), hwk⟩ : K) ∈ T₁ + T₂ := huniv ▸ Set.mem_univ _
    obtain ⟨k₁, hk₁, k₂, hk₂, hk_eq⟩ := hmem
    have hval : (k₁ : Fin n → ZMod 5) + (k₂ : Fin n → ZMod 5) = w - (xu + xv) :=
      congrArg Subtype.val hk_eq
    have hadd : (xu + (k₁ : Fin n → ZMod 5)) + (xv + (k₂ : Fin n → ZMod 5)) = w := by
      calc (xu + (k₁ : Fin n → ZMod 5)) + (xv + (k₂ : Fin n → ZMod 5))
          = (xu + xv) + ((k₁ : Fin n → ZMod 5) + (k₂ : Fin n → ZMod 5)) := by abel
        _ = (xu + xv) + (w - (xu + xv)) := by rw [hval]
        _ = w := add_sub_cancel _ _
    exact hA hk₁ hk₂ (hadd ▸ hwA)
  · let T₂ : Set K := {k | xv - (k : Fin n → ZMod 5) ∈ A}
    have hT₂_card : T₂.ncard = (fiberSet A ψ v).ncard := by
      let f : T₂ → fiberSet A ψ v := fun k ↦
        ⟨xv - (k.1 : Fin n → ZMod 5), mem_fiberSet_iff.mpr ⟨k.2, by
          rw [map_sub, hxv, LinearMap.mem_ker.mp (hker.symm ▸ k.1.2), sub_zero]⟩⟩
      have hbij : Function.Bijective f := by
        refine ⟨fun k₁ k₂ h ↦
            Subtype.ext (Subtype.ext (sub_right_injective (Subtype.ext_iff.mp h))),
          fun x ↦ ?_⟩
        have hx_mem := mem_fiberSet_iff.mp x.2
        have hxk : xv - x.1 ∈ K := by
          rw [← hker, LinearMap.mem_ker, map_sub, hxv, hx_mem.2, sub_self]
        refine ⟨⟨⟨xv - x.1, hxk⟩, by simpa [T₂, sub_sub_cancel] using hx_mem.1⟩,
          Subtype.ext (sub_sub_cancel xv x.1)⟩
      rw [← Nat.card_coe_set_eq T₂, Nat.card_congr (Equiv.ofBijective f hbij),
        Nat.card_coe_set_eq]
    have huniv : T₁ + T₂ = Set.univ :=
      add_eq_univ_of_ncard_add_ncard_gt (hT₁_card ▸ hT₂_card ▸ hsum_gt)
    have hwk : w - (xu - xv) ∈ K := by
      rw [← hker, LinearMap.mem_ker, map_sub, map_sub, hxu, hxv, hwψ, neg_one_smul,
        ← sub_eq_add_neg, sub_self]
    have hmem : (⟨w - (xu - xv), hwk⟩ : K) ∈ T₁ + T₂ := huniv ▸ Set.mem_univ _
    obtain ⟨k₁, hk₁, k₂, hk₂, hk_eq⟩ := hmem
    have hval : (k₁ : Fin n → ZMod 5) + (k₂ : Fin n → ZMod 5) = w - (xu - xv) :=
      congrArg Subtype.val hk_eq
    have hadd : w + (xv - (k₂ : Fin n → ZMod 5)) = xu + (k₁ : Fin n → ZMod 5) := by
      have hsum : (xu - xv) + ((k₁ : Fin n → ZMod 5) + (k₂ : Fin n → ZMod 5)) = w := by
        rw [hval, add_sub_cancel]
      rw [← hsum]; abel
    exact hA hwA hk₂ (hadd ▸ hk₁)

private lemma stdProj_le_ncard_verticalLine_inter_support
    {f : (Fin 3 → ZMod 5) → ℝ} (hf_le : ∀ v, f v ≤ 1) (P : Fin 2 → ZMod 5) :
    stdProj f P ≤ ((verticalLine P ∩ Function.support f).ncard : ℝ) := by
  rw [stdProj_apply, ncard_verticalLine_inter_support_eq]
  rw [← Finset.sum_filter_ne_zero (f := fun z : ZMod 5 ↦ f (vec3 (P 0) (P 1) z))]
  calc ∑ z ∈ Finset.univ.filter (fun z : ZMod 5 ↦ f (vec3 (P 0) (P 1) z) ≠ 0),
        f (vec3 (P 0) (P 1) z)
      ≤ ∑ _z ∈ Finset.univ.filter (fun z : ZMod 5 ↦ f (vec3 (P 0) (P 1) z) ≠ 0), (1 : ℝ) :=
        Finset.sum_le_sum fun z _ ↦ hf_le _
    _ = ((Finset.univ.filter (fun z : ZMod 5 ↦ f (vec3 (P 0) (P 1) z) ≠ 0)).card : ℝ) := by
        simp

private lemma ncard_verticalLine_inter_support_eq_three {n : ℕ}
    {A : Set (Fin n → ZMod 5)} {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)}
    {ψ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 3 → ZMod 5)}
    {K : Submodule (ZMod 5) (Fin n → ZMod 5)} (hker : LinearMap.ker ψ = K)
    (hproj : ∀ x : Fin n → ZMod 5, projXY (ψ x) = φ x)
    (hf_le : ∀ v, projWeight A ψ v ≤ 1)
    {P : Fin 2 → ZMod 5} (hP_gt : 2 < projWeight A φ P)
    {v₁ v₂ v₃ : Fin n → ZMod 5}
    (hcov : fiberSet A φ P ⊆ (v₁ +ᵥ (K : Set _)) ∪ (v₂ +ᵥ (K : Set _)) ∪ (v₃ +ᵥ (K : Set _)))
    (hstd : stdProj (projWeight A ψ) = projWeight A φ) :
    (verticalLine P ∩ Function.support (projWeight A ψ)).ncard = 3 := by
  have hsub : verticalLine P ∩ Function.support (projWeight A ψ) ⊆ {ψ v₁, ψ v₂, ψ v₃} := by
    intro w ⟨hwL, hwS⟩
    rw [Function.mem_support, projWeight_apply] at hwS
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero fun h0 ↦ hwS (by rw [h0]; simp)
    rw [mem_fiberSet_iff] at hx
    obtain ⟨hxA, hxψ⟩ := hx
    have hxφ : φ x = P := by
      rw [← hproj x, hxψ]
      rw [mem_verticalLine_iff] at hwL
      ext i; fin_cases i <;> simp [hwL.1, hwL.2]
    have hxk : x ∈ (v₁ +ᵥ (K : Set (Fin n → ZMod 5))) ∪
        (v₂ +ᵥ (K : Set (Fin n → ZMod 5))) ∪ (v₃ +ᵥ (K : Set (Fin n → ZMod 5))) :=
      hcov (mem_fiberSet_iff.mpr ⟨hxA, hxφ⟩)
    have hmap : ∀ v : Fin n → ZMod 5, x ∈ v +ᵥ (K : Set (Fin n → ZMod 5)) → w = ψ v := by
      intro v hv
      obtain ⟨k, hk, hkv⟩ := Set.mem_vadd_set.mp hv
      have hk0 : ψ k = 0 := LinearMap.mem_ker.mp (hker.symm ▸ hk)
      rw [← hxψ, ← hkv, vadd_eq_add, map_add, hk0, add_zero]
    rcases hxk with (h1 | h2) | h3
    · exact Or.inl (hmap v₁ h1)
    · exact Or.inr (Or.inl (hmap v₂ h2))
    · exact Or.inr (Or.inr (hmap v₃ h3))
  have hle3 : (verticalLine P ∩ Function.support (projWeight A ψ)).ncard ≤ 3 :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans
        (by simp))))
  have hsum_le : projWeight A φ P ≤
      ((verticalLine P ∩ Function.support (projWeight A ψ)).ncard : ℝ) := by
    rw [← hstd]
    exact stdProj_le_ncard_verticalLine_inter_support hf_le P
  have h2_lt : (2 : ℝ) < ((verticalLine P ∩ Function.support (projWeight A ψ)).ncard : ℝ) :=
    hP_gt.trans_le hsum_le
  have h2_nat : 2 < (verticalLine P ∩ Function.support (projWeight A ψ)).ncard := by
    exact_mod_cast h2_lt
  omega

private lemma ncard_verticalLine_pair_eq_three {n : ℕ}
    {A : Set (Fin n → ZMod 5)} {φ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)}
    {ψ : (Fin n → ZMod 5) →ₗ[ZMod 5] (Fin 3 → ZMod 5)}
    {K : Submodule (ZMod 5) (Fin n → ZMod 5)} (hker : LinearMap.ker ψ = K)
    (hproj : ∀ x : Fin n → ZMod 5, projXY (ψ x) = φ x)
    (hf_le : ∀ v, projWeight A ψ v ≤ 1)
    {Pstar Q : Fin 2 → ZMod 5} (hPstar0 : Pstar ≠ 0)
    (hsum_gt : 2.2 < projWeight A φ Q + projWeight A φ (Pstar + Q))
    {u₁ u₂ u₃ : Fin n → ZMod 5}
    (hcov : fiberSet A φ Q ∪ fiberSet A φ (Pstar + Q) ⊆
      (u₁ +ᵥ (K : Set _)) ∪ (u₂ +ᵥ (K : Set _)) ∪ (u₃ +ᵥ (K : Set _)))
    (hstd : stdProj (projWeight A ψ) = projWeight A φ) :
    (verticalLine Q ∩ Function.support (projWeight A ψ)).ncard +
      (verticalLine (Pstar + Q) ∩ Function.support (projWeight A ψ)).ncard = 3 := by
  let S₁ := verticalLine Q ∩ Function.support (projWeight A ψ)
  let S₂ := verticalLine (Pstar + Q) ∩ Function.support (projWeight A ψ)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    have hv1 : projXY v = Q := by
      have h := mem_verticalLine_iff.mp hv₁.1
      ext i; fin_cases i <;> simp [h.1, h.2]
    have hv2 : projXY v = Pstar + Q := by
      have h := mem_verticalLine_iff.mp hv₂.1
      ext i; fin_cases i <;> simp [h.1, h.2]
    exact hPstar0 (add_right_cancel (b := Q) (by rw [zero_add, ← hv2, hv1]))
  have hsub : S₁ ∪ S₂ ⊆ {ψ u₁, ψ u₂, ψ u₃} := by
    intro w hw
    have hwL : w ∈ verticalLine Q ∨ w ∈ verticalLine (Pstar + Q) := by
      rcases hw with h1 | h2
      · exact Or.inl h1.1
      · exact Or.inr h2.1
    have hwS : w ∈ Function.support (projWeight A ψ) := by
      rcases hw with h1 | h2
      · exact h1.2
      · exact h2.2
    rw [Function.mem_support, projWeight_apply] at hwS
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero fun h0 ↦ hwS (by rw [h0]; simp)
    rw [mem_fiberSet_iff] at hx
    obtain ⟨hxA, hxψ⟩ := hx
    have hxy : φ x = Q ∨ φ x = Pstar + Q := by
      rw [← hproj x, hxψ]
      rcases hwL with hL | hL <;> rw [mem_verticalLine_iff] at hL
      · exact Or.inl (by ext i; fin_cases i <;> simp [hL.1, hL.2])
      · exact Or.inr (by ext i; fin_cases i <;> simp [hL.1, hL.2])
    have hx_mem : x ∈ fiberSet A φ Q ∪ fiberSet A φ (Pstar + Q) := by
      rcases hxy with hQ | hPQ
      · exact Or.inl (mem_fiberSet_iff.mpr ⟨hxA, hQ⟩)
      · exact Or.inr (mem_fiberSet_iff.mpr ⟨hxA, hPQ⟩)
    have hxk := hcov hx_mem
    have hmap : ∀ u : Fin n → ZMod 5, x ∈ u +ᵥ (K : Set (Fin n → ZMod 5)) → w = ψ u := by
      intro u hu
      obtain ⟨k, hk, hku⟩ := Set.mem_vadd_set.mp hu
      have hk0 : ψ k = 0 := LinearMap.mem_ker.mp (hker.symm ▸ hk)
      rw [← hxψ, ← hku, vadd_eq_add, map_add, hk0, add_zero]
    rcases hxk with (h1 | h2) | h3
    · exact Or.inl (hmap u₁ h1)
    · exact Or.inr (Or.inl (hmap u₂ h2))
    · exact Or.inr (Or.inr (hmap u₃ h3))
  have hle3 : (S₁ ∪ S₂).ncard ≤ 3 :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans
        (by simp))))
  have hsum_part : ∀ P : Fin 2 → ZMod 5,
      projWeight A φ P ≤ ((verticalLine P ∩ Function.support (projWeight A ψ)).ncard : ℝ) := by
    intro P
    rw [← hstd]
    exact stdProj_le_ncard_verticalLine_inter_support hf_le P
  have hunion_eq : (S₁ ∪ S₂).ncard = S₁.ncard + S₂.ncard :=
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  have hgt22 : (2.2 : ℝ) < ((S₁ ∪ S₂).ncard : ℝ) := by
    rw [hunion_eq]; push_cast; linarith [hsum_part Q, hsum_part (Pstar + Q)]
  have h2_nat : 2 < (S₁ ∪ S₂).ncard := by
    by_contra hle; push Not at hle
    have hreal : ((S₁ ∪ S₂).ncard : ℝ) ≤ 2 := by exact_mod_cast hle
    linarith
  rw [← hunion_eq]
  omega

end Helpers

/-! ### 2. Propositions 2.7 and 2.10 (`prop_0133` and `prop_0135`) -/

section MainReduction

/-- If $n \ge 3$, $A \subseteq \mathbb{F}_5^n$ is sum-free with
$|A| \ge 28 \cdot 5^{n - 3}$, and some nonempty codimension-$2$ affine subspace
$T \subseteq \mathbb{F}_5^n$ satisfies $|A \cap T| > 3 \cdot 5^{n - 3}$, then $A$ is either
normal or a $\mathrm{VL}$-set. -/
theorem prop_0133 {n : ℕ} (hn : 3 ≤ n) {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree)
    (hcard : 28 * 5 ^ (n - 3) ≤ A.ncard)
    {T : AffineSubspace (ZMod 5) (Fin n → ZMod 5)}
    (hT_ne : (T : Set (Fin n → ZMod 5)).Nonempty)
    (hT_dim : Module.finrank (ZMod 5) T.direction = n - 2)
    (hAT : 3 * 5 ^ (n - 3) < (A ∩ (T : Set (Fin n → ZMod 5))).ncard) :
    IsNormalSumFree A ∨ IsVLSet A := by
  obtain ⟨φ, P, hφ, _, hT_pre, _⟩ := exists_surjective_fin2_ker_eq (by omega) T hT_ne hT_dim
  have hcard_real : 28 * (5 : ℝ) ^ ((n : ℤ) - 3) ≤ (A.ncard : ℝ) :=
    real_twenty_eight_le_of_nat hn hcard
  have hf_fish : IsFishy (projWeight A φ) := lem_1922 hA hcard_real hφ
  have hfib_eq : fiberSet A φ P = A ∩ (T : Set (Fin n → ZMod 5)) := by
    rw [fiberSet_def, hT_pre]
  have h3P : 3 < projWeight A φ P := by
    rw [projWeight_apply, hfib_eq, zpow_five_sub_three hn, lt_div_iff₀ (by positivity)]
    exact_mod_cast hAT
  rcases prop_fish hf_fish ⟨P, h3P⟩ with hcov | ⟨ψ, τ, hτ⟩
  · exact Or.inl (isNormalSumFree_of_covered_projWeight (by omega) hA hcard_real hφ hcov)
  · exact Or.inr (lem_VL_comp_equiv hA hφ ψ hτ)

/-- If $n \ge 3$, $A \subseteq \mathbb{F}_5^n$ is sum-free with
$|A| \ge 28 \cdot 5^{n - 3}$, and some nonempty codimension-$2$ affine subspace
$T \subseteq \mathbb{F}_5^n$ satisfies
$|A \cap T| + |A \cap (-T)| > 28 \cdot 5^{n - 4}$, then $A$ is either normal or a
$\mathrm{VL}$-set. -/
theorem prop_0135 {n : ℕ} (hn : 3 ≤ n) {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree)
    (hcard : 28 * 5 ^ (n - 3) ≤ A.ncard)
    {T : AffineSubspace (ZMod 5) (Fin n → ZMod 5)}
    (hT_ne : (T : Set (Fin n → ZMod 5)).Nonempty)
    (hT_dim : Module.finrank (ZMod 5) T.direction = n - 2)
    (hAT : (28 : ℝ) * (5 : ℝ) ^ ((n : ℤ) - 4) <
      ((A ∩ (T : Set (Fin n → ZMod 5))).ncard : ℝ) +
        ((A ∩ -(T : Set (Fin n → ZMod 5))).ncard : ℝ)) :
    IsNormalSumFree A ∨ IsVLSet A := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  obtain ⟨φ, P₀, hφ, hker_φ, hT_pre, hnegT_pre⟩ :=
    exists_surjective_fin2_ker_eq (by omega) T hT_ne hT_dim
  have hcard_real : 28 * (5 : ℝ) ^ ((n : ℤ) - 3) ≤ (A.ncard : ℝ) :=
    real_twenty_eight_le_of_nat hn hcard
  have hg_fish : IsFishy (projWeight A φ) := lem_1922 hA hcard_real hφ
  have hsum56 : 5.6 < projWeight A φ P₀ + projWeight A φ (-P₀) := by
    have hfib1 : fiberSet A φ P₀ = A ∩ (T : Set (Fin n → ZMod 5)) := by rw [fiberSet_def, hT_pre]
    have hfib2 : fiberSet A φ (-P₀) = A ∩ -(T : Set (Fin n → ZMod 5)) := by
      rw [fiberSet_def, hnegT_pre]
    rw [projWeight_apply, projWeight_apply, hfib1, hfib2, ← add_div,
      lt_div_iff₀ (five_zpow_pos _)]
    have hmul : (5.6 : ℝ) * (5 : ℝ) ^ ((n : ℤ) - 3) = (28 : ℝ) * (5 : ℝ) ^ ((n : ℤ) - 4) := by
      have h5 : (5 : ℝ) ≠ 0 := by norm_num
      have hexp : ((n : ℤ) - 3) = ((n : ℤ) - 4) + 1 := by omega
      rw [hexp, zpow_add₀ h5, zpow_one]
      ring
    linarith
  by_cases hgt3 : ∃ Q : Fin 2 → ZMod 5, 3 < projWeight A φ Q
  · obtain ⟨Q, hQ⟩ := hgt3
    obtain ⟨q, hq⟩ := hφ Q
    let T' : AffineSubspace (ZMod 5) (Fin n → ZMod 5) := AffineSubspace.mk' q (LinearMap.ker φ)
    have hT'_ne : (T' : Set (Fin n → ZMod 5)).Nonempty := ⟨q, AffineSubspace.self_mem_mk' q _⟩
    have hT'_dim : Module.finrank (ZMod 5) T'.direction = n - 2 := by
      rw [AffineSubspace.direction_mk']
      have hrk := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.mpr hφ, finrank_top, Module.finrank_fin_fun,
        Module.finrank_fin_fun] at hrk
      omega
    have hT'_eq : (T' : Set (Fin n → ZMod 5)) = φ ⁻¹' {Q} := by
      ext x
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, hq,
        sub_eq_zero, Set.mem_preimage, Set.mem_singleton_iff]
    have hAT' : 3 * 5 ^ (n - 3) < (A ∩ (T' : Set (Fin n → ZMod 5))).ncard := by
      rw [projWeight_apply, zpow_five_sub_three hn, lt_div_iff₀ (by positivity),
        fiberSet_def, ← hT'_eq] at hQ
      exact_mod_cast hQ
    exact prop_0133 hn hA hcard hT'_ne hT'_dim hAT'
  · push Not at hgt3
    have hPstar_ex : ∃ Pstar : Fin 2 → ZMod 5,
        2.8 < projWeight A φ Pstar ∧ 2.5 < projWeight A φ (-Pstar) := by
      by_cases hcmp : projWeight A φ (-P₀) ≤ projWeight A φ P₀
      · refine ⟨P₀, by linarith, by linarith [hgt3 P₀]⟩
      · refine ⟨-P₀, by linarith, by rw [neg_neg]; linarith [hgt3 (-P₀)]⟩
    obtain ⟨Pstar, hPstar_gt, hnegPstar_gt⟩ := hPstar_ex
    have hPstar_ne0 : Pstar ≠ 0 := fun h0 ↦ by
      subst h0
      have hceil := hg_fish.add_ceil_le (by linarith) (by linarith)
        (by rw [add_zero]; linarith : 0 < projWeight A φ (0 + 0))
      rw [add_zero] at hceil
      linarith [Int.le_ceil (projWeight A φ 0)]
    rcases lem_314_or_covered hg_fish hgt3 hPstar_gt hnegPstar_gt with
      hcov | ⟨Q₀, hQ₀_supp, hPQ₀_supp, hsum₀_gt⟩
    · exact Or.inl (isNormalSumFree_of_covered_projWeight (by omega) hA hcard_real hφ hcov)
    · have hQ₀_pos : 0 < projWeight A φ Q₀ :=
        lt_of_le_of_ne (projWeight_nonneg _ _ _) (Ne.symm (Function.mem_support.mp hQ₀_supp))
      have hPQ₀_pos : 0 < projWeight A φ (Pstar + Q₀) :=
        lt_of_le_of_ne (projWeight_nonneg _ _ _) (Ne.symm (Function.mem_support.mp hPQ₀_supp))
      obtain ⟨K, hK_le, hK_dim, ⟨v₁, v₂, v₃, hcov_Pstar⟩, _⟩ :=
        clm_1312 hn hA hφ hPstar_gt hQ₀_pos hPQ₀_pos hsum₀_gt
      obtain ⟨ψ, hψ_surj, hker_ψ, hproj⟩ := exists_lift_fin3_of_ker hn hφ hK_le hK_dim
      obtain ⟨hf_le1, hstd⟩ := projWeight_fin3_le_one_and_stdProj hn A hψ_surj hker_ψ hK_dim hproj
      have hf_acc : IsAcceptable (projWeight A ψ) := by
        refine (isAcceptable_iff _).mpr ⟨Pstar, (isAcceptableWith_iff _ _).mpr
          ⟨projWeight_nonneg A ψ, hf_le1, hstd ▸ hg_fish, ?_, ?_, ?_, ?_, ?_⟩⟩
        · exact fun u v ε hε huv ↦ projWeight_fin3_add_le_one hn hA hψ_surj hker_ψ hK_dim hε huv
        · rwa [hstd]
        · rwa [hstd]
        · exact ncard_verticalLine_inter_support_eq_three hker_ψ hproj hf_le1
            (by linarith) hcov_Pstar hstd
        · intro Q hQ hPQ hsum
          rw [hstd] at hQ hPQ hsum
          obtain ⟨K_Q, _, hK_Q_dim, ⟨u₁, u₂, u₃, hcov_Q⟩, ⟨w₁, w₂, w₃, hcov_pair⟩⟩ :=
            clm_1312 hn hA hφ hPstar_gt hQ hPQ hsum
          have hK_eq : K_Q = K :=
            unique_covering_subspace hn hPstar_gt hK_dim hK_Q_dim hcov_Pstar hcov_Q
          rw [hK_eq] at hcov_pair
          exact ncard_verticalLine_pair_eq_three hker_ψ hproj hf_le1 hPstar_ne0 hsum hcov_pair hstd
      rcases prop_klein_or_covered hf_acc with hcov | ⟨L, hL, hL_gt⟩
      · rw [hstd] at hcov
        exact Or.inl (isNormalSumFree_of_covered_projWeight (by omega) hA hcard_real hφ hcov)
      · let U : AffineSubspace (ZMod 5) (Fin n → ZMod 5) := L.comap ψ.toAffineMap
        have hU_coe : (U : Set (Fin n → ZMod 5)) = ψ ⁻¹' (L : Set (Fin 3 → ZMod 5)) := rfl
        obtain ⟨p₀, hp₀⟩ := hL.1
        obtain ⟨u₀, hu₀⟩ := hψ_surj p₀
        have hU_ne : (U : Set (Fin n → ZMod 5)).Nonempty :=
          ⟨u₀, by rw [hU_coe, Set.mem_preimage, hu₀]; exact hp₀⟩
        have hU_dir : U.direction = L.direction.comap ψ := by
          ext v
          rw [← AffineSubspace.vadd_mem_iff_mem_direction v (by
              change ψ u₀ ∈ L; rw [hu₀]; exact hp₀ : u₀ ∈ U),
            Submodule.mem_comap, ← AffineSubspace.vadd_mem_iff_mem_direction (ψ v) hp₀]
          change ψ (v + u₀) ∈ L ↔ ψ v + p₀ ∈ L
          rw [map_add, hu₀]
        have hU_dim : Module.finrank (ZMod 5) U.direction = n - 2 := by
          let res : U.direction →ₗ[ZMod 5] L.direction := ψ.restrict fun v hv ↦ by
            rw [hU_dir, Submodule.mem_comap] at hv; exact hv
          have hres_surj : Function.Surjective res := by
            rintro ⟨y, hy⟩
            obtain ⟨x, hx⟩ := hψ_surj y
            have hxU : x ∈ U.direction := by rw [hU_dir, Submodule.mem_comap, hx]; exact hy
            exact ⟨⟨x, hxU⟩, Subtype.ext hx⟩
          have hres_ker : LinearMap.ker res ≃ₗ[ZMod 5] K :=
            { toFun := fun ⟨⟨v, _⟩, hv⟩ ↦
                ⟨v, hker_ψ ▸ LinearMap.mem_ker.mpr (congrArg Subtype.val hv)⟩
              invFun := fun ⟨v, hv⟩ ↦
                ⟨⟨v, hU_dir ▸ by
                    rw [Submodule.mem_comap, hker_ψ.symm ▸ hv |> LinearMap.mem_ker.mp]
                    exact L.direction.zero_mem⟩,
                  Subtype.ext (LinearMap.mem_ker.mp (hker_ψ.symm ▸ hv))⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          have hrk := LinearMap.finrank_range_add_finrank_ker res
          rw [LinearMap.range_eq_top.mpr hres_surj, finrank_top, hres_ker.finrank_eq, hK_dim,
            hL.2] at hrk
          omega
        have hAU_eq : (A ∩ (U : Set (Fin n → ZMod 5))).ncard =
            ∑ v ∈ (L : Set (Fin 3 → ZMod 5)).toFinite.toFinset, (fiberSet A ψ v).ncard := by
          classical
          let Af : Finset (Fin n → ZMod 5) := (A ∩ (U : Set (Fin n → ZMod 5))).toFinite.toFinset
          have hAf : (Af : Set (Fin n → ZMod 5)) = A ∩ (U : Set (Fin n → ZMod 5)) :=
            Set.Finite.coe_toFinset _
          let Lf : Finset (Fin 3 → ZMod 5) := (L : Set (Fin 3 → ZMod 5)).toFinite.toFinset
          have hLf : (Lf : Set (Fin 3 → ZMod 5)) = (L : Set (Fin 3 → ZMod 5)) :=
            Set.Finite.coe_toFinset _
          have hcard_eq : Af.card = ∑ v ∈ Lf, (Af.filter fun x ↦ ψ x = v).card := by
            refine Finset.card_eq_sum_card_fiberwise fun x hx ↦ ?_
            have hxU : x ∈ ψ ⁻¹' (L : Set (Fin 3 → ZMod 5)) :=
              hU_coe ▸ (hAf ▸ Finset.mem_coe.mpr hx).2
            exact Finset.mem_coe.mp (hLf.symm ▸ hxU)
          have hterm : ∀ v ∈ Lf, (Af.filter fun x ↦ ψ x = v).card = (fiberSet A ψ v).ncard := by
            intro v hv
            rw [← Set.ncard_coe_finset]
            congr 1
            ext x
            rw [Finset.mem_coe, Finset.mem_filter, mem_fiberSet_iff]
            constructor
            · rintro ⟨hxAf, hψx⟩
              exact ⟨(hAf ▸ Finset.mem_coe.mpr hxAf).1, hψx⟩
            · rintro ⟨hxA, hψx⟩
              refine ⟨Finset.mem_coe.mp ?_, hψx⟩
              rw [hAf, Set.mem_inter_iff, hU_coe, Set.mem_preimage, hψx, ← hLf]
              exact ⟨hxA, Finset.mem_coe.mpr hv⟩
          rw [← Set.ncard_coe_finset, hAf] at hcard_eq
          exact hcard_eq.trans (Finset.sum_congr rfl hterm)
        have hAU : 3 * 5 ^ (n - 3) < (A ∩ (U : Set (Fin n → ZMod 5))).ncard := by
          have hsum_div : ((A ∩ (U : Set (Fin n → ZMod 5))).ncard : ℝ) /
              (5 : ℝ) ^ ((n : ℤ) - 3) =
              ∑ v ∈ (L : Set (Fin 3 → ZMod 5)).toFinite.toFinset, projWeight A ψ v := by
            rw [hAU_eq, Nat.cast_sum, Finset.sum_div]
            exact Finset.sum_congr rfl fun v _ ↦ (projWeight_apply A ψ v).symm
          rw [← hsum_div, zpow_five_sub_three hn, lt_div_iff₀ (by positivity)] at hL_gt
          exact_mod_cast hL_gt
        exact prop_0133 hn hA hcard hU_ne hU_dim hAU

end MainReduction

/-! ### 3. Main Theorem and Source-Discrepancy Refutations -/

section MainAndDiscrepancies

/-- Inductive structure theorem for every dimension $n \ge 2$: every sum-free subset
$A \subseteq \mathbb{F}_5^n$ with $|A| \ge 28 \cdot 5^{n - 3}$ is either normal or a
$\mathrm{VL}$-set. -/
theorem main_structure_of_ge_two {n : ℕ} (hn : 2 ≤ n) {A : Set (Fin n → ZMod 5)}
    (hA : A.IsSumFree) (hcard : 28 * (5 : ℝ) ^ ((n : ℤ) - 3) ≤ (A.ncard : ℝ)) :
    IsNormalSumFree A ∨ IsVLSet A := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hmul : (28 : ℝ) * (5 : ℝ) ^ (((2 : ℕ) : ℤ) - 3) = (28 : ℝ) / 5 := by norm_num
    rw [hmul] at hcard
    have h6 : 6 ≤ A.ncard := by
      by_contra hlt; push Not at hlt
      have hle : (A.ncard : ℝ) ≤ 5 := by exact_mod_cast Nat.lt_succ_iff.mp hlt
      linarith
    exact Or.inl (isNormalSumFree_of_isSumFree_card_ge_six hA h6)
  | succ m hm ih =>
    have h3 : 3 ≤ m + 1 := by omega
    have hcard_nat : 28 * 5 ^ ((m + 1) - 3) ≤ A.ncard := by
      rw [zpow_five_sub_three h3] at hcard
      exact_mod_cast hcard
    have hih : ∀ B : Set (Fin ((m + 1) - 1) → ZMod 5), B.IsSumFree →
        (28 : ℝ) * (5 : ℝ) ^ ((((m + 1) - 1 : ℕ) : ℤ) - 3) < (B.ncard : ℝ) →
        IsNormalSumFree B := by
      intro B hB_sf hB_gt
      change (28 : ℝ) * (5 : ℝ) ^ ((m : ℤ) - 3) < (B.ncard : ℝ) at hB_gt
      rcases ih hB_sf hB_gt.le with hnorm | hvl
      · exact hnorm
      · exfalso
        have hvl_card := hvl.ncard
        have hm3 : 3 ≤ m := hvl.1
        rw [zpow_five_sub_three hm3, hvl_card] at hB_gt
        push_cast at hB_gt
        exact lt_irrefl _ hB_gt
    obtain ⟨T, hT_ne, hT_dim, -, hAT⟩ :=
      exists_codim_two_affineSubspace_of_inductive_step h3 hA hcard_nat hih
    exact prop_0135 h3 hA hcard_nat hT_ne hT_dim hAT

/-- Exact value of the first sum-free number in $\mathbb{F}_5^n$ for all $n \ge 3$:
$\mathfrak{s}_1(\mathbb{F}_5^n) = 28 \cdot 5^{n - 3}$. -/
theorem sfNumber_one {n : ℕ} (hn : 3 ≤ n) :
    sfNumber (Fin n → ZMod 5) 1 = 28 * 5 ^ (n - 3) := by
  refine le_antisymm ?_ (le_sfNumber_one hn)
  refine sfNumber_le fun A hA ↦ ?_
  obtain ⟨hA_sf, hA_not⟩ := (mem_SFSet_one_iff (by omega)).mp hA
  by_contra hlt; push Not at hlt
  have hcard : 28 * (5 : ℝ) ^ ((n : ℤ) - 3) ≤ (A.ncard : ℝ) :=
    real_twenty_eight_le_of_nat hn hlt.le
  rcases main_structure_of_ge_two (by omega) hA_sf hcard with hnorm | hvl
  · exact hA_not hnorm
  · have hvl_card := hvl.ncard
    omega

/-- For every $n \ge 3$, the first sum-free number satisfies
$\mathfrak{s}_1(\mathbb{F}_5^n) = 28 \cdot 5^{n - 3}$, and every sum-free set
$A \subseteq \mathbb{F}_5^n$ of cardinality at least $28 \cdot 5^{n - 3}$ is either normal or a
$\mathrm{VL}$-set. -/
theorem thm_main {n : ℕ} (hn : 3 ≤ n) :
    sfNumber (Fin n → ZMod 5) 1 = 28 * 5 ^ (n - 3) ∧
      ∀ A : Set (Fin n → ZMod 5),
        A.IsSumFree → 28 * 5 ^ (n - 3) ≤ A.ncard → IsNormalSumFree A ∨ IsVLSet A :=
  ⟨sfNumber_one hn, fun _ hA hcard ↦
    main_structure_of_ge_two (by omega) hA (real_twenty_eight_le_of_nat hn hcard)⟩

/-- Exact value of Lev's aperiodic maximal sum-free invariant in dimension `3`:
`aperiodicMaxSumFreeCard (Fin 3 → ZMod 5) = 28`. -/
theorem aperiodicMaxSumFreeCard_fin_three :
    aperiodicMaxSumFreeCard (Fin 3 → ZMod 5) = 28 := by
  refine le_antisymm ?_ twenty_eight_le_aperiodicMaxSumFreeCard_fin_three
  refine aperiodicMaxSumFreeCard_le fun A hmax haper ↦ ?_
  by_contra hlt
  have hcard : 28 * (5 : ℝ) ^ (((3 : ℕ) : ℤ) - 3) ≤ (A.ncard : ℝ) := by
    have h28 : 28 ≤ A.ncard := by omega
    norm_num
    exact_mod_cast h28
  rcases main_structure_of_ge_two (by decide : 2 ≤ 3) hmax.isSumFree hcard with hnorm | hvl
  · exact IsNormalSumFree.not_isAddAperiodic_of_isMaximalSumFree
      (by decide : 2 ≤ 3) hnorm hmax haper
  · have hvl_card := hvl.ncard
    omega

/-- No subset of $\mathbb{F}_5^{n - 3}$ can have cardinality at least $28 \cdot 5^{n - 3}$,
since $|\mathbb{F}_5^{n - 3}| = 5^{n - 3} < 28 \cdot 5^{n - 3}$. -/
theorem no_subset_fin_sub_three_ncard_ge {n : ℕ} :
    ¬ ∃ A : Set (Fin (n - 3) → ZMod 5), 28 * 5 ^ (n - 3) ≤ A.ncard := by
  rintro ⟨A, hA⟩
  have hle : A.ncard ≤ 5 ^ (n - 3) := by
    calc A.ncard ≤ (Set.univ : Set (Fin (n - 3) → ZMod 5)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ A)
      _ = 5 ^ (n - 3) := by rw [Set.ncard_univ, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have hpos : 0 < 5 ^ (n - 3) := by positivity
  omega

/-- Strict upper bound `sfNumber (Fin (n - 3) → ZMod 5) 1 < 28 * 5 ^ (n - 3)`. -/
theorem sfNumber_fin_sub_three_one_lt {n : ℕ} :
    sfNumber (Fin (n - 3) → ZMod 5) 1 < 28 * 5 ^ (n - 3) := by
  have hle : sfNumber (Fin (n - 3) → ZMod 5) 1 ≤ 5 ^ (n - 3) := sfNumber_le fun A _ ↦ by
    calc A.ncard ≤ (Set.univ : Set (Fin (n - 3) → ZMod 5)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ A)
      _ = 5 ^ (n - 3) := by rw [Set.ncard_univ, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have hpos : 0 < 5 ^ (n - 3) := by positivity
  omega

/-- Inequality `sfNumber (Fin (n - 3) → ZMod 5) 1 ≠ 28 * 5 ^ (n - 3)`. -/
theorem sfNumber_fin_sub_three_one_ne {n : ℕ} :
    sfNumber (Fin (n - 3) → ZMod 5) 1 ≠ 28 * 5 ^ (n - 3) :=
  sfNumber_fin_sub_three_one_lt.ne

/-- Nonvanishing of Lev's invariant in $\mathbb{F}_5$: `aperiodicMaxSumFreeCard (ZMod 5) ≠ 0`
(in fact equal to $2$). -/
theorem aperiodicMaxSumFreeCard_zmod_five_ne_zero :
    aperiodicMaxSumFreeCard (ZMod 5) ≠ 0 := by
  rw [aperiodicMaxSumFreeCard_zmod_five]
  decide

/-- Coordinate form of nonvanishing of Lev's invariant in dimension `1`:
`aperiodicMaxSumFreeCard (Fin 1 → ZMod 5) ≠ 0`. -/
theorem aperiodicMaxSumFreeCard_fin_one_ne_zero :
    aperiodicMaxSumFreeCard (Fin 1 → ZMod 5) ≠ 0 := by
  rw [aperiodicMaxSumFreeCard_fin_one]
  decide

/-- The point $(0, 1, -2)$ does not lie on the affine line $(0, 1, 2) + \langle (1, -1, 1) \rangle$,
whereas $(-1, 2, 2)$, $(0, 1, -2)$, $(1, 0, -1)$, and $(2, -1, 0)$ all lie on
$(0, 1, -2) + \langle (1, -1, 1) \rangle$. -/
theorem vec3_zero_one_neg_two_notMem_printed_line_2710 :
    (¬ ∃ t : ZMod 5, vec3 0 1 (-2) = vec3 0 1 2 + t • vec3 1 (-1) 1) ∧
    (vec3 0 1 (-2) + (-1 : ZMod 5) • vec3 1 (-1) 1 = vec3 (-1) 2 2 ∧
     vec3 0 1 (-2) + (0 : ZMod 5) • vec3 1 (-1) 1 = vec3 0 1 (-2) ∧
     vec3 0 1 (-2) + (1 : ZMod 5) • vec3 1 (-1) 1 = vec3 1 0 (-1) ∧
     vec3 0 1 (-2) + (2 : ZMod 5) • vec3 1 (-1) 1 = vec3 2 (-1) 0) := by
  decide

end MainAndDiscrepancies

end Papers.arxiv_2604_02894
