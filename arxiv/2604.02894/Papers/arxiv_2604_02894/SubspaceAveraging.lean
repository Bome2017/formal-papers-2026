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
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2604_02894.Basic

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_02894.PlanarSumFree

/-!
# Subspace Averaging Reduction and Low-Dimensional Aperiodic Sum-Free Invariants

This module formalizes the subspace and hyperplane averaging steps of the inductive reduction in
Section 2, together with the low-dimensional evaluations and three-dimensional lower bound for
Lev's aperiodic maximal sum-free invariant $t(G)$, from Christian Reiher and Sofia Zotova,
*"Large sum-free sets in finite vector spaces II"* (`arXiv:2604.02894`), under standard Lean
axioms:

1. **Two-dimensional subspace averaging (`exists_two_dim_subspace_ncard_inter_ge_six`)**: Every
   subset $A \subseteq \mathbb{F}_5^n$ ($n \ge 3$) avoiding $0$ with $|A| \ge 28 \cdot 5^{n - 3}$
   meets some $2$-dimensional linear subspace $E \le \mathbb{F}_5^n$ in at least $6$ points.
2. **Symmetric line inside a dense plane (`exists_one_dim_subspace_ncard_inter_eq_two`)**: Whenever
   a sum-free subset $A \subseteq \mathbb{F}_5^n$ meets a $2$-dimensional subspace $E$ in at least
   $6$ points, planar normality produces a $1$-dimensional subspace $L \le E$ with
   $A \cap L = \{v, -v\}$ of size $2$.
3. **Hyperplane-through-line averaging (`exists_hyperplane_superset_ncard_inter_gt`)**: Given a
   $1$-dimensional subspace $L \le \mathbb{F}_5^n$ ($n \ge 3$) with $|A \cap L| = 2$ and
   $|A| \ge 28 \cdot 5^{n - 3}$, averaging over hyperplanes $H \ge L$ produces an
   $(n - 1)$-dimensional subspace $H \ge L$ with $|A \cap H| > 28 \cdot 5^{n - 4}$.
4. **Codimension-two affine subspace step (`exists_codim_two_affineSubspace_of_inductive_step`)**:
   Combining the averaging steps with the $(n - 1)$-dimensional normality hypothesis yields a
   codimension-$2$ affine subspace $T \subseteq \mathbb{F}_5^n$ avoiding $0$ such that
   $|A \cap T| + |A \cap (-T)| > 28 \cdot 5^{n - 4}$.
5. **Lev's invariant $t(G)$ in low dimensions**: Exact evaluations $t(\mathbb{F}_5) = 2$
   (`aperiodicMaxSumFreeCard_zmod_five`, `aperiodicMaxSumFreeCard_fin_one`),
   $\mathfrak{s}_1(\mathbb{F}_5) = 0$ (`sfNumber_fin_one_one`), $t(\mathbb{F}_5^2) = 5$
   (`aperiodicMaxSumFreeCard_fin_two`), and $28 \le t(\mathbb{F}_5^3)$
   (`twenty_eight_le_aperiodicMaxSumFreeCard_fin_three`).

## Source correspondence

- `VL-configurations.tex`:
  - Proof of `\label{thm:main}` assuming `\label{prop:0135}` (Section 2, lines 750–802):
    `exists_two_dim_subspace_ncard_inter_ge_six`,
    `exists_one_dim_subspace_ncard_inter_eq_two`,
    `exists_hyperplane_superset_ncard_inter_gt`,
    `exists_codim_two_affineSubspace_of_inductive_step`.
  - Section `\label{sec:conclude}` (lines 3319–3328):
    `isMaximalSumFree_pair_one_four_zmod_five`,
    `isAddAperiodic_pair_one_four_zmod_five`,
    `aperiodicMaxSumFreeCard_zmod_five`,
    `aperiodicMaxSumFreeCard_fin_one`,
    `sfNumber_fin_one_one`,
    `aperiodicMaxSumFreeCard_fin_two`,
    `twenty_eight_le_aperiodicMaxSumFreeCard_fin_three`.

## Formalization notes

- In Section 6 (`\label{sec:conclude}`, line 3325), the remark *"Clearly, we have $t(\mathbb{F}_5)
  = 0$"* conflates $t(\mathbb{F}_5)$ with $\mathfrak{s}_1(\mathbb{F}_5) = 0$
  (`sfNumber_fin_one_one`): under the definition of $t(G)$ in lines 3320–3323
  (`aperiodicMaxSumFreeCard`), the subset $\{1, 4\} \subseteq \mathbb{F}_5$ is both inclusion-wise
  maximal sum-free and additively aperiodic (`\mathrm{Sym}(\{1, 4\}) = \{0\}`), so
  $t(\mathbb{F}_5) = 2$ (`aperiodicMaxSumFreeCard_zmod_five`, `aperiodicMaxSumFreeCard_fin_one`).
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2604_02894

/-! ### 1. Finite Incidence, Cardinality, and Real-Threshold Helpers -/

private lemma prime_five : Nat.Prime 5 := by decide

private lemma zmod5_card : Fintype.card (ZMod 5) = 5 := ZMod.card 5

private lemma one_ne_neg_one_zmod_five : (1 : ZMod 5) ≠ -1 := by decide

private lemma zero_ne_one_zmod_five : (0 : ZMod 5) ≠ 1 := by decide

private lemma one_ne_four_zmod_five : (1 : ZMod 5) ≠ 4 := by decide

private lemma finset_pair_one_four_isMaximalSumFree :
    Set.IsMaximalSumFree (({1, 4} : Finset (ZMod 5)) : Set (ZMod 5)) := by
  decide

private lemma finset_pair_one_four_isAddAperiodic :
    Set.IsAddAperiodic (({1, 4} : Finset (ZMod 5)) : Set (ZMod 5)) := by
  decide

private lemma zmod5_sumFree_exists_unit_mul :
    ∀ S : Finset (ZMod 5), Set.IsSumFree (S : Set (ZMod 5)) →
      ∃ a : ZMod 5, a ≠ 0 ∧ ∀ x ∈ S, a * x = 1 ∨ a * x = -1 := by
  decide

private lemma sum_card_filter_mem_eq {α β : Type*}
    (S : Finset α) (ℱ : Finset β) (r : α → β → Prop) [∀ a b, Decidable (r a b)] :
    ∑ b ∈ ℱ, (S.filter (fun a ↦ r a b)).card =
      ∑ a ∈ S, (ℱ.filter (fun b ↦ r a b)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

private lemma card_filter_mem_submodule {n : ℕ}
    (U : Submodule (ZMod 5) (Fin n → ZMod 5)) [DecidablePred (· ∈ U)] :
    (Finset.univ.filter (fun v : Fin n → ZMod 5 ↦ v ∈ U)).card =
      5 ^ Module.finrank (ZMod 5) U := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 5) (V := U), zmod5_card]

private lemma card_filter_mem_and_notMem_submodule {n : ℕ}
    {U U' : Submodule (ZMod 5) (Fin n → ZMod 5)} (h : U ≤ U')
    [DecidablePred fun v : Fin n → ZMod 5 ↦ v ∈ U' ∧ v ∉ U] :
    (Finset.univ.filter (fun v : Fin n → ZMod 5 ↦ v ∈ U' ∧ v ∉ U)).card =
      5 ^ Module.finrank (ZMod 5) U' - 5 ^ Module.finrank (ZMod 5) U := by
  classical
  rw [Finset.filter_congr_decidable]
  have hpart :=
    Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun v : Fin n → ZMod 5 ↦ v ∈ U')) (p := (· ∈ U))
  have heq₁ :
      (Finset.univ.filter (fun v : Fin n → ZMod 5 ↦ v ∈ U')).filter (· ∈ U) =
        Finset.univ.filter (fun v : Fin n → ZMod 5 ↦ v ∈ U) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hv ↦ h hv
  have heq₂ :
      (Finset.univ.filter (fun v : Fin n → ZMod 5 ↦ v ∈ U')).filter (· ∉ U) =
        Finset.univ.filter (fun v : Fin n → ZMod 5 ↦ v ∈ U' ∧ v ∉ U) := by
    ext v
    simp [Finset.mem_filter]
  rw [heq₁, heq₂, card_filter_mem_submodule U, card_filter_mem_submodule U'] at hpart
  omega

private lemma twenty_eight_mul_five_zpow_sub_four_lt_iff {n k : ℕ} (hn : 3 ≤ n) :
    (28 : ℝ) * (5 : ℝ) ^ ((n : ℤ) - 4) < (k : ℝ) ↔ 28 * 5 ^ (n - 3) < 5 * k := by
  have hexp : ((n : ℤ) - 4) + 1 = ((n - 3 : ℕ) : ℤ) := by omega
  have hmul :
      (28 : ℝ) * (5 : ℝ) ^ ((n : ℤ) - 4) * 5 = ((28 * 5 ^ (n - 3) : ℕ) : ℝ) := by
    calc (28 : ℝ) * (5 : ℝ) ^ ((n : ℤ) - 4) * 5
        = (28 : ℝ) * ((5 : ℝ) ^ ((n : ℤ) - 4) * (5 : ℝ) ^ (1 : ℤ)) := by ring
      _ = (28 : ℝ) * (5 : ℝ) ^ (((n : ℤ) - 4) + 1) := by
          rw [← zpow_add₀ (by norm_num : (5 : ℝ) ≠ 0)]
      _ = (28 : ℝ) * ((5 ^ (n - 3) : ℕ) : ℝ) := by rw [hexp, zpow_natCast]; norm_cast
      _ = ((28 * 5 ^ (n - 3) : ℕ) : ℝ) := by push_cast; ring
  constructor
  · intro hlt
    have hlt5 : (28 : ℝ) * (5 : ℝ) ^ ((n : ℤ) - 4) * 5 < (k : ℝ) * 5 :=
      mul_lt_mul_of_pos_right hlt (by norm_num)
    rw [hmul, show (k : ℝ) * 5 = ((5 * k : ℕ) : ℝ) by push_cast; ring] at hlt5
    exact_mod_cast hlt5
  · intro hlt
    have hlt_real : ((28 * 5 ^ (n - 3) : ℕ) : ℝ) < ((5 * k : ℕ) : ℝ) := by exact_mod_cast hlt
    rw [← hmul, show ((5 * k : ℕ) : ℝ) = (k : ℝ) * 5 by push_cast; ring] at hlt_real
    exact lt_of_mul_lt_mul_right hlt_real (by norm_num : (0 : ℝ) ≤ 5)

/-! ### 2. Subspace and Hyperplane Averaging Steps -/

/-- For `3 ≤ n`, every subset `A ⊆ Fin n → ZMod 5` avoiding `0` of cardinality at least
`28 * 5 ^ (n - 3)` intersects some `2`-dimensional linear subspace `E` in at least `6` points. -/
theorem exists_two_dim_subspace_ncard_inter_ge_six {n : ℕ} (hn : 3 ≤ n)
    {A : Set (Fin n → ZMod 5)} (h0 : (0 : Fin n → ZMod 5) ∉ A)
    (hcard : 28 * 5 ^ (n - 3) ≤ A.ncard) :
    ∃ E : Submodule (ZMod 5) (Fin n → ZMod 5),
      Module.finrank (ZMod 5) E = 2 ∧ 6 ≤ (A ∩ (E : Set (Fin n → ZMod 5))).ncard := by
  classical
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  let V := Fin n → ZMod 5
  let ℰ : Finset (Submodule (ZMod 5) V) :=
    Finset.univ.filter (fun E : Submodule (ZMod 5) V ↦ Module.finrank (ZMod 5) E = 2)
  have hdimV : Module.finrank (ZMod 5) V = n := Module.finrank_fin_fun (ZMod 5)
  have hdimTop : Module.finrank (ZMod 5) (⊤ : Submodule (ZMod 5) V) = n := by
    rw [finrank_top, hdimV]
  have hℰ_card : ℰ.card = qBinom 5 n 2 := by
    have h := Submodule.card_finrank_eq (F := ZMod 5) (V := V) 2
    rwa [zmod5_card, hdimV] at h
  have hℰ_pos : 0 < ℰ.card := by
    rw [hℰ_card]
    exact Nat.qBinom_pos 5 (by omega : 2 ≤ n)
  let M₁ : ℕ := qBinom 5 (n - 1) 1
  have hdeg : ∀ v : V, v ≠ 0 → (ℰ.filter (fun E ↦ v ∈ E)).card = M₁ := by
    intro v hv
    let u : Submodule (ZMod 5) V := ZMod 5 ∙ v
    have hu_dim : Module.finrank (ZMod 5) u = 1 := finrank_span_singleton hv
    have hfilt :
        ℰ.filter (fun E ↦ v ∈ E) =
          Finset.univ.filter
            (fun E : Submodule (ZMod 5) V ↦
              u ≤ E ∧ E ≤ ⊤ ∧ Module.finrank (ZMod 5) E = Module.finrank (ZMod 5) u + 1) := by
      ext E
      simp only [ℰ, u, Finset.mem_filter, Finset.mem_univ, true_and, hu_dim,
        Submodule.span_singleton_le_iff_mem, le_top]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
    rw [hfilt, Submodule.card_le_and_le_and_finrank_eq (le_top : u ≤ ⊤) 1, zmod5_card,
      hdimTop, hu_dim]
  let S : Finset V := Finset.univ.filter (fun v : V ↦ v ≠ 0)
  have hS_eq : S = Finset.univ.filter (fun v : V ↦ v ∈ (⊤ : Submodule (ZMod 5) V) ∧
      v ∉ (⊥ : Submodule (ZMod 5) V)) := by ext v; simp [S]
  have hS_card : S.card = 5 ^ n - 1 := by
    rw [hS_eq, card_filter_mem_and_notMem_submodule (bot_le : (⊥ : Submodule (ZMod 5) V) ≤ ⊤),
      hdimTop, finrank_bot, pow_zero]
  have hE_nz : ∀ E ∈ ℰ, (S.filter (fun v ↦ v ∈ E)).card = 24 := by
    intro E hE
    have hE_dim : Module.finrank (ZMod 5) E = 2 := (Finset.mem_filter.mp hE).2
    have hfilt : S.filter (fun v ↦ v ∈ E) =
        Finset.univ.filter (fun v : V ↦ v ∈ E ∧ v ∉ (⊥ : Submodule (ZMod 5) V)) := by
      ext v; simp [S, and_comm]
    rw [hfilt, card_filter_mem_and_notMem_submodule (bot_le : (⊥ : Submodule (ZMod 5) V) ≤ E),
      hE_dim, finrank_bot]
    norm_num
  have hdouble_V : ℰ.card * 24 = (5 ^ n - 1) * M₁ := by
    calc ℰ.card * 24 = ∑ _E ∈ ℰ, 24 := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ E ∈ ℰ, (S.filter (fun v ↦ v ∈ E)).card :=
          Finset.sum_congr rfl fun E hE ↦ (hE_nz E hE).symm
      _ = ∑ v ∈ S, (ℰ.filter (fun E ↦ v ∈ E)).card :=
          sum_card_filter_mem_eq S ℰ (fun v E ↦ v ∈ E)
      _ = ∑ _v ∈ S, M₁ := Finset.sum_congr rfl fun v hv ↦ hdeg v (Finset.mem_filter.mp hv).2
      _ = (5 ^ n - 1) * M₁ := by rw [Finset.sum_const, smul_eq_mul, hS_card]
  let Af : Finset V := A.toFinset
  have hAf_card : Af.card = A.ncard := (Set.ncard_eq_toFinset_card' A).symm
  have hdouble_A : ∑ E ∈ ℰ, (Af.filter (fun v ↦ v ∈ E)).card = A.ncard * M₁ := by
    calc ∑ E ∈ ℰ, (Af.filter (fun v ↦ v ∈ E)).card
        = ∑ v ∈ Af, (ℰ.filter (fun E ↦ v ∈ E)).card :=
          sum_card_filter_mem_eq Af ℰ (fun v E ↦ v ∈ E)
      _ = ∑ _v ∈ Af, M₁ := Finset.sum_congr rfl fun v hv ↦
          hdeg v (fun hv0 ↦ h0 (hv0 ▸ Set.mem_toFinset.mp hv))
      _ = A.ncard * M₁ := by rw [Finset.sum_const, smul_eq_mul, hAf_card]
  have hP_pos : 1 ≤ 5 ^ (n - 3) := Nat.one_le_pow _ _ (by norm_num)
  have hpow_n : 5 ^ n = 125 * 5 ^ (n - 3) := by
    conv_lhs => rw [show n = 3 + (n - 3) by omega, pow_add]
    norm_num
  have hstrict_coeff : (5 ^ n - 1) * 5 < 24 * A.ncard := by omega
  have hsum_lt :
      ∑ _E ∈ ℰ, (5 ^ n - 1) * 5 <
        ∑ E ∈ ℰ, (5 ^ n - 1) * (Af.filter (fun v ↦ v ∈ E)).card := by
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hdouble_A]
    calc ℰ.card * ((5 ^ n - 1) * 5)
        < ℰ.card * (24 * A.ncard) := Nat.mul_lt_mul_of_pos_left hstrict_coeff hℰ_pos
      _ = A.ncard * (ℰ.card * 24) := by ring
      _ = A.ncard * ((5 ^ n - 1) * M₁) := by rw [hdouble_V]
      _ = (5 ^ n - 1) * (A.ncard * M₁) := by ring
  obtain ⟨E, hE_mem, hE_lt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  have h5_lt : 5 < (Af.filter (fun v ↦ v ∈ E)).card := Nat.lt_of_mul_lt_mul_left hE_lt
  have hinter_coe : ((Af.filter (fun v ↦ v ∈ E) : Finset V) : Set V) = A ∩ (E : Set V) := by
    ext v; simp [Af]
  refine ⟨E, (Finset.mem_filter.mp hE_mem).2, ?_⟩
  rw [← hinter_coe, Set.ncard_coe_finset]
  omega

/-- If a sum-free subset `A ⊆ Fin n → ZMod 5` intersects a `2`-dimensional subspace `E` in at
least `6` points, then `E` contains a `1`-dimensional subspace `L` meeting `A` in a symmetric
pair `{v, -v}` of cardinality `2`. -/
theorem exists_one_dim_subspace_ncard_inter_eq_two {n : ℕ}
    {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree)
    {E : Submodule (ZMod 5) (Fin n → ZMod 5)} (hE : Module.finrank (ZMod 5) E = 2)
    (hAE : 6 ≤ (A ∩ (E : Set (Fin n → ZMod 5))).ncard) :
    ∃ L : Submodule (ZMod 5) (Fin n → ZMod 5),
      L ≤ E ∧ Module.finrank (ZMod 5) L = 1 ∧
        (A ∩ (L : Set (Fin n → ZMod 5))).ncard = 2 ∧
        ∃ v ∈ L, v ≠ 0 ∧ A ∩ (L : Set (Fin n → ZMod 5)) = {v, -v} := by
  classical
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  let V := Fin n → ZMod 5
  let e : E ≃ₗ[ZMod 5] (Fin 2 → ZMod 5) :=
    LinearEquiv.ofFinrankEq E (Fin 2 → ZMod 5)
      (hE.trans (Module.finrank_fin_fun (ZMod 5)).symm)
  let ι : (Fin 2 → ZMod 5) →ₗ[ZMod 5] V := E.subtype.comp e.symm.toLinearMap
  have hι_inj : Function.Injective ι := E.injective_subtype.comp e.symm.injective
  let B : Set (Fin 2 → ZMod 5) := ι ⁻¹' A
  have himgB : ι '' B = A ∩ (E : Set V) := by
    ext y
    simp only [B, Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe]
    exact ⟨fun ⟨x, hxA, hxy⟩ ↦ hxy ▸ ⟨hxA, (e.symm x).2⟩,
      fun ⟨hyA, hyE⟩ ↦ ⟨e ⟨y, hyE⟩, by simp [ι, hyA], by simp [ι]⟩⟩
  have hB_sf : B.IsSumFree := hA.preimage ι.toAddMonoidHom
  have hB_card : 6 ≤ B.ncard := by rwa [← Set.ncard_image_of_injective B hι_inj, himgB]
  obtain ⟨φ, hφ_surj, hvals⟩ :=
    isNormalSumFree_iff_exists_linearMap.mp (isNormalSumFree_of_isSumFree_card_ge_six hB_sf hB_card)
  obtain ⟨u₀, hu₀⟩ := hφ_surj 1
  have hker_dim : Module.finrank (ZMod 5) (LinearMap.ker φ) = 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at hrk
    omega
  let S₁ : Finset (Fin 2 → ZMod 5) := Finset.univ.filter (fun w ↦ φ w = 1)
  have hS₁_card : S₁.card = 5 := by
    let K : Finset (Fin 2 → ZMod 5) := Finset.univ.filter (fun z ↦ z ∈ LinearMap.ker φ)
    have hbij : S₁ = K.map ⟨fun z ↦ u₀ + z, add_right_injective u₀⟩ := by
      ext w
      simp only [S₁, K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk, LinearMap.mem_ker]
      exact ⟨fun hw ↦ ⟨w - u₀, by rw [map_sub, hw, hu₀, sub_self], add_sub_cancel u₀ w⟩,
        fun ⟨z, hz, hw⟩ ↦ hw ▸ by rw [map_add, hu₀, hz, add_zero]⟩
    rw [hbij, Finset.card_map, card_filter_mem_submodule (LinearMap.ker φ), hker_dim, pow_one]
  have hcov : B.toFinset ⊆ S₁.biUnion (fun w ↦ B.toFinset ∩ ({w, -w} : Finset _)) := by
    intro x hx
    rw [Finset.mem_biUnion]
    rcases hvals x (Set.mem_toFinset.mp hx) with h1 | hm1
    · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩, by simp [hx]⟩
    · refine ⟨-x, Finset.mem_filter.mpr ⟨Finset.mem_univ (-x), ?_⟩, by simp [hx]⟩
      rw [map_neg, hm1, neg_neg]
  have hex_two : ∃ w ∈ S₁, 2 ≤ (B.toFinset ∩ ({w, -w} : Finset _)).card := by
    by_contra hall
    push Not at hall
    have hle : B.toFinset.card ≤ ∑ _w ∈ S₁, 1 :=
      (Finset.card_le_card hcov).trans
        (Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun w hw ↦ Nat.lt_succ_iff.mp (hall w hw)))
    rw [Finset.sum_const, smul_eq_mul, mul_one, hS₁_card, ← Set.ncard_eq_toFinset_card' B] at hle
    omega
  obtain ⟨w, hwS₁, hw2⟩ := hex_two
  have hφw : φ w = 1 := (Finset.mem_filter.mp hwS₁).2
  have hw0 : w ≠ 0 := fun h ↦ zero_ne_one_zmod_five ((map_zero φ).symm.trans (h ▸ hφw))
  have hinter_eq_pair : B.toFinset ∩ ({w, -w} : Finset _) = ({w, -w} : Finset _) :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (Finset.card_le_two.trans hw2)
  have hw_in_B : w ∈ B := Set.mem_toFinset.mp
    (Finset.mem_of_mem_inter_left (by simp [hinter_eq_pair] : w ∈ B.toFinset ∩ {w, -w}))
  have hnw_in_B : -w ∈ B := Set.mem_toFinset.mp
    (Finset.mem_of_mem_inter_left (by simp [hinter_eq_pair] : -w ∈ B.toFinset ∩ {w, -w}))
  let v : V := ι w
  let L : Submodule (ZMod 5) V := ZMod 5 ∙ v
  have hv0 : v ≠ 0 := fun hv ↦ hw0 (hι_inj (hv.trans (map_zero ι).symm))
  have hLE : L ≤ E := (Submodule.span_singleton_le_iff_mem v E).mpr (e.symm w).2
  have hL_dim : Module.finrank (ZMod 5) L = 1 := finrank_span_singleton hv0
  have hinter_L : A ∩ (L : Set V) = {v, -v} := by
    ext y
    simp only [L, Set.mem_inter_iff, SetLike.mem_coe, Submodule.mem_span_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hyA, c, rfl⟩
      have hcw_B : c • w ∈ B := by change ι (c • w) ∈ A; simpa [v, map_smul] using hyA
      have hφ_cw : c = 1 ∨ c = -1 := by
        have hval := hvals (c • w) hcw_B
        rwa [map_smul, hφw, smul_eq_mul, mul_one] at hval
      rcases hφ_cw with rfl | rfl
      · exact Or.inl (one_smul (ZMod 5) v)
      · exact Or.inr (neg_one_smul (ZMod 5) v)
    · rintro (rfl | rfl)
      · exact ⟨hw_in_B, 1, one_smul (ZMod 5) v⟩
      · exact ⟨(map_neg ι w).symm ▸ hnw_in_B, -1, neg_one_smul (ZMod 5) v⟩
  have hv_ne_nv : v ≠ -v := fun hvv ↦ one_ne_neg_one_zmod_five <| by
    have hww : w = -w := hι_inj (hvv.trans (map_neg ι w).symm)
    calc (1 : ZMod 5) = φ w := hφw.symm
      _ = φ (-w) := congrArg φ hww
      _ = -1 := by rw [map_neg, hφw]
  refine ⟨L, hLE, hL_dim, ?_, v, Submodule.mem_span_singleton_self v, hv0, hinter_L⟩
  rw [hinter_L, Set.ncard_pair hv_ne_nv]

/-- For `3 ≤ n`, if `A ⊆ Fin n → ZMod 5` has cardinality at least `28 * 5 ^ (n - 3)` and meets a
`1`-dimensional subspace `L` in `2` points, then there exists an `(n - 1)`-dimensional subspace
`H` containing `L` with `(28 : ℝ) * (5 : ℝ) ^ ((n : ℤ) - 4) < ((A ∩ H).ncard : ℝ)`. -/
theorem exists_hyperplane_superset_ncard_inter_gt {n : ℕ} (hn : 3 ≤ n)
    {A : Set (Fin n → ZMod 5)} (hcard : 28 * 5 ^ (n - 3) ≤ A.ncard)
    {L : Submodule (ZMod 5) (Fin n → ZMod 5)} (hL : Module.finrank (ZMod 5) L = 1)
    (hAL : (A ∩ (L : Set (Fin n → ZMod 5))).ncard = 2) :
    ∃ H : Submodule (ZMod 5) (Fin n → ZMod 5),
      L ≤ H ∧ Module.finrank (ZMod 5) H = n - 1 ∧
        (28 : ℝ) * (5 : ℝ) ^ ((n : ℤ) - 4) < ((A ∩ (H : Set (Fin n → ZMod 5))).ncard : ℝ) := by
  classical
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  let V := Fin n → ZMod 5
  have hdimV : Module.finrank (ZMod 5) V = n := Module.finrank_fin_fun (ZMod 5)
  have hdimTop : Module.finrank (ZMod 5) (⊤ : Submodule (ZMod 5) V) = n := by
    rw [finrank_top, hdimV]
  let ℋ : Finset (Submodule (ZMod 5) V) :=
    Finset.univ.filter (fun H : Submodule (ZMod 5) V ↦ L ≤ H ∧ Module.finrank (ZMod 5) H = n - 1)
  have hℋ_eq :
      ℋ = Finset.univ.filter
        (fun H : Submodule (ZMod 5) V ↦
          L ≤ H ∧ H ≤ ⊤ ∧
            Module.finrank (ZMod 5) H = Module.finrank (ZMod 5) L + (n - 2)) := by
    ext H
    simp only [ℋ, Finset.mem_filter, Finset.mem_univ, true_and, le_top, hL]
    have hadd : 1 + (n - 2) = n - 1 := by omega
    rw [hadd]
  have hℋ_card : ℋ.card = qBinom 5 (n - 1) (n - 2) := by
    rw [hℋ_eq, Submodule.card_le_and_le_and_finrank_eq (le_top : L ≤ ⊤) (n - 2), zmod5_card,
      hdimTop, hL]
  have hℋ_pos : 0 < ℋ.card := by
    rw [hℋ_card]
    exact Nat.qBinom_pos 5 (by omega : n - 2 ≤ n - 1)
  let M_H : ℕ := qBinom 5 (n - 2) (n - 3)
  have hdeg : ∀ w : V, w ∉ L → (ℋ.filter (fun H ↦ w ∈ H)).card = M_H := by
    intro w hw
    let U : Submodule (ZMod 5) V := L ⊔ (ZMod 5 ∙ w)
    have hU_dim : Module.finrank (ZMod 5) U = 2 := by
      rw [Submodule.finrank_sup_span_singleton hw, hL]
    have hfilt :
        ℋ.filter (fun H ↦ w ∈ H) =
          Finset.univ.filter
            (fun H : Submodule (ZMod 5) V ↦
              U ≤ H ∧ H ≤ ⊤ ∧
                Module.finrank (ZMod 5) H = Module.finrank (ZMod 5) U + (n - 3)) := by
      ext H
      simp only [ℋ, U, Finset.mem_filter, Finset.mem_univ, true_and, le_top, sup_le_iff,
        Submodule.span_singleton_le_iff_mem, hU_dim]
      have hadd : 2 + (n - 3) = n - 1 := by omega
      rw [hadd]
      exact ⟨fun ⟨⟨hLH, hdim⟩, hwH⟩ ↦ ⟨⟨hLH, hwH⟩, hdim⟩,
        fun ⟨⟨hLH, hwH⟩, hdim⟩ ↦ ⟨⟨hLH, hdim⟩, hwH⟩⟩
    rw [hfilt, Submodule.card_le_and_le_and_finrank_eq (le_top : U ≤ ⊤) (n - 3), zmod5_card,
      hdimTop, hU_dim]
  let S : Finset V := Finset.univ.filter (fun w : V ↦ w ∉ L)
  have hS_eq :
      S = Finset.univ.filter (fun w : V ↦ w ∈ (⊤ : Submodule (ZMod 5) V) ∧ w ∉ L) := by
    ext w
    simp [S]
  have hS_card : S.card = 5 ^ n - 5 := by
    rw [hS_eq, card_filter_mem_and_notMem_submodule (le_top : L ≤ ⊤), hdimTop, hL, pow_one]
  have hH_out : ∀ H ∈ ℋ, (S.filter (fun w ↦ w ∈ H)).card = 5 ^ (n - 1) - 5 := by
    intro H hH
    obtain ⟨hLH, hH_dim⟩ := (Finset.mem_filter.mp hH).2
    have hfilt :
        S.filter (fun w ↦ w ∈ H) = Finset.univ.filter (fun w : V ↦ w ∈ H ∧ w ∉ L) := by
      ext w
      simp [S, and_comm]
    rw [hfilt, card_filter_mem_and_notMem_submodule hLH, hH_dim, hL, pow_one]
  have hdouble_V : ℋ.card * (5 ^ (n - 1) - 5) = (5 ^ n - 5) * M_H := by
    calc ℋ.card * (5 ^ (n - 1) - 5)
        = ∑ H ∈ ℋ, (5 ^ (n - 1) - 5) := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ H ∈ ℋ, (S.filter (fun w ↦ w ∈ H)).card :=
          Finset.sum_congr rfl fun H hH ↦ (hH_out H hH).symm
      _ = ∑ w ∈ S, (ℋ.filter (fun H ↦ w ∈ H)).card :=
          sum_card_filter_mem_eq S ℋ (fun w H ↦ w ∈ H)
      _ = ∑ _w ∈ S, M_H :=
          Finset.sum_congr rfl fun w hw ↦ hdeg w (Finset.mem_filter.mp hw).2
      _ = (5 ^ n - 5) * M_H := by rw [Finset.sum_const, smul_eq_mul, hS_card]
  let Bf : Finset V := (A \ (L : Set V)).toFinset
  have hBf_card : Bf.card = A.ncard - 2 := by
    have heq_diff : A \ (L : Set V) = A \ (A ∩ (L : Set V)) := by ext x; simp
    have hsdiff : (A \ (A ∩ (L : Set V))).ncard = A.ncard - (A ∩ (L : Set V)).ncard :=
      Set.ncard_sdiff (Set.inter_subset_left : A ∩ (L : Set V) ⊆ A)
    rw [← Set.ncard_eq_toFinset_card', heq_diff, hsdiff, hAL]
  have hdouble_B : ∑ H ∈ ℋ, (Bf.filter (fun w ↦ w ∈ H)).card = (A.ncard - 2) * M_H := by
    calc ∑ H ∈ ℋ, (Bf.filter (fun w ↦ w ∈ H)).card
        = ∑ w ∈ Bf, (ℋ.filter (fun H ↦ w ∈ H)).card :=
          sum_card_filter_mem_eq Bf ℋ (fun w H ↦ w ∈ H)
      _ = ∑ _w ∈ Bf, M_H := Finset.sum_congr rfl fun w hw ↦
          hdeg w (Set.mem_toFinset.mp hw).2
      _ = (A.ncard - 2) * M_H := by rw [Finset.sum_const, smul_eq_mul, hBf_card]
  have hAH_decomp : ∀ H ∈ ℋ,
      (A ∩ (H : Set V)).ncard = 2 + (Bf.filter (fun w ↦ w ∈ H)).card := by
    intro H hH
    obtain ⟨hLH, -⟩ := (Finset.mem_filter.mp hH).2
    have hunion :
        A ∩ (H : Set V) = (A ∩ (L : Set V)) ∪ ((A \ (L : Set V)) ∩ (H : Set V)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, SetLike.mem_coe]
      constructor
      · rintro ⟨hxA, hxH⟩
        by_cases hxL : x ∈ L
        · exact Or.inl ⟨hxA, hxL⟩
        · exact Or.inr ⟨⟨hxA, hxL⟩, hxH⟩
      · rintro (⟨hxA, hxL⟩ | ⟨⟨hxA, -⟩, hxH⟩)
        · exact ⟨hxA, hLH hxL⟩
        · exact ⟨hxA, hxH⟩
    have hdisj : Disjoint (A ∩ (L : Set V)) ((A \ (L : Set V)) ∩ (H : Set V)) :=
      Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.1.2 hx₁.2
    have hcoe : ((Bf.filter (fun w ↦ w ∈ H) : Finset V) : Set V) =
        (A \ (L : Set V)) ∩ (H : Set V) := by ext x; simp [Bf]
    rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hAL, ← hcoe,
      Set.ncard_coe_finset]
  have hsum_AH :
      (5 ^ n - 5) * ∑ H ∈ ℋ, (A ∩ (H : Set V)).ncard =
        (2 * (5 ^ n - 5) + (A.ncard - 2) * (5 ^ (n - 1) - 5)) * ℋ.card := by
    have hsum1 : ∑ H ∈ ℋ, (A ∩ (H : Set V)).ncard = 2 * ℋ.card + (A.ncard - 2) * M_H := by
      calc ∑ H ∈ ℋ, (A ∩ (H : Set V)).ncard
          = ∑ H ∈ ℋ, (2 + (Bf.filter (fun w ↦ w ∈ H)).card) :=
            Finset.sum_congr rfl fun H hH ↦ hAH_decomp H hH
        _ = (∑ _H ∈ ℋ, 2) + ∑ H ∈ ℋ, (Bf.filter (fun w ↦ w ∈ H)).card := Finset.sum_add_distrib
        _ = 2 * ℋ.card + (A.ncard - 2) * M_H := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm, hdouble_B]
    calc (5 ^ n - 5) * ∑ H ∈ ℋ, (A ∩ (H : Set V)).ncard
        = (5 ^ n - 5) * (2 * ℋ.card + (A.ncard - 2) * M_H) := by rw [hsum1]
      _ = 2 * (5 ^ n - 5) * ℋ.card + (A.ncard - 2) * ((5 ^ n - 5) * M_H) := by ring
      _ = 2 * (5 ^ n - 5) * ℋ.card + (A.ncard - 2) * (ℋ.card * (5 ^ (n - 1) - 5)) := by
          rw [← hdouble_V]
      _ = (2 * (5 ^ n - 5) + (A.ncard - 2) * (5 ^ (n - 1) - 5)) * ℋ.card := by ring
  let P : ℕ := 5 ^ (n - 3)
  have hP_pos : 1 ≤ P := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨Q, hPQ⟩ : ∃ Q : ℕ, P = Q + 1 := ⟨P - 1, (Nat.sub_add_cancel hP_pos).symm⟩
  have hpow_n : 5 ^ n = 125 * P := by
    conv_lhs => rw [show n = 3 + (n - 3) by omega, pow_add]
    rfl
  have hpow_nm1 : 5 ^ (n - 1) = 25 * P := by
    conv_lhs => rw [show n - 1 = 2 + (n - 3) by omega, pow_add]
    rfl
  have halg :
      28 * P * (5 ^ n - 5) <
        5 * (2 * (5 ^ n - 5) + (A.ncard - 2) * (5 ^ (n - 1) - 5)) := by
    have hmono :
        5 * (2 * (5 ^ n - 5) + (28 * P - 2) * (5 ^ (n - 1) - 5)) ≤
          5 * (2 * (5 ^ n - 5) + (A.ncard - 2) * (5 ^ (n - 1) - 5)) :=
      Nat.mul_le_mul_left 5
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hcard 2)) _)
    refine lt_of_lt_of_le ?_ hmono
    rw [hpow_n, hpow_nm1, hPQ, show 125 * (Q + 1) - 5 = 125 * Q + 120 by omega,
      show 28 * (Q + 1) - 2 = 28 * Q + 26 by omega, show 25 * (Q + 1) - 5 = 25 * Q + 20 by omega]
    have hdiff :
        5 * (2 * (125 * Q + 120) + (28 * Q + 26) * (25 * Q + 20)) =
          28 * (Q + 1) * (125 * Q + 120) + (440 * Q + 440) := by ring
    omega
  have hsum_lt :
      ∑ _H ∈ ℋ, (5 ^ n - 5) * (28 * P) <
        ∑ H ∈ ℋ, (5 ^ n - 5) * (5 * (A ∩ (H : Set V)).ncard) := by
    rw [Finset.sum_const, smul_eq_mul]
    have hrhs :
        ∑ H ∈ ℋ, (5 ^ n - 5) * (5 * (A ∩ (H : Set V)).ncard) =
          5 * ((5 ^ n - 5) * ∑ H ∈ ℋ, (A ∩ (H : Set V)).ncard) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun H _ ↦ by ring
    rw [hrhs, hsum_AH]
    calc ℋ.card * ((5 ^ n - 5) * (28 * P)) = (28 * P * (5 ^ n - 5)) * ℋ.card := by ring
      _ < (5 * (2 * (5 ^ n - 5) + (A.ncard - 2) * (5 ^ (n - 1) - 5))) * ℋ.card :=
          Nat.mul_lt_mul_of_pos_right halg hℋ_pos
      _ = 5 * ((2 * (5 ^ n - 5) + (A.ncard - 2) * (5 ^ (n - 1) - 5)) * ℋ.card) := by ring
  obtain ⟨H, hH_mem, hH_lt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  obtain ⟨hLH, hH_dim⟩ := (Finset.mem_filter.mp hH_mem).2
  exact ⟨H, hLH, hH_dim,
    (twenty_eight_mul_five_zpow_sub_four_lt_iff hn).mpr (Nat.lt_of_mul_lt_mul_left hH_lt)⟩

/-- Assuming the `(n - 1)`-dimensional normality step above the threshold
`28 * 5 ^ ((n - 1) - 3)`, every sum-free subset `A ⊆ Fin n → ZMod 5` (`3 ≤ n`) of cardinality at
least `28 * 5 ^ (n - 3)` admits a nonempty codimension-`2` affine subspace `T` avoiding `0` with
`(28 : ℝ) * (5 : ℝ) ^ ((n : ℤ) - 4) < ((A ∩ T).ncard : ℝ) + ((A ∩ -T).ncard : ℝ)`. -/
theorem exists_codim_two_affineSubspace_of_inductive_step {n : ℕ} (hn : 3 ≤ n)
    {A : Set (Fin n → ZMod 5)} (hA : A.IsSumFree) (hcard : 28 * 5 ^ (n - 3) ≤ A.ncard)
    (ih : ∀ B : Set (Fin (n - 1) → ZMod 5), B.IsSumFree →
      (28 : ℝ) * (5 : ℝ) ^ (((n - 1 : ℕ) : ℤ) - 3) < (B.ncard : ℝ) → IsNormalSumFree B) :
    ∃ T : AffineSubspace (ZMod 5) (Fin n → ZMod 5),
      (T : Set (Fin n → ZMod 5)).Nonempty ∧
        Module.finrank (ZMod 5) T.direction = n - 2 ∧
        (0 : Fin n → ZMod 5) ∉ T ∧
        (28 : ℝ) * (5 : ℝ) ^ ((n : ℤ) - 4) <
          ((A ∩ (T : Set (Fin n → ZMod 5))).ncard : ℝ) +
            ((A ∩ -(T : Set (Fin n → ZMod 5))).ncard : ℝ) := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  let V := Fin n → ZMod 5
  have hA_ne : A.Nonempty := by
    have hpos : 0 < 28 * 5 ^ (n - 3) := by positivity
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨E, hE_dim, hAE⟩ :=
    exists_two_dim_subspace_ncard_inter_ge_six hn (hA.zero_notMem hA_ne) hcard
  obtain ⟨L, -, hL_dim, hAL, -⟩ := exists_one_dim_subspace_ncard_inter_eq_two hA hE_dim hAE
  obtain ⟨H, -, hH_dim, hAH_gt⟩ := exists_hyperplane_superset_ncard_inter_gt hn hcard hL_dim hAL
  let e : H ≃ₗ[ZMod 5] (Fin (n - 1) → ZMod 5) :=
    LinearEquiv.ofFinrankEq H (Fin (n - 1) → ZMod 5)
      (hH_dim.trans (Module.finrank_fin_fun (ZMod 5)).symm)
  let j : (Fin (n - 1) → ZMod 5) →ₗ[ZMod 5] V := H.subtype.comp e.symm.toLinearMap
  have hj_inj : Function.Injective j := H.injective_subtype.comp e.symm.injective
  let B : Set (Fin (n - 1) → ZMod 5) := j ⁻¹' A
  have himgB : j '' B = A ∩ (H : Set V) := by
    ext y
    simp only [B, Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe]
    exact ⟨fun ⟨x, hxA, hxy⟩ ↦ hxy ▸ ⟨hxA, (e.symm x).2⟩,
      fun ⟨hyA, hyH⟩ ↦ ⟨e ⟨y, hyH⟩, by simp [j, hyA], by simp [j]⟩⟩
  have hB_sf : B.IsSumFree := hA.preimage j.toAddMonoidHom
  have hB_card : B.ncard = (A ∩ (H : Set V)).ncard := by
    rw [← himgB, Set.ncard_image_of_injective B hj_inj]
  have hB_gt : (28 : ℝ) * (5 : ℝ) ^ (((n - 1 : ℕ) : ℤ) - 3) < (B.ncard : ℝ) := by
    rwa [show ((n - 1 : ℕ) : ℤ) - 3 = (n : ℤ) - 4 by omega, hB_card]
  obtain ⟨φ, hφ_surj, hvals⟩ := isNormalSumFree_iff_exists_linearMap.mp (ih B hB_sf hB_gt)
  obtain ⟨x₀, hx₀⟩ := hφ_surj 1
  let K₀ : Submodule (ZMod 5) (Fin (n - 1) → ZMod 5) := LinearMap.ker φ
  have hK₀_dim : Module.finrank (ZMod 5) K₀ = n - 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at hrk
    change 1 + Module.finrank (ZMod 5) K₀ = n - 1 at hrk
    omega
  let W : Submodule (ZMod 5) V := K₀.map j
  let T : AffineSubspace (ZMod 5) V := AffineSubspace.mk' (j x₀) W
  have hT_ne : (T : Set V).Nonempty := ⟨j x₀, AffineSubspace.self_mem_mk' (j x₀) W⟩
  have hT_dim : Module.finrank (ZMod 5) T.direction = n - 2 := by
    rw [AffineSubspace.direction_mk']
    exact (K₀.equivMapOfInjective j hj_inj).symm.finrank_eq.trans hK₀_dim
  have h0T : (0 : V) ∉ T := by
    intro h0_mem
    rw [AffineSubspace.mem_mk', vsub_eq_sub, zero_sub, Submodule.neg_mem_iff] at h0_mem
    obtain ⟨k, hk, hjk⟩ := Submodule.mem_map.mp h0_mem
    have hφk : φ k = 0 := hk
    rw [hj_inj hjk, hx₀] at hφk
    exact zero_ne_one_zmod_five hφk.symm
  have hsub_AH : A ∩ (H : Set V) ⊆ (A ∩ (T : Set V)) ∪ (A ∩ -(T : Set V)) := by
    intro y hy
    rw [← himgB] at hy
    obtain ⟨x, hxB, rfl⟩ := hy
    rcases hvals x hxB with h1 | hm1
    · refine Or.inl ⟨hxB, ?_⟩
      change j x ∈ T
      rw [AffineSubspace.mem_mk', vsub_eq_sub, ← map_sub]
      exact Submodule.mem_map_of_mem (show φ (x - x₀) = 0 by rw [map_sub, h1, hx₀, sub_self])
    · refine Or.inr ⟨hxB, ?_⟩
      rw [Set.mem_neg, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, ← map_neg, ← map_sub]
      refine Submodule.mem_map_of_mem ?_
      change φ (-x - x₀) = 0
      rw [map_sub, map_neg, hm1, neg_neg, hx₀, sub_self]
  have hncard_le :
      (A ∩ (H : Set V)).ncard ≤
        (A ∩ (T : Set V)).ncard + (A ∩ -(T : Set V)).ncard :=
    (Set.ncard_le_ncard hsub_AH (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have hreal_le :
      ((A ∩ (H : Set V)).ncard : ℝ) ≤
        ((A ∩ (T : Set V)).ncard : ℝ) + ((A ∩ -(T : Set V)).ncard : ℝ) := by
    exact_mod_cast hncard_le
  exact ⟨T, hT_ne, hT_dim, h0T, hAH_gt.trans_le hreal_le⟩

/-! ### 3. Lev's Invariant `aperiodicMaxSumFreeCard` in Dimensions `1`, `2`, and `3` -/

/-- The symmetric pair `{1, 4}` in `ZMod 5` is inclusion-wise maximal sum-free. -/
theorem isMaximalSumFree_pair_one_four_zmod_five :
    Set.IsMaximalSumFree ({(1 : ZMod 5), 4} : Set (ZMod 5)) := by
  simpa using finset_pair_one_four_isMaximalSumFree

/-- The symmetric pair `{1, 4}` in `ZMod 5` is additively aperiodic. -/
theorem isAddAperiodic_pair_one_four_zmod_five :
    Set.IsAddAperiodic ({(1 : ZMod 5), 4} : Set (ZMod 5)) := by
  simpa using finset_pair_one_four_isAddAperiodic

/-- Exact value of Lev's invariant on `ZMod 5`: `aperiodicMaxSumFreeCard (ZMod 5) = 2`,
attained by `{1, 4} ⊆ ZMod 5`. -/
theorem aperiodicMaxSumFreeCard_zmod_five :
    aperiodicMaxSumFreeCard (ZMod 5) = 2 := by
  have hle : 2 * aperiodicMaxSumFreeCard (ZMod 5) ≤ 5 := by
    simpa [Nat.card_zmod] using two_mul_aperiodicMaxSumFreeCard_le_card (ZMod 5)
  have hge : 2 ≤ aperiodicMaxSumFreeCard (ZMod 5) := by
    have h := le_aperiodicMaxSumFreeCard isMaximalSumFree_pair_one_four_zmod_five
      isAddAperiodic_pair_one_four_zmod_five
    rwa [Set.ncard_pair one_ne_four_zmod_five] at h
  omega

private def finOneZModFiveAddEquiv : (Fin 1 → ZMod 5) ≃+ ZMod 5 where
  toFun f := f 0
  invFun c _ := c
  left_inv f := funext fun i ↦ congrArg f (Subsingleton.elim 0 i)
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Exact value of Lev's invariant in dimension `1`:
`aperiodicMaxSumFreeCard (Fin 1 → ZMod 5) = 2`. -/
theorem aperiodicMaxSumFreeCard_fin_one :
    aperiodicMaxSumFreeCard (Fin 1 → ZMod 5) = 2 :=
  finOneZModFiveAddEquiv.aperiodicMaxSumFreeCard_eq.trans aperiodicMaxSumFreeCard_zmod_five

/-- Every sum-free subset of `Fin 1 → ZMod 5` is normal, so the first sum-free number in
dimension `1` vanishes: `sfNumber (Fin 1 → ZMod 5) 1 = 0`. -/
theorem sfNumber_fin_one_one :
    sfNumber (Fin 1 → ZMod 5) 1 = 0 := by
  have : Fact (Nat.Prime 5) := ⟨prime_five⟩
  refine Nat.eq_zero_of_le_zero (sfNumber_le fun A hA ↦ ?_)
  obtain ⟨hA_sf, hA_not⟩ := (mem_SFSet_one_iff (le_rfl : 1 ≤ 1)).mp hA
  exfalso
  apply hA_not
  let ι : ZMod 5 →+ (Fin 1 → ZMod 5) := finOneZModFiveAddEquiv.symm.toAddMonoidHom
  classical
  let S : Finset (ZMod 5) := (ι ⁻¹' A).toFinset
  have hS_sf : Set.IsSumFree (S : Set (ZMod 5)) := by
    rw [Set.coe_toFinset]
    exact hA_sf.preimage ι
  obtain ⟨a, ha0, ha_vals⟩ := zmod5_sumFree_exists_unit_mul S hS_sf
  let φ : (Fin 1 → ZMod 5) →ₗ[ZMod 5] ZMod 5 := a • LinearMap.proj (0 : Fin 1)
  have hφ_surj : Function.Surjective φ := fun c ↦
    ⟨fun _ ↦ a⁻¹ * c, by simp [φ, mul_inv_cancel_left₀ ha0]⟩
  refine isNormalSumFree_iff_exists_linearMap.mpr ⟨φ, hφ_surj, fun v hv ↦ ?_⟩
  have hv_eq : ι (v 0) = v := finOneZModFiveAddEquiv.symm_apply_apply v
  have hv0_mem : v 0 ∈ S := Set.mem_toFinset.mpr (by simpa [hv_eq] using hv)
  simpa [φ] using ha_vals (v 0) hv0_mem

/-- Exact value of Lev's invariant in dimension `2`:
`aperiodicMaxSumFreeCard (Fin 2 → ZMod 5) = 5`. -/
theorem aperiodicMaxSumFreeCard_fin_two :
    aperiodicMaxSumFreeCard (Fin 2 → ZMod 5) = 5 := by
  refine le_antisymm ?_ ?_
  · refine aperiodicMaxSumFreeCard_le fun A hmax haper ↦ ?_
    by_contra hlt
    have h6 : 6 ≤ A.ncard := by omega
    have hnorm : IsNormalSumFree A :=
      isNormalSumFree_of_isSumFree_card_ge_six hmax.isSumFree h6
    exact IsNormalSumFree.not_isAddAperiodic_of_isMaximalSumFree (le_rfl : 2 ≤ 2) hnorm hmax haper
  · have h := le_aperiodicMaxSumFreeCard fig1SetA_isMaximalSumFree fig1SetA_isAddAperiodic
    rwa [fig1SetA_ncard] at h

/-- Lower bound on Lev's invariant in dimension `3` witnessed by the Lev–Versteegen configuration:
`28 ≤ aperiodicMaxSumFreeCard (Fin 3 → ZMod 5)`. -/
theorem twenty_eight_le_aperiodicMaxSumFreeCard_fin_three :
    28 ≤ aperiodicMaxSumFreeCard (Fin 3 → ZMod 5) := by
  have h := le_aperiodicMaxSumFreeCard lambdaSet_isMaximalSumFree lambdaSet_isAddAperiodic
  rwa [lambdaSet_ncard] at h

end Papers.arxiv_2604_02894
