module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Kąkol, "Normal sequences without
   strongly normal subsequences", arXiv:2609.17432, https://arxiv.org/abs/2609.17432. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17432.Construction

import Mathlib.Data.Set.Card
import Mathlib.Logic.Encodable.Basic

/-!
# Coinitial Subfamilies Under Almost Inclusion and the Harmonic Distance Obstruction

Formalization of Proposition 3.5 and lines 378–392 of Section 3 of
Jerzy Kąkol, *"Normal sequences without strongly normal subsequences"*:

1. **Proposition 3.5**: any family
   $\mathcal{A} \subseteq [\mathbb{N}]^\infty$ coinitial under $A \subseteq^* B$ (meaning every
   infinite $B \subseteq \mathbb{N}$ almost contains some $A \in \mathcal{A}$) has cardinality
   $\mathfrak{c}$.
2. **Harmonic obstruction under almost inclusion**: whenever $A \subseteq^* B$, the rank of
   $c_j \in A \cap B$ inside $A$ satisfies $\mathrm{count}_A(c_j) \le j + |A \setminus B|$,
   giving $\|S_m^*\| \le H_m$, $\mathrm{Re}(S_m^*(e_A)) \ge H_{m+d} - H_d$, and
   $\mathrm{dist}(e_A, D_B(y^*)) = 1$.

## Main declarations

- `Papers.arxiv_2609_17432.AlmostSubset`: almost inclusion $A \subseteq^* B$ (`(A \ B).Finite`).
- `Papers.arxiv_2609_17432.mk_eq_continuum_of_forall_infinite_exists_almostSubset`:
  Proposition 3.5.
- `Papers.arxiv_2609_17432.count_nth_inter_le_add_ncard`: rank bound
  $\mathrm{count}_A(c_j) \le j + |A \setminus B|$.
- `Papers.arxiv_2609_17432.norm_constructionPartialSum_inter_le`: norm bound along $A \cap B$.
- `Papers.arxiv_2609_17432.harmonicPartial_sub_le_re_constructionPartialSum_inter_single`:
  lower bound $H_{m+d} - H_d \le \mathrm{Re}(\sum_{j=0}^{m-1} y_{c_j}^*(e_A))$.
- `Papers.arxiv_2609_17432.infDist_single_subseqSummabilityDomain_of_almostSubset`:
  harmonic obstruction $\mathrm{dist}(e_A, D_B(y^*)) = 1$ whenever $A \subseteq^* B$.

## Source correspondence

- `Kakol_normal_sequences_revised.tex`:
  - Section 3, lines 358–392.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17432

open Cardinal Filter Topology

section CoinitialObstruction

/-- Almost inclusion $A \subseteq^* B$ on subsets of $\mathbb{N}$, meaning $A \setminus B$ is
finite. -/
@[expose]
def AlmostSubset (A B : Set ℕ) : Prop :=
  (A \ B).Finite

/-- Definitional unfolding of `AlmostSubset`. -/
theorem almostSubset_def (A B : Set ℕ) :
    AlmostSubset A B = (A \ B).Finite :=
  rfl

/-- Characterization of `AlmostSubset`. -/
@[simp]
theorem almostSubset_iff {A B : Set ℕ} :
    AlmostSubset A B ↔ (A \ B).Finite :=
  Iff.rfl

/-- If $A \subseteq^* B$ and $A$ is infinite, then $A \cap B$ is infinite. -/
theorem AlmostSubset.inter_infinite {A B : Set ℕ} (hAB : AlmostSubset A B) (hA : A.Infinite) :
    (A ∩ B).Infinite := by
  have heq : A ∩ B = A \ (A \ B) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_sdiff, not_and, not_not]
    exact ⟨fun ⟨hnA, hnB⟩ ↦ ⟨hnA, fun _ ↦ hnB⟩, fun ⟨hnA, h⟩ ↦ ⟨hnA, h hnA⟩⟩
  rw [heq]
  exact hA.sdiff hAB

private def branchSet (t : ℕ → Bool) : Set ℕ :=
  Set.range fun k : ℕ ↦ Encodable.encode (List.ofFn fun i : Fin k ↦ t i)

private lemma branchSet_infinite (t : ℕ → Bool) : (branchSet t).Infinite := by
  refine Set.infinite_range_of_injective fun k₁ k₂ h ↦ ?_
  have hlist : (List.ofFn fun i : Fin k₁ ↦ t i) = (List.ofFn fun i : Fin k₂ ↦ t i) :=
    Encodable.encode_injective h
  simpa using congrArg List.length hlist

private lemma branchSet_inter_finite {s t : ℕ → Bool} (hst : s ≠ t) :
    (branchSet s ∩ branchSet t).Finite := by
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hst
  refine ((Finset.range (k₀ + 1)).image
    (fun k : ℕ ↦ Encodable.encode (List.ofFn fun i : Fin k ↦ s i))).finite_toSet.subset ?_
  rintro n ⟨⟨k₁, rfl⟩, ⟨k₂, hk₂⟩⟩
  have hlist : (List.ofFn fun i : Fin k₂ ↦ t i) = (List.ofFn fun i : Fin k₁ ↦ s i) :=
    Encodable.encode_injective hk₂
  obtain rfl : k₂ = k₁ := by
    simpa using congrArg List.length hlist
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k₂, Finset.mem_range.mpr ?_, rfl⟩)
  by_contra! hgt
  have hlen_t : k₀ < (List.ofFn fun i : Fin k₂ ↦ t i).length := by simpa using hgt
  have hlen_s : k₀ < (List.ofFn fun i : Fin k₂ ↦ s i).length := by simpa using hgt
  have hget := congrArg (fun l : List Bool ↦ l[k₀]?) hlist
  rw [List.getElem?_eq_getElem hlen_t, List.getElem?_eq_getElem hlen_s] at hget
  simp only [List.getElem_ofFn, Option.some.injEq] at hget
  exact hk₀ hget.symm

/-- **Proposition 3.5**: if $\mathcal{A} \subseteq [\mathbb{N}]^\infty$
has the property that every infinite $B \subseteq \mathbb{N}$ almost contains some
$A \in \mathcal{A}$ ($A \subseteq^* B$), then $|\mathcal{A}| = \mathfrak{c}$. -/
theorem mk_eq_continuum_of_forall_infinite_exists_almostSubset (𝒜 : Set InfNatSubsets)
    (h𝒜 : ∀ B : InfNatSubsets, ∃ A ∈ 𝒜, AlmostSubset A.1 B.1) :
    #𝒜 = Cardinal.continuum.{0} := by
  refine le_antisymm ?_ ?_
  · exact (Cardinal.mk_set_le 𝒜).trans_eq mk_infNatSubsets
  · choose f hf𝒜 hfAB using fun t : ℕ → Bool ↦ h𝒜 ⟨branchSet t, branchSet_infinite t⟩
    let φ : (ℕ → Bool) → 𝒜 := fun t ↦ ⟨f t, hf𝒜 t⟩
    have hφ_inj : Function.Injective φ := by
      intro s t hst_eq
      by_contra hne
      have hA_eq : f s = f t := congrArg Subtype.val hst_eq
      let A : InfNatSubsets := f s
      have hAs : (A.1 \ branchSet s).Finite := hfAB s
      have hAt : (A.1 \ branchSet t).Finite := by
        dsimp only [A]
        rw [hA_eq]
        exact hfAB t
      have hsub : A.1 ⊆
          (A.1 \ branchSet s) ∪ (A.1 \ branchSet t) ∪ (branchSet s ∩ branchSet t) := by
        intro n hnA
        by_cases hns : n ∈ branchSet s
        · by_cases hnt : n ∈ branchSet t
          · exact Or.inr ⟨hns, hnt⟩
          · exact Or.inl (Or.inr ⟨hnA, hnt⟩)
        · exact Or.inl (Or.inl ⟨hnA, hns⟩)
      exact A.2 (((hAs.union hAt).union (branchSet_inter_finite hne)).subset hsub)
    calc
      Cardinal.continuum.{0} = #(ℕ → Bool) := by simp
      _ ≤ #𝒜 := Cardinal.mk_le_of_injective hφ_inj

/-- Rank bound for the $j$-th element of $A \cap B$ inside $A$ when $A \subseteq^* B$:
$\mathrm{count}_A(c_j) \le j + |A \setminus B|$. -/
theorem count_nth_inter_le_add_ncard (A B : InfNatSubsets) (hAB : AlmostSubset A.1 B.1) (j : ℕ) :
    @Nat.count (· ∈ A.1) (Classical.decPred _)
      (Nat.nth (· ∈ (⟨A.1 ∩ B.1, hAB.inter_infinite A.2⟩ : InfNatSubsets).1) j) ≤
      j + (A.1 \ B.1).ncard := by
  classical
  have hfinAB : (A.1 \ B.1).Finite := hAB
  obtain ⟨C, hC⟩ : ∃ C : InfNatSubsets, C.1 = A.1 ∩ B.1 :=
    ⟨⟨A.1 ∩ B.1, hAB.inter_infinite A.2⟩, rfl⟩
  let c : ℕ := Nat.nth (· ∈ C.1) j
  have hcC : c ∈ C.1 := Nat.nth_mem_of_infinite C.2 j
  have hcount_C : @Nat.count (· ∈ C.1) (Classical.decPred _) c = j :=
    Nat.nth_injective C.2 (Nat.nth_count hcC)
  have hsub : (Finset.range c).filter (· ∈ A.1) ⊆
      (Finset.range c).filter (· ∈ C.1) ∪ hfinAB.toFinset := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_range, hfinAB.mem_toFinset, hC]
    by_cases hkB : k ∈ B.1
    · exact Or.inl ⟨hk.1, hk.2, hkB⟩
    · exact Or.inr ⟨hk.2, hkB⟩
  have hcard_C : ((Finset.range c).filter (· ∈ C.1)).card = j := by
    rw [← Nat.count_eq_card_filter_range]
    exact hcount_C
  have hgoal : @Nat.count (· ∈ A.1) (Classical.decPred _) c ≤ j + (A.1 \ B.1).ncard := by
    rw [Nat.count_eq_card_filter_range]
    calc
      ((Finset.range c).filter (· ∈ A.1)).card
          ≤ ((Finset.range c).filter (· ∈ C.1) ∪ hfinAB.toFinset).card :=
        Finset.card_le_card hsub
      _ ≤ ((Finset.range c).filter (· ∈ C.1)).card + hfinAB.toFinset.card :=
        Finset.card_union_le _ _
      _ = j + (A.1 \ B.1).ncard := by
        rw [hcard_C, ← Set.ncard_eq_toFinset_card _ hfinAB]
  simpa [c, hC] using hgoal

/-- Norm bound along $C = A \cap B$ for $A \subseteq^* B$:
$\left\|\sum_{j=0}^{m-1} y_{c_j}^*\right\| \le H_m$. -/
theorem norm_constructionPartialSum_inter_le (𝕜 : Type*) [RCLike 𝕜]
    (A B : InfNatSubsets) (hAB : AlmostSubset A.1 B.1) (m : ℕ) :
    ‖constructionPartialSum 𝕜 ⟨A.1 ∩ B.1, hAB.inter_infinite A.2⟩ m‖ ≤ harmonicPartial m :=
  le_of_eq (norm_constructionPartialSum ⟨A.1 ∩ B.1, hAB.inter_infinite A.2⟩ m)

private lemma harmonicPartial_eq_sum (k : ℕ) :
    harmonicPartial k = ∑ j ∈ Finset.range k, 1 / ((j + 1 : ℕ) : ℝ) := by
  let U : InfNatSubsets := ⟨Set.univ, Set.infinite_univ⟩
  have h1 : (harmonicPartial k : ℝ) = constructionPartialSum ℝ U k (lp.single 1 U 1) :=
    (constructionPartialSum_apply_single_self U k).symm
  rw [h1, constructionPartialSum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [constructionSeq_apply_single, coeffReal_nth, RCLike.ofReal_real_eq_id, id_eq]

/-- Lower bound on the pairing with $e_A$ along $C = A \cap B$ for $A \subseteq^* B$:
$H_{m+d} - H_d \le \mathrm{Re}\left(\sum_{j=0}^{m-1} y_{c_j}^*(e_A)\right)$ where
$d = |A \setminus B|$. -/
theorem harmonicPartial_sub_le_re_constructionPartialSum_inter_single (𝕜 : Type*) [RCLike 𝕜]
    (A B : InfNatSubsets) (hAB : AlmostSubset A.1 B.1) (m : ℕ) :
    harmonicPartial (m + (A.1 \ B.1).ncard) - harmonicPartial (A.1 \ B.1).ncard ≤
      RCLike.re (constructionPartialSum 𝕜 ⟨A.1 ∩ B.1, hAB.inter_infinite A.2⟩ m
        (lp.single 1 A 1)) := by
  classical
  let d : ℕ := (A.1 \ B.1).ncard
  have hshift : harmonicPartial (m + d) - harmonicPartial d =
      ∑ j ∈ Finset.range m, 1 / (((j + d) + 1 : ℕ) : ℝ) := by
    have hadd : m + d = d + m := Nat.add_comm m d
    rw [hadd, harmonicPartial_eq_sum (d + m), harmonicPartial_eq_sum d,
      Finset.sum_range_add, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring_nf
  obtain ⟨C, hC⟩ : ∃ C : InfNatSubsets, C.1 = A.1 ∩ B.1 :=
    ⟨⟨A.1 ∩ B.1, hAB.inter_infinite A.2⟩, rfl⟩
  have hre : RCLike.re (constructionPartialSum 𝕜 C m (lp.single 1 A 1)) =
      ∑ j ∈ Finset.range m, coeffReal (Nat.nth (· ∈ C.1) j) A := by
    rw [constructionPartialSum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [constructionSeq_apply_single, RCLike.ofReal_re]
  have hgoal : harmonicPartial (m + d) - harmonicPartial d ≤
      RCLike.re (constructionPartialSum 𝕜 C m (lp.single 1 A 1)) := by
    rw [hshift, hre]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsubA : C.1 ⊆ A.1 := hC ▸ Set.inter_subset_left
    have hcA : Nat.nth (· ∈ C.1) j ∈ A.1 := hsubA (Nat.nth_mem_of_infinite C.2 j)
    rw [coeffReal_of_mem hcA]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hcnt : @Nat.count (· ∈ A.1) (Classical.decPred _) (Nat.nth (· ∈ C.1) j) ≤ j + d := by
      simpa [hC, d] using count_nth_inter_le_add_ncard A B hAB j
    exact_mod_cast Nat.add_le_add_right hcnt 1
  have hC_eq : C = ⟨A.1 ∩ B.1, hAB.inter_infinite A.2⟩ := Subtype.ext hC
  rwa [hC_eq] at hgoal

private lemma subseqSummabilityDomain_le_of_subset {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (y : ℕ → StrongDual 𝕜 E)
    {C B : InfNatSubsets} (hCB : C.1 ⊆ B.1) :
    subseqSummabilityDomain y B ≤ subseqSummabilityDomain y C := by
  classical
  intro x hxB
  rw [mem_subseqSummabilityDomain_iff] at hxB ⊢
  let ψ : ℕ → ℕ := fun j ↦ @Nat.count (· ∈ B.1) (Classical.decPred _) (Nat.nth (· ∈ C.1) j)
  have hψ_strict : StrictMono ψ := by
    intro j₁ j₂ hj
    have hlt : Nat.nth (· ∈ C.1) j₁ < Nat.nth (· ∈ C.1) j₂ := Nat.nth_strictMono C.2 hj
    have hmem₁ : Nat.nth (· ∈ C.1) j₁ ∈ B.1 := hCB (Nat.nth_mem_of_infinite C.2 j₁)
    have hsucc : @Nat.count (· ∈ B.1) (Classical.decPred _) (Nat.nth (· ∈ C.1) j₁ + 1) =
        @Nat.count (· ∈ B.1) (Classical.decPred _) (Nat.nth (· ∈ C.1) j₁) + 1 := by
      rw [Nat.count_succ, ite_eq_left_iff.mpr fun h ↦ absurd hmem₁ h]
    have hle := @Nat.count_monotone (· ∈ B.1) (Classical.decPred _)
      (Nat.nth (· ∈ C.1) j₁ + 1) (Nat.nth (· ∈ C.1) j₂) (Nat.succ_le_of_lt hlt)
    dsimp only [ψ]
    omega
  have hcomp : Summable (fun j : ℕ ↦ ‖y (Nat.nth (· ∈ B.1) (ψ j)) x‖) :=
    hxB.comp_injective hψ_strict.injective
  refine hcomp.congr fun j ↦ ?_
  have hmem : Nat.nth (· ∈ C.1) j ∈ B.1 := hCB (Nat.nth_mem_of_infinite C.2 j)
  rw [Nat.nth_count hmem]

private noncomputable def scaledPartialSum (𝕜 : Type*) [RCLike 𝕜]
    (C : InfNatSubsets) (m : ℕ) :
    StrongDual 𝕜 (lp (fun _ : InfNatSubsets ↦ 𝕜) 1) :=
  (1 / (harmonicPartial (m + 1) : 𝕜)) • constructionPartialSum 𝕜 C (m + 1)

private lemma norm_scaledPartialSum_le_one (𝕜 : Type*) [RCLike 𝕜]
    (C : InfNatSubsets) (m : ℕ) :
    ‖scaledPartialSum 𝕜 C m‖ ≤ 1 := by
  have hpos : 0 < harmonicPartial (m + 1) := harmonicPartial_succ_pos m
  dsimp only [scaledPartialSum]
  rw [norm_smul, norm_div, norm_one, RCLike.norm_ofReal, abs_of_pos hpos,
    norm_constructionPartialSum]
  exact le_of_eq (one_div_mul_cancel (ne_of_gt hpos))

private lemma tendsto_scaledPartialSum_single_inter (𝕜 : Type*) [RCLike 𝕜]
    {A B C : InfNatSubsets} (hAB : AlmostSubset A.1 B.1) (hC : C.1 = A.1 ∩ B.1) :
    Tendsto
      (fun m : ℕ ↦
        ‖(scaledPartialSum 𝕜 C m)
          (lp.single (E := fun _ : InfNatSubsets ↦ 𝕜) 1 A (1 : 𝕜))‖)
      atTop (𝓝 1) := by
  have hC_eq : C = ⟨A.1 ∩ B.1, hAB.inter_infinite A.2⟩ := Subtype.ext hC
  let d : ℕ := (A.1 \ B.1).ncard
  let x₀ : lp (fun _ : InfNatSubsets ↦ 𝕜) 1 := lp.single 1 A 1
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀, lp.norm_single]
  have hupper : ∀ m : ℕ, ‖scaledPartialSum 𝕜 C m x₀‖ ≤ 1 := fun m ↦ by
    calc
      ‖scaledPartialSum 𝕜 C m x₀‖ ≤ ‖scaledPartialSum 𝕜 C m‖ * ‖x₀‖ :=
        ContinuousLinearMap.le_opNorm (scaledPartialSum 𝕜 C m) x₀
      _ ≤ 1 * 1 := by
        rw [hx₀_norm]
        exact mul_le_mul_of_nonneg_right (norm_scaledPartialSum_le_one 𝕜 C m) zero_le_one
      _ = 1 := one_mul 1
  have hlower : ∀ m : ℕ,
      1 - harmonicPartial d / harmonicPartial (m + 1) ≤ ‖scaledPartialSum 𝕜 C m x₀‖ := by
    intro m
    have hpos : 0 < harmonicPartial (m + 1) := harmonicPartial_succ_pos m
    have hmono : harmonicPartial (m + 1) ≤ harmonicPartial (m + 1 + d) := by
      rw [harmonicPartial_eq_sum (m + 1), harmonicPartial_eq_sum (m + 1 + d)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right _ _))
        (fun _ _ _ ↦ by positivity)
    have hre_bound : harmonicPartial (m + 1 + d) - harmonicPartial d ≤
        RCLike.re (constructionPartialSum 𝕜 C (m + 1) x₀) := by
      rw [hC_eq]
      exact harmonicPartial_sub_le_re_constructionPartialSum_inter_single 𝕜 A B hAB (m + 1)
    have hre_v : RCLike.re (scaledPartialSum 𝕜 C m x₀) =
        RCLike.re (constructionPartialSum 𝕜 C (m + 1) x₀) / harmonicPartial (m + 1) := by
      dsimp only [scaledPartialSum]
      rw [smul_apply, smul_eq_mul, one_div, ← RCLike.ofReal_inv,
        RCLike.re_ofReal_mul, inv_mul_eq_div]
    calc
      1 - harmonicPartial d / harmonicPartial (m + 1)
          = (harmonicPartial (m + 1) - harmonicPartial d) / harmonicPartial (m + 1) := by
        rw [sub_div, div_self (ne_of_gt hpos)]
      _ ≤ (harmonicPartial (m + 1 + d) - harmonicPartial d) / harmonicPartial (m + 1) :=
        div_le_div_of_nonneg_right (sub_le_sub_right hmono _) hpos.le
      _ ≤ RCLike.re (constructionPartialSum 𝕜 C (m + 1) x₀) / harmonicPartial (m + 1) :=
        div_le_div_of_nonneg_right hre_bound hpos.le
      _ = RCLike.re (scaledPartialSum 𝕜 C m x₀) := hre_v.symm
      _ ≤ ‖scaledPartialSum 𝕜 C m x₀‖ := RCLike.re_le_norm _
  have hlim_low : Tendsto (fun m : ℕ ↦ 1 - harmonicPartial d / harmonicPartial (m + 1))
      atTop (𝓝 1) := by
    have hdiv0 : Tendsto (fun m : ℕ ↦ harmonicPartial d / harmonicPartial (m + 1))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_harmonicPartial_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using tendsto_const_nhds.sub hdiv0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_low tendsto_const_nhds hlower hupper

private lemma tendsto_scaledPartialSum_mem_domain (𝕜 : Type*) [RCLike 𝕜]
    (C : InfNatSubsets) {x : lp (fun _ : InfNatSubsets ↦ 𝕜) 1}
    (hx : x ∈ subseqSummabilityDomain (constructionSeq 𝕜) C) :
    Tendsto (fun m : ℕ ↦ ‖scaledPartialSum 𝕜 C m x‖) atTop (𝓝 0) := by
  rw [mem_subseqSummabilityDomain_iff] at hx
  let M : ℝ := ∑' j : ℕ, ‖constructionSeq 𝕜 (Nat.nth (· ∈ C.1) j) x‖
  have hlim : Tendsto (fun m : ℕ ↦ M / harmonicPartial (m + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_harmonicPartial_atTop.comp (tendsto_add_atTop_nat 1))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hlim
  have hpos : 0 < harmonicPartial (m + 1) := harmonicPartial_succ_pos m
  dsimp only [scaledPartialSum]
  rw [smul_apply, smul_eq_mul, norm_mul, norm_div, norm_one,
    RCLike.norm_ofReal, abs_of_pos hpos, one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  calc
    ‖constructionPartialSum 𝕜 C (m + 1) x‖
        ≤ ∑ j ∈ Finset.range (m + 1), ‖constructionSeq 𝕜 (Nat.nth (· ∈ C.1) j) x‖ := by
      rw [constructionPartialSum_apply]
      exact norm_sum_le _ _
    _ ≤ M := hx.sum_le_tsum (Finset.range (m + 1)) (fun _ _ ↦ norm_nonneg _)

private lemma infDist_single_inter_eq_one (𝕜 : Type*) [RCLike 𝕜]
    {A B C : InfNatSubsets} (hAB : AlmostSubset A.1 B.1) (hC : C.1 = A.1 ∩ B.1) :
    Metric.infDist (lp.single (E := fun _ : InfNatSubsets ↦ 𝕜) 1 A (1 : 𝕜))
      (subseqSummabilityDomain (constructionSeq 𝕜) C :
        Set (lp (fun _ : InfNatSubsets ↦ 𝕜) 1)) = 1 :=
  infDist_eq_one_of_norm_functional_tendsto
    (by simp [lp.norm_single])
    (subseqSummabilityDomain (constructionSeq 𝕜) C)
    (scaledPartialSum 𝕜 C)
    (norm_scaledPartialSum_le_one 𝕜 C)
    (tendsto_scaledPartialSum_single_inter 𝕜 hAB hC)
    (fun _ hx ↦ tendsto_scaledPartialSum_mem_domain 𝕜 C hx)

/-- Harmonic obstruction under almost inclusion: whenever $A \subseteq^* B$ in
$[\mathbb{N}]^\infty$, $\mathrm{dist}(e_A, D_B(y^*)) = 1$. -/
theorem infDist_single_subseqSummabilityDomain_of_almostSubset (𝕜 : Type*) [RCLike 𝕜]
    {A B : InfNatSubsets} (hAB : AlmostSubset A.1 B.1) :
    Metric.infDist (lp.single (E := fun _ : InfNatSubsets ↦ 𝕜) 1 A (1 : 𝕜))
      (subseqSummabilityDomain (constructionSeq 𝕜) B :
        Set (lp (fun _ : InfNatSubsets ↦ 𝕜) 1)) = 1 := by
  obtain ⟨C, hC⟩ : ∃ C : InfNatSubsets, C.1 = A.1 ∩ B.1 :=
    ⟨⟨A.1 ∩ B.1, hAB.inter_infinite A.2⟩, rfl⟩
  let x₀ : lp (fun _ : InfNatSubsets ↦ 𝕜) 1 := lp.single 1 A 1
  have hle_B : Metric.infDist x₀
      (subseqSummabilityDomain (constructionSeq 𝕜) B :
        Set (lp (fun _ : InfNatSubsets ↦ 𝕜) 1)) ≤ 1 := by
    calc
      Metric.infDist x₀
          (subseqSummabilityDomain (constructionSeq 𝕜) B :
            Set (lp (fun _ : InfNatSubsets ↦ 𝕜) 1))
          ≤ dist x₀ 0 :=
        Metric.infDist_le_dist_of_mem (subseqSummabilityDomain (constructionSeq 𝕜) B).zero_mem
      _ = ‖x₀‖ := dist_zero_right x₀
      _ = 1 := by simp [x₀, lp.norm_single]
  have hCB : C.1 ⊆ B.1 := by
    rw [hC]
    exact Set.inter_subset_right
  have hC_le_B : Metric.infDist x₀
      (subseqSummabilityDomain (constructionSeq 𝕜) C :
        Set (lp (fun _ : InfNatSubsets ↦ 𝕜) 1)) ≤
      Metric.infDist x₀
        (subseqSummabilityDomain (constructionSeq 𝕜) B :
          Set (lp (fun _ : InfNatSubsets ↦ 𝕜) 1)) :=
    Metric.infDist_le_infDist_of_subset
      (subseqSummabilityDomain_le_of_subset (constructionSeq 𝕜) hCB)
      ⟨0, (subseqSummabilityDomain (constructionSeq 𝕜) B).zero_mem⟩
  rw [infDist_single_inter_eq_one 𝕜 hAB hC] at hC_le_B
  exact le_antisymm hle_B hC_le_B

end CoinitialObstruction

end Papers.arxiv_2609_17432

end
