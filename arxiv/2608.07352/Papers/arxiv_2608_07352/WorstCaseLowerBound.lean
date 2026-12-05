module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadley Black, Geelon So, "Learning
   Nearest-Neighbor Maps from Adaptive Queries", arXiv:2608.07352,
   https://arxiv.org/abs/2608.07352. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07352.SegmentLowerBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Worst-Case Normed-Space Lower Bounds

This module proves the general normed-space minimax lower bounds from Sections 1.1 and 2.2 of
arXiv:2608.07352:

* `characterization_lower_bound` (Theorem `thm:characterization`, bullet 2): for every nontrivial
  finite-dimensional normed space $E$ and $n \ge 2$, there is a compact domain $K \subset E$ on
  which any randomized adaptive algorithm that almost surely recovers every $n$-point hidden set
  must make at least $\lfloor n / 2 \rfloor \cdot (\kappa - 1)$ queries.
* `worst_case_lower_bound` (Theorem `thm:worst-case-lower-bound`): for every finite-dimensional
  normed space $E$ with $\kappa \ge 2$ and $n \ge 2$, there is a compact domain $K \subset E$
  (independent of $p$) on which any measurable randomized adaptive algorithm that recovers every
  $n$-point hidden set with probability $p \in (1/2, 1]$ must make at least $n \kappa / 165$
  queries.
* `worst_case_lower_bound_of_pos_prob`: companion bound for arbitrary positive success probability
  $p \in (0, 1]$ yielding $(p / 30) \cdot n \kappa$ queries.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2608_07352

section KissingGadget

/-- Uncurrying a family of measurable maps indexed by a countable discrete space is measurable. -/
private theorem measurable_uncurry_discrete' {Θ Q E' : Type*} [Countable Θ]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace Q] [MeasurableSpace E']
    {o : Θ → Q → E'} (ho : ∀ θ, Measurable (o θ)) : Measurable (Function.uncurry o) := by
  intro s hs
  have heq : Function.uncurry o ⁻¹' s = ⋃ θ : Θ, ({θ} : Set Θ) ×ˢ (o θ ⁻¹' s) := by
    ext ⟨θ, q⟩
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun θ ↦ MeasurableSet.of_discrete.prod (ho θ hs)

/-- Any map out of a finite subset of a Hausdorff Borel space is measurable. -/
private theorem measurable_of_finite_subtype {E' : Type*} [TopologicalSpace E'] [T2Space E']
    [MeasurableSpace E'] [BorelSpace E'] {K : Set E'} (hK : K.Finite) (f : K → E') :
    Measurable f := by
  intro s _
  have _ : Finite K := Set.finite_coe_iff.mpr hK
  have hfin : (f ⁻¹' s).Finite := Set.toFinite _
  have heq : f ⁻¹' s = ⋃ x ∈ hfin.toFinset, ({x} : Set K) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_singleton_iff, hfin.mem_toFinset]
    exact ⟨fun h ↦ ⟨x, h, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy⟩
  rw [heq]
  refine MeasurableSet.biUnion (Finset.countable_toSet _) fun x _ ↦ ?_
  have hsing : ({x} : Set K) = Subtype.val ⁻¹' ({(x : E')} : Set E') := by
    ext y
    simp [Subtype.ext_iff]
  rw [hsing]
  exact measurable_subtype_coe isClosed_singleton.measurableSet

/-- Elementary binomial-term bound for small `κ ≥ 2`: whenever `k ≥ 1` and `5 * M ≤ k`,
`C(M + k, k) * (1 / 2) ^ k ≤ 1 / 2`. -/
private theorem choose_add_mul_half_pow_le_half {M k : ℕ} (hk : 1 ≤ k) (hMk : 5 * M ≤ k) :
    (Nat.choose (M + k) k : ℝ) * ((1 : ℝ) / 2) ^ k ≤ 1 / 2 := by
  by_cases hM : M = 0
  · subst hM
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul]
    have hpow : ((1 : ℝ) / 2) ^ k ≤ ((1 : ℝ) / 2) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    simpa using hpow
  · have hMpos : 1 ≤ M := Nat.pos_of_ne_zero hM
    have hbinom : (Nat.choose (M + k) M : ℝ) * ((1 : ℝ) / 4) ^ M ≤ ((5 : ℝ) / 4) ^ (M + k) := by
      have hexp := add_pow ((1 : ℝ) / 4) (1 : ℝ) (M + k)
      have hmem : M ∈ Finset.range (M + k + 1) := Finset.mem_range.mpr (by omega)
      have hterm := Finset.single_le_sum
        (f := fun j ↦ ((1 : ℝ) / 4) ^ j * (1 : ℝ) ^ (M + k - j) * (Nat.choose (M + k) j : ℝ))
        (fun j _ ↦ by positivity) hmem
      have hval : ((1 : ℝ) / 4 + 1) ^ (M + k) = ((5 : ℝ) / 4) ^ (M + k) := by norm_num
      rw [hval] at hexp
      rw [hexp]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hterm
    have hsymm : Nat.choose (M + k) k = Nat.choose (M + k) M := by
      rw [Nat.add_comm M k, Nat.choose_symm_add, Nat.add_comm k M]
    have hstep1 :
        (Nat.choose (M + k) k : ℝ) * ((1 : ℝ) / 2) ^ k ≤ (5 : ℝ) ^ M * ((5 : ℝ) / 8) ^ k := by
      rw [hsymm]
      have hch : (Nat.choose (M + k) M : ℝ) ≤ ((5 : ℝ) / 4) ^ (M + k) * (4 : ℝ) ^ M := by
        have h1 := mul_le_mul_of_nonneg_right hbinom (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ M)
        have hcancel : ((1 : ℝ) / 4) ^ M * (4 : ℝ) ^ M = 1 := by
          rw [← mul_pow]; norm_num
        calc
          (Nat.choose (M + k) M : ℝ)
              = (Nat.choose (M + k) M : ℝ) * (((1 : ℝ) / 4) ^ M * (4 : ℝ) ^ M) := by
                  rw [hcancel, mul_one]
          _ = ((Nat.choose (M + k) M : ℝ) * ((1 : ℝ) / 4) ^ M) * (4 : ℝ) ^ M := by ring
          _ ≤ ((5 : ℝ) / 4) ^ (M + k) * (4 : ℝ) ^ M := h1
      calc
        (Nat.choose (M + k) M : ℝ) * ((1 : ℝ) / 2) ^ k
            ≤ (((5 : ℝ) / 4) ^ (M + k) * (4 : ℝ) ^ M) * ((1 : ℝ) / 2) ^ k :=
              mul_le_mul_of_nonneg_right hch (by positivity)
        _ = (5 : ℝ) ^ M * ((5 : ℝ) / 8) ^ k := by
              rw [pow_add]
              have hA : ((5 : ℝ) / 4) ^ M * (4 : ℝ) ^ M = (5 : ℝ) ^ M := by
                rw [← mul_pow]; norm_num
              have hB : ((5 : ℝ) / 4) ^ k * ((1 : ℝ) / 2) ^ k = ((5 : ℝ) / 8) ^ k := by
                rw [← mul_pow]; norm_num
              calc
                (((5 : ℝ) / 4) ^ M * ((5 : ℝ) / 4) ^ k * (4 : ℝ) ^ M) * ((1 : ℝ) / 2) ^ k
                    = (((5 : ℝ) / 4) ^ M * (4 : ℝ) ^ M) *
                        (((5 : ℝ) / 4) ^ k * ((1 : ℝ) / 2) ^ k) := by ring
                _ = (5 : ℝ) ^ M * ((5 : ℝ) / 8) ^ k := by rw [hA, hB]
    have hpow_k : ((5 : ℝ) / 8) ^ k ≤ ((5 : ℝ) / 8) ^ (5 * M) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hMk
    have hbase : (5 : ℝ) * ((5 : ℝ) / 8) ^ 5 ≤ 1 / 2 := by norm_num
    calc
      (Nat.choose (M + k) k : ℝ) * ((1 : ℝ) / 2) ^ k
          ≤ (5 : ℝ) ^ M * ((5 : ℝ) / 8) ^ k := hstep1
      _ ≤ (5 : ℝ) ^ M * ((5 : ℝ) / 8) ^ (5 * M) :=
            mul_le_mul_of_nonneg_left hpow_k (by positivity)
      _ = ((5 : ℝ) * ((5 : ℝ) / 8) ^ 5) ^ M := by rw [pow_mul, ← mul_pow]
      _ ≤ ((1 : ℝ) / 2) ^ M := pow_le_pow_left₀ (by positivity) hbase M
      _ ≤ ((1 : ℝ) / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hMpos
      _ = 1 / 2 := pow_one _

/-- If `p ≤ 1`, `0 ≤ x`, `1 ≤ k`, and `p ≤ x ^ k`, then `p ≤ x`. -/
private theorem le_of_le_pow_of_le_one {p x : ℝ} {k : ℕ} (hp1 : p ≤ 1) (hx : 0 ≤ x)
    (hk : 1 ≤ k) (hpx : p ≤ x ^ k) : p ≤ x := by
  by_contra hlt
  push Not at hlt
  have hx1 : x ≤ 1 := hlt.le.trans hp1
  have hpow : x ^ k ≤ x := by
    simpa using pow_le_pow_of_le_one hx hx1 hk
  linarith

/-- Compact multi-block kissing-packing domain `K_n` (Section 2.2 of arXiv:2608.07352). -/
private structure KissingGadgetData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) where
  k : ℕ
  hk : k = n / 2
  hk_pos : 1 ≤ k
  U : Finset E
  hU_kiss : IsKissingConfig (U : Set E)
  hU_card : U.card = kissingNumber E
  v : Fin k → E
  hv_sep : ∀ i j : Fin k, i ≠ j → 5 ≤ ‖v i - v j‖
  vExtra : E
  hvExtra_sep : ∀ i : Fin k, 5 ≤ ‖vExtra - v i‖
  K : Set E
  hK_nonempty : K.Nonempty
  hK_finite : K.Finite
  hK_compact : IsCompact K
  Hseq : (Fin k → U) → FinSeq E
  hH_sub : ∀ u, (Hseq u).toSet ⊆ K
  hH_card : ∀ u, (Hseq u).toSet.ncard = n
  hH_inj : Function.Injective (fun u ↦ (Hseq u).toSet)
  baseOracle : K → E
  blockOf : K → Option (Fin k)
  Hits : Fin k → K → U → Prop
  decHits : ∀ i q a, Decidable (Hits i q a)
  hitAns : Fin k → U → E
  hHitCard : ∀ i q, blockOf q = some i → (Finset.univ.filter fun a : U ↦ Hits i q a).card ≤ 1
  hOracle_nn : ∀ u,
    let _ := decHits
    IsNearestNeighborMap K (Hseq u).toSet (blockOracle baseOracle blockOf Hits hitAns u)

section KissingGadgetBuild

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def buildKissingGadget (hκ : 2 ≤ kissingNumber E) {n : ℕ} (hn : 2 ≤ n) :
    KissingGadgetData E n := by
  classical
  let hEx := exists_finset_isKissingConfig_card_eq (E := E)
  let U : Finset E := hEx.choose
  have hU_kiss : IsKissingConfig (U : Set E) := hEx.choose_spec.1
  have hU_k := isKissingConfig_iff.mp hU_kiss
  have hU_card : U.card = kissingNumber E := hEx.choose_spec.2
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  let e : E := hUne.choose
  have heU : e ∈ U := hUne.choose_spec
  have he_norm : ‖e‖ = 1 := hU_k.1 e heU
  let k : ℕ := n / 2
  have hk_pos : 1 ≤ k := by omega
  let v : Fin k → E := fun i ↦ (5 * (i.val : ℝ)) • e
  let vExtra : E := (5 * (k : ℝ)) • e
  have hv_sep : ∀ i j : Fin k, i ≠ j → 5 ≤ ‖v i - v j‖ := fun i j hne ↦ by
    have hsub : v i - v j = (5 * ((i.val : ℝ) - (j.val : ℝ))) • e := by
      dsimp only [v]
      rw [← sub_smul]
      congr 1; ring
    rw [hsub, norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num)]
    have hdiff : (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    linarith
  have hvExtra_sep : ∀ i : Fin k, 5 ≤ ‖vExtra - v i‖ := fun i ↦ by
    have hsub : vExtra - v i = (5 * ((k : ℝ) - (i.val : ℝ))) • e := by
      dsimp only [vExtra, v]
      rw [← sub_smul]
      congr 1; ring
    have hge1 : (1 : ℝ) ≤ (k : ℝ) - (i.val : ℝ) := by
      have : i.val + 1 ≤ k := i.isLt
      have : (i.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    rw [hsub, norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  let K₀ : Finset E := insert 0 U
  have hK₀_norm : ∀ w ∈ K₀, ‖w‖ ≤ 1 := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with rfl | hwU
    · simp
    · exact (hU_k.1 w hwU).le
  let Kblocks : Finset E := Finset.univ.biUnion fun i : Fin k ↦ K₀.image (v i + ·)
  let Kfin : Finset E := if n % 2 = 0 then Kblocks else insert vExtra Kblocks
  let K : Set E := (Kfin : Set E)
  have hK_nonempty : K.Nonempty := by
    refine ⟨v ⟨0, by omega⟩, ?_⟩
    have hmem : v ⟨0, by omega⟩ ∈ Kblocks := by
      refine Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
      exact Finset.mem_image.mpr ⟨0, Finset.mem_insert_self 0 U, add_zero _⟩
    dsimp only [K, Kfin]
    split_ifs
    · exact hmem
    · exact Finset.mem_insert_of_mem hmem
  have hblock_disj : ∀ (i j : Fin k) (w₁ w₂ : E), w₁ ∈ K₀ → w₂ ∈ K₀ →
      v i + w₁ = v j + w₂ → i = j ∧ w₁ = w₂ := by
    intro i j w₁ w₂ hw₁ hw₂ heq
    have hij : i = j := by
      by_contra hne
      have hsep := hv_sep i j hne
      have hsub : v i - v j = w₂ - w₁ := by
        have := congrArg (· - v j - w₁) heq
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      have hle : ‖w₂ - w₁‖ ≤ 2 := by
        calc
          ‖w₂ - w₁‖ ≤ ‖w₂‖ + ‖w₁‖ := norm_sub_le w₂ w₁
          _ ≤ 1 + 1 := add_le_add (hK₀_norm w₂ hw₂) (hK₀_norm w₁ hw₁)
          _ = 2 := by norm_num
      rw [hsub] at hsep
      linarith
    subst hij
    exact ⟨rfl, add_left_cancel heq⟩
  have hvExtra_not_block : ∀ (i : Fin k) (w : E), w ∈ K₀ → vExtra ≠ v i + w := by
    intro i w hw heq
    have hsep := hvExtra_sep i
    have hsub : vExtra - v i = w := by rw [heq]; abel
    have hle := hK₀_norm w hw
    rw [hsub] at hsep
    linarith
  let Hblocks : (Fin k → U) → FinSeq E := fun u ↦
    FinSeq.append ⟨k, v⟩ ⟨k, fun i ↦ v i + (u i).val⟩
  let Hseq : (Fin k → U) → FinSeq E := fun u ↦
    if n % 2 = 0 then Hblocks u else FinSeq.append (FinSeq.singleton vExtra) (Hblocks u)
  have hHblocks_set : ∀ u, (Hblocks u).toSet =
      Set.range v ∪ Set.range (fun i : Fin k ↦ v i + (u i).val) := fun u ↦ by
    ext x
    rw [show (Hblocks u).toSet = (FinSeq.append ⟨k, v⟩ ⟨k, fun i ↦ v i + (u i).val⟩).toSet from rfl,
      FinSeq.mem_toSet_append]
    simp only [FinSeq.mem_toSet_iff, mem_union, mem_range]
  have hH_sub : ∀ u, (Hseq u).toSet ⊆ K := fun u x hx ↦ by
    have hmem_blocks : ∀ y ∈ (Hblocks u).toSet, y ∈ Kblocks := by
      intro y hy
      rw [hHblocks_set] at hy
      rcases hy with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨0, Finset.mem_insert_self 0 U, add_zero _⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨(u i).val, Finset.mem_insert_of_mem (u i).property, rfl⟩⟩
    dsimp only [Hseq, K, Kfin] at hx ⊢
    split_ifs at hx ⊢
    · exact hmem_blocks x hx
    · rcases FinSeq.mem_toSet_append.mp hx with h1 | h2
      · rw [FinSeq.toSet_singleton, Set.mem_singleton_iff] at h1
        exact h1 ▸ Finset.mem_insert_self vExtra Kblocks
      · exact Finset.mem_insert_of_mem (hmem_blocks x h2)
  have hHblocks_card : ∀ u, (Hblocks u).toSet.ncard = 2 * k := fun u ↦ by
    rw [hHblocks_set]
    have hinj1 : Function.Injective v := fun i j h ↦
      (hblock_disj i j 0 0 (Finset.mem_insert_self 0 U) (Finset.mem_insert_self 0 U)
        (by simpa using h)).1
    have hinj2 : Function.Injective (fun i : Fin k ↦ v i + (u i).val) := fun i j h ↦
      (hblock_disj i j _ _ (Finset.mem_insert_of_mem (u i).property)
        (Finset.mem_insert_of_mem (u j).property) h).1
    have hdisj : Disjoint (Set.range v) (Set.range fun i : Fin k ↦ v i + (u i).val) := by
      rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      have h0 := (hblock_disj i j 0 (u j).val (Finset.mem_insert_self 0 U)
        (Finset.mem_insert_of_mem (u j).property) (by simpa using hj.symm)).2
      have hnorm := hU_k.1 (u j).val (u j).property
      rw [← h0, norm_zero] at hnorm
      norm_num at hnorm
    rw [Set.ncard_union_eq hdisj (Set.finite_range _) (Set.finite_range _),
      Set.ncard_range_of_injective hinj1, Set.ncard_range_of_injective hinj2,
      Nat.card_fin]
    omega
  have hH_card : ∀ u, (Hseq u).toSet.ncard = n := fun u ↦ by
    dsimp only [Hseq]
    split_ifs with hpar
    · rw [hHblocks_card u]; omega
    · have hnotmem : vExtra ∉ (Hblocks u).toSet := by
        rw [hHblocks_set]
        rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · exact hvExtra_not_block i 0 (Finset.mem_insert_self 0 U) (by simpa using hi.symm)
        · exact hvExtra_not_block i (u i).val (Finset.mem_insert_of_mem (u i).property) hi.symm
      have heq : (FinSeq.append (FinSeq.singleton vExtra) (Hblocks u)).toSet =
          insert vExtra (Hblocks u).toSet := by
        ext x
        simp [FinSeq.mem_toSet_append, FinSeq.toSet_singleton]
      rw [heq, Set.ncard_insert_of_notMem hnotmem (Hblocks u).toSet_finite, hHblocks_card u]
      omega
  have hH_inj : Function.Injective (fun u ↦ (Hseq u).toSet) := fun u₁ u₂ heq ↦ by
    dsimp only at heq
    funext i
    have hmem : v i + (u₁ i).val ∈ (Hseq u₂).toSet := by
      rw [← heq]
      dsimp only [Hseq]
      split_ifs
      · rw [hHblocks_set]; exact Or.inr ⟨i, rfl⟩
      · exact FinSeq.mem_toSet_append.mpr (Or.inr (by rw [hHblocks_set]; exact Or.inr ⟨i, rfl⟩))
    have hmem_blk : v i + (u₁ i).val ∈ (Hblocks u₂).toSet := by
      dsimp only [Hseq] at hmem
      split_ifs at hmem
      · exact hmem
      · rcases FinSeq.mem_toSet_append.mp hmem with h1 | h2
        · rw [FinSeq.toSet_singleton, Set.mem_singleton_iff] at h1
          exact (hvExtra_not_block i (u₁ i).val
            (Finset.mem_insert_of_mem (u₁ i).property) h1.symm).elim
        · exact h2
    rw [hHblocks_set] at hmem_blk
    rcases hmem_blk with ⟨j, hj⟩ | ⟨j, hj⟩
    · have h0 := (hblock_disj i j (u₁ i).val 0 (Finset.mem_insert_of_mem (u₁ i).property)
        (Finset.mem_insert_self 0 U) (by simpa using hj.symm)).2
      have hnorm := hU_k.1 (u₁ i).val (u₁ i).property
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    · have hpair := hblock_disj i j (u₁ i).val (u₂ j).val
        (Finset.mem_insert_of_mem (u₁ i).property)
        (Finset.mem_insert_of_mem (u₂ j).property) hj.symm
      rcases hpair with ⟨rfl, hw⟩
      exact Subtype.ext hw
  let blockOf : K → Option (Fin k) := fun q ↦
    if h : ∃ i : Fin k, (q : E) - v i ∈ K₀ then some (Classical.choose h) else none
  let baseOracle : K → E := fun q ↦
    match blockOf q with
    | none => vExtra
    | some i => v i
  let Hits : Fin k → K → U → Prop := fun i q a ↦ (q : E) = v i + a.val
  let hitAns : Fin k → U → E := fun i a ↦ v i + a.val
  have hblockOf_some : ∀ (q : K) (i : Fin k), blockOf q = some i ↔ (q : E) - v i ∈ K₀ := by
    intro q i
    constructor
    · intro h
      dsimp only [blockOf] at h
      split_ifs at h with hex
      · rw [← Option.some.inj h]
        exact Classical.choose_spec hex
    · intro hi
      have hex : ∃ j : Fin k, (q : E) - v j ∈ K₀ := ⟨i, hi⟩
      dsimp only [blockOf]
      simp only [hex, ↓reduceDIte]
      congr 1
      have hj := Classical.choose_spec hex
      have heq : v (Classical.choose hex) + ((q : E) - v (Classical.choose hex)) =
          v i + ((q : E) - v i) := by abel
      exact (hblock_disj _ _ _ _ hj hi heq).1
  have hHitCard : ∀ i q, blockOf q = some i →
      (Finset.univ.filter fun a : U ↦ Hits i q a).card ≤ 1 := by
    intro i q _
    refine Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ ↦ ?_
    have h1 : (q : E) = v i + a₁.val := (Finset.mem_filter.mp ha₁).2
    have h2 : (q : E) = v i + a₂.val := (Finset.mem_filter.mp ha₂).2
    exact Subtype.ext (add_left_cancel (h1.symm.trans h2))
  have hOracle_nn : ∀ u,
      IsNearestNeighborMap K (Hseq u).toSet (blockOracle baseOracle blockOf Hits hitAns u) := by
    intro u
    refine isNearestNeighborMap_iff_norm.mpr fun q ↦ ?_
    have hv_in : ∀ i : Fin k, v i ∈ (Hseq u).toSet := fun i ↦ by
      dsimp only [Hseq]
      split_ifs
      · rw [hHblocks_set]; exact Or.inl ⟨i, rfl⟩
      · exact FinSeq.mem_toSet_append.mpr (Or.inr (by rw [hHblocks_set]; exact Or.inl ⟨i, rfl⟩))
    have hvu_in : ∀ i : Fin k, v i + (u i).val ∈ (Hseq u).toSet := fun i ↦ by
      dsimp only [Hseq]
      split_ifs
      · rw [hHblocks_set]; exact Or.inr ⟨i, rfl⟩
      · exact FinSeq.mem_toSet_append.mpr (Or.inr (by rw [hHblocks_set]; exact Or.inr ⟨i, rfl⟩))
    cases hbq : blockOf q with
    | none =>
      have hqK : (q : E) ∈ Kfin := q.property
      have hnot_blk : (q : E) ∉ Kblocks := by
        intro hmem
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmem
        obtain ⟨w, hw, hwq⟩ := Finset.mem_image.mp hi
        have hsub : (q : E) - v i = w := by rw [← hwq]; abel
        have hsome := (hblockOf_some q i).mpr (hsub ▸ hw)
        rw [hbq] at hsome
        simp at hsome
      have hodd : n % 2 ≠ 0 := by
        intro heven
        dsimp only [Kfin] at hqK
        simp only [heven, ↓reduceIte] at hqK
        exact hnot_blk hqK
      have hq_eq : (q : E) = vExtra := by
        dsimp only [Kfin] at hqK
        simp only [hodd, ↓reduceIte] at hqK
        rcases Finset.mem_insert.mp hqK with h1 | h2
        · exact h1
        · exact (hnot_blk h2).elim
      have hoq : blockOracle baseOracle blockOf Hits hitAns u q = vExtra := by
        simp [blockOracle_eq, baseOracle, hbq]
      rw [hoq, hq_eq, sub_self, norm_zero]
      refine ⟨?_, fun _ _ ↦ norm_nonneg _⟩
      dsimp only [Hseq]
      simp only [hodd, ↓reduceIte]
      exact FinSeq.mem_toSet_append.mpr (Or.inl (by simp [FinSeq.toSet_singleton]))
    | some i =>
      have hwK₀ : (q : E) - v i ∈ K₀ := (hblockOf_some q i).mp hbq
      set w := (q : E) - v i
      have hqw : (q : E) = v i + w := by dsimp only [w]; abel
      by_cases hhit : Hits i q (u i)
      · have hoq : blockOracle baseOracle blockOf Hits hitAns u q = v i + (u i).val := by
          simp [blockOracle_eq, hbq, hhit, hitAns]
        rw [hoq]
        have hq_eq : (q : E) = v i + (u i).val := hhit
        rw [hq_eq, sub_self, norm_zero]
        exact ⟨hvu_in i, fun _ _ ↦ norm_nonneg _⟩
      · have hoq : blockOracle baseOracle blockOf Hits hitAns u q = v i := by
          simp [blockOracle_eq, baseOracle, hbq, hhit]
        rw [hoq]
        refine ⟨hv_in i, fun h hh ↦ ?_⟩
        have hqvi : ‖(q : E) - v i‖ = ‖w‖ := rfl
        have hwnorm : ‖w‖ ≤ 1 := hK₀_norm w hwK₀
        have hblk_bound : ∀ y ∈ (Hblocks u).toSet, ‖w‖ ≤ ‖(q : E) - y‖ := by
          intro y hy
          rw [hHblocks_set] at hy
          rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · by_cases hji : j = i
            · subst hji; exact le_rfl
            · have hsep := hv_sep i j (Ne.symm hji)
              have hsub : (q : E) - v j = (v i - v j) + w := by rw [hqw]; abel
              rw [hsub]
              have h1 : ‖v i - v j‖ - ‖w‖ ≤ ‖(v i - v j) + w‖ := by
                have := norm_sub_le ((v i - v j) + w) w
                rw [add_sub_cancel_right] at this
                linarith
              linarith
          · by_cases hji : j = i
            · rcases hji with rfl
              have hsub : (q : E) - (v j + (u j).val) = w - (u j).val := by rw [hqw]; abel
              rw [hsub]
              rcases Finset.mem_insert.mp hwK₀ with hw0 | hwU
              · rw [hw0, norm_zero]; exact norm_nonneg _
              · have hwne : w ≠ (u j).val := fun heq ↦ hhit (by dsimp only [Hits]; rw [hqw, heq])
                have h1 : 1 ≤ ‖w - (u j).val‖ := hU_k.2 w hwU (u j).val (u j).property hwne
                linarith
            · have hsep := hv_sep i j (Ne.symm hji)
              have hsub : (q : E) - (v j + (u j).val) = (v i - v j) + (w - (u j).val) := by
                rw [hqw]; abel
              rw [hsub]
              have hwu : ‖w - (u j).val‖ ≤ 2 := by
                calc
                  ‖w - (u j).val‖ ≤ ‖w‖ + ‖(u j).val‖ := norm_sub_le _ _
                  _ ≤ 1 + 1 := add_le_add hwnorm (hU_k.1 _ (u j).property).le
                  _ = 2 := by norm_num
              have h1 : ‖v i - v j‖ - ‖w - (u j).val‖ ≤ ‖(v i - v j) + (w - (u j).val)‖ := by
                have := norm_sub_le ((v i - v j) + (w - (u j).val)) (w - (u j).val)
                rw [add_sub_cancel_right] at this
                linarith
              linarith
        rw [hqvi]
        dsimp only [Hseq] at hh
        split_ifs at hh
        · exact hblk_bound h hh
        · rcases FinSeq.mem_toSet_append.mp hh with h1 | h2
          · rw [FinSeq.toSet_singleton, Set.mem_singleton_iff] at h1
            subst h1
            have hsep := hvExtra_sep i
            have hsub : (q : E) - vExtra = -(vExtra - v i) + w := by rw [hqw]; abel
            rw [hsub]
            have h1 : ‖-(vExtra - v i)‖ - ‖w‖ ≤ ‖-(vExtra - v i) + w‖ := by
              have := norm_sub_le (-(vExtra - v i) + w) w
              rw [add_sub_cancel_right] at this
              linarith
            rw [norm_neg] at h1
            linarith
          · exact hblk_bound h h2
  exact
    { k := k
      hk := rfl
      hk_pos := hk_pos
      U := U
      hU_kiss := hU_kiss
      hU_card := hU_card
      v := v
      hv_sep := hv_sep
      vExtra := vExtra
      hvExtra_sep := hvExtra_sep
      K := K
      hK_nonempty := hK_nonempty
      hK_finite := Kfin.finite_toSet
      hK_compact := Kfin.finite_toSet.isCompact
      Hseq := Hseq
      hH_sub := hH_sub
      hH_card := hH_card
      hH_inj := hH_inj
      baseOracle := baseOracle
      blockOf := blockOf
      Hits := Hits
      decHits := inferInstance
      hitAns := hitAns
      hHitCard := hHitCard
      hOracle_nn := hOracle_nn }

/-- Single-query miss-adversary step for `deterministic_kissing_lower_bound`. -/
private noncomputable def kissingAdvStep {n : ℕ} (G : KissingGadgetData E n)
    (S : Fin G.k → Finset G.U) (q : G.K) : E × (Fin G.k → Finset G.U) := by
  classical
  exact match G.blockOf q with
    | none => (G.baseOracle q, S)
    | some i =>
      if h : ∃ a : G.U, G.Hits i q a then
        let a := Classical.choose h
        if a ∈ S i then
          if 2 ≤ (S i).card then (G.baseOracle q, Function.update S i ((S i).erase a))
          else (G.hitAns i a, S)
        else (G.baseOracle q, S)
      else (G.baseOracle q, S)

/-- `m`-step online miss-adversary execution for `deterministic_kissing_lower_bound`. -/
private noncomputable def kissingAdvRun {n : ℕ} (G : KissingGadgetData E n)
    (alg : AdaptiveQueryAlg G.K E (FinSeq E)) :
    ℕ → SimState G.K E → (Fin G.k → Finset G.U) → SimState G.K E × (Fin G.k → Finset G.U)
  | 0, st, S => (st, S)
  | m + 1, st, S =>
    match nextQuery alg st with
    | none => (st, S)
    | some q =>
      let res := kissingAdvStep G S q
      kissingAdvRun G alg m (applyAnswer alg st res.1) res.2

/-- **Online Miss-Adversary Lower Bound** for deterministic algorithms on `KissingGadgetData`:
any deterministic algorithm recovering every `Hseq u` (`u : Fin k → U`) within `M` queries must
satisfy `k * (|U| - 1) ≤ M`. -/
private theorem deterministic_kissing_lower_bound {n : ℕ} (G : KissingGadgetData E n)
    (hκ : 2 ≤ G.U.card) (alg : AdaptiveQueryAlg G.K E (FinSeq E)) (M : ℕ)
    (hrec : ∀ u : Fin G.k → G.U,
      let _ := G.decHits
      let o := blockOracle G.baseOracle G.blockOf G.Hits G.hitAns u
      alg.QueryBound o M ∧ ∃ out : FinSeq E, alg.Outputs o out ∧ out.toSet = (G.Hseq u).toSet) :
    G.k * (G.U.card - 1) ≤ M := by
  classical
  let _ := G.decHits
  let oOf (u : Fin G.k → G.U) : G.K → E := blockOracle G.baseOracle G.blockOf G.Hits G.hitAns u
  have hpot : ∀ (m : ℕ) (st : SimState G.K E) (S : Fin G.k → Finset G.U),
      (∀ i, (S i).Nonempty) →
      let out := kissingAdvRun G alg m st S
      (∀ i, (out.2 i).Nonempty) ∧
      (∀ i, out.2 i ⊆ S i) ∧
      (∑ i : Fin G.k, ((S i).card - 1)) ≤ (∑ i : Fin G.k, ((out.2 i).card - 1)) + m ∧
      (∀ u : Fin G.k → G.U, (∀ i, u i ∈ out.2 i) → simRun alg (oOf u) m st = out.1) := by
    intro m
    induction m with
    | zero =>
      intro st S hne
      refine ⟨hne, fun _ ↦ Subset.rfl, by simp [kissingAdvRun], fun u _ ↦ ?_⟩
      rw [simRun_zero]
      rfl
    | succ m ih =>
      intro st S hne
      dsimp only [kissingAdvRun]
      cases hnq : nextQuery alg st with
      | none =>
        dsimp only
        refine ⟨hne, fun _ ↦ Subset.rfl, by omega, fun u _ ↦ ?_⟩
        rw [simRun_succ, hnq]
      | some q =>
        dsimp only
        set res := kissingAdvStep G S q
        have hstep_props :
            (∀ i, (res.2 i).Nonempty) ∧
            (∀ i, res.2 i ⊆ S i) ∧
            (∑ i : Fin G.k, ((S i).card - 1)) ≤ (∑ i : Fin G.k, ((res.2 i).card - 1)) + 1 ∧
            (∀ u : Fin G.k → G.U, (∀ i, u i ∈ res.2 i) → oOf u q = res.1) := by
          dsimp only [res, kissingAdvStep]
          cases hbq : G.blockOf q with
          | none =>
            dsimp only
            refine ⟨hne, fun _ ↦ Subset.rfl, by omega, fun u _ ↦ ?_⟩
            simp [oOf, blockOracle_eq, hbq]
          | some i₀ =>
            dsimp only
            by_cases hex : ∃ a : G.U, G.Hits i₀ q a
            · simp only [hex, ↓reduceDIte]
              set a := Classical.choose hex
              have ha_hit : G.Hits i₀ q a := Classical.choose_spec hex
              have ha_uniq : ∀ b : G.U, G.Hits i₀ q b → b = a := fun b hb ↦ by
                have hle := G.hHitCard i₀ q hbq
                exact Finset.card_le_one.mp hle b
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩) a
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_hit⟩)
              by_cases haS : a ∈ S i₀
              · simp only [haS, ↓reduceIte]
                by_cases hcard2 : 2 ≤ (S i₀).card
                · simp only [hcard2, ↓reduceIte]
                  refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_, fun u hu ↦ ?_⟩
                  · by_cases hji : j = i₀
                    · subst hji
                      rw [Function.update_self, ← Finset.card_pos, Finset.card_erase_of_mem haS]
                      omega
                    · rw [Function.update_of_ne hji]; exact hne j
                  · by_cases hji : j = i₀
                    · subst hji; rw [Function.update_self]; exact Finset.erase_subset a (S j)
                    · rw [Function.update_of_ne hji]
                  · have hsum1 := Finset.add_sum_erase Finset.univ
                      (fun j : Fin G.k ↦ (S j).card - 1) (Finset.mem_univ i₀)
                    have hsum2 := Finset.add_sum_erase Finset.univ
                      (fun j : Fin G.k ↦ (Function.update S i₀ ((S i₀).erase a) j).card - 1)
                      (Finset.mem_univ i₀)
                    have hrest :
                        ∑ j ∈ Finset.univ.erase i₀,
                          ((Function.update S i₀ ((S i₀).erase a) j).card - 1) =
                        ∑ j ∈ Finset.univ.erase i₀, ((S j).card - 1) := by
                      refine Finset.sum_congr rfl fun j hj ↦ ?_
                      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
                    rw [Function.update_self, Finset.card_erase_of_mem haS, hrest] at hsum2
                    omega
                  · have hui : u i₀ ∈ (S i₀).erase a := by simpa using hu i₀
                    have hune : u i₀ ≠ a := (Finset.mem_erase.mp hui).1
                    have hmiss : ¬ G.Hits i₀ q (u i₀) := fun h ↦ hune (ha_uniq (u i₀) h)
                    simp [oOf, blockOracle_eq, hbq, hmiss]
                · simp only [hcard2, ↓reduceIte]
                  refine ⟨hne, fun _ ↦ Subset.rfl, by omega, fun u hu ↦ ?_⟩
                  have hcard1 : (S i₀).card = 1 := by
                    have hpos : 0 < (S i₀).card := Finset.card_pos.mpr (hne i₀)
                    omega
                  have heq : u i₀ = a :=
                    Finset.card_le_one.mp (by omega : (S i₀).card ≤ 1) (u i₀) (hu i₀) a haS
                  simp [oOf, blockOracle_eq, hbq, heq, ha_hit]
              · simp only [haS, ↓reduceIte]
                refine ⟨hne, fun _ ↦ Subset.rfl, by omega, fun u hu ↦ ?_⟩
                have hune : u i₀ ≠ a := fun h ↦ haS (h ▸ hu i₀)
                have hmiss : ¬ G.Hits i₀ q (u i₀) := fun h ↦ hune (ha_uniq (u i₀) h)
                simp [oOf, blockOracle_eq, hbq, hmiss]
            · simp only [hex, ↓reduceDIte]
              refine ⟨hne, fun _ ↦ Subset.rfl, by omega, fun u _ ↦ ?_⟩
              have hmiss : ¬ G.Hits i₀ q (u i₀) := fun h ↦ hex ⟨u i₀, h⟩
              simp [oOf, blockOracle_eq, hbq, hmiss]
        obtain ⟨hne', hsub', hpot', hcons'⟩ := hstep_props
        obtain ⟨hneF, hsubF, hpotF, hconsF⟩ := ih (applyAnswer alg st res.1) res.2 hne'
        refine ⟨hneF, fun i ↦ (hsubF i).trans (hsub' i), by omega, fun u hu ↦ ?_⟩
        have hu' : ∀ i, u i ∈ res.2 i := fun i ↦ hsubF i (hu i)
        rw [simRun_succ, hnq]
        dsimp only
        rw [hcons' u hu']
        exact hconsF u hu
  let S₀ : Fin G.k → Finset G.U := fun _ ↦ Finset.univ
  have hS₀_ne : ∀ i : Fin G.k, (S₀ i).Nonempty := fun _ ↦ by
    rw [← Finset.card_pos, Finset.card_univ, Fintype.card_coe]
    omega
  obtain ⟨hneF, _, hpotF, hconsF⟩ := hpot M initSimState S₀ hS₀_ne
  by_contra hlt
  push Not at hlt
  have hS₀_pot : ∑ i : Fin G.k, ((S₀ i).card - 1) = G.k * (G.U.card - 1) := by
    simp [S₀]
  rw [hS₀_pot] at hpotF
  have hpos_sum : 0 < ∑ i : Fin G.k, (((kissingAdvRun G alg M initSimState S₀).2 i).card - 1) := by
    omega
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_sum.ne'
  have hcard2 : 1 < ((kissingAdvRun G alg M initSimState S₀).2 i₀).card := by omega
  obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp hcard2
  let base : Fin G.k → G.U := fun j ↦ Classical.choose (hneF j)
  let u₁ : Fin G.k → G.U := Function.update base i₀ a₁
  let u₂ : Fin G.k → G.U := Function.update base i₀ a₂
  have hu₁ : ∀ i, u₁ i ∈ (kissingAdvRun G alg M initSimState S₀).2 i := fun i ↦ by
    by_cases h : i = i₀
    · subst h; simpa [u₁] using ha₁
    · simpa [u₁, h, base] using Classical.choose_spec (hneF i)
  have hu₂ : ∀ i, u₂ i ∈ (kissingAdvRun G alg M initSimState S₀).2 i := fun i ↦ by
    by_cases h : i = i₀
    · subst h; simpa [u₂] using ha₂
    · simpa [u₂, h, base] using Classical.choose_spec (hneF i)
  obtain ⟨hM₁, out₁, hout₁, hset₁⟩ := hrec u₁
  obtain ⟨hM₂, out₂, hout₂, hset₂⟩ := hrec u₂
  have hf₁ := finalOutput_simRun_eq_some_of_outputs hM₁ hout₁
  have hf₂ := finalOutput_simRun_eq_some_of_outputs hM₂ hout₂
  rw [hconsF u₁ hu₁] at hf₁
  rw [hconsF u₂ hu₂] at hf₂
  have hout_eq : out₁ = out₂ := Option.some.inj (hf₁.symm.trans hf₂)
  have hu_eq : u₁ = u₂ := G.hH_inj (by dsimp only; rw [← hset₁, ← hset₂, hout_eq])
  have ha_eq : a₁ = a₂ := by
    have := congrFun hu_eq i₀
    simpa [u₁, u₂] using this
  exact hne ha_eq

/-- Shared Yao + Pascal discrete recovery inequality on `KissingGadgetData`. -/
private theorem kissing_gadget_yao_bound [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (G : KissingGadgetData E n) (hκ : 2 ≤ kissingNumber E)
    {p : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (R : RandomizedQueryAlg Ω G.K E (FinSeq E)) (M : ℕ) (hR : R.IsMeasurable)
    (hrec : ∀ (H : Set E) (o : G.K → E), H ⊆ G.K → H.Finite → H.ncard = n →
      IsNearestNeighborMap G.K H o →
      R.QueryBound o M ∧
      ENNReal.ofReal p ≤ R.prob {ω | ∃ out : FinSeq E,
        (R.alg ω).Outputs o out ∧ out.toSet = H}) :
    p ≤ (Nat.choose (M + G.k) G.k : ℝ) * ((1 : ℝ) / (kissingNumber E : ℝ)) ^ G.k := by
  classical
  let _ := G.decHits
  have _ : IsProbabilityMeasure R.prob := R.isProbabilityMeasure
  let κ : ℕ := kissingNumber E
  have hU_card : Fintype.card G.U = κ := by rw [Fintype.card_coe]; exact G.hU_card
  have _ : Nonempty G.U := Fintype.card_pos_iff.mp (by omega)
  let _ : MeasurableSpace G.U := ⊤
  have _ : DiscreteMeasurableSpace G.U := ⟨fun _ ↦ trivial⟩
  let ν : Measure G.U := ((κ : ℝ≥0∞)⁻¹) • Measure.count
  have _ : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      hU_card, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : κ ≠ 0)) (ENNReal.natCast_ne_top _)
  let oOf (u : Fin G.k → G.U) : G.K → E := blockOracle G.baseOracle G.blockOf G.Hits G.hitAns u
  have ho_meas : Measurable (Function.uncurry oOf) :=
    measurable_uncurry_discrete' fun u ↦ measurable_of_finite_subtype G.hK_finite (oOf u)
  have hrec_u : ∀ u : Fin G.k → G.U, R.QueryBound (oOf u) M ∧
      ENNReal.ofReal p ≤ R.prob {ω | ∃ out : FinSeq E,
        (R.alg ω).Outputs (oOf u) out ∧ out.toSet = (G.Hseq u).toSet} := fun u ↦
    hrec (G.Hseq u).toSet (oOf u) (G.hH_sub u) (G.Hseq u).toSet_finite (G.hH_card u)
      (G.hOracle_nn u)
  let S : Set (Ω × (Fin G.k → G.U)) := {x | ∃ out : FinSeq E,
    (R.alg x.1).Outputs (oOf x.2) out ∧ out.toSet = (G.Hseq x.2).toSet}
  have hS_meas : MeasurableSet S :=
    measurableSet_recovery_param R hR ho_meas (fun _ _ ↦ MeasurableSet.of_discrete)
      (fun u ↦ (hrec_u u).1)
  have hκpos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast (by omega : 0 < κ)
  have hpi_card : ∀ A : Set (Fin G.k → G.U),
      Measure.pi (fun _ : Fin G.k ↦ ν) A = ENNReal.ofReal ((A.ncard : ℝ) / ((κ : ℝ) ^ G.k)) := by
    intro A
    have hfin : A.Finite := Set.toFinite A
    set s := hfin.toFinset
    have hAs : A = (s : Set (Fin G.k → G.U)) := (Set.Finite.coe_toFinset hfin).symm
    have hsing : ∀ u : Fin G.k → G.U,
        Measure.pi (fun _ : Fin G.k ↦ ν) ({u} : Set (Fin G.k → G.U)) =
          ENNReal.ofReal ((1 : ℝ) / ((κ : ℝ) ^ G.k)) := by
      intro u
      have heq : ({u} : Set (Fin G.k → G.U)) = Set.univ.pi fun i ↦ {u i} := by
        ext v; simp [funext_iff]
      rw [heq, Measure.pi_pi]
      have h1 : ∀ i : Fin G.k, ν ({u i} : Set G.U) = ENNReal.ofReal ((1 : ℝ) / (κ : ℝ)) := by
        intro i
        simp only [ν, smul_apply, smul_eq_mul]
        rw [Measure.count_singleton' MeasurableSet.of_discrete, mul_one]
        rw [ENNReal.ofReal_div_of_pos hκpos, ENNReal.ofReal_one, ENNReal.ofReal_natCast, one_div]
      simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity), one_div, inv_pow, one_div]
    rw [hAs, Set.ncard_coe_finset]
    have hs_eq : (s : Set (Fin G.k → G.U)) = ⋃ u ∈ s, ({u} : Set (Fin G.k → G.U)) := by
      ext u; simp
    have hdisj : (s : Set (Fin G.k → G.U)).PairwiseDisjoint fun u ↦ ({u} : Set (Fin G.k → G.U)) :=
      fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
    rw [hs_eq, measure_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
    simp only [hsing, Finset.sum_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast s.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; ring
  have hdet : ∀ ω : Ω,
      Measure.pi (fun _ : Fin G.k ↦ ν) {u : Fin G.k → G.U | (ω, u) ∈ S} ≤
        ENNReal.ofReal ((Nat.choose (M + G.k) G.k : ℝ) * ((1 : ℝ) / (κ : ℝ)) ^ G.k) := by
    intro ω
    let algSet : AdaptiveQueryAlg G.K E (Set E) :=
      ⟨fun hist ↦ match (R.alg ω).step hist with
        | .inl out => Sum.inl out.toSet
        | .inr batch => Sum.inr batch⟩
    have hsim_map : ∀ (o : G.K → E) (m : ℕ) (st : SimState G.K E),
        simRun algSet o m st = simRun (R.alg ω) o m st := by
      intro o m
      induction m with
      | zero => intro _; rw [simRun_zero, simRun_zero]
      | succ m ih =>
        intro st
        have hnq : nextQuery algSet st = nextQuery (R.alg ω) st := by
          simp only [nextQuery_eq, algSet]
          split_ifs
          · rfl
          · cases hst : (R.alg ω).step st.1 <;> rfl
        have haa : ∀ a, applyAnswer algSet st a = applyAnswer (R.alg ω) st a := fun a ↦ by
          simp only [applyAnswer_eq, algSet, RandomizedQueryAlg.alg_step]
          by_cases hlt : st.2.2.1 < st.2.1.1
          · simp only [hlt, ↓reduceDIte]
          · simp only [hlt, ↓reduceDIte]
            generalize R.step ω st.1 = s
            cases s <;> rfl
        rw [simRun_succ, simRun_succ, hnq]
        cases nextQuery (R.alg ω) st with
        | none => rfl
        | some q => dsimp only; rw [haa]; exact ih _
    have hfin_map : ∀ (st : SimState G.K E) (out : FinSeq E),
        finalOutput (R.alg ω) st = some out → finalOutput algSet st = some out.toSet := by
      intro st out h
      simp only [finalOutput_eq, algSet, RandomizedQueryAlg.alg_step] at h ⊢
      by_cases hlt : st.2.2.1 < st.2.1.1
      · simp [hlt] at h
      · simp only [hlt, ↓reduceIte] at h ⊢
        generalize R.step ω st.1 = s at h ⊢
        cases s with
        | inl o' =>
          simp only [Option.some.injEq] at h ⊢
          rw [h]
        | inr _ => simp at h
    have hsub :
        {u : Fin G.k → G.U | (ω, u) ∈ S} ⊆
        {u : Fin G.k → G.U |
          finalOutput algSet (simRun algSet (blockOracle G.baseOracle G.blockOf G.Hits G.hitAns
            (mergeBlocks ∅ (fun _ ↦ Classical.choice inferInstance) u)) M initSimState) =
            some ((G.Hseq (mergeBlocks ∅ (fun _ ↦ Classical.choice inferInstance) u)).toSet)} := by
      intro u hu
      obtain ⟨out, hout, hset⟩ := hu
      have hqb := (RandomizedQueryAlg.queryBound_iff.mp (hrec_u u).1) ω
      have hf := finalOutput_simRun_eq_some_of_outputs hqb hout
      have hf' := hfin_map _ out hf
      simpa only [mem_ofPred_eq, mergeBlocks_empty, hsim_map, hset] using hf'
    have hbound := pascal_discrete_recovery_bound algSet G.baseOracle G.blockOf G.Hits G.hitAns
      (fun u ↦ (G.Hseq u).toSet) G.hH_inj G.hHitCard M ∅ (fun _ ↦ Classical.choice inferInstance)
      initSimState
    simp only [Finset.card_empty, Nat.sub_zero, hU_card] at hbound
    rw [hpi_card]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      ({u : Fin G.k → G.U | (ω, u) ∈ S}.ncard : ℝ) / ((κ : ℝ) ^ G.k)
          ≤ ({u : Fin G.k → G.U |
              finalOutput algSet (simRun algSet (blockOracle G.baseOracle G.blockOf G.Hits G.hitAns
                (mergeBlocks ∅ (fun _ ↦ Classical.choice inferInstance) u)) M initSimState) =
                some ((G.Hseq (mergeBlocks ∅ (fun _ ↦ Classical.choice inferInstance)
                  u)).toSet)}.ncard : ℝ) /
            ((κ : ℝ) ^ G.k) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (Nat.choose (M + G.k) G.k : ℝ) * ((1 : ℝ) / (κ : ℝ)) ^ G.k := hbound
  have hyao := yao_lower_bound (P := R.prob) (μ := Measure.pi fun _ : Fin G.k ↦ ν)
    hS_meas (fun u ↦ (hrec_u u).2) hdet
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hyao

end KissingGadgetBuild

/-- **Theorem `thm:characterization` (Bullet 2 — Minimax Lower Bound, Probability 1)**:
For every nontrivial finite-dimensional normed space `E` and `n ≥ 2`, there is a compact nonempty
domain `K ⊆ E` on which any randomized adaptive algorithm that almost surely recovers every
`n`-point hidden set `H ⊆ K` within `M` queries must satisfy
`(n / 2) * (kissingNumber E - 1) ≤ M`. -/
theorem characterization_lower_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {n : ℕ} (hn : 2 ≤ n) :
    ∃ K : Set E, K.Nonempty ∧ IsCompact K ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (R : RandomizedQueryAlg Ω K E (FinSeq E)) (M : ℕ),
        (∀ (H : Set E) (o : K → E), H ⊆ K → H.Finite → H.ncard = n →
          IsNearestNeighborMap K H o →
          R.QueryBound o M ∧
          ∀ᵐ ω ∂R.prob, ∃ out : FinSeq E, (R.alg ω).Outputs o out ∧ out.toSet = H) →
        (n / 2) * (kissingNumber E - 1) ≤ M := by
  have hκ : 2 ≤ kissingNumber E := two_le_kissingNumber (E := E)
  let G := buildKissingGadget (E := E) hκ hn
  let _ := G.decHits
  refine ⟨G.K, G.hK_nonempty, G.hK_compact, ?_⟩
  intro Ω _ R M hrec
  have _ : IsProbabilityMeasure R.prob := R.isProbabilityMeasure
  let oOf (u : Fin G.k → G.U) : G.K → E := blockOracle G.baseOracle G.blockOf G.Hits G.hitAns u
  have hae_u : ∀ u : Fin G.k → G.U,
      R.QueryBound (oOf u) M ∧
      ∀ᵐ ω ∂R.prob, ∃ out : FinSeq E,
        (R.alg ω).Outputs (oOf u) out ∧ out.toSet = (G.Hseq u).toSet :=
    fun u ↦ hrec (G.Hseq u).toSet (oOf u) (G.hH_sub u) (G.Hseq u).toSet_finite (G.hH_card u)
      (G.hOracle_nn u)
  have hae_all : ∀ᵐ ω ∂R.prob, ∀ u : Fin G.k → G.U,
      ∃ out : FinSeq E, (R.alg ω).Outputs (oOf u) out ∧ out.toSet = (G.Hseq u).toSet :=
    ae_all_iff.mpr fun u ↦ (hae_u u).2
  have _ : (ae R.prob).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero R.prob)
  obtain ⟨ω, hω⟩ := hae_all.exists
  have hdet := deterministic_kissing_lower_bound G (G.hU_card.symm ▸ hκ) (R.alg ω) M
    (fun u ↦ ⟨(RandomizedQueryAlg.queryBound_iff.mp (hae_u u).1) ω, hω u⟩)
  simpa only [G.hk, G.hU_card] using hdet

/-- **Theorem `thm:worst-case-lower-bound` (Constant-Probability Minimax Lower Bound)**:
Suppose a finite-dimensional normed space `E` has kissing number `κ ≥ 2` and `n ≥ 2`. Then there
exists a compact nonempty domain `K ⊆ E` (independent of `p`) such that for every `p ∈ (1/2, 1]`,
every measurable randomized adaptive algorithm that recovers every `n`-point hidden set `H ⊆ K`
with probability at least `p` in `M` queries satisfies `(n * κ : ℝ) / 165 ≤ M`. -/
theorem worst_case_lower_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hκ : 2 ≤ kissingNumber E) {n : ℕ} (hn : 2 ≤ n) :
    ∃ K : Set E, K.Nonempty ∧ IsCompact K ∧
      ∀ {p : ℝ}, 1 / 2 < p → p ≤ 1 →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (R : RandomizedQueryAlg Ω K E (FinSeq E)) (M : ℕ),
          R.IsMeasurable →
          (∀ (H : Set E) (o : K → E), H ⊆ K → H.Finite → H.ncard = n →
            IsNearestNeighborMap K H o →
            R.QueryBound o M ∧
            ENNReal.ofReal p ≤ R.prob {ω | ∃ out : FinSeq E,
              (R.alg ω).Outputs o out ∧ out.toSet = H}) →
          (n : ℝ) * (kissingNumber E : ℝ) / 165 ≤ (M : ℝ) := by
  let G := buildKissingGadget (E := E) hκ hn
  refine ⟨G.K, G.hK_nonempty, G.hK_compact, ?_⟩
  intro p hp hp1 Ω _ R M hR hrec
  let κ : ℕ := kissingNumber E
  have hκpos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast (by omega : 0 < κ)
  have hp_le := kissing_gadget_yao_bound G hκ R M hR hrec
  have hn3k : (n : ℝ) ≤ 3 * (G.k : ℝ) := by
    have : n ≤ 3 * G.k := by have := G.hk; omega
    exact_mod_cast this
  by_cases hκ12 : 12 ≤ κ
  · have hexp := choose_mul_pow_le_exp_pow (M := M + G.k) (k := G.k) (p := 1 / (κ : ℝ))
      G.hk_pos (by positivity)
    have hp_base := le_of_le_pow_of_le_one hp1 (by positivity) G.hk_pos (hp_le.trans hexp)
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hkposR : (0 : ℝ) < (G.k : ℝ) := by exact_mod_cast G.hk_pos
    have h1 : p * (G.k : ℝ) * (κ : ℝ) ≤ Real.exp 1 * ((M : ℝ) + (G.k : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hp_base
        (by positivity : (0 : ℝ) ≤ (G.k : ℝ) * (κ : ℝ))
      have hrhs : Real.exp 1 * ((M + G.k : ℕ) : ℝ) * ((1 : ℝ) / (κ : ℝ)) / (G.k : ℝ) *
          ((G.k : ℝ) * (κ : ℝ)) = Real.exp 1 * ((M : ℝ) + (G.k : ℝ)) := by
        push_cast; field_simp [hkposR.ne', hκpos.ne']
      rw [hrhs] at hmul
      linarith
    have h2 : p * (G.k : ℝ) * (κ : ℝ) ≤ 3 * ((M : ℝ) + (G.k : ℝ)) := by
      have : Real.exp 1 * ((M : ℝ) + (G.k : ℝ)) ≤ 3 * ((M : ℝ) + (G.k : ℝ)) :=
        mul_le_mul_of_nonneg_right he3.le (by positivity)
      linarith
    have hκ12R : (12 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ12
    have hhalf_kκ : (1 / 2 : ℝ) * (G.k : ℝ) * (κ : ℝ) ≤ p * (G.k : ℝ) * (κ : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp.le hkposR.le) hκpos.le
    have h3k_le : 3 * (G.k : ℝ) ≤ (1 / 4 : ℝ) * (G.k : ℝ) * (κ : ℝ) := by nlinarith
    have hqtr : (1 / 4 : ℝ) * (G.k : ℝ) * (κ : ℝ) ≤ 3 * (M : ℝ) := by linarith
    change (n : ℝ) * (κ : ℝ) / 165 ≤ (M : ℝ)
    nlinarith
  · have hκ11 : (κ : ℝ) ≤ 11 := by exact_mod_cast (by omega : κ ≤ 11)
    have h5M : G.k < 5 * M := by
      by_contra hle
      push Not at hle
      have hκ2 : (2 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
      have hinv : (1 : ℝ) / (κ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hκ2
      have hhalf := choose_add_mul_half_pow_le_half G.hk_pos hle
      have hmono : (Nat.choose (M + G.k) G.k : ℝ) * ((1 : ℝ) / (κ : ℝ)) ^ G.k ≤
          (Nat.choose (M + G.k) G.k : ℝ) * ((1 : ℝ) / 2) ^ G.k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv G.k) (Nat.cast_nonneg _)
      linarith
    have h5MR : (G.k : ℝ) ≤ 5 * (M : ℝ) := by exact_mod_cast h5M.le
    change (n : ℝ) * (κ : ℝ) / 165 ≤ (M : ℝ)
    nlinarith

/-- Companion version of `worst_case_lower_bound` for arbitrary positive success probability
`p ∈ (0, 1]` (using the compact unit segment when `p * κ < 6`). -/
theorem worst_case_lower_bound_of_pos_prob {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hκ : 2 ≤ kissingNumber E) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    ∃ K : Set E, K.Nonempty ∧ IsCompact K ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (R : RandomizedQueryAlg Ω K E (FinSeq E)) (M : ℕ),
        R.IsMeasurable →
        (∀ (H : Set E) (o : K → E), H ⊆ K → H.Finite → H.ncard = n →
          IsNearestNeighborMap K H o →
          R.QueryBound o M ∧
          ENNReal.ofReal p ≤ R.prob {ω | ∃ out : FinSeq E,
            (R.alg ω).Outputs o out ∧ out.toSet = H}) →
        (p / 30) * (n : ℝ) * (kissingNumber E : ℝ) ≤ (M : ℝ) := by
  by_cases hbig : (6 : ℝ) ≤ p * (kissingNumber E : ℝ)
  · let G := buildKissingGadget (E := E) hκ hn
    refine ⟨G.K, G.hK_nonempty, G.hK_compact, ?_⟩
    intro Ω _ R M hR hrec
    let κ : ℕ := kissingNumber E
    have hκpos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast (by omega : 0 < κ)
    have hp_le := kissing_gadget_yao_bound G hκ R M hR hrec
    have hexp := choose_mul_pow_le_exp_pow (M := M + G.k) (k := G.k) (p := 1 / (κ : ℝ))
      G.hk_pos (by positivity)
    have hp_base := le_of_le_pow_of_le_one hp1 (by positivity) G.hk_pos (hp_le.trans hexp)
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hkposR : (0 : ℝ) < (G.k : ℝ) := by exact_mod_cast G.hk_pos
    have h1 : p * (G.k : ℝ) * (κ : ℝ) ≤ 3 * ((M : ℝ) + (G.k : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hp_base
        (by positivity : (0 : ℝ) ≤ (G.k : ℝ) * (κ : ℝ))
      have hrhs : Real.exp 1 * ((M + G.k : ℕ) : ℝ) * ((1 : ℝ) / (κ : ℝ)) / (G.k : ℝ) *
          ((G.k : ℝ) * (κ : ℝ)) = Real.exp 1 * ((M : ℝ) + (G.k : ℝ)) := by
        push_cast; field_simp [hkposR.ne', hκpos.ne']
      rw [hrhs] at hmul
      have : Real.exp 1 * ((M : ℝ) + (G.k : ℝ)) ≤ 3 * ((M : ℝ) + (G.k : ℝ)) :=
        mul_le_mul_of_nonneg_right he3.le (by positivity)
      linarith
    have hn3k : (n : ℝ) ≤ 3 * (G.k : ℝ) := by
      have : n ≤ 3 * G.k := by have := G.hk; omega
      exact_mod_cast this
    nlinarith
  · push Not at hbig
    obtain ⟨U, hU_kiss, hU_card⟩ := exists_finset_isKissingConfig_card_eq (E := E)
    obtain ⟨e, heU⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    have he_norm : ‖e‖ = 1 := (isKissingConfig_iff.mp hU_kiss).1 e heU
    have he_ne : e ≠ 0 := by intro h; rw [h, norm_zero] at he_norm; norm_num at he_norm
    let K : Set E := (fun t : ℝ ↦ t • e) '' Set.Icc (0 : ℝ) 1
    have hK_ne : K.Nonempty := ⟨0, 0, ⟨le_rfl, zero_le_one⟩, zero_smul ℝ e⟩
    have hK_cpt : IsCompact K := isCompact_Icc.image (continuous_id.smul continuous_const)
    refine ⟨K, hK_ne, hK_cpt, ?_⟩
    intro Ω _ R M hR hrec
    let coord : K → ℝ := fun q ↦ ‖(q : E)‖
    have hcoord_meas : Measurable coord := continuous_subtype_val.norm.measurable
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (0 : E) + t • e ∈ K := fun t ht ↦ by
      rw [zero_add]; exact ⟨t, ht, rfl⟩
    have hcoord_dist : ∀ (q : K) {s₁ s₂ : ℝ},
        s₁ ∈ Set.Icc (0 : ℝ) 1 → s₂ ∈ Set.Icc (0 : ℝ) 1 →
        (‖(q : E) - ((0 : E) + s₁ • e)‖ ≤ ‖(q : E) - ((0 : E) + s₂ • e)‖ ↔
          |coord q - s₁| ≤ |coord q - s₂|) := by
      intro q s₁ s₂ _ _
      obtain ⟨t, ht, hqt⟩ := q.property
      have hcq : coord q = t := by
        dsimp only [coord]
        rw [← hqt, norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]
      rw [hcq, zero_add, zero_add, ← hqt]
      have hsub : ∀ s : ℝ, ‖t • e - s • e‖ = |t - s| := fun s ↦ by
        rw [← sub_smul, norm_smul, he_norm, mul_one, Real.norm_eq_abs]
      rw [hsub s₁, hsub s₂]
    have hseg_lb := segment_lower_bound he_ne zero_lt_one hseg coord hcoord_meas hcoord_dist
      hp hn R M hR hrec
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith

end KissingGadget

end Papers.arxiv_2608_07352
