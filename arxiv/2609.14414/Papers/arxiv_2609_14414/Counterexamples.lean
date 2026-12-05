module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reznichenko E. A., Sadovnichiy Yu., "A New
   Approach to Universal Measurability", arXiv:2609.14414, https://arxiv.org/abs/2609.14414.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14414.AlternatingMeasures
public import PaperLib.Topology.SelectionPrinciples.MrowkaIsbell
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Mrówka–Isbell Counterexample to Universal Measurability Implications

Constructs a convergent maximal almost disjoint (MAD) family `convMadFamily` on
$\mathbb{N} \simeq \mathbb{Q} \cap [0, 1]$ and its Mrówka–Isbell space
`convMadSpace := Topology.PsiSpace convMadFamily` to formally verify the `v2` retractions,
counterexample remark `(b)`, and condition necessities in Reznichenko--Sadovnichiy
(`gums-en-corrected.tex`, `arXiv:2609.14414v2`) under standard Lean axioms. In `v2`, the authors
marked Corollaries `c:main:1` and `c:main:2` as `(Incorrect statement.)`, removed condition `(v)`
from Theorem `t:main:1`, and explicitly stated the hypothesis $M_p(X) \subseteq M_q(X)$:

1. **Retracted Corollary `c:main:1`** (`refute_corollary_main_1`): `convMadSpace` is Tychonoff,
   pseudocompact, and locally compact, yet not universally $M_a^*$-measurable.
2. **Retracted Corollary `c:main:2`** (`refute_corollary_main_2`): `convMadSpace` is Tychonoff
   yet not universally $M_{[\tau,\sigma]}$-measurable.
3. **Counterexample statement `(b)` in `About this version`**
   (`exists_pseudocompact_locallyCompact_not_cStarEmbedded_tau_sigma`): `convMadSpace` is a
   pseudocompact locally compact Tychonoff space with $M_\sigma(X) = M(\beta X)$ such that
   $M_\tau(X)$ is not $C^*$-embedded in $M_\sigma(X)$.
4. **Verification of `About this version` `(a)` for Theorem `t:main:1`**
   (`refute_theorem_main_1_v_implies_iv`, `refute_theorem_main_1_v_implies_i`): `convMadSpace`
   satisfies the former separable-metrizable pushforward condition `(v)` for $(p, q) =
   (\tau, \sigma)$, while the Hahn–Banach lift of Lebesgue measure along `convLimitMap` onto
   $[0, 1]$ cannot be sequentially matched on monomials by any measure in
   $M_d(\mathrm{convMadSpace}) = M_\tau(\mathrm{convMadSpace}) = M_R(\mathrm{convMadSpace})$.
5. **Verification of `About this version` `(c)` — necessity of $M_p(X) \subseteq M_q(X)$ in
   Theorem `t:main:1`** (`counterexample_theorem_main_1_without_inclusion`): on `unitInterval`
   with $(p, q) = (R, d)$, conditions `(iv)` and `(v)` hold while
   $M_R([0, 1]) \not\subseteq M_d([0, 1])$ and conditions `(i)`--`(iii)` fail.

All results depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `gums-en-corrected.tex` (§1.4 `L731-753`, `About this version`
  `L974-983`, `arXiv:2609.14414v2`):
  - Retracted Corollary  (`L747-749`, `(Incorrect statement.)` in `v2`):
    `refute_corollary_main_1`.
  - Retracted Corollary  (`L751-753`, `(Incorrect statement.)` in `v2`):
    `refute_corollary_main_2`.
  - `About this version` `(b)` (`L980`):
    `exists_pseudocompact_locallyCompact_not_cStarEmbedded_tau_sigma`.
  - `About this version` `(a)` (`L979`, removal of condition `(v)` from Theorem
    ): `refute_theorem_main_1_v_implies_iv`,
    `refute_theorem_main_1_v_implies_i`.
  - `About this version` `(c)` (`L981`, explicit `M_p(X) ⊆ M_q(X)` hypothesis in Theorem
    ): `counterexample_theorem_main_1_without_inclusion`.
-/

public section

namespace Papers.arxiv_2609_14414

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology unitInterval

/-! ### 1. Convergent MAD family on `ℚ ∩ [0, 1]` and its Mrówka–Isbell space -/

section ConvergentMadFamily

private abbrev RatUnitQ : Type := {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1}

private noncomputable def enumQ : ℕ ≃ RatUnitQ := by
  classical
  have : Countable RatUnitQ := Subtype.countable
  have : Infinite RatUnitQ := Infinite.of_injective
    (fun n : ℕ ↦ (⟨1 / ((n : ℚ) + 1), by positivity, by
      exact_mod_cast (div_le_one (by positivity : (0 : ℚ) < n + 1)).mpr
        (by linarith)⟩ : RatUnitQ))
    fun m n h ↦ by
      have h1 := congrArg (fun x : RatUnitQ ↦ (x.1 : ℚ)) h
      simp only [one_div, inv_inj] at h1
      exact Nat.cast_injective (add_right_cancel h1)
  exact (@Denumerable.eqv RatUnitQ (Classical.choice (nonempty_denumerable RatUnitQ))).symm

private noncomputable def toI01 (n : ℕ) : unitInterval :=
  ⟨(enumQ n).1, (enumQ n).2⟩

private lemma infinite_rat_in_Ioo {a b : ℝ} (hab : a < b) :
    {q : ℚ | a < (q : ℝ) ∧ (q : ℝ) < b}.Infinite := by
  intro hfin
  let T : Set ℚ := {q : ℚ | a < (q : ℝ) ∧ (q : ℝ) < b}
  rcases hfin.toFinset.eq_empty_or_nonempty with hempty | hne
  · obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
    have hqT : q ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hqa, hqb⟩
    rw [hempty] at hqT
    exact Finset.notMem_empty q hqT
  · let m : ℚ := hfin.toFinset.max' hne
    have hm : m ∈ T := hfin.mem_toFinset.mp (Finset.max'_mem _ hne)
    obtain ⟨q, hmq, hqb⟩ := exists_rat_btwn hm.2
    have hq_mem : q ∈ hfin.toFinset :=
      hfin.mem_toFinset.mpr ⟨hm.1.trans hmq, hqb⟩
    have hle : q ≤ m := Finset.le_max' _ q hq_mem
    have hlt : (m : ℝ) < q := hmq
    exact hlt.not_ge (Rat.cast_le.mpr hle)

private lemma infinite_toI01_ball (y : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | |(toI01 n : ℝ) - (y : ℝ)| < ε}.Infinite := by
  let a : ℝ := max 0 ((y : ℝ) - ε)
  let b : ℝ := min 1 ((y : ℝ) + ε)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    refine ⟨⟨zero_lt_one, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [y.2.1, y.2.2]
  let f : {q : ℚ | a < (q : ℝ) ∧ (q : ℝ) < b} → ℕ := fun q ↦
    enumQ.symm ⟨q.1, ⟨(le_max_left 0 ((y : ℝ) - ε)).trans q.2.1.le,
      q.2.2.le.trans (min_le_left 1 ((y : ℝ) + ε))⟩⟩
  have hf_inj : Injective f := fun q₁ q₂ h ↦ Subtype.ext <|
    congrArg (fun x : RatUnitQ ↦ (x.1 : ℚ)) (enumQ.symm.injective h)
  have : Infinite {q : ℚ | a < (q : ℝ) ∧ (q : ℝ) < b} := (infinite_rat_in_Ioo hab).to_subtype
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro _ ⟨q, rfl⟩
  have hval : (toI01 (f q) : ℝ) = (q.1 : ℝ) := by
    dsimp [toI01, f]
    rw [enumQ.apply_symm_apply]
  rw [Set.mem_ofPred_eq, hval, abs_sub_lt_iff]
  have hq1 : (y : ℝ) - ε < (q.1 : ℝ) := lt_of_le_of_lt (le_max_right 0 _) q.2.1
  have hq2 : (q.1 : ℝ) < (y : ℝ) + ε := lt_of_lt_of_le q.2.2 (min_le_right 1 _)
  exact ⟨by linarith, by linarith⟩

private noncomputable def seqOf (y : unitInterval) : ℕ → ℕ :=
  Nat.rec (Classical.choose (infinite_toI01_ball y zero_lt_one).nonempty) fun k prev ↦
    Classical.choose (((infinite_toI01_ball y (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2))).sdiff
      (Set.finite_le_nat prev)).nonempty)

private lemma seqOf_dist (y : unitInterval) (k : ℕ) :
    |(toI01 (seqOf y k) : ℝ) - (y : ℝ)| < 1 / ((k : ℝ) + 1) := by
  cases k with
  | zero =>
    simpa [seqOf] using
      Classical.choose_spec (infinite_toI01_ball y zero_lt_one).nonempty
  | succ k =>
    have hspec := Classical.choose_spec
      (((infinite_toI01_ball y (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2))).sdiff
        (Set.finite_le_nat (seqOf y k))).nonempty)
    have h2 : (1 : ℝ) / ((k : ℝ) + 2) = 1 / (((Nat.succ k : ℕ) : ℝ) + 1) := by
      push_cast; ring
    rw [← h2]
    exact hspec.1

private lemma strictMono_seqOf (y : unitInterval) : StrictMono (seqOf y) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have hspec := Classical.choose_spec
      (((infinite_toI01_ball y (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2))).sdiff
        (Set.finite_le_nat (seqOf y k))).nonempty)
    exact lt_of_not_ge fun hle ↦ hspec.2 hle

private lemma tendsto_seqOf (y : unitInterval) :
    Tendsto (fun k ↦ toI01 (seqOf y k)) atTop (𝓝 y) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  rw [Filter.eventually_atTop]
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq]
  refine (seqOf_dist y k).trans_le ?_
  have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
  exact hle.trans hN.le

private lemma tendsto_cofinite_inf_principal_range {f : ℕ → ℕ}
    {y : unitInterval} (hlim : Tendsto (fun k ↦ toI01 (f k)) atTop (𝓝 y)) :
    Tendsto toI01 (Filter.cofinite ⊓ Filter.principal (Set.range f)) (𝓝 y) := by
  rw [Filter.tendsto_def]
  intro U hU
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop'.mp hlim U hU
  let F : Set ℕ := f '' {k : ℕ | k < N}
  have hF_fin : F.Finite := (Set.finite_lt_nat N).image f
  refine Filter.mem_of_superset (Filter.inter_mem
    (Filter.mem_inf_of_left (s := Fᶜ) (Filter.mem_cofinite.mpr (by rwa [compl_compl])))
    (Filter.mem_inf_of_right (Filter.mem_principal_self (Set.range f)))) ?_
  rintro n ⟨hnF, k, rfl⟩
  have hge : N ≤ k := by
    by_contra hlt
    exact hnF ⟨k, Nat.lt_of_not_ge hlt, rfl⟩
  exact hN k hge

private noncomputable def baseFamily : Set (Set ℕ) :=
  Set.range fun y : unitInterval ↦ Set.range (seqOf y)

private lemma isAlmostDisjointFamily_baseFamily :
    Topology.IsAlmostDisjointFamily baseFamily := by
  refine (Topology.isAlmostDisjointFamily_iff baseFamily).mpr ⟨?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact Set.infinite_range_of_injective (strictMono_seqOf y).injective
  · rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ hne
    have hyne : y₁ ≠ y₂ := fun h ↦ hne (congrArg (fun y ↦ Set.range (seqOf y)) h)
    let d : ℝ := |(y₁ : ℝ) - (y₂ : ℝ)|
    have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hyne))
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hd)
    refine (((Set.finite_lt_nat N).image (seqOf y₁)).union
      ((Set.finite_lt_nat N).image (seqOf y₂))).subset ?_
    rintro m ⟨⟨k₁, rfl⟩, ⟨k₂, hk₂⟩⟩
    by_cases hk₁_lt : k₁ < N
    · exact Or.inl ⟨k₁, hk₁_lt, rfl⟩
    · by_cases hk₂_lt : k₂ < N
      · exact Or.inr ⟨k₂, hk₂_lt, hk₂⟩
      · exfalso
        have h1 : |(toI01 (seqOf y₁ k₁) : ℝ) - (y₁ : ℝ)| < d / 2 := by
          refine (seqOf_dist y₁ k₁).trans ?_
          have hk1 : (1 : ℝ) / ((k₁ : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.succ_le_succ (not_lt.mp hk₁_lt))
          exact hk1.trans_lt hN
        have h2 : |(toI01 (seqOf y₂ k₂) : ℝ) - (y₂ : ℝ)| < d / 2 := by
          refine (seqOf_dist y₂ k₂).trans ?_
          have hk2 : (1 : ℝ) / ((k₂ : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.succ_le_succ (not_lt.mp hk₂_lt))
          exact hk2.trans_lt hN
        rw [hk₂] at h2
        have htri : d ≤ |(toI01 (seqOf y₁ k₁) : ℝ) - (y₁ : ℝ)| +
            |(toI01 (seqOf y₁ k₁) : ℝ) - (y₂ : ℝ)| := by
          dsimp [d]
          calc |(y₁ : ℝ) - (y₂ : ℝ)|
              = |((toI01 (seqOf y₁ k₁) : ℝ) - (y₂ : ℝ)) -
                  ((toI01 (seqOf y₁ k₁) : ℝ) - (y₁ : ℝ))| := by ring_nf
            _ ≤ |(toI01 (seqOf y₁ k₁) : ℝ) - (y₂ : ℝ)| +
                  |(toI01 (seqOf y₁ k₁) : ℝ) - (y₁ : ℝ)| := abs_sub _ _
            _ = _ := add_comm _ _
        linarith

private lemma neBot_cofinite_inf_principal {A : Set ℕ} (hA : A.Infinite) :
    (Filter.cofinite ⊓ Filter.principal A).NeBot := by
  refine Filter.neBot_iff.mpr fun hbot ↦ ?_
  have hemp : (∅ : Set ℕ) ∈ Filter.cofinite ⊓ Filter.principal A := by rw [hbot]; trivial
  obtain ⟨s, hs, t, ht, hsub⟩ := Filter.mem_inf_iff.mp hemp
  have hs_fin : sᶜ.Finite := Filter.mem_cofinite.mp hs
  have hAt : A ⊆ t := Filter.mem_principal.mp ht
  refine hA (hs_fin.subset fun n hnA hns ↦ ?_)
  have hmem : n ∈ s ∩ t := ⟨hns, hAt hnA⟩
  rw [← hsub] at hmem
  exact hmem

private lemma infinite_baseFamily : baseFamily.Infinite := by
  have hinj : Injective (fun y : unitInterval ↦ Set.range (seqOf y)) := by
    intro y₁ y₂ h
    dsimp only at h
    have : (Filter.cofinite ⊓ Filter.principal (Set.range (seqOf y₁))).NeBot :=
      neBot_cofinite_inf_principal
        (Set.infinite_range_of_injective (strictMono_seqOf y₁).injective)
    have hlim₁ := tendsto_cofinite_inf_principal_range (tendsto_seqOf y₁)
    have hlim₂ := tendsto_cofinite_inf_principal_range (tendsto_seqOf y₂)
    rw [← h] at hlim₂
    exact tendsto_nhds_unique hlim₁ hlim₂
  have : Infinite unitInterval := Infinite.of_injective toI01 fun m n h ↦
    enumQ.injective (Subtype.ext (Rat.cast_injective (congrArg Subtype.val h)))
  exact Set.infinite_range_of_injective hinj

private lemma exists_convMadFamily :
    ∃ ℳ : Set (Set ℕ),
      baseFamily ⊆ ℳ ∧
      Topology.IsAlmostDisjointFamily ℳ ∧
      (∀ A ∈ ℳ, ∃ l : unitInterval,
        Tendsto toI01 (Filter.cofinite ⊓ Filter.principal A) (𝓝 l)) ∧
      ∀ T : Set ℕ, T.Infinite → ∃ A ∈ ℳ, (T ∩ A).Infinite := by
  let S : Set (Set (Set ℕ)) :=
    {𝒜 | baseFamily ⊆ 𝒜 ∧ Topology.IsAlmostDisjointFamily 𝒜 ∧
      ∀ A ∈ 𝒜, ∃ l : unitInterval,
        Tendsto toI01 (Filter.cofinite ⊓ Filter.principal A) (𝓝 l)}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    rintro c hc hch ⟨𝒜₀, h𝒜₀⟩
    refine ⟨⋃₀ c, ⟨(hc h𝒜₀).1.trans (subset_sUnion_of_mem h𝒜₀),
      (Topology.isAlmostDisjointFamily_iff (⋃₀ c)).mpr ⟨?_, ?_⟩, ?_⟩,
      fun _ hs ↦ subset_sUnion_of_mem hs⟩
    · rintro A ⟨𝒜, h𝒜c, hA𝒜⟩
      exact (hc h𝒜c).2.1.infinite_of_mem hA𝒜
    · rintro A ⟨𝒜₁, h𝒜₁, hA⟩ B ⟨𝒜₂, h𝒜₂, hB⟩ hne
      rcases hch.total h𝒜₁ h𝒜₂ with hsub | hsub
      · exact (hc h𝒜₂).2.1.finite_inter (hsub hA) hB hne
      · exact (hc h𝒜₁).2.1.finite_inter hA (hsub hB) hne
    · rintro A ⟨𝒜, h𝒜c, hA𝒜⟩
      exact (hc h𝒜c).2.2 A hA𝒜
  have hbase : baseFamily ∈ S := ⟨Subset.rfl, isAlmostDisjointFamily_baseFamily, by
    rintro _ ⟨y, rfl⟩
    exact ⟨y, tendsto_cofinite_inf_principal_range (tendsto_seqOf y)⟩⟩
  obtain ⟨ℳ, hbaseℳ, hmax⟩ := zorn_subset_nonempty S hchain baseFamily hbase
  refine ⟨ℳ, hbaseℳ, hmax.prop.2.1, hmax.prop.2.2, fun T hTinf ↦ ?_⟩
  by_contra hfin
  push Not at hfin
  let e0 : ℕ ↪ T := Set.Infinite.natEmbedding T hTinf
  let e : ℕ ↪ ℕ := e0.trans ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨l, _, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.isSeqCompact fun n ↦ Set.mem_univ (toI01 (e n))
  let T' : Set ℕ := Set.range (e ∘ φ)
  have hT'_sub : T' ⊆ T := by
    rintro _ ⟨k, rfl⟩
    exact (e0 (φ k)).2
  have hT'_inf : T'.Infinite :=
    Set.infinite_range_of_injective (e.injective.comp hφ_mono.injective)
  have hT'_conv : ∃ l : unitInterval,
      Tendsto toI01 (Filter.cofinite ⊓ Filter.principal T') (𝓝 l) :=
    ⟨l, tendsto_cofinite_inf_principal_range hφ_lim⟩
  have hT'_fin : ∀ A ∈ ℳ, (T' ∩ A).Finite := fun A hA ↦
    (hfin A hA).subset (inter_subset_inter_left A hT'_sub)
  have hT'_not : T' ∉ ℳ := fun hT'ℳ ↦ hT'_inf (by simpa using hT'_fin T' hT'ℳ)
  have hℳ' : insert T' ℳ ∈ S := ⟨hbaseℳ.trans (subset_insert T' ℳ),
    (Topology.isAlmostDisjointFamily_iff (insert T' ℳ)).mpr
      ⟨by rintro A (rfl | hA); exacts [hT'_inf, hmax.prop.2.1.infinite_of_mem hA],
       by rintro A (rfl | hA) B (rfl | hB) hne
          · exact (hne rfl).elim
          · exact hT'_fin B hB
          · simpa [Set.inter_comm] using hT'_fin A hA
          · exact hmax.prop.2.1.finite_inter hA hB hne⟩,
    by rintro A (rfl | hA); exacts [hT'_conv, hmax.prop.2.2 A hA]⟩
  exact hT'_not (hmax.le_of_ge hℳ' (subset_insert T' ℳ) (mem_insert T' ℳ))

/-- A maximal almost disjoint family `convMadFamily` on $\mathbb{N} \simeq \mathbb{Q} \cap [0, 1]$
whose members all converge in $[0, 1]$ along the cofinite trace filter. -/
noncomputable def convMadFamily : Set (Set ℕ) :=
  Classical.choose exists_convMadFamily

/-- The Mrówka–Isbell space $\Psi(\mathrm{convMadFamily})$ constructed from the convergent MAD
family `convMadFamily`. -/
abbrev convMadSpace : Type := Topology.PsiSpace convMadFamily

private lemma baseFamily_subset_convMadFamily : baseFamily ⊆ convMadFamily :=
  (Classical.choose_spec exists_convMadFamily).1

private lemma isAlmostDisjointFamily_convMadFamily :
    Topology.IsAlmostDisjointFamily convMadFamily :=
  (Classical.choose_spec exists_convMadFamily).2.1

private lemma convMadFamily_converges (A : convMadFamily) :
    ∃ l : unitInterval, Tendsto toI01 (Filter.cofinite ⊓ Filter.principal (A : Set ℕ)) (𝓝 l) :=
  (Classical.choose_spec exists_convMadFamily).2.2.1 A.1 A.2

/-- `convMadFamily` is a maximal almost disjoint family on $\mathbb{N}$. -/
theorem isMaximalAlmostDisjointFamily_convMadFamily :
    Topology.IsMaximalAlmostDisjointFamily convMadFamily :=
  (Topology.isMaximalAlmostDisjointFamily_def convMadFamily).mpr
    ⟨isAlmostDisjointFamily_convMadFamily,
     infinite_baseFamily.mono baseFamily_subset_convMadFamily,
     (Classical.choose_spec exists_convMadFamily).2.2.2⟩

/-- `convMadSpace` is a Tychonoff ($T_{3\frac{1}{2}}$) topological space. -/
theorem t35Space_convMadSpace : T35Space convMadSpace := by
  have : T2Space convMadSpace := Topology.t2Space_psiSpace isAlmostDisjointFamily_convMadFamily
  have : ZeroDimensionalSpace convMadSpace :=
    Topology.zeroDimensionalSpace_psiSpace isAlmostDisjointFamily_convMadFamily
  have : CompletelyRegularSpace convMadSpace := ⟨fun x F hF hxF ↦ by
    classical
    have hnhds := zeroDimensionalSpace_iff_nhds_hasBasis_isClopen.mp inferInstance x
    obtain ⟨U, ⟨hUclopen, hxU⟩, hUFc⟩ := hnhds.mem_iff.mp (hF.isOpen_compl.mem_nhds hxF)
    refine ⟨fun y ↦ if y ∈ U then (0 : unitInterval) else (1 : unitInterval), ?_,
      ite_eq_left_iff.mpr fun h ↦ (h hxU).elim,
      fun y hyF ↦ ite_eq_right_iff.mpr fun hyU ↦ (hUFc hyU hyF).elim⟩
    refine Continuous.if (fun y hy ↦ False.elim ?_) continuous_const continuous_const
    simp [hUclopen.frontier_eq] at hy⟩
  exact ⟨⟩

private lemma isCompact_psiBasicNbhd {𝒜 : Set (Set ℕ)} (A : 𝒜) (F : Set ℕ) :
    IsCompact (Topology.psiBasicNbhd A F) := by
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hUo hcov ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov (Topology.rem_mem_psiBasicNbhd A F))
  have hfin : {n : ℕ | n ∈ (A : Set ℕ) ∧ Topology.PsiSpace.nat n ∉ U i₀}.Finite :=
    Topology.isOpen_psiSpace_iff.mp (hUo i₀) A hi₀
  let G : Set ℕ := {n : ℕ | n ∈ (A : Set ℕ) \ F ∧ Topology.PsiSpace.nat n ∉ U i₀}
  have hG_fin : G.Finite := hfin.subset fun n ⟨⟨hnA, _⟩, hnU⟩ ↦ ⟨hnA, hnU⟩
  have hchoose : ∀ n : G, ∃ i : ι, Topology.PsiSpace.nat n.1 ∈ U i := fun n ↦
    Set.mem_iUnion.mp (hcov (Topology.mem_psiBasicNbhd_nat.mpr n.2.1))
  choose idx hidx using hchoose
  classical
  let s : Finset ι := insert i₀
    (hG_fin.toFinset.attach.image fun n ↦ idx ⟨n.1, hG_fin.mem_toFinset.mp n.2⟩)
  refine ⟨s, fun z hz ↦ ?_⟩
  rcases Topology.PsiSpace.eq_nat_or_rem z with ⟨n, rfl⟩ | ⟨B, rfl⟩
  · by_cases hn : Topology.PsiSpace.nat n ∈ U i₀
    · exact Set.mem_biUnion (Finset.mem_insert_self i₀ _) hn
    · have hnG : n ∈ G := ⟨Topology.mem_psiBasicNbhd_nat.mp hz, hn⟩
      refine Set.mem_biUnion (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨⟨n, hG_fin.mem_toFinset.mpr hnG⟩, Finset.mem_attach _ _, rfl⟩)) ?_
      exact hidx ⟨n, hnG⟩
  · obtain rfl : B = A := Topology.mem_psiBasicNbhd_rem.mp hz
    exact Set.mem_biUnion (Finset.mem_insert_self i₀ _) hi₀

/-- `convMadSpace` is locally compact. -/
theorem locallyCompactSpace_convMadSpace : LocallyCompactSpace convMadSpace := by
  have : T2Space convMadSpace := Topology.t2Space_psiSpace isAlmostDisjointFamily_convMadFamily
  have hwlc : WeaklyLocallyCompactSpace convMadSpace := ⟨fun x ↦ by
    rcases Topology.PsiSpace.eq_nat_or_rem x with ⟨n, rfl⟩ | ⟨A, rfl⟩
    · exact ⟨{Topology.PsiSpace.nat n}, isCompact_singleton,
        (Topology.isClopen_singleton_nat n).isOpen.mem_nhds rfl⟩
    · exact ⟨Topology.psiBasicNbhd A ∅, isCompact_psiBasicNbhd A ∅,
        (Topology.isOpen_psiBasicNbhd A Set.finite_empty).mem_nhds
          (Topology.rem_mem_psiBasicNbhd A ∅)⟩⟩
  exact inferInstance

/-- `convMadSpace` is pseudocompact. -/
theorem isPseudocompact_convMadSpace : TopologicalSpace.IsPseudocompact convMadSpace :=
  Topology.isPseudocompact_psiSpace isMaximalAlmostDisjointFamily_convMadFamily

/-- Every compact subset of `convMadSpace` is countable. -/
theorem countable_of_isCompact_convMadSpace (K : Set convMadSpace) (hK : IsCompact K) :
    K.Countable := by
  have : T2Space convMadSpace := Topology.t2Space_psiSpace isAlmostDisjointFamily_convMadFamily
  let S : Set convMadFamily := {A | Topology.PsiSpace.rem A ∈ K}
  have hS_comp : IsCompact (Topology.PsiSpace.rem '' S) :=
    hK.of_isClosed_subset (Topology.isClosed_image_rem S)
      (by rintro _ ⟨A, hA, rfl⟩; exact hA)
  obtain ⟨t, htcov⟩ := hS_comp.elim_finite_subcover
    (fun A : convMadFamily ↦ Topology.psiBasicNbhd A ∅)
    (fun A ↦ Topology.isOpen_psiBasicNbhd A Set.finite_empty)
    (by rintro _ ⟨A, _, rfl⟩; exact Set.mem_iUnion.mpr ⟨A, Topology.rem_mem_psiBasicNbhd A ∅⟩)
  have hS_sub : S ⊆ (t : Set convMadFamily) := fun A hA ↦ by
    obtain ⟨B, hBt, hAB⟩ := Set.mem_iUnion₂.mp (htcov ⟨A, hA, rfl⟩)
    exact (Topology.mem_psiBasicNbhd_rem.mp hAB) ▸ hBt
  have hS_cnt : (Topology.PsiSpace.rem '' S).Countable :=
    (t.countable_toSet.mono hS_sub).image _
  refine ((Set.countable_range Topology.PsiSpace.nat).union hS_cnt).mono fun x hx ↦ ?_
  rcases Topology.PsiSpace.eq_nat_or_rem x with ⟨n, rfl⟩ | ⟨A, rfl⟩
  · exact Or.inl (Set.mem_range_self n)
  · exact Or.inr ⟨A, hx, rfl⟩

end ConvergentMadFamily

/-! ### 2. Measure class collapses and limit surjection onto `[0, 1]` -/

section MeasureClassesAndLimitMap

/-- On `convMadSpace`, the $\tau$-additive measures $M_\tau(\mathrm{convMadSpace})$ collapse to
the discrete measures $M_d(\mathrm{convMadSpace})$. -/
theorem isMeasureClass_tau_eq_d_convMadSpace :
    isMeasureClass .tau convMadSpace = isMeasureClass .d convMadSpace := by
  refine Subset.antisymm (fun μ hμ ↦ ?_)
    ((isMeasureClass_d_subset_R convMadSpace).trans (isMeasureClass_R_subset_tau convMadSpace))
  have : T35Space convMadSpace := t35Space_convMadSpace
  have : LocallyCompactSpace convMadSpace := locallyCompactSpace_convMadSpace
  have hopen : IsOpen (Set.range (stoneCechUnit : convMadSpace → StoneCech convMadSpace)) :=
    (isHausdorffCompactification_stoneCechUnit.isOpen_range_iff_locallyCompactSpace).mpr
      locallyCompactSpace_convMadSpace
  let : MeasurableSpace (StoneCech convMadSpace) := borel (StoneCech convMadSpace)
  have : BorelSpace (StoneCech convMadSpace) := ⟨rfl⟩
  let var := measureDualVariation (StoneCech convMadSpace) μ
  have := regular_measureDualVariation (StoneCech convMadSpace) μ
  have := isFiniteMeasure_measureDualVariation (StoneCech convMadSpace) μ
  have hrem0 : var (Set.range (stoneCechUnit : convMadSpace → StoneCech convMadSpace))ᶜ = 0 :=
    mem_isMeasureClass_tau.mp hμ _ hopen.isClosed_compl.isCompact Subset.rfl
  let M : ℝ≥0∞ := var (Set.range (stoneCechUnit : convMadSpace → StoneCech convMadSpace))
  have hM_ne : M ≠ ⊤ := measure_ne_top var _
  have hex : ∀ n : ℕ, ∃ K ⊆ Set.range (stoneCechUnit : convMadSpace → StoneCech convMadSpace),
      IsCompact K ∧ M.toReal - var.real K ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    by_cases hpos : 0 < M.toReal - 1 / ((n : ℝ) + 1)
    · have hlt : ENNReal.ofReal (M.toReal - 1 / ((n : ℝ) + 1)) < M := by
        rw [ENNReal.ofReal_lt_iff_lt_toReal hpos.le hM_ne]
        have hpos1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      obtain ⟨K, hKsub, hKc, hKgt⟩ := hopen.measurableSet.exists_lt_isCompact hlt
      have hK_real : M.toReal - 1 / ((n : ℝ) + 1) < var.real K := by
        rw [measureReal_def]
        exact (ENNReal.ofReal_lt_iff_lt_toReal hpos.le (measure_ne_top var K)).mp hKgt
      exact ⟨K, hKsub, hKc, by linarith⟩
    · refine ⟨∅, empty_subset _, isCompact_empty, ?_⟩
      simp only [measureReal_empty, sub_zero]
      linarith
  choose K hKsub hKc hKapprox using hex
  let L : ℕ → Set convMadSpace := fun n ↦ stoneCechUnit ⁻¹' K n
  have hL_cnt : ∀ n, (L n).Countable := fun n ↦ by
    refine countable_of_isCompact_convMadSpace (L n) ?_
    rw [isHausdorffCompactification_stoneCechUnit.isEmbedding.isInducing.isCompact_iff,
      Set.image_preimage_eq_iff.mpr (hKsub n)]
    exact hKc n
  let C : Set convMadSpace := ⋃ n : ℕ, L n
  have hC_cnt : C.Countable := countable_iUnion hL_cnt
  have hC_img : (stoneCechUnit '' C) = ⋃ n : ℕ, K n := by
    simp only [C, image_iUnion, L]
    exact iUnion_congr fun n ↦ Set.image_preimage_eq_iff.mpr (hKsub n)
  have hdiff0 : var (Set.range (stoneCechUnit : convMadSpace → StoneCech convMadSpace) \
      ⋃ n : ℕ, K n) = 0 := by
    refine (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hmono : var.real (Set.range stoneCechUnit \ ⋃ m : ℕ, K m) ≤
        var.real (Set.range stoneCechUnit \ K n) := by
      simp only [measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (sdiff_subset_sdiff_right (subset_iUnion K n)))
    have hsplit : var (Set.range stoneCechUnit ∩ K n) +
        var (Set.range stoneCechUnit \ K n) = M :=
      measure_inter_add_sdiff (Set.range stoneCechUnit) (hKc n).isClosed.measurableSet
    rw [inter_eq_right.mpr (hKsub n)] at hsplit
    have hreal : var.real (K n) + var.real (Set.range stoneCechUnit \ K n) = M.toReal := by
      simp only [measureReal_def, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      exact congrArg ENNReal.toReal hsplit
    linarith [hKapprox n]
  refine mem_isMeasureClass_d.mpr ⟨C, hC_cnt, ?_⟩
  refine nonpos_iff_eq_zero.mp ((measure_mono ?_).trans_eq (measure_union_null hrem0 hdiff0))
  rw [hC_img]
  intro z hz
  by_cases hzr : z ∈ Set.range (stoneCechUnit : convMadSpace → StoneCech convMadSpace)
  · exact Or.inr ⟨hzr, hz⟩
  · exact Or.inl hzr

/-- On `convMadSpace`, the Radon measures $M_R(\mathrm{convMadSpace})$ collapse to
$M_d(\mathrm{convMadSpace})$. -/
theorem isMeasureClass_R_eq_d_convMadSpace :
    isMeasureClass .R convMadSpace = isMeasureClass .d convMadSpace :=
  Subset.antisymm
    ((isMeasureClass_R_subset_tau convMadSpace).trans isMeasureClass_tau_eq_d_convMadSpace.subset)
    (isMeasureClass_d_subset_R convMadSpace)

private lemma isMeasureClass_sigma_eq_univ_of_isPseudocompact (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.IsPseudocompact X] :
    isMeasureClass .sigma X = Set.univ := by
  refine Set.eq_univ_of_forall fun μ ↦ mem_isMeasureClass_sigma.mpr fun K hK hG hKsub ↦ ?_
  by_cases hKe : K = ∅
  · subst hKe; exact measure_empty
  · exfalso
    obtain ⟨z₀, hz₀⟩ := Set.nonempty_iff_ne_empty.mpr hKe
    obtain ⟨U, hUo, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hG
    have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
    choose g hg0 hg1 hg01 using fun n : ℕ ↦
      exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := z₀))
        (hUo n).isClosed_compl (Set.disjoint_singleton_left.mpr fun hzc ↦
          hzc (Set.mem_iInter.mp hz₀ n))
    have hbound : ∀ (n : ℕ) (z : StoneCech X), ‖(1 / 2 : ℝ) ^ (n + 1) * g n z‖ ≤
        (1 / 2 : ℝ) ^ (n + 1) := fun n z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hg01 n z).1)]
      exact mul_le_of_le_one_right (by positivity) (hg01 n z).2
    let G : C(StoneCech X, ℝ) :=
      ⟨fun z ↦ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * g n z,
        continuous_tsum (fun n ↦ continuous_const.mul (g n).continuous)
          (summable_geometric_two.comp_injective Nat.succ_injective) hbound⟩
    have hGz₀ : G z₀ = 0 := by
      simp [G, show ∀ n, g n z₀ = 0 from fun n ↦ hg0 n (Set.mem_singleton z₀)]
    have hG_pos : ∀ x : X, 0 < G (stoneCechUnit x) := fun x ↦ by
      have hnotK : stoneCechUnit x ∉ ⋂ n, U n := fun hmem ↦ hKsub hmem (Set.mem_range_self x)
      obtain ⟨n, hn⟩ := by simpa only [Set.mem_iInter, not_forall] using hnotK
      have hgn : g n (stoneCechUnit x) = 1 := hg1 n hn
      have hsum : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * g k (stoneCechUnit x)) :=
        (summable_geometric_two.comp_injective Nat.succ_injective).of_norm_bounded
          fun k ↦ hbound k (stoneCechUnit x)
      calc (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
        _ = (1 / 2 : ℝ) ^ (n + 1) * g n (stoneCechUnit x) := by rw [hgn, mul_one]
        _ ≤ G (stoneCechUnit x) := hsum.le_tsum n fun k _ ↦
            mul_nonneg (by positivity) (hg01 k (stoneCechUnit x)).1
    let φ : C(X, ℝ) := ⟨fun x ↦ 1 / G (stoneCechUnit x),
      continuous_const.div (G.continuous.comp continuous_stoneCechUnit) fun x ↦ (hG_pos x).ne'⟩
    obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
      (TopologicalSpace.IsPseudocompact.isBounded_range φ)
    let M₁ : ℝ := max M 1
    have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hle : ∀ x : X, 1 / M₁ ≤ G (stoneCechUnit x) := fun x ↦ by
      have hφx : φ x ≤ M₁ := by
        have hball := Metric.mem_closedBall.mp (hM (Set.mem_range_self x))
        rw [Real.dist_eq, sub_zero] at hball
        exact (le_abs_self _).trans (hball.trans (le_max_left M 1))
      exact (div_le_iff₀ hM₁).mpr (((div_le_iff₀ (hG_pos x)).mp hφx).trans_eq (mul_comm _ _))
    have hcl : 1 / M₁ ≤ G z₀ := (isClosed_le continuous_const G.continuous).closure_subset_iff.mpr
      (Set.range_subset_iff.mpr hle)
      ((denseRange_stoneCechUnit (α := X)).closure_range ▸ Set.mem_univ z₀)
    rw [hGz₀] at hcl
    linarith [one_div_pos.mpr hM₁]

/-- On `convMadSpace`, every measure in $M(\beta\,\mathrm{convMadSpace})$ is $\sigma$-additive:
$M_\sigma(\mathrm{convMadSpace}) = M(\beta\,\mathrm{convMadSpace})$. -/
theorem isMeasureClass_sigma_eq_univ_convMadSpace :
    isMeasureClass .sigma convMadSpace = Set.univ :=
  have := isPseudocompact_convMadSpace
  isMeasureClass_sigma_eq_univ_of_isPseudocompact convMadSpace

private noncomputable def limitPoint (A : convMadFamily) : unitInterval :=
  Classical.choose (convMadFamily_converges A)

private lemma limitPoint_spec (A : convMadFamily) :
    Tendsto toI01 (Filter.cofinite ⊓ Filter.principal (A : Set ℕ)) (𝓝 (limitPoint A)) :=
  Classical.choose_spec (convMadFamily_converges A)

/-- Canonical continuous surjection `convMadSpace → [0, 1]` sending `n` to `enumQ n` and each
remainder point `A ∈ convMadFamily` to its limit point in `[0, 1]`. -/
noncomputable def convLimitMap : C(convMadSpace, unitInterval) where
  toFun := Sum.elim toI01 limitPoint
  continuous_toFun := continuous_def.mpr fun U hUo ↦
    Topology.isOpen_psiSpace_iff.mpr fun A hAU ↦ by
      have hU_nhds : U ∈ 𝓝 (limitPoint A) := hUo.mem_nhds hAU
      obtain ⟨s, hs, t, ht, hsub⟩ :=
        Filter.mem_inf_iff.mp (Filter.tendsto_def.mp (limitPoint_spec A) U hU_nhds)
      have hs_fin : sᶜ.Finite := Filter.mem_cofinite.mp hs
      have hAt : (A : Set ℕ) ⊆ t := Filter.mem_principal.mp ht
      refine hs_fin.subset fun n ⟨hnA, hnU⟩ hns ↦ hnU ?_
      change toI01 n ∈ U
      have hmem : n ∈ s ∩ t := ⟨hns, hAt hnA⟩
      rw [← hsub] at hmem
      exact hmem

/-- `convLimitMap : convMadSpace → [0, 1]` is surjective. -/
theorem surjective_convLimitMap : Function.Surjective convLimitMap := fun y ↦ by
  let A : convMadFamily := ⟨Set.range (seqOf y), baseFamily_subset_convMadFamily ⟨y, rfl⟩⟩
  refine ⟨Topology.PsiSpace.rem A, ?_⟩
  change limitPoint A = y
  have : (Filter.cofinite ⊓ Filter.principal (A : Set ℕ)).NeBot :=
    neBot_cofinite_inf_principal (isAlmostDisjointFamily_convMadFamily.infinite_of_mem A.2)
  exact tendsto_nhds_unique (limitPoint_spec A)
    (tendsto_cofinite_inf_principal_range (tendsto_seqOf y))

/-- The metrizable pushforward property (formerly condition `(v)` of Theorem `t:main:1`, removed
in `v2`, `About this version` `(a)` `gums-en-corrected.tex:979`) holds on `convMadSpace`: every
continuous surjection onto a metrizable space `Y` pushes all measures in
$M(\beta\,\mathrm{convMadSpace})$ into $M_R(Y)$. -/
theorem pushforward_convMadSpace.{u} (Y : Type u) [TopologicalSpace Y] [MetrizableSpace Y]
    (f : C(convMadSpace, Y)) (hf : Function.Surjective f) :
    Set.MapsTo (measureDualMap (stoneCechMap f)) Set.univ (isMeasureClass .R Y) := by
  have : TopologicalSpace.IsPseudocompact Y :=
    isPseudocompact_convMadSpace.of_continuous_surjective f.continuous hf
  have : CompactSpace Y := TopologicalSpace.IsPseudocompact.compactSpace_of_metrizableSpace
  intro μ _
  refine mem_isMeasureClass_R.mpr ⟨Set.univ, isCompact_univ.isSigmaCompact, ?_⟩
  have hrem : (Set.range (stoneCechUnit : Y → StoneCech Y))ᶜ = ∅ := by
    have h := IsHausdorffCompactification.remainder_eq_empty_of_compactSpace
      (isHausdorffCompactification_stoneCechUnit (X := Y))
    rwa [TopologicalSpace.compactificationRemainder_def] at h
  rw [Set.image_univ, hrem]
  exact measure_empty

end MeasureClassesAndLimitMap

/-! ### 3. Lebesgue functional, Hahn–Banach lift, and v2 counterexamples -/

section Refutations

/-- Probability dual functional on `C([0, 1], ℝ)` induced by Lebesgue measure on `[0, 1]`. -/
noncomputable def lebesgueUnitDual : MeasureDual unitInterval :=
  (WeakDual.toStrongDual (𝕜 := ℝ) (E := C(unitInterval, ℝ))).symm <|
    LinearMap.mkContinuous
      { toFun := fun g ↦
          ∫ t in Set.Icc (0 : ℝ) 1, g (Set.projIcc (0 : ℝ) 1 zero_le_one t) ∂volume
        map_add' := fun g₁ g₂ ↦ by
          have hint : ∀ g : C(unitInterval, ℝ),
              IntegrableOn (fun t : ℝ ↦ g (Set.projIcc (0 : ℝ) 1 zero_le_one t))
                (Set.Icc (0 : ℝ) 1) volume := fun g ↦
            (g.continuous.comp continuous_projIcc).continuousOn.integrableOn_Icc
          simpa using integral_add (hint g₁) (hint g₂)
        map_smul' := fun c g ↦ by
          simpa [smul_eq_mul] using
            integral_smul c (fun t : ℝ ↦ g (Set.projIcc (0 : ℝ) 1 zero_le_one t)) }
      1 fun g ↦ by
        rw [one_mul]
        have hint : IntegrableOn (fun t : ℝ ↦ g (Set.projIcc (0 : ℝ) 1 zero_le_one t))
            (Set.Icc (0 : ℝ) 1) volume :=
          (g.continuous.comp continuous_projIcc).continuousOn.integrableOn_Icc
        refine (norm_integral_le_integral_norm _).trans ?_
        have hconst : IntegrableOn (fun _ : ℝ ↦ ‖g‖) (Set.Icc (0 : ℝ) 1) volume :=
          integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
        refine (integral_mono hint.norm hconst fun t ↦ ?_).trans ?_
        · simpa [Real.norm_eq_abs] using
            ContinuousMap.norm_coe_le_norm g (Set.projIcc (0 : ℝ) 1 zero_le_one t)
        · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]
          norm_num

/-- Evaluation formula for `lebesgueUnitDual`. -/
@[simp]
theorem lebesgueUnitDual_apply (g : C(unitInterval, ℝ)) :
    lebesgueUnitDual g =
      ∫ t in Set.Icc (0 : ℝ) 1, g (Set.projIcc (0 : ℝ) 1 zero_le_one t) ∂volume := by
  rw [lebesgueUnitDual]
  rfl

/-- `lebesgueUnitDual` is a probability measure on `[0, 1]`. -/
theorem lebesgueUnitDual_mem_probMeasures : lebesgueUnitDual ∈ probMeasures unitInterval := by
  refine (mem_probMeasures_iff unitInterval).mpr
    ⟨(mem_nonnegMeasures_iff unitInterval).mpr ?_, ?_⟩
  · intro g hg
    rw [lebesgueUnitDual_apply]
    exact setIntegral_nonneg measurableSet_Icc fun t _ ↦ hg _
  · rw [lebesgueUnitDual_apply]
    simp only [ContinuousMap.coe_one, Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
    rw [Measure.real, Real.volume_Icc]
    norm_num

private noncomputable def convLimitMapExt : C(StoneCech convMadSpace, unitInterval) :=
  ⟨stoneCechExtend convLimitMap.continuous, continuous_stoneCechExtend convLimitMap.continuous⟩

private lemma surjective_convLimitMapExt : Function.Surjective convLimitMapExt := fun y ↦ by
  obtain ⟨x, hx⟩ := surjective_convLimitMap y
  exact ⟨stoneCechUnit x, (stoneCechExtend_stoneCechUnit convLimitMap.continuous x).trans hx⟩

private lemma exists_lebesgueLift :
    ∃ μ : MeasureDual (StoneCech convMadSpace),
      μ ∈ probMeasures (StoneCech convMadSpace) ∧
      ∀ g : C(unitInterval, ℝ), μ (g.comp convLimitMapExt) = lebesgueUnitDual g := by
  let Φ : C(unitInterval, ℝ) →ₗᵢ[ℝ] C(StoneCech convMadSpace, ℝ) :=
    { toFun := fun g ↦ g.comp convLimitMapExt
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun g ↦ le_antisymm
        (ContinuousMap.norm_le _ (norm_nonneg g) |>.mpr fun z ↦
          ContinuousMap.norm_coe_le_norm g (convLimitMapExt z))
        (ContinuousMap.norm_le _ (norm_nonneg (g.comp convLimitMapExt)) |>.mpr fun y ↦ by
          obtain ⟨z, rfl⟩ := surjective_convLimitMapExt y
          exact ContinuousMap.norm_coe_le_norm (g.comp convLimitMapExt) z) }
  let p : Subspace ℝ C(StoneCech convMadSpace, ℝ) := LinearMap.range Φ.toLinearMap
  let e : C(unitInterval, ℝ) ≃ₗ[ℝ] p := LinearEquiv.ofInjective Φ.toLinearMap Φ.injective
  have he_norm : ∀ x : p, ‖e.symm x‖ = ‖(x : C(StoneCech convMadSpace, ℝ))‖ := fun x ↦ by
    have hx : (x : C(StoneCech convMadSpace, ℝ)) = Φ (e.symm x) := by
      have h := e.apply_symm_apply x
      exact congrArg Subtype.val h.symm
    rw [hx, Φ.norm_map]
  let f₀Lin : p →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ lebesgueUnitDual (e.symm x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by simp only [map_smul, RingHom.id_apply, smul_eq_mul] }
  have hf₀_bound : ∀ x : p, ‖f₀Lin x‖ ≤ 1 * ‖x‖ := fun x ↦ by
    rw [one_mul]
    change |lebesgueUnitDual (e.symm x)| ≤ ‖(x : C(StoneCech convMadSpace, ℝ))‖
    rw [← he_norm x]
    have hle := (measureDualToStrong unitInterval lebesgueUnitDual).le_opNorm (e.symm x)
    have hprob := (mem_probMeasures_iff unitInterval).mp lebesgueUnitDual_mem_probMeasures
    rw [measureDualToStrong_apply,
      norm_eq_apply_one_of_mem_nonnegMeasures hprob.1, hprob.2, one_mul] at hle
    exact hle
  let f₀ : StrongDual ℝ p := LinearMap.mkContinuous f₀Lin 1 hf₀_bound
  obtain ⟨G, hGext, hGnorm⟩ := exists_extension_norm_eq p f₀
  let μ : MeasureDual (StoneCech convMadSpace) :=
    (WeakDual.toStrongDual (𝕜 := ℝ) (E := C(StoneCech convMadSpace, ℝ))).symm G
  have hcomp : ∀ g : C(unitInterval, ℝ), μ (g.comp convLimitMapExt) = lebesgueUnitDual g := by
    intro g
    change G (Φ g) = lebesgueUnitDual g
    have hmem : Φ g = (e g : C(StoneCech convMadSpace, ℝ)) := rfl
    rw [hmem, hGext (e g)]
    change lebesgueUnitDual (e.symm (e g)) = lebesgueUnitDual g
    rw [e.symm_apply_apply]
  have hμ1 : μ 1 = 1 := by
    have h1 : (1 : C(StoneCech convMadSpace, ℝ)) =
        (1 : C(unitInterval, ℝ)).comp convLimitMapExt := rfl
    rw [h1, hcomp 1, ((mem_probMeasures_iff unitInterval).mp lebesgueUnitDual_mem_probMeasures).2]
  have hnorm_le : ‖measureDualToStrong (StoneCech convMadSpace) μ‖ ≤ 1 := by
    have hG_eq : measureDualToStrong (StoneCech convMadSpace) μ = G :=
      ContinuousLinearMap.ext fun g ↦ measureDualToStrong_apply _ μ g
    rw [hG_eq, hGnorm]
    exact LinearMap.mkContinuous_norm_le f₀Lin zero_le_one hf₀_bound
  have hnorm_ge : 1 ≤ ‖measureDualToStrong (StoneCech convMadSpace) μ‖ := by
    have h1 := (measureDualToStrong (StoneCech convMadSpace) μ).le_opNorm 1
    rw [measureDualToStrong_apply, hμ1, norm_one] at h1
    have hnorm1 : ‖(1 : C(StoneCech convMadSpace, ℝ))‖ ≤ 1 :=
      (ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp
    linarith [mul_le_mul_of_nonneg_left hnorm1 (norm_nonneg (measureDualToStrong _ μ))]
  have hnorm_eq : ‖measureDualToStrong (StoneCech convMadSpace) μ‖ = μ 1 :=
    (le_antisymm hnorm_le hnorm_ge).trans hμ1.symm
  exact ⟨μ, (mem_probMeasures_iff _).mpr ⟨mem_nonnegMeasures_of_apply_one_eq_norm hnorm_eq, hμ1⟩,
    hcomp⟩

/-- Hahn–Banach lift of `lebesgueUnitDual` along `stoneCechExtend convLimitMap.continuous`
to a probability measure on `StoneCech convMadSpace`. -/
noncomputable def lebesgueLift : MeasureDual (StoneCech convMadSpace) :=
  Classical.choose exists_lebesgueLift

/-- `lebesgueLift` is a probability measure on `StoneCech convMadSpace`. -/
theorem lebesgueLift_mem_probMeasures :
    lebesgueLift ∈ probMeasures (StoneCech convMadSpace) :=
  (Classical.choose_spec exists_lebesgueLift).1

/-- `lebesgueLift` extends `lebesgueUnitDual` along `stoneCechExtend convLimitMap.continuous`. -/
theorem lebesgueLift_comp (g : C(unitInterval, ℝ)) :
    lebesgueLift (g.comp ⟨stoneCechExtend convLimitMap.continuous,
      continuous_stoneCechExtend convLimitMap.continuous⟩) = lebesgueUnitDual g :=
  (Classical.choose_spec exists_lebesgueLift).2 g

private noncomputable def powI01 (n : ℕ) : C(unitInterval, ℝ) :=
  ⟨fun y : unitInterval ↦ (y : ℝ) ^ n, continuous_subtype_val.pow n⟩

private noncomputable def powLift (n : ℕ) : C(StoneCech convMadSpace, ℝ) :=
  (powI01 n).comp convLimitMapExt

private lemma lebesgueUnitDual_variation_compl_ne_zero {D : Set unitInterval}
    (hD_cnt : D.Countable)
    (hDc_null : let _ : MeasurableSpace unitInterval := borel unitInterval
      measureDualVariation unitInterval lebesgueUnitDual Dᶜ = 0) : False := by
  let : MeasurableSpace unitInterval := borel unitInterval
  have : BorelSpace unitInterval := ⟨rfl⟩
  let var := measureDualVariation unitInterval lebesgueUnitDual
  have := isFiniteMeasure_measureDualVariation unitInterval lebesgueUnitDual
  have huniv : var Set.univ = 1 := by
    have h1 := norm_measureDualToStrong_eq_variation unitInterval lebesgueUnitDual
    rw [norm_eq_apply_one_of_mem_nonnegMeasures
      ((mem_probMeasures_iff unitInterval).mp lebesgueUnitDual_mem_probMeasures).1,
      ((mem_probMeasures_iff unitInterval).mp lebesgueUnitDual_mem_probMeasures).2] at h1
    exact (ENNReal.toReal_eq_one_iff _).mp h1.symm
  have hD_one : var D = 1 := by
    have hsum := (measure_add_measure_compl hD_cnt.measurableSet (μ := var)).trans huniv
    rw [hDc_null, add_zero] at hsum
    exact hsum
  have hex_pt : ∃ x₀ ∈ D, var {x₀} ≠ 0 := by
    by_contra hall
    push Not at hall
    have hD0 : var D = 0 := by
      rw [← Set.biUnion_of_singleton D]
      exact (measure_biUnion_null_iff hD_cnt).mpr hall
    rw [hD0] at hD_one
    exact zero_ne_one hD_one
  obtain ⟨x₀, _, hx₀⟩ := hex_pt
  have hx₀_pos : 0 < var.real {x₀} := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hx₀ (measure_ne_top var {x₀})
  let δ : ℝ := var.real {x₀} / 4
  have hδ : 0 < δ := by positivity
  let tent : C(unitInterval, ℝ) :=
    ⟨fun y ↦ max 0 (1 - |(y : ℝ) - (x₀ : ℝ)| / δ),
      continuous_const.max (continuous_const.sub
        (((continuous_subtype_val.sub continuous_const).abs).div_const δ))⟩
  have htent_nn : ∀ y : unitInterval, 0 ≤ tent y := fun _ ↦ le_max_left _ _
  have htent_le1 : ∀ y : unitInterval, tent y ≤ 1 := fun y ↦ by
    refine max_le zero_le_one ?_
    linarith [div_nonneg (abs_nonneg ((y : ℝ) - (x₀ : ℝ))) hδ.le]
  have htent_x₀ : tent x₀ = 1 := by
    simp [tent]
  have hlo : var.real {x₀} ≤ lebesgueUnitDual tent := by
    rw [measureDual_apply_eq_integral_of_mem_nonnegMeasures
      ((mem_probMeasures_iff unitInterval).mp lebesgueUnitDual_mem_probMeasures).1 tent]
    have hset : ∫ y in ({x₀} : Set unitInterval), tent y ∂var = var.real {x₀} := by
      rw [Measure.restrict_singleton, integral_smul_measure,
        integral_dirac' _ _ tent.continuous.stronglyMeasurable, smul_eq_mul, htent_x₀, mul_one,
        measureReal_def]
    rw [← hset]
    exact setIntegral_le_integral tent.continuous.integrable_of_compactSpace
      (ae_of_all var htent_nn)
  have hhi : lebesgueUnitDual tent ≤ 2 * δ := by
    rw [lebesgueUnitDual_apply]
    let Iδ : Set ℝ := Set.Icc ((x₀ : ℝ) - δ) ((x₀ : ℝ) + δ)
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, tent (Set.projIcc (0 : ℝ) 1 zero_le_one t) ≤
        Iδ.indicator (fun _ ↦ (1 : ℝ)) t := fun t ht ↦ by
      by_cases htI : t ∈ Iδ
      · rw [Set.indicator_of_mem htI]
        exact htent_le1 _
      · rw [Set.indicator_of_notMem htI]
        have hproj : (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = t :=
          congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ht)
        have hge : δ ≤ |t - (x₀ : ℝ)| := by
          by_contra hlt
          rw [not_le, abs_sub_lt_iff] at hlt
          exact htI ⟨by linarith, by linarith⟩
        have hle0 : 1 - |(Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) - (x₀ : ℝ)| / δ ≤ 0 := by
          rw [hproj, sub_nonpos, one_le_div hδ]
          exact hge
        exact le_of_eq (max_eq_left hle0)
    have hint₁ : IntegrableOn (fun t : ℝ ↦ tent (Set.projIcc (0 : ℝ) 1 zero_le_one t))
        (Set.Icc (0 : ℝ) 1) volume :=
      (tent.continuous.comp continuous_projIcc).continuousOn.integrableOn_Icc
    have hint₂_vol : Integrable (Iδ.indicator (fun _ ↦ (1 : ℝ))) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (C := (1 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne))
    have h1 := setIntegral_mono_on hint₁ hint₂_vol.integrableOn measurableSet_Icc hpt
    have h2 : ∫ t in Set.Icc (0 : ℝ) 1, Iδ.indicator (fun _ ↦ (1 : ℝ)) t ∂volume ≤
        ∫ t, Iδ.indicator (fun _ ↦ (1 : ℝ)) t ∂volume :=
      setIntegral_le_integral hint₂_vol
        (ae_of_all volume fun t ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t)
    have h3 : ∫ t, Iδ.indicator (fun _ ↦ (1 : ℝ)) t ∂volume = 2 * δ := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Icc]
      have hdiff : ((x₀ : ℝ) + δ) - ((x₀ : ℝ) - δ) = 2 * δ := by ring
      rw [hdiff, ENNReal.toReal_ofReal (by positivity)]
    exact (h1.trans h2).trans_eq h3
  dsimp only [δ] at hhi
  linarith

private lemma not_exists_d_eq_lebesgueLift :
    ¬ ∃ ν ∈ isMeasureClass .d convMadSpace,
        ∀ n : ℕ, ν (powLift n) = lebesgueLift (powLift n) := by
  rintro ⟨ν, hνd, hνeq⟩
  let η : MeasureDual unitInterval := measureDualMap convLimitMapExt ν
  have hη_pow : ∀ n : ℕ, η (powI01 n) = lebesgueUnitDual (powI01 n) := fun n ↦ by
    dsimp only [η]
    rw [measureDualMap_apply]
    change ν (powLift n) = lebesgueUnitDual (powI01 n)
    rw [hνeq n]
    exact lebesgueLift_comp (powI01 n)
  let Psub : Submodule ℝ C(unitInterval, ℝ) := Submodule.span ℝ (Set.range powI01)
  have hmul : ∀ f ∈ Psub, ∀ g ∈ Psub, f * g ∈ Psub := fun f hf g hg ↦ by
    induction hf using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨m, rfl⟩ := h
      induction hg using Submodule.span_induction with
      | mem _ h' =>
        obtain ⟨n, rfl⟩ := h'
        refine Submodule.subset_span ⟨m + n, ContinuousMap.ext fun y ↦ ?_⟩
        simp only [powI01, ContinuousMap.mul_apply, ContinuousMap.coe_mk, pow_add]
      | zero => simp [Psub.zero_mem]
      | add x y _ _ hx hy => rw [mul_add]; exact Psub.add_mem hx hy
      | smul a x _ hx => rw [mul_smul_comm]; exact Psub.smul_mem a hx
    | zero => simp [Psub.zero_mem]
    | add x y _ _ hx hy => rw [add_mul]; exact Psub.add_mem hx hy
    | smul a x _ hx => rw [smul_mul_assoc]; exact Psub.smul_mem a hx
  let A : Subalgebra ℝ C(unitInterval, ℝ) :=
    { carrier := (Psub : Set C(unitInterval, ℝ))
      mul_mem' := fun hf hg ↦ hmul _ hf _ hg
      one_mem' := Submodule.subset_span ⟨0, ContinuousMap.ext fun y ↦ by simp [powI01]⟩
      add_mem' := fun hf hg ↦ Psub.add_mem hf hg
      zero_mem' := Psub.zero_mem
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Psub.smul_mem r (Submodule.subset_span ⟨0, ContinuousMap.ext fun y ↦ by
          simp [powI01]⟩) }
  have hsep : A.SeparatesPoints := fun x y hxy ↦ by
    refine ⟨powI01 1, ⟨powI01 1, Submodule.subset_span ⟨1, rfl⟩, rfl⟩, ?_⟩
    simpa [powI01] using Subtype.coe_ne_coe.mpr hxy
  have hA_dense : Dense (A : Set C(unitInterval, ℝ)) := by
    rw [dense_iff_closure_eq, ← Subalgebra.topologicalClosure_coe A,
      ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep]
    rfl
  have hη_eq : η = lebesgueUnitDual := DFunLike.ext _ _ fun g ↦ by
    rw [← measureDualToStrong_apply unitInterval η g,
      ← measureDualToStrong_apply unitInterval lebesgueUnitDual g]
    refine congrFun ((measureDualToStrong unitInterval η).continuous.ext_on hA_dense
      (measureDualToStrong unitInterval lebesgueUnitDual).continuous fun f hf ↦ ?_) g
    have hfP : f ∈ Psub := hf
    clear hf
    induction hfP using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨n, rfl⟩ := h
      rw [measureDualToStrong_apply, measureDualToStrong_apply]
      exact hη_pow n
    | zero => simp
    | add x y _ _ hx hy =>
      rw [measureDualToStrong_apply, measureDualToStrong_apply] at hx hy ⊢
      rw [map_add, map_add, hx, hy]
    | smul a x _ hx =>
      rw [measureDualToStrong_apply, measureDualToStrong_apply] at hx ⊢
      rw [map_smul, map_smul, hx]
  obtain ⟨C, hC_cnt, hC_null⟩ := mem_isMeasureClass_d.mp hνd
  let D : Set unitInterval := convLimitMap '' C
  have hD_cnt : D.Countable := hC_cnt.image convLimitMap
  let : MeasurableSpace unitInterval := borel unitInterval
  have hDc_null : measureDualVariation unitInterval lebesgueUnitDual Dᶜ = 0 := by
    have hpre : convLimitMapExt ⁻¹' Dᶜ ⊆ (stoneCechUnit '' C)ᶜ := by
      rintro z hz ⟨x, hxC, rfl⟩
      exact hz ⟨x, hxC, (stoneCechExtend_stoneCechUnit convLimitMap.continuous x).symm⟩
    refine nonpos_iff_eq_zero.mp ?_
    calc measureDualVariation unitInterval lebesgueUnitDual Dᶜ
          = measureDualVariation unitInterval (measureDualMap convLimitMapExt ν) Dᶜ := by
              rw [← hη_eq]
      _ ≤ measureDualVariation (StoneCech convMadSpace) ν (convLimitMapExt ⁻¹' Dᶜ) :=
          measureDualVariation_measureDualMap_le convLimitMapExt ν Dᶜ
      _ ≤ measureDualVariation (StoneCech convMadSpace) ν (stoneCechUnit '' C)ᶜ :=
          measure_mono hpre
      _ = 0 := hC_null
  exact lebesgueUnitDual_variation_compl_ne_zero hD_cnt hDc_null

/-- Non-vacuity witness for the Mrówka–Isbell counterexample `convMadSpace`: it is Tychonoff
($T_{3\frac{1}{2}}$), pseudocompact, and locally compact. -/
theorem nonvacuous_psiCounterexample :
    T35Space convMadSpace ∧ TopologicalSpace.IsPseudocompact convMadSpace ∧
      LocallyCompactSpace convMadSpace :=
  ⟨t35Space_convMadSpace, isPseudocompact_convMadSpace, locallyCompactSpace_convMadSpace⟩

/-- Verification of the `v2` retraction of Corollary `c:main:1` (`gums-en-corrected.tex:747-749`,
marked `(Incorrect statement.)`, and `About this version` `(b)` `L980`): there exists a
pseudocompact (even locally compact) Tychonoff space `X` that is not universally
$M_a^*$-measurable. -/
theorem refute_corollary_main_1 :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T35Space X ∧ TopologicalSpace.IsPseudocompact X ∧
        ¬ IsUniversallyQPStarMeasurable .M .a X := by
  refine ⟨convMadSpace, inferInstance, t35Space_convMadSpace, isPseudocompact_convMadSpace,
    fun h ↦ ?_⟩
  rw [isUniversallyQPStarMeasurable_iff] at h
  have hsub : isMeasureClass .R convMadSpace ⊆ isMeasureClass .a convMadSpace :=
    (isMeasureClass_R_subset_tau convMadSpace).trans
      ((isMeasureClass_tau_subset_sigma convMadSpace).trans
        (isMeasureClass_sigma_subset_a convMadSpace))
  have h4 := ((tfae_universallyM_pq_measurable hsub).out 2 4).mp h
  obtain ⟨ν, hνR, hνeq⟩ := h4 lebesgueLift mem_isMeasureClass_a powLift
  rw [isMeasureClass_R_eq_d_convMadSpace] at hνR
  exact not_exists_d_eq_lebesgueLift ⟨ν, hνR, hνeq⟩

private lemma pushforward_tau_sigma_convMadSpace.{u} :
    ∀ (Y : Type u) [TopologicalSpace Y] [MetrizableSpace Y]
      (f : C(convMadSpace, Y)), Function.Surjective f →
        Set.MapsTo (measureDualMap (stoneCechMap f)) (isMeasureClass .sigma convMadSpace)
          (isMeasureClass .tau Y) := by
  intro Y _ _ f hf
  rw [isMeasureClass_sigma_eq_univ_convMadSpace]
  exact (pushforward_convMadSpace Y f hf).mono_right (isMeasureClass_R_subset_tau Y)

private lemma not_seq_match_tau_sigma_convMadSpace :
    ¬ (∀ μ ∈ isMeasureClass .sigma convMadSpace, ∀ h : ℕ → C(StoneCech convMadSpace, ℝ),
        ∃ ν ∈ isMeasureClass .tau convMadSpace, ∀ n : ℕ, ν (h n) = μ (h n)) := by
  intro h4
  have hL : lebesgueLift ∈ isMeasureClass .sigma convMadSpace := by
    rw [isMeasureClass_sigma_eq_univ_convMadSpace]
    exact Set.mem_univ _
  obtain ⟨ν, hντ, hνeq⟩ := h4 lebesgueLift hL powLift
  rw [isMeasureClass_tau_eq_d_convMadSpace] at hντ
  exact not_exists_d_eq_lebesgueLift ⟨ν, hντ, hνeq⟩

private lemma not_universallyM_tau_sigma_convMadSpace :
    ¬ IsUniversallyQPQMeasurable .M .tau .sigma convMadSpace := fun h ↦ by
  exact not_seq_match_tau_sigma_convMadSpace
    (((tfae_universallyM_pq_measurable
      (isMeasureClass_tau_subset_sigma convMadSpace)).out 1 4).mp h)

/-- Verification of the `v2` retraction of Corollary `c:main:2` (`gums-en-corrected.tex:751-753`,
marked `(Incorrect statement.)`, and `About this version` `(b)` `L980`): there exists a Tychonoff
space `X` that is not universally $M_{[\tau,\sigma]}$-measurable. -/
theorem refute_corollary_main_2 :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T35Space X ∧ ¬ IsUniversallyQPQMeasurable .M .tau .sigma X :=
  ⟨convMadSpace, inferInstance, t35Space_convMadSpace, not_universallyM_tau_sigma_convMadSpace⟩

/-- Counterexample statement from `About this version` `(b)` (`gums-en-corrected.tex:980`):
there exists a pseudocompact locally compact Tychonoff space `X` with $M_\sigma(X) = M(\beta X)$
such that $M_\tau(X)$ is not $C^*$-embedded in $M_\sigma(X)$. -/
theorem exists_pseudocompact_locallyCompact_not_cStarEmbedded_tau_sigma :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T35Space X ∧ TopologicalSpace.IsPseudocompact X ∧ LocallyCompactSpace X ∧
        isMeasureClass .sigma X = Set.univ ∧
        ¬ IsUniversallyQPQStarMeasurable .M .tau .sigma X := by
  refine ⟨convMadSpace, inferInstance, t35Space_convMadSpace, isPseudocompact_convMadSpace,
    locallyCompactSpace_convMadSpace, isMeasureClass_sigma_eq_univ_convMadSpace, fun h ↦ ?_⟩
  exact not_seq_match_tau_sigma_convMadSpace
    (((tfae_universallyM_pq_measurable
      (isMeasureClass_tau_subset_sigma convMadSpace)).out 2 4).mp h)

/-- Verification of `About this version` `(a)` (`gums-en-corrected.tex:979`, explaining why
condition `(v)` was removed from Theorem `t:main:1` `L731-743` in `v2`): on `convMadSpace` with
$(p, q) = (\tau, \sigma)$, the separable metrizable pushforward property `(v)` holds for all
separable metrizable codomains `Y : Type u`, while `(iv)` fails for `lebesgueLift` and the
monomial sequence `powLift`. -/
theorem refute_theorem_main_1_v_implies_iv.{u} :
    ∃ (X : Type) (_ : TopologicalSpace X) (p q : MeasureClass),
      T35Space X ∧ isMeasureClass p X ⊆ isMeasureClass q X ∧
      (∀ (Y : Type u) [TopologicalSpace Y] [SeparableSpace Y] [MetrizableSpace Y]
        (f : C(X, Y)), Function.Surjective f →
          Set.MapsTo (measureDualMap (stoneCechMap f)) (isMeasureClass q X)
            (isMeasureClass p Y)) ∧
      ¬ (∀ μ ∈ isMeasureClass q X, ∀ h : ℕ → C(StoneCech X, ℝ),
          ∃ ν ∈ isMeasureClass p X, ∀ n : ℕ, ν (h n) = μ (h n)) :=
  ⟨convMadSpace, inferInstance, .tau, .sigma, t35Space_convMadSpace,
    isMeasureClass_tau_subset_sigma convMadSpace,
    (fun Y _ _ _ f hf ↦ pushforward_tau_sigma_convMadSpace.{u} Y f hf),
    not_seq_match_tau_sigma_convMadSpace⟩

/-- Verification of `About this version` `(a)` (`gums-en-corrected.tex:979`, explaining why
condition `(v)` was removed from Theorem `t:main:1` `L731-743` in `v2`): on `convMadSpace` with
$(p, q) = (\tau, \sigma)$, the separable metrizable pushforward property `(v)` holds for all
separable metrizable codomains `Y : Type u`, while `(i)` fails. -/
theorem refute_theorem_main_1_v_implies_i.{u} :
    ∃ (X : Type) (_ : TopologicalSpace X) (p q : MeasureClass),
      T35Space X ∧ isMeasureClass p X ⊆ isMeasureClass q X ∧
      (∀ (Y : Type u) [TopologicalSpace Y] [SeparableSpace Y] [MetrizableSpace Y]
        (f : C(X, Y)), Function.Surjective f →
          Set.MapsTo (measureDualMap (stoneCechMap f)) (isMeasureClass q X)
            (isMeasureClass p Y)) ∧
      ¬ IsUniversallyQPQMeasurable .M p q X :=
  ⟨convMadSpace, inferInstance, .tau, .sigma, t35Space_convMadSpace,
    isMeasureClass_tau_subset_sigma convMadSpace,
    (fun Y _ _ _ f hf ↦ pushforward_tau_sigma_convMadSpace.{u} Y f hf),
    not_universallyM_tau_sigma_convMadSpace⟩

/-- Verification of `About this version` `(c)` (`gums-en-corrected.tex:981`, showing that the
explicit hypothesis $M_p(X) \subseteq M_q(X)$ in Theorem `t:main:1` `L731-743` is necessary):
on `unitInterval` with $(p, q) = (R, d)$, conditions `(iv)` and `(v)` hold while
$M_R([0, 1]) \not\subseteq M_d([0, 1])$ and conditions `(i)`--`(iii)` all fail. -/
theorem counterexample_theorem_main_1_without_inclusion.{u} :
    ∃ (X : Type) (_ : TopologicalSpace X) (p q : MeasureClass),
      T35Space X ∧
      (∀ μ ∈ isMeasureClass q X, ∀ h : ℕ → C(StoneCech X, ℝ),
        ∃ ν ∈ isMeasureClass p X, ∀ n : ℕ, ν (h n) = μ (h n)) ∧
      (∀ (Y : Type u) [TopologicalSpace Y] [SeparableSpace Y] [MetrizableSpace Y]
        (f : C(X, Y)), Function.Surjective f →
          Set.MapsTo (measureDualMap (stoneCechMap f)) (isMeasureClass q X)
            (isMeasureClass p Y)) ∧
      ¬ (isMeasureClass p X ⊆ isMeasureClass q X) ∧
      ¬ IsUniversallyQPQMeasurable .M p q X ∧
      ¬ IsUniversallyQPQStarMeasurable .M p q X ∧
      ¬ IsGδDenseIn (measureSpace .M p X) (measureSpace .M q X) := by
  have hnot : ¬ (isMeasureClass .R unitInterval ⊆ isMeasureClass .d unitInterval) := by
    intro hsub
    let ι : C(unitInterval, StoneCech unitInterval) :=
      ⟨stoneCechUnit, continuous_stoneCechUnit⟩
    let μ₀ : MeasureDual (StoneCech unitInterval) := measureDualMap ι lebesgueUnitDual
    have hμ₀_R : μ₀ ∈ isMeasureClass .R unitInterval := by
      refine mem_isMeasureClass_R.mpr ⟨Set.univ, isCompact_univ.isSigmaCompact, ?_⟩
      have hfull : stoneCechUnit '' (Set.univ : Set unitInterval) = Set.univ := by
        rw [Set.image_univ, ← (isCompact_range continuous_stoneCechUnit).isClosed.closure_eq,
          denseRange_stoneCechUnit.closure_range]
      rw [hfull, Set.compl_univ, measure_empty]
    obtain ⟨C, hC_cnt, hC_null⟩ := mem_isMeasureClass_d.mp (hsub hμ₀_R)
    let π : C(StoneCech unitInterval, unitInterval) :=
      ⟨stoneCechExtend continuous_id, continuous_stoneCechExtend continuous_id⟩
    have hcomp : measureDualMap π μ₀ = lebesgueUnitDual := DFunLike.ext _ _ fun g ↦ by
      rw [measureDualMap_apply, measureDualMap_apply]
      congr 1
      ext x
      exact congrArg g (stoneCechExtend_stoneCechUnit continuous_id x)
    let : MeasurableSpace unitInterval := borel unitInterval
    have hpre : π ⁻¹' Cᶜ ⊆ (stoneCechUnit '' C)ᶜ := by
      rintro z hz ⟨x, hxC, rfl⟩
      exact hz (by
        change stoneCechExtend continuous_id (stoneCechUnit x) ∈ C
        rw [stoneCechExtend_stoneCechUnit continuous_id x]
        exact hxC)
    have hDc : measureDualVariation unitInterval lebesgueUnitDual Cᶜ = 0 :=
      nonpos_iff_eq_zero.mp <| calc
        measureDualVariation unitInterval lebesgueUnitDual Cᶜ
            = measureDualVariation unitInterval (measureDualMap π μ₀) Cᶜ := by rw [hcomp]
        _ ≤ measureDualVariation (StoneCech unitInterval) μ₀ (π ⁻¹' Cᶜ) :=
            measureDualVariation_measureDualMap_le π μ₀ Cᶜ
        _ ≤ measureDualVariation (StoneCech unitInterval) μ₀ (stoneCechUnit '' C)ᶜ :=
            measure_mono hpre
        _ = 0 := hC_null
    exact lebesgueUnitDual_variation_compl_ne_zero hC_cnt hDc
  refine ⟨unitInterval, inferInstance, .R, .d, inferInstance,
    fun μ hμ _ ↦ ⟨μ, isMeasureClass_d_subset_R unitInterval hμ, fun _ ↦ rfl⟩,
    fun Y _ _ _ f _ μ hμ ↦ isMeasureClass_d_subset_R Y <| by
      simpa only [measureSpace_M] using
        measureDualMap_stoneCechMap_mapsTo f .M .d ((measureSpace_M .d unitInterval).symm ▸ hμ),
    hnot,
    fun h ↦ hnot (by
      rw [isUniversallyQPQMeasurable_iff, isCEmbeddedIn_iff, measureSpace_M, measureSpace_M] at h
      exact h.1),
    fun h ↦ hnot (by
      rw [isUniversallyQPQStarMeasurable_iff, isCStarEmbeddedIn_iff, measureSpace_M,
        measureSpace_M] at h
      exact h.1),
    fun h ↦ hnot (by
      rw [isGδDenseIn_iff, measureSpace_M, measureSpace_M] at h
      exact h.1)⟩

end Refutations

end Papers.arxiv_2609_14414
