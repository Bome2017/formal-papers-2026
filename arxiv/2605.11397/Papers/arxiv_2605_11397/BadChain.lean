module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyuhyun Lim, "On minimal collections of
   sequences for testing continuity", arXiv:2605.11397, https://arxiv.org/abs/2605.11397.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11397.Defs

/-!
# Constructing a Bad Maximal Chain

This module formalizes Section 3 of Gyuhyun Lim, *"On minimal collections
of sequences for testing continuity"* (`arXiv:2605.11397`), proving that the inclusion-ordered
poset of sequential test sets at a point $p \in X$ admits a bad maximal chain (a maximal chain
whose intersection fails to be a test set) whenever `discontinuousAtSet X p` is nonempty.

## Main declarations

- **Finite modification invariance**: `mem_convergentSeqs_of_eventuallyEq` and
  `mem_witnessSeqs_iff_of_eventuallyEq`.
- **Prefix-fixed and punctured prefix-fixed families**: `prefixSeqSet`, `prefixSeqSet_def`,
  `mem_prefixSeqSet_iff`, `prefixSeqSet_antitone`, `puncturedPrefixSeqSet`,
  `puncturedPrefixSeqSet_def`, `mem_puncturedPrefixSeqSet_iff`, and
  `puncturedPrefixSeqSet_subset_prefixSeqSet`.
- **Non-triviality and chain properties**: `nontrivial_of_nonempty_discontinuousAtSet`,
  `puncturedPrefixSeqSet_nonempty`, `puncturedPrefixSeqSet_succ_subset`,
  `puncturedPrefixSeqSet_antitone`, `puncturedPrefixSeqSet_mem_testSets_of_nonempty_witness`,
  `puncturedPrefixSeqSet_mem_testSets`, and `iInter_puncturedPrefixSeqSet_eq_empty`.
- **Existence of a bad maximal chain**: `exists_isBadMaxChain`.

## Source correspondence

- `main.tex`:
  - Lemma `\ref{lem:finite_modification}` (`mem_convergentSeqs_of_eventuallyEq`,
    `mem_witnessSeqs_iff_of_eventuallyEq`).
  - Definition `\ref{def:AnBn}` (`prefixSeqSet`, `puncturedPrefixSeqSet`) and
    Remark `\ref{rem:nontrivial_space_from_Dp}` (`nontrivial_of_nonempty_discontinuousAtSet`).
  - Lemma `\ref{lem:Bn_chain}` (`puncturedPrefixSeqSet_nonempty`,
    `puncturedPrefixSeqSet_succ_subset`, `puncturedPrefixSeqSet_antitone`).
  - Proposition `\ref{prop:Bn_is_testset}` (`puncturedPrefixSeqSet_mem_testSets`).
  - Lemma `\ref{lem:Bn_intersection_empty}` (`iInter_puncturedPrefixSeqSet_eq_empty`) and
    Theorem `\ref{thm:bad_chain_exists}` (`exists_isBadMaxChain`).
-/

@[expose] public section

open Filter Function Set Topology
open PaperLib

namespace Papers.arxiv_2605_11397

/-! ### Finite modification -/

section FiniteModification

/-- Changing finitely many initial terms of a sequence in `convergentSeqs X p` preserves
membership in `convergentSeqs X p`. -/
theorem mem_convergentSeqs_of_eventuallyEq {X : Type*} [TopologicalSpace X] {p : X}
    {T S : ℕ → X} (hT : T ∈ convergentSeqs X p) (hTS : ∃ N : ℕ, ∀ n ≥ N, T n = S n) :
    S ∈ convergentSeqs X p := by
  rw [mem_convergentSeqs_iff] at hT ⊢
  exact hT.congr' (eventually_atTop.mpr hTS)

/-- Changing finitely many initial terms of a convergent sequence preserves membership in
`witnessSeqs X p f` for every function $f : X \to \mathbb{R}$. -/
theorem mem_witnessSeqs_iff_of_eventuallyEq {X : Type*} [TopologicalSpace X] {p : X}
    {T S : ℕ → X} (hT : T ∈ convergentSeqs X p) (hTS : ∃ N : ℕ, ∀ n ≥ N, T n = S n)
    (f : X → ℝ) :
    T ∈ witnessSeqs X p f ↔ S ∈ witnessSeqs X p f := by
  have hS : S ∈ convergentSeqs X p := mem_convergentSeqs_of_eventuallyEq hT hTS
  rw [mem_convergentSeqs_iff] at hT hS
  rw [mem_witnessSeqs_iff, mem_witnessSeqs_iff]
  have hcomp : (f ∘ T) =ᶠ[atTop] (f ∘ S) :=
    (eventually_atTop.mpr hTS).mono fun _ hn ↦ congrArg f hn
  exact and_congr (iff_of_true hT hS) (not_congr (tendsto_congr' hcomp))

end FiniteModification

/-! ### Prefix-fixed families -/

section PrefixFamilies

/-- The family $A_n(a)$ of sequences in `convergentSeqs X p` whose first $n$ terms agree
with those of $a$. -/
def prefixSeqSet (X : Type*) [TopologicalSpace X] (p : X) (a : ℕ → X) (n : ℕ) :
    Set (ℕ → X) :=
  {T ∈ convergentSeqs X p | ∀ k < n, T k = a k}

/-- Definitional unfolding of `prefixSeqSet`. -/
theorem prefixSeqSet_def (X : Type*) [TopologicalSpace X] (p : X) (a : ℕ → X) (n : ℕ) :
    prefixSeqSet X p a n = {T ∈ convergentSeqs X p | ∀ k < n, T k = a k} :=
  rfl

/-- Membership characterization for `prefixSeqSet`. -/
@[simp, grind =]
theorem mem_prefixSeqSet_iff {X : Type*} [TopologicalSpace X] {p : X} {a : ℕ → X} {n : ℕ}
    {T : ℕ → X} :
    T ∈ prefixSeqSet X p a n ↔ Tendsto T atTop (𝓝 p) ∧ ∀ k < n, T k = a k := by
  rw [prefixSeqSet_def, mem_sep_iff, mem_convergentSeqs_iff]

/-- The prefix-fixed families `prefixSeqSet X p a n` are antitone in $n$. -/
theorem prefixSeqSet_antitone (X : Type*) [TopologicalSpace X] (p : X) (a : ℕ → X) :
    Antitone (prefixSeqSet X p a) := by
  intro m n hmn T hT
  rw [mem_prefixSeqSet_iff] at hT ⊢
  exact ⟨hT.1, fun k hk ↦ hT.2 k (lt_of_lt_of_le hk hmn)⟩

/-- The punctured prefix-fixed family $B_n(a) = A_n(a) \setminus \{a\}$ obtained by removing
the reference sequence $a$. -/
def puncturedPrefixSeqSet (X : Type*) [TopologicalSpace X] (p : X) (a : ℕ → X) (n : ℕ) :
    Set (ℕ → X) :=
  prefixSeqSet X p a n \ {a}

/-- Definitional unfolding of `puncturedPrefixSeqSet`. -/
theorem puncturedPrefixSeqSet_def (X : Type*) [TopologicalSpace X] (p : X) (a : ℕ → X) (n : ℕ) :
    puncturedPrefixSeqSet X p a n = prefixSeqSet X p a n \ {a} :=
  rfl

/-- Membership characterization for `puncturedPrefixSeqSet`. -/
@[simp, grind =]
theorem mem_puncturedPrefixSeqSet_iff {X : Type*} [TopologicalSpace X] {p : X} {a : ℕ → X}
    {n : ℕ} {T : ℕ → X} :
    T ∈ puncturedPrefixSeqSet X p a n ↔
      (Tendsto T atTop (𝓝 p) ∧ ∀ k < n, T k = a k) ∧ T ≠ a := by
  rw [puncturedPrefixSeqSet_def, Set.mem_sdiff, mem_prefixSeqSet_iff, mem_singleton_iff]

/-- Every punctured prefix-fixed family `puncturedPrefixSeqSet X p a n` is contained in
`prefixSeqSet X p a n`. -/
theorem puncturedPrefixSeqSet_subset_prefixSeqSet (X : Type*) [TopologicalSpace X] (p : X)
    (a : ℕ → X) (n : ℕ) :
    puncturedPrefixSeqSet X p a n ⊆ prefixSeqSet X p a n := by
  rw [puncturedPrefixSeqSet_def]
  exact sdiff_subset

/-- If `discontinuousAtSet X p` is nonempty, then $X$ is nontrivial. -/
theorem nontrivial_of_nonempty_discontinuousAtSet {X : Type*} [TopologicalSpace X] {p : X}
    (hDp : (discontinuousAtSet X p).Nonempty) : Nontrivial X :=
  (nonIsolatedAt_iff_nonempty_discontinuousAtSet.mpr hDp).nontrivial

/-- When `discontinuousAtSet X p` is nonempty and $a \in \mathrm{convergentSeqs}(X, p)$, each
punctured prefix-fixed family `puncturedPrefixSeqSet X p a n` is nonempty. -/
theorem puncturedPrefixSeqSet_nonempty {X : Type*} [TopologicalSpace X] {p : X} {a : ℕ → X}
    (ha : a ∈ convergentSeqs X p) (hDp : (discontinuousAtSet X p).Nonempty) (n : ℕ) :
    (puncturedPrefixSeqSet X p a n).Nonempty := by
  classical
  have hnt : Nontrivial X := nontrivial_of_nonempty_discontinuousAtSet hDp
  obtain ⟨x, hx⟩ := exists_ne (a n)
  let T : ℕ → X := fun k ↦ if k = n then x else a k
  have hT_conv : T ∈ convergentSeqs X p := by
    refine mem_convergentSeqs_of_eventuallyEq ha ⟨n + 1, fun k hk ↦ ?_⟩
    have hne : k ≠ n := Nat.ne_of_gt hk
    simp [T, hne]
  refine ⟨T, mem_puncturedPrefixSeqSet_iff.mpr ⟨⟨mem_convergentSeqs_iff.mp hT_conv, ?_⟩, ?_⟩⟩
  · intro k hk
    have hne : k ≠ n := Nat.ne_of_lt hk
    simp [T, hne]
  · intro hTa
    have hTx : T n = x := by simp [T]
    exact hx (hTx.symm.trans (congrFun hTa n))

/-- The punctured prefix-fixed families satisfy $B_{n+1}(a) \subseteq B_n(a)$ for every $n$. -/
theorem puncturedPrefixSeqSet_succ_subset (X : Type*) [TopologicalSpace X] (p : X)
    (a : ℕ → X) (n : ℕ) :
    puncturedPrefixSeqSet X p a (n + 1) ⊆ puncturedPrefixSeqSet X p a n := by
  rw [puncturedPrefixSeqSet_def, puncturedPrefixSeqSet_def]
  exact sdiff_subset_sdiff_left (prefixSeqSet_antitone X p a (Nat.le_succ n))

/-- The punctured prefix-fixed families `puncturedPrefixSeqSet X p a n` are antitone in $n$. -/
theorem puncturedPrefixSeqSet_antitone (X : Type*) [TopologicalSpace X] (p : X)
    (a : ℕ → X) :
    Antitone (puncturedPrefixSeqSet X p a) :=
  antitone_nat_of_succ_le (puncturedPrefixSeqSet_succ_subset X p a)

/-- If `discontinuousAtSet X p` is nonempty and every $f \in \mathrm{discontinuousAtSet}(X, p)$
has a nonempty witness family `witnessSeqs X p f`, then every `puncturedPrefixSeqSet X p a n`
is a test set at $p$. -/
theorem puncturedPrefixSeqSet_mem_testSets_of_nonempty_witness {X : Type*} [TopologicalSpace X]
    {p : X} (a : ℕ → X) (hDp : (discontinuousAtSet X p).Nonempty)
    (hw : ∀ f ∈ discontinuousAtSet X p, (witnessSeqs X p f).Nonempty) (n : ℕ) :
    puncturedPrefixSeqSet X p a n ∈ testSets X p := by
  classical
  rw [mem_testSets_iff]
  refine ⟨fun T hT ↦ mem_convergentSeqs_iff.mpr (mem_puncturedPrefixSeqSet_iff.mp hT).1.1, ?_⟩
  intro f hf
  obtain ⟨S, hSf⟩ := hw f hf
  have hS_conv : S ∈ convergentSeqs X p := witnessSeqs_subset_convergentSeqs X p f hSf
  have hnt : Nontrivial X := nontrivial_of_nonempty_discontinuousAtSet hDp
  obtain ⟨x, hx⟩ := exists_ne (a n)
  let T : ℕ → X := fun k ↦ if k < n then a k else if k = n then x else S k
  have hST : ∃ N : ℕ, ∀ k ≥ N, S k = T k := by
    refine ⟨n + 1, fun k hk ↦ ?_⟩
    have hnlt : ¬ k < n := not_lt.mpr (Nat.le_of_succ_le hk)
    have hne : k ≠ n := Nat.ne_of_gt hk
    simp [T, hnlt, hne]
  have hT_conv : T ∈ convergentSeqs X p := mem_convergentSeqs_of_eventuallyEq hS_conv hST
  have hTf : T ∈ witnessSeqs X p f :=
    (mem_witnessSeqs_iff_of_eventuallyEq hS_conv hST f).mp hSf
  have hTB : T ∈ puncturedPrefixSeqSet X p a n := by
    refine mem_puncturedPrefixSeqSet_iff.mpr ⟨⟨mem_convergentSeqs_iff.mp hT_conv, ?_⟩, ?_⟩
    · intro k hk
      simp [T, hk]
    · intro hTa
      have hTx : T n = x := by simp [T]
      exact hx (hTx.symm.trans (congrFun hTa n))
  exact ⟨T, hTB, hTf⟩

/-- When $X$ is Fréchet–Urysohn at $p$ and `discontinuousAtSet X p` is nonempty, every
punctured prefix-fixed family `puncturedPrefixSeqSet X p a n` is a test set at $p$. -/
theorem puncturedPrefixSeqSet_mem_testSets {X : Type*} [TopologicalSpace X] {p : X}
    (hFU : FrechetUrysohnAt X p) (a : ℕ → X) (hDp : (discontinuousAtSet X p).Nonempty) (n : ℕ) :
    puncturedPrefixSeqSet X p a n ∈ testSets X p :=
  puncturedPrefixSeqSet_mem_testSets_of_nonempty_witness a hDp
    (fun _ hf ↦ (mem_discontinuousAtSet_iff_nonempty_witnessSeqs hFU).mp hf) n

end PrefixFamilies

/-! ### Existence of a bad maximal chain -/

section BadChainExistence

/-- The total intersection $\bigcap_{n \in \mathbb{N}} B_n(a)$ of the punctured prefix-fixed
families is empty. -/
theorem iInter_puncturedPrefixSeqSet_eq_empty (X : Type*) [TopologicalSpace X] (p : X)
    (a : ℕ → X) :
    (⋂ n : ℕ, puncturedPrefixSeqSet X p a n) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro T hT
  rw [mem_iInter] at hT
  have hTa : T = a := by
    ext k
    exact (mem_puncturedPrefixSeqSet_iff.mp (hT (k + 1))).1.2 k (Nat.lt_succ_self k)
  exact (mem_puncturedPrefixSeqSet_iff.mp (hT 0)).2 hTa

private lemma exists_isBadMaxChain_of_nonempty_witness {X : Type*} [TopologicalSpace X] {p : X}
    (hDp : (discontinuousAtSet X p).Nonempty)
    (hw : ∀ f ∈ discontinuousAtSet X p, (witnessSeqs X p f).Nonempty) :
    ∃ 𝒞 : Set (Set (ℕ → X)), IsBadMaxChain X p 𝒞 := by
  let a : ℕ → X := fun _ ↦ p
  let 𝒞₀ : Set (Set (ℕ → X)) := range (puncturedPrefixSeqSet X p a)
  have h𝒞₀_sub : 𝒞₀ ⊆ testSets X p := by
    rintro _ ⟨n, rfl⟩
    exact puncturedPrefixSeqSet_mem_testSets_of_nonempty_witness a hDp hw n
  have h𝒞₀_chain : IsChain (· ⊆ ·) 𝒞₀ := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ -
    rcases le_total m n with hmn | hnm
    · exact Or.inr (puncturedPrefixSeqSet_antitone X p a hmn)
    · exact Or.inl (puncturedPrefixSeqSet_antitone X p a hnm)
  obtain ⟨𝒞, h𝒞_max, h𝒞₀𝒞⟩ := exists_isMaxChainInTestSets_superset h𝒞₀_sub h𝒞₀_chain
  have hsInter_empty : ⋂₀ 𝒞 = ∅ := by
    rw [← iInter_puncturedPrefixSeqSet_eq_empty X p a]
    refine subset_antisymm
      (subset_iInter fun n ↦ sInter_subset_of_mem (h𝒞₀𝒞 ⟨n, rfl⟩))
      ?_
    rw [iInter_puncturedPrefixSeqSet_eq_empty]
    exact empty_subset _
  have hsInter_notMem : ⋂₀ 𝒞 ∉ testSets X p := by
    rw [hsInter_empty]
    exact empty_notMem_testSets hDp
  exact ⟨𝒞, isBadMaxChain_iff.mpr ⟨h𝒞_max, hsInter_notMem⟩⟩

/-- When `discontinuousAtSet X p` is nonempty, there exists a bad maximal chain in
`testSets X p`. -/
theorem exists_isBadMaxChain {X : Type*} [TopologicalSpace X] {p : X}
    (hDp : (discontinuousAtSet X p).Nonempty) :
    ∃ 𝒞 : Set (Set (ℕ → X)), IsBadMaxChain X p 𝒞 := by
  by_cases hw : ∀ f ∈ discontinuousAtSet X p, (witnessSeqs X p f).Nonempty
  · exact exists_isBadMaxChain_of_nonempty_witness hDp hw
  · push Not at hw
    obtain ⟨f, hfDp, hfw⟩ := hw
    have htest_empty : testSets X p = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro A hA
      obtain ⟨T, -, hTf⟩ := (mem_testSets_iff.mp hA).2 f hfDp
      rw [hfw] at hTf
      exact hTf
    refine ⟨∅, isBadMaxChain_iff.mpr ⟨isMaxChainInTestSets_iff.mpr ?_, ?_⟩⟩
    · refine ⟨empty_subset _, fun _ hx ↦ (notMem_empty _ hx).elim, fun 𝒟 h𝒟 _ _ ↦ ?_⟩
      rw [htest_empty] at h𝒟
      exact subset_empty_iff.mp h𝒟
    · rw [htest_empty]
      exact notMem_empty _

end BadChainExistence

end Papers.arxiv_2605_11397
