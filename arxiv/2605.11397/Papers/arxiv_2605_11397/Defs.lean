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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Zorn
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Separation.Basic
public import PaperLib.Topology.TopologicalSpace.Sequences.FrechetUrysohn

import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.MetricSpace.Basic

/-!
# Preliminaries: From Continuity to Test Sets

This module formalizes Section 2 of Gyuhyun Lim, *"On minimal collections
of sequences for testing continuity"* (`arXiv:2605.11397`), translating continuity at a point $p$
in a topological space $X$ into the poset of sequential test sets ordered by inclusion.

## Main declarations

- **Pointwise framework**: `NonIsolatedAt`, `nhdsKernel`, `T1At`, with `_def` and
  `@[simp, grind =]` `_iff`/`mem_*` APIs, `nonIsolatedAt_iff_mem_closure`,
  `nonIsolatedAt_iff_nhdsWithin_neBot`, `NonIsolatedAt.nontrivial`, `NonIsolatedAt.exists_ne`,
  `self_mem_nhdsKernel`, `nhdsKernel_eq_ker_nhds`, `t1At_of_t1Space`,
  `T1At.exists_isOpen_mem_notMem`, `T1At.exists_isOpen_notMem_mem`,
  `nhdsKernel_eq_singleton_iff`, `nhdsKernel_eq_singleton_of_t1At`,
  `eventually_ne_of_tendsto_of_nhdsKernel_eq`, and `finite_preimage_singleton_of_tendsto_of_t1At`
  (reusing `FrechetUrysohnAt` from `PaperLib.Topology.Sequences.FrechetUrysohn`).
- **Sequences and discontinuity witnesses**: `convergentSeqs`, `discontinuousAtSet`,
  `witnessSeqs`, with `_def`, `@[simp, grind =]` `_iff`, `const_mem_convergentSeqs`,
  `witnessSeqs_subset_convergentSeqs`, and `mem_discontinuousAtSet_of_mem_witnessSeqs`.
- **Oscillating example on $\mathbb{R}$**: `oscillatingTestFun`, `oscillatingWitnessSeq`,
  `oscillatingNonWitnessSeq`, `oscillatingWitnessSeq_mem_witnessSeqs`,
  `oscillatingNonWitnessSeq_mem_convergentSeqs`, `oscillatingNonWitnessSeq_notMem_witnessSeqs`,
  and `oscillatingTestFun_mem_discontinuousAtSet`.
- **Sequential characterizations**: `continuousAt_iff_forall_mem_convergentSeqs`,
  `mem_discontinuousAtSet_iff_nonempty_witnessSeqs`,
  `not_nonIsolatedAt_iff_discontinuousAtSet_eq_empty`, and
  `nonIsolatedAt_iff_nonempty_discontinuousAtSet`.
- **Test sets, minimal test sets, and maximal chains**: `testSets`, `testSets_subset_powerset`,
  `empty_notMem_testSets`, `convergentSeqs_mem_testSets`, `IsMinimalTestSet`,
  `IsMaxChainInTestSets`, `IsGoodMaxChain`, `IsBadMaxChain`,
  `sInter_eq_of_isMinimalTestSet_of_mem_chain`, `exists_maxChain_superset`, and
  `exists_isMaxChainInTestSets_superset`.

## Source correspondence

- `main.tex`:
  - Definitions `\ref{def:FU_at_P}`, `\ref{def:nonisolated}`, `\ref{def:kernel}`.
  - Lemma `\ref{lem:kernel_T1}` and Remark `\ref{rem:kernel_consequence}`.
  - Definition `\ref{def:SpDpDf}` and Example `\ref{ex:witnessing_in_R}`.
  - Lemmas `\ref{lem:seq_char_continuity}`, `\ref{lem:isolated_implies_Dp_empty}` and
    Remark `\ref{rem:vacuous_case}`.
  - Definition `\ref{def:testset}` and Remark `\ref{rem:Sp_is_testset}`.
  - Definitions `\ref{def:minimal_testset}`, `\ref{def:goodbad}`, and
    Lemmas `\ref{lem:min_chain_intersection}`, `\ref{lem:chain_extension}`.
-/

@[expose] public section

open Filter Function Set Topology
open PaperLib

namespace Papers.arxiv_2605_11397

/-! ### Standing framework at a point -/

section PointwiseFramework

/-- A point $p$ in a topological space $X$ is **non-isolated** if every neighborhood of $p$
contains a point distinct from $p$. -/
def NonIsolatedAt (X : Type*) [TopologicalSpace X] (p : X) : Prop :=
  ∀ U ∈ 𝓝 p, ∃ x ∈ U, x ≠ p

/-- Definitional unfolding of `NonIsolatedAt`. -/
theorem nonIsolatedAt_def (X : Type*) [TopologicalSpace X] (p : X) :
    NonIsolatedAt X p = (∀ U ∈ 𝓝 p, ∃ x ∈ U, x ≠ p) :=
  rfl

/-- Characterization of `NonIsolatedAt`. -/
@[simp, grind =]
theorem nonIsolatedAt_iff {X : Type*} [TopologicalSpace X] {p : X} :
    NonIsolatedAt X p ↔ ∀ U ∈ 𝓝 p, ∃ x ∈ U, x ≠ p :=
  Iff.rfl

/-- A point $p \in X$ is non-isolated if and only if $p \in \overline{X \setminus \{p\}}$. -/
theorem nonIsolatedAt_iff_mem_closure {X : Type*} [TopologicalSpace X] {p : X} :
    NonIsolatedAt X p ↔ p ∈ closure ({p}ᶜ : Set X) := by
  rw [nonIsolatedAt_iff, mem_closure_iff_nhds]
  simp [Set.Nonempty, and_comm]

/-- A point $p \in X$ is non-isolated if and only if the punctured neighborhood filter
$\mathcal{N}(p) \setminus \{p\}$ is nontrivial (`NeBot`). -/
theorem nonIsolatedAt_iff_nhdsWithin_neBot {X : Type*} [TopologicalSpace X] {p : X} :
    NonIsolatedAt X p ↔ (𝓝[≠] p).NeBot :=
  nonIsolatedAt_iff_mem_closure.trans mem_closure_iff_nhdsWithin_neBot

/-- If $p$ is non-isolated in $X$, then $X$ is nontrivial. -/
theorem NonIsolatedAt.nontrivial {X : Type*} [TopologicalSpace X] {p : X}
    (hp : NonIsolatedAt X p) : Nontrivial X := by
  obtain ⟨x, -, hne⟩ := hp Set.univ Filter.univ_mem
  exact ⟨⟨x, p, hne⟩⟩

/-- If $p$ is non-isolated in $X$, then for every $x \in X$ there exists $y \neq x$. -/
theorem NonIsolatedAt.exists_ne {X : Type*} [TopologicalSpace X] {p : X}
    (hp : NonIsolatedAt X p) (x : X) : ∃ y : X, y ≠ x := by
  have hnt : Nontrivial X := hp.nontrivial
  exact _root_.exists_ne x

/-- The **neighborhood kernel** of $p \in X$ is the intersection of all open neighborhoods
of $p$. -/
def nhdsKernel (X : Type*) [TopologicalSpace X] (p : X) : Set X :=
  ⋂ U ∈ {U : Set X | IsOpen U ∧ p ∈ U}, U

/-- Definitional unfolding of `nhdsKernel`. -/
theorem nhdsKernel_def (X : Type*) [TopologicalSpace X] (p : X) :
    nhdsKernel X p = ⋂ U ∈ {U : Set X | IsOpen U ∧ p ∈ U}, U :=
  rfl

/-- Membership characterization for `nhdsKernel`. -/
@[simp, grind =]
theorem mem_nhdsKernel_iff {X : Type*} [TopologicalSpace X] {p x : X} :
    x ∈ nhdsKernel X p ↔ ∀ U : Set X, IsOpen U → p ∈ U → x ∈ U := by
  simp [nhdsKernel]

/-- Every point belongs to its own neighborhood kernel. -/
theorem self_mem_nhdsKernel {X : Type*} [TopologicalSpace X] (p : X) :
    p ∈ nhdsKernel X p :=
  mem_nhdsKernel_iff.mpr fun _ _ hpU ↦ hpU

/-- The neighborhood kernel `nhdsKernel X p` equals the filter kernel `(𝓝 p).ker`. -/
theorem nhdsKernel_eq_ker_nhds {X : Type*} [TopologicalSpace X] (p : X) :
    nhdsKernel X p = (𝓝 p).ker := by
  ext x
  rw [mem_nhdsKernel_iff, Filter.mem_ker]
  refine ⟨fun hx s hs ↦ ?_, fun hx U hUo hpU ↦ hx U (hUo.mem_nhds hpU)⟩
  obtain ⟨U, hUs, hUo, hpU⟩ := mem_nhds_iff.mp hs
  exact hUs (hx U hUo hpU)

/-- A topological space $X$ is **$T_1$ at $p \in X$** if every $x \neq p$ is separated from
$p$ by open neighborhoods in both directions. -/
def T1At (X : Type*) [TopologicalSpace X] (p : X) : Prop :=
  ∀ x : X, x ≠ p →
    (∃ U : Set X, IsOpen U ∧ p ∈ U ∧ x ∉ U) ∧ (∃ V : Set X, IsOpen V ∧ x ∈ V ∧ p ∉ V)

/-- Definitional unfolding of `T1At`. -/
theorem t1At_def (X : Type*) [TopologicalSpace X] (p : X) :
    T1At X p =
      (∀ x : X, x ≠ p →
        (∃ U : Set X, IsOpen U ∧ p ∈ U ∧ x ∉ U) ∧ (∃ V : Set X, IsOpen V ∧ x ∈ V ∧ p ∉ V)) :=
  rfl

/-- Characterization of `T1At`. -/
@[simp, grind =]
theorem t1At_iff {X : Type*} [TopologicalSpace X] {p : X} :
    T1At X p ↔
      ∀ x : X, x ≠ p →
        (∃ U : Set X, IsOpen U ∧ p ∈ U ∧ x ∉ U) ∧ (∃ V : Set X, IsOpen V ∧ x ∈ V ∧ p ∉ V) :=
  Iff.rfl

/-- Every $T_1$ topological space satisfies `T1At` at every point. -/
theorem t1At_of_t1Space (X : Type*) [TopologicalSpace X] [T1Space X] (p : X) :
    T1At X p := fun x hx ↦
  ⟨⟨{x}ᶜ, isOpen_compl_singleton, hx.symm, notMem_compl_iff.mpr rfl⟩,
    ⟨{p}ᶜ, isOpen_compl_singleton, hx, notMem_compl_iff.mpr rfl⟩⟩

/-- From `T1At X p` and `x ≠ p`, obtain an open neighborhood of $p$ excluding $x$. -/
theorem T1At.exists_isOpen_mem_notMem {X : Type*} [TopologicalSpace X] {p : X}
    (hp : T1At X p) {x : X} (hx : x ≠ p) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ x ∉ U :=
  (hp x hx).1

/-- From `T1At X p` and `x ≠ p`, obtain an open neighborhood of $x$ excluding $p$. -/
theorem T1At.exists_isOpen_notMem_mem {X : Type*} [TopologicalSpace X] {p : X}
    (hp : T1At X p) {x : X} (hx : x ≠ p) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ p ∉ V :=
  (hp x hx).2

/-- The neighborhood kernel `nhdsKernel X p` collapses to `{p}` if and only if every point
distinct from $p$ is excluded by some open neighborhood of $p$. -/
theorem nhdsKernel_eq_singleton_iff {X : Type*} [TopologicalSpace X] {p : X} :
    nhdsKernel X p = {p} ↔ ∀ x : X, x ≠ p → ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ x ∉ U := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · have hxnot : x ∉ nhdsKernel X p := by
      rw [h]
      exact hx
    simpa [mem_nhdsKernel_iff] using hxnot
  · ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ self_mem_nhdsKernel p⟩
    by_contra hne
    obtain ⟨U, hUo, hpU, hxU⟩ := h x hne
    exact hxU (mem_nhdsKernel_iff.mp hx U hUo hpU)

/-- If $X$ is $T_1$ at $p$, then the neighborhood kernel `nhdsKernel X p` is `{p}`. -/
theorem nhdsKernel_eq_singleton_of_t1At {X : Type*} [TopologicalSpace X] {p : X}
    (hp : T1At X p) : nhdsKernel X p = {p} :=
  nhdsKernel_eq_singleton_iff.mpr fun _ hx ↦ hp.exists_isOpen_mem_notMem hx

/-- If `nhdsKernel X p = {p}` and `T` converges to $p$, then for any $x \neq p$, `T n ≠ x`
eventually. -/
theorem eventually_ne_of_tendsto_of_nhdsKernel_eq {X : Type*} [TopologicalSpace X]
    {T : ℕ → X} {p x : X} (hker : nhdsKernel X p = {p})
    (hT : Tendsto T atTop (𝓝 p)) (hx : x ≠ p) :
    ∀ᶠ n in atTop, T n ≠ x := by
  obtain ⟨U, hUo, hpU, hxU⟩ := nhdsKernel_eq_singleton_iff.mp hker x hx
  exact Filter.Eventually.mono (hT (hUo.mem_nhds hpU)) fun _ hn hEq ↦ hxU (hEq ▸ hn)

/-- If $X$ is $T_1$ at $p$ and `T` converges to $p$, then any fixed value $x \neq p$ occurs
only finitely many times in `T`. -/
theorem finite_preimage_singleton_of_tendsto_of_t1At {X : Type*} [TopologicalSpace X]
    {T : ℕ → X} {p x : X} (hp : T1At X p)
    (hT : Tendsto T atTop (𝓝 p)) (hx : x ≠ p) :
    (T ⁻¹' {x}).Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_ne_of_tendsto_of_nhdsKernel_eq (nhdsKernel_eq_singleton_of_t1At hp) hT hx)
  refine (Finset.range N).finite_toSet.subset fun n hn ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hle
  exact hN n (Nat.le_of_not_lt hle) hn

end PointwiseFramework

/-! ### Convergent sequences, discontinuous functions, and witnessing sequences -/

section WitnessFamilies

/-- The family $\mathcal{S}_p$ of all sequences in $X$ converging to $p$. -/
def convergentSeqs (X : Type*) [TopologicalSpace X] (p : X) : Set (ℕ → X) :=
  {T : ℕ → X | Tendsto T atTop (𝓝 p)}

/-- Definitional unfolding of `convergentSeqs`. -/
theorem convergentSeqs_def (X : Type*) [TopologicalSpace X] (p : X) :
    convergentSeqs X p = {T : ℕ → X | Tendsto T atTop (𝓝 p)} :=
  rfl

/-- Membership characterization for `convergentSeqs`. -/
@[simp, grind =]
theorem mem_convergentSeqs_iff {X : Type*} [TopologicalSpace X] {p : X} {T : ℕ → X} :
    T ∈ convergentSeqs X p ↔ Tendsto T atTop (𝓝 p) :=
  Iff.rfl

/-- The constant sequence at $p$ belongs to `convergentSeqs X p`. -/
theorem const_mem_convergentSeqs (X : Type*) [TopologicalSpace X] (p : X) :
    (fun _ : ℕ ↦ p) ∈ convergentSeqs X p :=
  tendsto_const_nhds

/-- The set $\mathcal{D}_p$ of real-valued functions $f : X \to \mathbb{R}$ discontinuous
at $p$. -/
def discontinuousAtSet (X : Type*) [TopologicalSpace X] (p : X) : Set (X → ℝ) :=
  {f : X → ℝ | ¬ ContinuousAt f p}

/-- Definitional unfolding of `discontinuousAtSet`. -/
theorem discontinuousAtSet_def (X : Type*) [TopologicalSpace X] (p : X) :
    discontinuousAtSet X p = {f : X → ℝ | ¬ ContinuousAt f p} :=
  rfl

/-- Membership characterization for `discontinuousAtSet`. -/
@[simp, grind =]
theorem mem_discontinuousAtSet_iff {X : Type*} [TopologicalSpace X] {p : X} {f : X → ℝ} :
    f ∈ discontinuousAtSet X p ↔ ¬ ContinuousAt f p :=
  Iff.rfl

/-- For $f : X \to \mathbb{R}$, the family $D(f)$ of sequences in `convergentSeqs X p` along
which $f(T_n)$ fails to converge to $f(p)$. -/
def witnessSeqs (X : Type*) [TopologicalSpace X] (p : X) (f : X → ℝ) : Set (ℕ → X) :=
  {T ∈ convergentSeqs X p | ¬ Tendsto (f ∘ T) atTop (𝓝 (f p))}

/-- Definitional unfolding of `witnessSeqs`. -/
theorem witnessSeqs_def (X : Type*) [TopologicalSpace X] (p : X) (f : X → ℝ) :
    witnessSeqs X p f = {T ∈ convergentSeqs X p | ¬ Tendsto (f ∘ T) atTop (𝓝 (f p))} :=
  rfl

/-- Membership characterization for `witnessSeqs`. -/
@[simp, grind =]
theorem mem_witnessSeqs_iff {X : Type*} [TopologicalSpace X] {p : X} {f : X → ℝ}
    {T : ℕ → X} :
    T ∈ witnessSeqs X p f ↔ Tendsto T atTop (𝓝 p) ∧ ¬ Tendsto (f ∘ T) atTop (𝓝 (f p)) :=
  Iff.rfl

/-- Every witnessing sequence of $f$ at $p$ converges to $p$. -/
theorem witnessSeqs_subset_convergentSeqs (X : Type*) [TopologicalSpace X]
    (p : X) (f : X → ℝ) :
    witnessSeqs X p f ⊆ convergentSeqs X p :=
  fun _ hT ↦ hT.1

/-- If `witnessSeqs X p f` is inhabited, then $f$ is discontinuous at $p$. -/
theorem mem_discontinuousAtSet_of_mem_witnessSeqs {X : Type*} [TopologicalSpace X]
    {p : X} {f : X → ℝ} {T : ℕ → X} (hT : T ∈ witnessSeqs X p f) :
    f ∈ discontinuousAtSet X p :=
  fun hf ↦ hT.2 (hf.tendsto.comp hT.1)

end WitnessFamilies

/-! ### Oscillating witness example on the real line -/

section OscillatingExample

/-- Oscillating test function $f : \mathbb{R} \to \mathbb{R}$ defined by $f(x) = \sin(1/x)$ for
$x \neq 0$ and $f(0) = 0$. -/
noncomputable def oscillatingTestFun (x : ℝ) : ℝ :=
  if x = 0 then 0 else Real.sin (1 / x)

/-- Definitional unfolding of `oscillatingTestFun`. -/
theorem oscillatingTestFun_def (x : ℝ) :
    oscillatingTestFun x = if x = 0 then 0 else Real.sin (1 / x) :=
  rfl

/-- Value of `oscillatingTestFun` at $0$. -/
@[simp]
theorem oscillatingTestFun_zero : oscillatingTestFun 0 = 0 := by
  simp [oscillatingTestFun]

/-- Value of `oscillatingTestFun` away from $0$. -/
theorem oscillatingTestFun_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    oscillatingTestFun x = Real.sin (1 / x) := by
  simp [oscillatingTestFun, hx]

/-- Witnessing sequence $T_n = (2n\pi + \pi/2)^{-1}$ converging to $0$ along which
`oscillatingTestFun` is identically $1$. -/
noncomputable def oscillatingWitnessSeq (n : ℕ) : ℝ :=
  1 / ((2 * n : ℝ) * Real.pi + Real.pi / 2)

/-- Definitional unfolding of `oscillatingWitnessSeq`. -/
theorem oscillatingWitnessSeq_def (n : ℕ) :
    oscillatingWitnessSeq n = 1 / ((2 * n : ℝ) * Real.pi + Real.pi / 2) :=
  rfl

/-- Non-witnessing sequence $S_n = ((n + 1)\pi)^{-1}$ converging to $0$ along which
`oscillatingTestFun` is identically $0$. -/
noncomputable def oscillatingNonWitnessSeq (n : ℕ) : ℝ :=
  1 / (((n + 1 : ℕ) : ℝ) * Real.pi)

/-- Definitional unfolding of `oscillatingNonWitnessSeq`. -/
theorem oscillatingNonWitnessSeq_def (n : ℕ) :
    oscillatingNonWitnessSeq n = 1 / (((n + 1 : ℕ) : ℝ) * Real.pi) :=
  rfl

private lemma tendsto_one_div_atTop {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) :
    Tendsto (fun n ↦ 1 / d n) atTop (𝓝 0) := by
  simp_rw [one_div]
  exact tendsto_inv_atTop_zero.comp hd

/-- `oscillatingWitnessSeq` belongs to `witnessSeqs ℝ 0 oscillatingTestFun`. -/
theorem oscillatingWitnessSeq_mem_witnessSeqs :
    oscillatingWitnessSeq ∈ witnessSeqs ℝ 0 oscillatingTestFun := by
  rw [mem_witnessSeqs_iff]
  refine ⟨?_, ?_⟩
  · have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    refine tendsto_one_div_atTop (tendsto_atTop_mono (fun n ↦ ?_) hmul)
    linarith [Real.pi_pos]
  · have hconst : oscillatingTestFun ∘ oscillatingWitnessSeq = fun _ ↦ 1 := by
      ext n
      have hdpos : 0 < (2 * n : ℝ) * Real.pi + Real.pi / 2 := by positivity
      have hne : oscillatingWitnessSeq n ≠ 0 := one_div_ne_zero hdpos.ne'
      rw [Function.comp_apply, oscillatingTestFun_of_ne_zero hne, oscillatingWitnessSeq_def,
        one_div_one_div, Real.sin_add_pi_div_two]
      have hcast : (2 * n : ℝ) * Real.pi = (((2 * n : ℕ) : ℝ) * Real.pi) := by
        push_cast
        rfl
      rw [hcast, Real.cos_nat_mul_pi]
      simp [pow_mul]
    rw [hconst, oscillatingTestFun_zero]
    intro hlim
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique h1 hlim)

/-- `oscillatingNonWitnessSeq` converges to $0$ in $\mathbb{R}$. -/
theorem oscillatingNonWitnessSeq_mem_convergentSeqs :
    oscillatingNonWitnessSeq ∈ convergentSeqs ℝ 0 := by
  rw [mem_convergentSeqs_iff]
  have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.pi) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos
  refine tendsto_one_div_atTop (tendsto_atTop_mono (fun n ↦ ?_) hmul)
  push_cast
  linarith [Real.pi_pos]

/-- `oscillatingNonWitnessSeq` does not witness discontinuity of `oscillatingTestFun` at $0$. -/
theorem oscillatingNonWitnessSeq_notMem_witnessSeqs :
    oscillatingNonWitnessSeq ∉ witnessSeqs ℝ 0 oscillatingTestFun := by
  intro hmem
  have hconst : oscillatingTestFun ∘ oscillatingNonWitnessSeq = fun _ ↦ 0 := by
    ext n
    have hdpos : 0 < (((n + 1 : ℕ) : ℝ) * Real.pi) := by positivity
    have hne : oscillatingNonWitnessSeq n ≠ 0 := one_div_ne_zero hdpos.ne'
    rw [Function.comp_apply, oscillatingTestFun_of_ne_zero hne, oscillatingNonWitnessSeq_def,
      one_div_one_div, Real.sin_nat_mul_pi]
  apply (mem_witnessSeqs_iff.mp hmem).2
  rw [hconst, oscillatingTestFun_zero]
  exact tendsto_const_nhds

/-- `oscillatingTestFun` belongs to `discontinuousAtSet ℝ 0`. -/
theorem oscillatingTestFun_mem_discontinuousAtSet :
    oscillatingTestFun ∈ discontinuousAtSet ℝ 0 :=
  mem_discontinuousAtSet_of_mem_witnessSeqs oscillatingWitnessSeq_mem_witnessSeqs

end OscillatingExample

/-! ### Sequential characterization of continuity and non-isolation -/

section ContinuityCharacterization

/-- In a space Fréchet–Urysohn at $p$, a function $f : X \to \mathbb{R}$ is continuous at $p$
if and only if $f \circ T$ converges to $f(p)$ for every $T \in \mathcal{S}_p$. -/
theorem continuousAt_iff_forall_mem_convergentSeqs {X : Type*} [TopologicalSpace X]
    {p : X} {f : X → ℝ} (hfu : FrechetUrysohnAt X p) :
    ContinuousAt f p ↔
      ∀ T ∈ convergentSeqs X p, Tendsto (f ∘ T) atTop (𝓝 (f p)) := by
  refine ⟨fun hf T hT ↦ hf.tendsto.comp hT, fun hseq ↦ ?_⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  by_contra hnot
  let A : Set X := {x : X | ε ≤ dist (f x) (f p)}
  have hpA : p ∈ closure A := by
    refine mem_closure_iff_nhds.mpr fun U hU ↦ ?_
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    apply hnot
    refine Filter.eventually_of_mem hU fun x hxU ↦ ?_
    by_contra hle
    have hxA : x ∈ A := not_lt.mp hle
    have hxint : x ∈ U ∩ A := ⟨hxU, hxA⟩
    rw [hdisj] at hxint
    exact hxint
  obtain ⟨T, hTA, hTp⟩ := (frechetUrysohnAt_iff.mp hfu) A hpA
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (hseq T hTp) ε hε)
  exact not_le.mpr (hN N le_rfl) (hTA N)

/-- In a space Fréchet–Urysohn at $p$, $f$ is discontinuous at $p$ if and only if
`witnessSeqs X p f` is nonempty. -/
theorem mem_discontinuousAtSet_iff_nonempty_witnessSeqs {X : Type*} [TopologicalSpace X]
    {p : X} {f : X → ℝ} (hfu : FrechetUrysohnAt X p) :
    f ∈ discontinuousAtSet X p ↔ (witnessSeqs X p f).Nonempty := by
  rw [mem_discontinuousAtSet_iff, continuousAt_iff_forall_mem_convergentSeqs hfu]
  push Not
  rfl

private lemma discontinuousAtSet_eq_empty_of_not_nonIsolatedAt {X : Type*} [TopologicalSpace X]
    {p : X} (hiso : ¬ NonIsolatedAt X p) :
    discontinuousAtSet X p = ∅ := by
  rw [nonIsolatedAt_iff] at hiso
  push Not at hiso
  obtain ⟨U, hU, hUp⟩ := hiso
  ext f
  simp only [mem_discontinuousAtSet_iff, mem_empty_iff_false, iff_false, not_not]
  intro V hV
  change f ⁻¹' V ∈ 𝓝 p
  refine Filter.mem_of_superset hU fun x hxU ↦ ?_
  rw [Set.mem_preimage, hUp x hxU]
  exact mem_of_mem_nhds hV

private lemma nonempty_discontinuousAtSet_of_nonIsolatedAt {X : Type*} [TopologicalSpace X]
    {p : X} (hp : NonIsolatedAt X p) :
    (discontinuousAtSet X p).Nonempty := by
  classical
  let h : X → ℝ := fun x ↦ if x = p then 1 else 0
  refine ⟨h, fun hc ↦ ?_⟩
  have hhp : h p = 1 := by simp [h]
  have hV : Set.Ioo (1 / 2 : ℝ) (3 / 2) ∈ 𝓝 (h p) := by
    rw [hhp]
    exact Ioo_mem_nhds (by norm_num) (by norm_num)
  obtain ⟨x, hxV, hxne⟩ := hp _ (hc hV)
  have hhx : h x = 0 := by simp [h, hxne]
  rw [Set.mem_preimage, hhx, Set.mem_Ioo] at hxV
  linarith

/-- A point $p \in X$ is isolated if and only if `discontinuousAtSet X p` is empty. -/
theorem not_nonIsolatedAt_iff_discontinuousAtSet_eq_empty {X : Type*} [TopologicalSpace X]
    {p : X} :
    ¬ NonIsolatedAt X p ↔ discontinuousAtSet X p = ∅ := by
  refine ⟨discontinuousAtSet_eq_empty_of_not_nonIsolatedAt, fun hdp hp ↦ ?_⟩
  obtain ⟨f, hf⟩ := nonempty_discontinuousAtSet_of_nonIsolatedAt hp
  rw [hdp] at hf
  exact hf

/-- A point $p \in X$ is non-isolated if and only if `discontinuousAtSet X p` is nonempty. -/
theorem nonIsolatedAt_iff_nonempty_discontinuousAtSet {X : Type*} [TopologicalSpace X]
    {p : X} :
    NonIsolatedAt X p ↔ (discontinuousAtSet X p).Nonempty := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, ← not_nonIsolatedAt_iff_discontinuousAtSet_eq_empty,
    not_not]

end ContinuityCharacterization

/-! ### Test sets, minimal test sets, and maximal chains -/

section TestSets

/-- A subfamily $A \subseteq \mathcal{S}_p$ is a **test set** at $p$ if it meets `witnessSeqs X p f`
for every $f$ discontinuous at $p$. -/
def testSets (X : Type*) [TopologicalSpace X] (p : X) : Set (Set (ℕ → X)) :=
  {A ⊆ convergentSeqs X p | ∀ f ∈ discontinuousAtSet X p, (A ∩ witnessSeqs X p f).Nonempty}

/-- Definitional unfolding of `testSets`. -/
theorem testSets_def (X : Type*) [TopologicalSpace X] (p : X) :
    testSets X p =
      {A ⊆ convergentSeqs X p | ∀ f ∈ discontinuousAtSet X p, (A ∩ witnessSeqs X p f).Nonempty} :=
  rfl

/-- Membership characterization for `testSets`. -/
@[simp, grind =]
theorem mem_testSets_iff {X : Type*} [TopologicalSpace X] {p : X} {A : Set (ℕ → X)} :
    A ∈ testSets X p ↔
      A ⊆ convergentSeqs X p ∧ ∀ f ∈ discontinuousAtSet X p, (A ∩ witnessSeqs X p f).Nonempty :=
  Iff.rfl

/-- Every test set is a subset of `convergentSeqs X p`. -/
theorem testSets_subset_powerset (X : Type*) [TopologicalSpace X] (p : X) :
    testSets X p ⊆ 𝒫 (convergentSeqs X p) :=
  fun _ hA ↦ hA.1

/-- When `discontinuousAtSet X p` is nonempty, the empty set is not a test set. -/
theorem empty_notMem_testSets {X : Type*} [TopologicalSpace X] {p : X}
    (hdp : (discontinuousAtSet X p).Nonempty) :
    (∅ : Set (ℕ → X)) ∉ testSets X p := by
  intro hempty
  obtain ⟨f, hf⟩ := hdp
  obtain ⟨T, hT, -⟩ := (mem_testSets_iff.mp hempty).2 f hf
  exact hT

/-- When $X$ is Fréchet–Urysohn at $p$, the full family `convergentSeqs X p` is a test set. -/
theorem convergentSeqs_mem_testSets {X : Type*} [TopologicalSpace X] {p : X}
    (hfu : FrechetUrysohnAt X p) :
    convergentSeqs X p ∈ testSets X p := by
  refine mem_testSets_iff.mpr ⟨Subset.rfl, fun f hf ↦ ?_⟩
  obtain ⟨T, hT⟩ := (mem_discontinuousAtSet_iff_nonempty_witnessSeqs hfu).mp hf
  exact ⟨T, witnessSeqs_subset_convergentSeqs X p f hT, hT⟩

/-- A test set $A$ is **minimal** if it is minimal in `testSets X p` under inclusion. -/
def IsMinimalTestSet (X : Type*) [TopologicalSpace X] (p : X) (A : Set (ℕ → X)) : Prop :=
  A ∈ testSets X p ∧ ∀ B ∈ testSets X p, B ⊆ A → B = A

/-- Definitional unfolding of `IsMinimalTestSet`. -/
theorem isMinimalTestSet_def (X : Type*) [TopologicalSpace X] (p : X) (A : Set (ℕ → X)) :
    IsMinimalTestSet X p A = (A ∈ testSets X p ∧ ∀ B ∈ testSets X p, B ⊆ A → B = A) :=
  rfl

/-- Characterization of `IsMinimalTestSet`. -/
@[simp, grind =]
theorem isMinimalTestSet_iff {X : Type*} [TopologicalSpace X] {p : X} {A : Set (ℕ → X)} :
    IsMinimalTestSet X p A ↔ A ∈ testSets X p ∧ ∀ B ∈ testSets X p, B ⊆ A → B = A :=
  Iff.rfl

/-- A family $\mathcal{C}$ is a **maximal chain in `testSets X p`** if $\mathcal{C} \subseteq
\mathrm{testSets}(X, p)$ is a chain under inclusion and is not strictly contained in any other
chain in `testSets X p`. -/
def IsMaxChainInTestSets (X : Type*) [TopologicalSpace X] (p : X)
    (𝒞 : Set (Set (ℕ → X))) : Prop :=
  𝒞 ⊆ testSets X p ∧ IsChain (· ⊆ ·) 𝒞 ∧
    ∀ 𝒟, 𝒟 ⊆ testSets X p → IsChain (· ⊆ ·) 𝒟 → 𝒞 ⊆ 𝒟 → 𝒟 = 𝒞

/-- Definitional unfolding of `IsMaxChainInTestSets`. -/
theorem isMaxChainInTestSets_def (X : Type*) [TopologicalSpace X] (p : X)
    (𝒞 : Set (Set (ℕ → X))) :
    IsMaxChainInTestSets X p 𝒞 =
      (𝒞 ⊆ testSets X p ∧ IsChain (· ⊆ ·) 𝒞 ∧
        ∀ 𝒟, 𝒟 ⊆ testSets X p → IsChain (· ⊆ ·) 𝒟 → 𝒞 ⊆ 𝒟 → 𝒟 = 𝒞) :=
  rfl

/-- Characterization of `IsMaxChainInTestSets`. -/
@[simp, grind =]
theorem isMaxChainInTestSets_iff {X : Type*} [TopologicalSpace X] {p : X}
    {𝒞 : Set (Set (ℕ → X))} :
    IsMaxChainInTestSets X p 𝒞 ↔
      𝒞 ⊆ testSets X p ∧ IsChain (· ⊆ ·) 𝒞 ∧
        ∀ 𝒟, 𝒟 ⊆ testSets X p → IsChain (· ⊆ ·) 𝒟 → 𝒞 ⊆ 𝒟 → 𝒟 = 𝒞 :=
  Iff.rfl

/-- A maximal chain $\mathcal{C}$ in `testSets X p` is **good** if $\bigcap \mathcal{C} \in
\mathrm{testSets}(X, p)$. -/
def IsGoodMaxChain (X : Type*) [TopologicalSpace X] (p : X) (𝒞 : Set (Set (ℕ → X))) : Prop :=
  IsMaxChainInTestSets X p 𝒞 ∧ ⋂₀ 𝒞 ∈ testSets X p

/-- Definitional unfolding of `IsGoodMaxChain`. -/
theorem isGoodMaxChain_def (X : Type*) [TopologicalSpace X] (p : X)
    (𝒞 : Set (Set (ℕ → X))) :
    IsGoodMaxChain X p 𝒞 = (IsMaxChainInTestSets X p 𝒞 ∧ ⋂₀ 𝒞 ∈ testSets X p) :=
  rfl

/-- Characterization of `IsGoodMaxChain`. -/
@[simp, grind =]
theorem isGoodMaxChain_iff {X : Type*} [TopologicalSpace X] {p : X}
    {𝒞 : Set (Set (ℕ → X))} :
    IsGoodMaxChain X p 𝒞 ↔ IsMaxChainInTestSets X p 𝒞 ∧ ⋂₀ 𝒞 ∈ testSets X p :=
  Iff.rfl

/-- A maximal chain $\mathcal{C}$ in `testSets X p` is **bad** if $\bigcap \mathcal{C} \notin
\mathrm{testSets}(X, p)$. -/
def IsBadMaxChain (X : Type*) [TopologicalSpace X] (p : X) (𝒞 : Set (Set (ℕ → X))) : Prop :=
  IsMaxChainInTestSets X p 𝒞 ∧ ⋂₀ 𝒞 ∉ testSets X p

/-- Definitional unfolding of `IsBadMaxChain`. -/
theorem isBadMaxChain_def (X : Type*) [TopologicalSpace X] (p : X)
    (𝒞 : Set (Set (ℕ → X))) :
    IsBadMaxChain X p 𝒞 = (IsMaxChainInTestSets X p 𝒞 ∧ ⋂₀ 𝒞 ∉ testSets X p) :=
  rfl

/-- Characterization of `IsBadMaxChain`. -/
@[simp, grind =]
theorem isBadMaxChain_iff {X : Type*} [TopologicalSpace X] {p : X}
    {𝒞 : Set (Set (ℕ → X))} :
    IsBadMaxChain X p 𝒞 ↔ IsMaxChainInTestSets X p 𝒞 ∧ ⋂₀ 𝒞 ∉ testSets X p :=
  Iff.rfl

/-- If a chain $\mathcal{C}$ in `testSets X p` contains a minimal test set $A$, then
$\bigcap \mathcal{C} = A$. -/
theorem sInter_eq_of_isMinimalTestSet_of_mem_chain {X : Type*} [TopologicalSpace X]
    {p : X} {A : Set (ℕ → X)} {𝒞 : Set (Set (ℕ → X))}
    (hmin : IsMinimalTestSet X p A) (h𝒞_sub : 𝒞 ⊆ testSets X p)
    (h𝒞_chain : IsChain (· ⊆ ·) 𝒞) (hA : A ∈ 𝒞) :
    ⋂₀ 𝒞 = A := by
  refine Subset.antisymm (sInter_subset_of_mem hA) (subset_sInter fun B hB ↦ ?_)
  rcases h𝒞_chain.total hA hB with hAB | hBA
  · exact hAB
  · rw [hmin.2 B (h𝒞_sub hB) hBA]

/-- Hausdorff maximal principle: every chain in a partially ordered set is contained in a
maximal chain. -/
theorem exists_maxChain_superset {P : Type*} [PartialOrder P] {C₀ : Set P}
    (hC₀ : IsChain (· ≤ ·) C₀) :
    ∃ C : Set P, IsMaxChain (· ≤ ·) C ∧ C₀ ⊆ C :=
  hC₀.exists_maxChain

/-- Every chain in `testSets X p` extends to a maximal chain in `testSets X p`. -/
theorem exists_isMaxChainInTestSets_superset {X : Type*} [TopologicalSpace X] {p : X}
    {𝒞₀ : Set (Set (ℕ → X))} (h𝒞₀_sub : 𝒞₀ ⊆ testSets X p)
    (h𝒞₀_chain : IsChain (· ⊆ ·) 𝒞₀) :
    ∃ 𝒞 : Set (Set (ℕ → X)), IsMaxChainInTestSets X p 𝒞 ∧ 𝒞₀ ⊆ 𝒞 := by
  let C₀ : Set ↥(testSets X p) := Subtype.val ⁻¹' 𝒞₀
  have hC₀_chain : IsChain (· ≤ ·) C₀ :=
    fun a ha b hb hab ↦ h𝒞₀_chain ha hb (Subtype.coe_ne_coe.mpr hab)
  obtain ⟨C, hC_max, hC₀C⟩ := exists_maxChain_superset hC₀_chain
  refine ⟨Subtype.val '' C, ⟨?_, ?_, fun 𝒟 h𝒟_sub h𝒟_chain h𝒞𝒟 ↦ ?_⟩, ?_⟩
  · rintro _ ⟨a, -, rfl⟩
    exact a.2
  · exact hC_max.1.image_of_map_rel _ _ Subtype.val fun _ _ h ↦ h
  · let D : Set ↥(testSets X p) := Subtype.val ⁻¹' 𝒟
    have hD_chain : IsChain (· ≤ ·) D :=
      fun a ha b hb hab ↦ h𝒟_chain ha hb (Subtype.coe_ne_coe.mpr hab)
    have hCD : C ⊆ D := fun a ha ↦ h𝒞𝒟 ⟨a, ha, rfl⟩
    rw [hC_max.2 hD_chain hCD]
    exact Subset.antisymm (fun A hA ↦ ⟨⟨A, h𝒟_sub hA⟩, hA, rfl⟩)
      fun _ ⟨_, ha, hEq⟩ ↦ hEq ▸ ha
  · intro A hA
    exact ⟨⟨A, h𝒞₀_sub hA⟩, hC₀C hA, rfl⟩

end TestSets

end Papers.arxiv_2605_11397
