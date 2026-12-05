module

/- Source paper attribution (adapted work):
   Adapted from Yingqi Zhang (https://arxiv.org/abs/2607.14302); copyright (c) 2026 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv-2607.14302/README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yingqi Zhang,
"Exact Online Rank Recycling in Floyd's Uniform Subset Sampler",
arXiv:2607.14302 (v1), https://arxiv.org/abs/2607.14302.
Original paper copyright (c) 2026 Yingqi Zhang, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2607.14302/README.md.
-/

public import Papers.arxiv_2607_14302.BoundedDraw
public import Papers.arxiv_2607_14302.FloydBijection
public import Papers.arxiv_2607_14302.UniformState

import Mathlib.MeasureTheory.Measure.Count

/-!
# Online Rank Recycling in Floyd's Uniform Subset Sampler

This module formalizes Algorithm 2 (`\label{alg:floyd-recycle}`) and Corollary 4
(`\label{cor:uniformity}`, *"Exactness and output--pool independence"*) from Section 4, together
with the exact divisible specialization of Section 5 (Equation 21,
`\label{eq:exact-global-product}`), of Yingqi Zhang, *"Exact Online Rank Recycling in Floyd's
Uniform Subset Sampler"* (`arXiv:2607.14302v1`):

1. **Uniform distribution on $k$-subsets of $[n]$ (`IsUniformKSubset`)**: scoped discrete
   measurable-space structure on `kSubsets n k` and the exact uniformity predicate
   $\forall s \in \binom{[n]}{k},\; \mu\{\omega \mid S(\omega) = s\} = 1 / \binom{n}{k}$.
2. **Base case ($r = 0$, $S = \varnothing$)**: the unique $0$-subset `emptyKSubset n`, its
   automatic uniformity `isUniformKSubset_emptyKSubset`, and its independence from any initial
   uniform state `IsUniformState.indep_emptyKSubset`.
3. **Complement invariance and final output selection**: preservation of `IsUniformKSubset` and
   `IsUniformStateIndep` under `complKSubsetsEquiv` and under the Algorithm 2 output selector
   `floydOutputEquiv : kSubsets n (min m (n - m)) ≃ kSubsets n m`.
4. **Single-round Floyd transition and online rank recycling**: given an $(r-1)$-subset
   $S \sim \mathrm{Unif}\binom{[j]}{r-1}$, an independent draw $T \sim \mathrm{Unif}([j+1])$, and a
   post-draw residual uniform state $(Z', M')$ independent of $(T, S)$, the round-$r$ Floyd
   transition $S'$ and recycled rank digit $D = \mathrm{rank}_{S'}(T)$ are independent and uniform
   on $\binom{[j+1]}{r}$ and $[r]$ respectively (`floydRound_joint_eq`,
   `floydRound_uniformKSubset`, `floydRound_rank_isUniformState`, `floydRound_indep_rank_set`),
   remain jointly independent of $(Z', M')$ (`floydRound_indep_pool`), and after
   $\mathrm{Recycle}(D, r)$ yield an updated uniform state $(rZ' + D, rM')$ independent of $S'$
   (`floydRound_recycle_uniformStateIndep`, `floydRound_of_acceptedSplit`).
5. **Executable Algorithm 2 and Corollary 4 (`floydOnlineSampler_uniform_and_indep`)**:
   round-by-round execution (`floydOnlineState`, `floydOnlineSet`, `floydOnlineZ`, `floydOnlineM`,
   `floydOnlineStream`, `floydOnlineOutputSet`) calling Algorithm 1 (`BoundedDraw`) at each round
   $r = 1, \ldots, k = \min(m, n - m)$, proving by induction (`floydOnline_loop_invariant`) via
   Proposition 2 (`boundedDraw_contract`) and Theorem 3 (`floydRankEquiv`) that every draw
   terminates almost surely, the returned $m$-subset is uniform on $\binom{[n]}{m}$, the final
   pool $(Z_k, M_k)$ is a uniform state independent of the returned subset, and the remaining
   source-digit stream is i.i.d. uniform on $[A]$ and independent of $((Z_k, M_k), S_{\text{out}})$.
6. **Self-contained exact-split specialization (`floydExact_uniform_and_indep`)**: multi-round
   no-rejection execution when $P(n, k) \mid M_0$ almost surely (Section 5, Equation 21).
7. **Intended-domain non-vacuity**: concrete witnesses on `canonSamplerMeasure M₀ A` for arbitrary
   $M_0 \ge 1, A \ge 2, R \ge 2, m \le n$ (including $M_0 = 1$, starting from an empty pool) and
   on $\mathrm{Fin}(P(n, k))$ for the divisible specialization.

## Main declarations

* `Papers.arxiv_2607_14302.IsUniformKSubset`: uniform distribution over $\binom{[n]}{k}$.
* `Papers.arxiv_2607_14302.emptyKSubset`,
  `Papers.arxiv_2607_14302.isUniformKSubset_emptyKSubset`,
  `Papers.arxiv_2607_14302.IsUniformState.indep_emptyKSubset`: $r = 0$ initialization.
* `Papers.arxiv_2607_14302.IsUniformKSubset.compl`,
  `Papers.arxiv_2607_14302.IsUniformStateIndep.compl`,
  `Papers.arxiv_2607_14302.floydOutputEquiv`: complement invariance and output branch
  equivalence (Algorithm 2, lines 14–17).
* `Papers.arxiv_2607_14302.floydRoundSet`, `Papers.arxiv_2607_14302.floydRoundRank`,
  `Papers.arxiv_2607_14302.floydRound_joint_eq`,
  `Papers.arxiv_2607_14302.floydRound_uniformKSubset`,
  `Papers.arxiv_2607_14302.floydRound_rank_isUniformState`,
  `Papers.arxiv_2607_14302.floydRound_indep_rank_set`,
  `Papers.arxiv_2607_14302.floydRound_indep_pool`,
  `Papers.arxiv_2607_14302.floydRound_recycle_uniformStateIndep`,
  `Papers.arxiv_2607_14302.floydRound_of_acceptedSplit`: single-round probabilistic
  transition and online rank recycling.
* `Papers.arxiv_2607_14302.floydOnlineState`, `Papers.arxiv_2607_14302.floydOnlineSet`,
  `Papers.arxiv_2607_14302.floydOnlineZ`, `Papers.arxiv_2607_14302.floydOnlineM`,
  `Papers.arxiv_2607_14302.floydOnlineStream`, `Papers.arxiv_2607_14302.floydOnlineOutputSet`,
  `Papers.arxiv_2607_14302.floydOnline_loop_invariant`,
  `Papers.arxiv_2607_14302.floydOnlineSampler_uniform_and_indep`,
  `Papers.arxiv_2607_14302.floydOnlineSampler_paper`: executable Algorithm 2 and Corollary 4
  (`\label{cor:uniformity}`).
* `Papers.arxiv_2607_14302.floydExactSet`, `Papers.arxiv_2607_14302.floydExactZ`,
  `Papers.arxiv_2607_14302.floydExactM`, `Papers.arxiv_2607_14302.floydExactOutputSet`,
  `Papers.arxiv_2607_14302.floydExact_loop_invariant`,
  `Papers.arxiv_2607_14302.floydExact_uniform_and_indep`: self-contained multi-round
  execution under exact range divisibility $P(n, k) \mid M_0$ (Section 5, Eq. 21).
* `Papers.arxiv_2607_14302.nonvacuity_floydOnlineSampler`,
  `Papers.arxiv_2607_14302.nonvacuity_floydRound_of_acceptedSplit`,
  `Papers.arxiv_2607_14302.nonvacuity_floydExact_uniform_and_indep`: non-vacuity witnesses.

## Source correspondence

* Section 4, Algorithm 2 (`\label{alg:floyd-recycle}`), lines 1–17.
* Section 4.1, Corollary 4 (`\label{cor:uniformity}`).
* Section 5, Equation 21 (`\label{eq:exact-global-product}`).
-/

public section

namespace Papers.arxiv_2607_14302

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### 1. Uniform distribution on $k$-subsets of $[n]$ -/

/-- Discrete measurable space on the finite family `kSubsets n k` of $k$-subsets of $[n]$. -/
scoped instance instMeasurableSpaceKSubsets (n k : ℕ) : MeasurableSpace (kSubsets n k) := ⊤

/-- `kSubsets n k` carries the discrete measurable space structure. -/
scoped instance instDiscreteMeasurableSpaceKSubsets (n k : ℕ) :
    DiscreteMeasurableSpace (kSubsets n k) := ⟨fun _ ↦ trivial⟩

/-- A random $k$-subset $S : \Omega \to \binom{[n]}{k}$ is uniformly distributed on
$\binom{[n]}{k}$ with respect to $\mu$ if every $k$-subset $s \in \binom{[n]}{k}$ is attained
with probability $1 / \binom{n}{k}$ (Section 1 and Section 4, Corollary 4). -/
def IsUniformKSubset {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n k : ℕ}
    (S : Ω → kSubsets n k) : Prop :=
  ∀ s : kSubsets n k, μ {ω | S ω = s} = 1 / (n.choose k : ENNReal)

/-- Definitional equation for `IsUniformKSubset`. -/
theorem isUniformKSubset_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n k : ℕ}
    (S : Ω → kSubsets n k) :
    IsUniformKSubset μ S =
      (∀ s : kSubsets n k, μ {ω | S ω = s} = 1 / (n.choose k : ENNReal)) := by
  rfl

/-- Characterization of `IsUniformKSubset`. -/
@[simp, grind =]
theorem isUniformKSubset_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n k : ℕ}
    (S : Ω → kSubsets n k) :
    IsUniformKSubset μ S ↔
      ∀ s : kSubsets n k, μ {ω | S ω = s} = 1 / (n.choose k : ENNReal) := by
  rfl

/-- Under `IsUniformKSubset μ S`, the preimage of any singleton $\{s\}$ has measure
$1 / \binom{n}{k}$. -/
theorem IsUniformKSubset.measure_preimage_singleton {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n k : ℕ} {S : Ω → kSubsets n k} (hS : IsUniformKSubset μ S)
    (s : kSubsets n k) :
    μ (S ⁻¹' {s}) = 1 / (n.choose k : ENNReal) :=
  hS s

/-- Under `IsUniformKSubset μ S`, for every finite subset $A \in \binom{[n]}{k}$, the event
that the underlying `Finset ℕ` of $S(\omega)$ equals $A$ has measure $1 / \binom{n}{k}$. -/
theorem IsUniformKSubset.measure_coe_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n k : ℕ} {S : Ω → kSubsets n k} (hS : IsUniformKSubset μ S)
    {A : Finset ℕ} (hA : A ∈ kSubsets n k) :
    μ {ω | (S ω : Finset ℕ) = A} = 1 / (n.choose k : ENNReal) := by
  have hset : {ω | (S ω : Finset ℕ) = A} = {ω | S ω = ⟨A, hA⟩} := by
    ext ω
    simp [Subtype.ext_iff]
  rw [hset]
  exact hS ⟨A, hA⟩

/-! ### 2. Base case ($r = 0$, $S = \varnothing$) -/

/-- The empty subset $\varnothing \in \binom{[n]}{0}$ (Algorithm 2, line 2). -/
def emptyKSubset (n : ℕ) : kSubsets n 0 :=
  ⟨∅, by simp⟩

/-- Definitional equation for `emptyKSubset`. -/
theorem emptyKSubset_def (n : ℕ) :
    emptyKSubset n = ⟨∅, by simp⟩ := by
  rfl

/-- Underlying finset of `emptyKSubset n`. -/
@[simp, grind =]
theorem emptyKSubset_val (n : ℕ) :
    (emptyKSubset n : Finset ℕ) = ∅ := by
  rfl

/-- There is at most one $0$-element subset of $[n]$. -/
scoped instance instSubsingletonKSubsetsZero (n : ℕ) : Subsingleton (kSubsets n 0) := by
  refine ⟨fun a b ↦ Subtype.ext ?_⟩
  have ha : a.1 = ∅ := Finset.card_eq_zero.mp (mem_kSubsets.mp a.2).2
  have hb : b.1 = ∅ := Finset.card_eq_zero.mp (mem_kSubsets.mp b.2).2
  rw [ha, hb]

/-- The type `kSubsets n 0` of $0$-subsets of $[n]$ has a unique element,
namely `emptyKSubset n`. -/
scoped instance instUniqueKSubsetsZero (n : ℕ) : Unique (kSubsets n 0) where
  default := emptyKSubset n
  uniq s := Subsingleton.elim s (emptyKSubset n)

/-- On any probability space, the constant initial set $S \equiv \varnothing \in \binom{[n]}{0}$
is uniformly distributed on $\binom{[n]}{0}$ (Corollary 4 proof, base case $r = 0$). -/
theorem isUniformKSubset_emptyKSubset {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    IsUniformKSubset μ (fun _ ↦ emptyKSubset n) := by
  intro s
  have hs : s = emptyKSubset n := Subsingleton.elim s (emptyKSubset n)
  subst hs
  simp

private theorem indepFun_const_right {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Ω → α) (c : β) : IndepFun f (fun _ ↦ c) μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  by_cases hc : c ∈ t
  · have ht : (fun _ : Ω ↦ c) ⁻¹' t = univ := by
      ext ω
      simp [hc]
    simp [ht]
  · have ht : (fun _ : Ω ↦ c) ⁻¹' t = ∅ := by
      ext ω
      simp [hc]
    simp [ht]

/-- Any initial uniform state $(Z_0, M_0)$ on a probability space is a uniform state independent
of the initial constant subset $S_0 \equiv \varnothing \in \binom{[n]}{0}$
(Corollary 4 proof, base case $r = 0$). -/
theorem IsUniformState.indep_emptyKSubset {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z₀ M₀ : Ω → ℕ}
    (hZM : IsUniformState μ Z₀ M₀) (n : ℕ) :
    IsUniformStateIndep μ Z₀ M₀ (fun _ ↦ emptyKSubset n) :=
  (isUniformStateIndep_iff μ Z₀ M₀ _).mpr
    ⟨hZM, indepFun_const_right (fun ω ↦ (Z₀ ω, M₀ ω)) (emptyKSubset n)⟩

/-! ### 3. Complement invariance and final output selection (Algorithm 2, lines 14–17) -/

/-- Composing a random $k$-subset with a bijection to $k'$-subsets when
$\binom{n}{k} = \binom{n'}{k'}$ preserves `IsUniformKSubset`. -/
theorem IsUniformKSubset.map_equiv {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n n' k k' : ℕ} {S : Ω → kSubsets n k}
    (hS : IsUniformKSubset μ S) (e : kSubsets n k ≃ kSubsets n' k')
    (hchoose : n'.choose k' = n.choose k) :
    IsUniformKSubset μ (fun ω ↦ e (S ω)) := by
  intro s'
  have hpre : {ω | e (S ω) = s'} = {ω | S ω = e.symm s'} := by
    ext ω
    exact e.eq_symm_apply.symm
  rw [hpre, hS (e.symm s'), hchoose]

/-- Composing the external variable with a measurable map preserves `IsUniformStateIndep`. -/
theorem IsUniformStateIndep.map_right {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} {Z M : Ω → ℕ} {Y : Ω → α}
    (h : IsUniformStateIndep μ Z M Y) {f : α → β} (hf : Measurable f) :
    IsUniformStateIndep μ Z M (fun ω ↦ f (Y ω)) := by
  rcases (isUniformStateIndep_iff μ Z M Y).mp h with ⟨hZM, hindep⟩
  exact (isUniformStateIndep_iff μ Z M _).mpr ⟨hZM, hindep.comp measurable_id hf⟩

/-- The deterministic complement map `complKSubsetsEquiv n k h` ($S \mapsto [n] \setminus S$)
maps a uniform $k$-subset of $[n]$ to a uniform $(n - k)$-subset of $[n]$
(Corollary 4 proof, complement branch). -/
theorem IsUniformKSubset.compl {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n k : ℕ} (h : k ≤ n) {S : Ω → kSubsets n k}
    (hS : IsUniformKSubset μ S) :
    IsUniformKSubset μ (fun ω ↦ complKSubsetsEquiv n k h (S ω)) :=
  hS.map_equiv (complKSubsetsEquiv n k h) (Nat.choose_symm h)

/-- The deterministic complement map `complKSubsetsEquiv n k h` preserves independence from the
residual uniform state $(Z, M)$ (Corollary 4 proof, complement branch). -/
theorem IsUniformStateIndep.compl {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n k : ℕ} (h : k ≤ n) {Z M : Ω → ℕ} {S : Ω → kSubsets n k}
    (hZMS : IsUniformStateIndep μ Z M S) :
    IsUniformStateIndep μ Z M (fun ω ↦ complKSubsetsEquiv n k h (S ω)) :=
  hZMS.map_right Measurable.of_discrete

/-- Equivalence between `kSubsets n₁ k₁` and `kSubsets n₂ k₂` induced by parameter equalities
$n_1 = n_2$ and $k_1 = k_2$, preserving the underlying `Finset ℕ`. -/
def castKSubsetsEquiv {n₁ n₂ k₁ k₂ : ℕ} (hn : n₁ = n₂) (hk : k₁ = k₂) :
    kSubsets n₁ k₁ ≃ kSubsets n₂ k₂ where
  toFun S := ⟨S.1, by rw [← hn, ← hk]; exact S.2⟩
  invFun S' := ⟨S'.1, by rw [hn, hk]; exact S'.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Underlying finset of `castKSubsetsEquiv`. -/
@[simp, grind =]
theorem castKSubsetsEquiv_apply {n₁ n₂ k₁ k₂ : ℕ} (hn : n₁ = n₂) (hk : k₁ = k₂)
    (S : kSubsets n₁ k₁) :
    (castKSubsetsEquiv hn hk S : Finset ℕ) = S.1 := by
  rfl

private lemma floydOutput_mem_kSubsets {n m : ℕ} (hm : m ≤ n)
    (S : kSubsets n (min m (n - m))) :
    (if min m (n - m) = m then S.1 else Finset.range n \ S.1) ∈ kSubsets n m := by
  rcases mem_kSubsets.mp S.2 with ⟨hsub, hcard⟩
  split_ifs with h
  · rw [mem_kSubsets]
    exact ⟨hsub, hcard.trans h⟩
  · rw [mem_kSubsets]
    refine ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, hcard]
    omega

private lemma floydOutput_symm_mem_kSubsets {n m : ℕ} (hm : m ≤ n)
    (S' : kSubsets n m) :
    (if min m (n - m) = m then S'.1 else Finset.range n \ S'.1) ∈
      kSubsets n (min m (n - m)) := by
  rcases mem_kSubsets.mp S'.2 with ⟨hsub, hcard⟩
  split_ifs with h
  · rw [mem_kSubsets]
    exact ⟨hsub, hcard.trans h.symm⟩
  · rw [mem_kSubsets]
    refine ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, hcard]
    omega

/-- The final output selector of Algorithm 2 (lines 14–17): for $m \le n$ and
$k = \min(m, n - m)$, returns $S$ when $k = m$ and returns $[n] \setminus S$ otherwise, forming
a bijection $\binom{[n]}{\min(m, n - m)} \xrightarrow{\sim} \binom{[n]}{m}$. -/
def floydOutputEquiv (n m : ℕ) (hm : m ≤ n) :
    kSubsets n (min m (n - m)) ≃ kSubsets n m where
  toFun S := ⟨if min m (n - m) = m then S.1 else Finset.range n \ S.1,
    floydOutput_mem_kSubsets hm S⟩
  invFun S' := ⟨if min m (n - m) = m then S'.1 else Finset.range n \ S'.1,
    floydOutput_symm_mem_kSubsets hm S'⟩
  left_inv S := by
    ext x
    dsimp only
    split_ifs with h
    · rfl
    · have hsub : S.1 ⊆ Finset.range n := (mem_kSubsets.mp S.2).1
      simp only [Finset.mem_sdiff]
      exact ⟨fun hx ↦ Classical.byContradiction fun hnx ↦ hx.2 ⟨hx.1, hnx⟩,
        fun hx ↦ ⟨hsub hx, fun hnx ↦ hnx.2 hx⟩⟩
  right_inv S' := by
    ext x
    dsimp only
    split_ifs with h
    · rfl
    · have hsub : S'.1 ⊆ Finset.range n := (mem_kSubsets.mp S'.2).1
      simp only [Finset.mem_sdiff]
      exact ⟨fun hx ↦ Classical.byContradiction fun hnx ↦ hx.2 ⟨hx.1, hnx⟩,
        fun hx ↦ ⟨hsub hx, fun hnx ↦ hnx.2 hx⟩⟩

/-- Underlying finset of `floydOutputEquiv n m hm S`: equals $S$ when $\min(m, n - m) = m$ and
$[n] \setminus S$ otherwise (Algorithm 2, lines 14–17). -/
@[simp, grind =]
theorem floydOutputEquiv_apply (n m : ℕ) (hm : m ≤ n) (S : kSubsets n (min m (n - m))) :
    (floydOutputEquiv n m hm S : Finset ℕ) =
      if min m (n - m) = m then S.1 else Finset.range n \ S.1 := by
  rfl

/-- Underlying finset of `(floydOutputEquiv n m hm).symm S'`. -/
@[simp, grind =]
theorem floydOutputEquiv_symm_apply (n m : ℕ) (hm : m ≤ n) (S' : kSubsets n m) :
    ((floydOutputEquiv n m hm).symm S' : Finset ℕ) =
      if min m (n - m) = m then S'.1 else Finset.range n \ S'.1 := by
  rfl

/-- Binomial symmetry for $k = \min(m, n - m)$: $\binom{n}{\min(m, n - m)} = \binom{n}{m}$ for
$m \le n$. -/
theorem choose_min_sub_eq (n m : ℕ) (hm : m ≤ n) :
    n.choose (min m (n - m)) = n.choose m := by
  rcases min_cases m (n - m) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, Nat.choose_symm hm]

/-- Applying the Algorithm 2 output selector `floydOutputEquiv n m hm` to a uniform
$\min(m, n - m)$-subset of $[n]$ produces a uniform $m$-subset of $[n]$. -/
theorem IsUniformKSubset.floydOutput {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n m : ℕ} (hm : m ≤ n)
    {S : Ω → kSubsets n (min m (n - m))} (hS : IsUniformKSubset μ S) :
    IsUniformKSubset μ (fun ω ↦ floydOutputEquiv n m hm (S ω)) :=
  hS.map_equiv (floydOutputEquiv n m hm) (choose_min_sub_eq n m hm).symm

/-- Applying the Algorithm 2 output selector `floydOutputEquiv n m hm` preserves independence from
the residual uniform state $(Z, M)$. -/
theorem IsUniformStateIndep.floydOutput {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n m : ℕ} (hm : m ≤ n)
    {Z M : Ω → ℕ} {S : Ω → kSubsets n (min m (n - m))}
    (hZMS : IsUniformStateIndep μ Z M S) :
    IsUniformStateIndep μ Z M (fun ω ↦ floydOutputEquiv n m hm (S ω)) :=
  hZMS.map_right Measurable.of_discrete

/-! ### 4. Single-round probabilistic transition and online rank recycling -/

/-- The bounded draw $T(\omega) \bmod (j + 1)$ packaged as an element of `Fin (j + 1)`, which
coincides with $T(\omega)$ whenever $T(\omega) < j + 1$. -/
def floydRoundDrawFin {Ω : Type*} (j : ℕ) (T : Ω → ℕ) (ω : Ω) : Fin (j + 1) :=
  ⟨T ω % (j + 1), Nat.mod_lt _ (Nat.succ_pos j)⟩

/-- Definitional equation for `floydRoundDrawFin`. -/
theorem floydRoundDrawFin_def {Ω : Type*} (j : ℕ) (T : Ω → ℕ) (ω : Ω) :
    floydRoundDrawFin j T ω = ⟨T ω % (j + 1), Nat.mod_lt _ (Nat.succ_pos j)⟩ := by
  rfl

/-- Coercion of `floydRoundDrawFin j T ω` to `ℕ`. -/
@[simp, grind =]
theorem floydRoundDrawFin_val {Ω : Type*} (j : ℕ) (T : Ω → ℕ) (ω : Ω) :
    (floydRoundDrawFin j T ω : ℕ) = T ω % (j + 1) := by
  rfl

/-- The round-$r$ updated subset $S'(\omega) = F(S(\omega), T(\omega) \bmod (j + 1)) \in
\binom{[j + 1]}{r}$ of Algorithm 2 (lines 6–9). -/
def floydRoundSet {Ω : Type*} (j r : ℕ) (hr : 1 ≤ r)
    (S : Ω → kSubsets j (r - 1)) (T : Ω → ℕ) (ω : Ω) : kSubsets (j + 1) r :=
  (floydRankEquiv j r hr (S ω, floydRoundDrawFin j T ω)).1

/-- Definitional equation for `floydRoundSet`. -/
theorem floydRoundSet_def {Ω : Type*} (j r : ℕ) (hr : 1 ≤ r)
    (S : Ω → kSubsets j (r - 1)) (T : Ω → ℕ) (ω : Ω) :
    floydRoundSet j r hr S T ω =
      (floydRankEquiv j r hr (S ω, floydRoundDrawFin j T ω)).1 := by
  rfl

/-- Underlying `Finset ℕ` of `floydRoundSet`. -/
@[simp, grind =]
theorem floydRoundSet_coe {Ω : Type*} (j r : ℕ) (hr : 1 ≤ r)
    (S : Ω → kSubsets j (r - 1)) (T : Ω → ℕ) (ω : Ω) :
    (floydRoundSet j r hr S T ω : Finset ℕ) =
      floydTransition j (S ω).1 (T ω % (j + 1)) := by
  rw [floydRoundSet_def, floydRankEquiv_apply_fst, floydRoundDrawFin_val]

/-- When $T(\omega) < j + 1$, the underlying finset of `floydRoundSet` is
`floydTransition j (S ω).1 (T ω)`. -/
theorem floydRoundSet_coe_of_lt {Ω : Type*} (j r : ℕ) (hr : 1 ≤ r)
    (S : Ω → kSubsets j (r - 1)) (T : Ω → ℕ) {ω : Ω} (hT : T ω < j + 1) :
    (floydRoundSet j r hr S T ω : Finset ℕ) = floydTransition j (S ω).1 (T ω) := by
  rw [floydRoundSet_coe, Nat.mod_eq_of_lt hT]

/-- The round-$r$ recycled zero-based rank digit
$D(\omega) = \mathrm{rank}_{S'(\omega)}(T(\omega) \bmod (j + 1)) \in [r]$ of Algorithm 2
(line 10). -/
def floydRoundRank {Ω : Type*} (j r : ℕ) (hr : 1 ≤ r)
    (S : Ω → kSubsets j (r - 1)) (T : Ω → ℕ) (ω : Ω) : ℕ :=
  ((floydRankEquiv j r hr (S ω, floydRoundDrawFin j T ω)).2 : ℕ)

/-- Definitional equation for `floydRoundRank`. -/
theorem floydRoundRank_def {Ω : Type*} (j r : ℕ) (hr : 1 ≤ r)
    (S : Ω → kSubsets j (r - 1)) (T : Ω → ℕ) (ω : Ω) :
    floydRoundRank j r hr S T ω =
      ((floydRankEquiv j r hr (S ω, floydRoundDrawFin j T ω)).2 : ℕ) := by
  rfl

/-- Evaluation of `floydRoundRank` in terms of `setRank` and `floydTransition`. -/
@[simp, grind =]
theorem floydRoundRank_apply {Ω : Type*} (j r : ℕ) (hr : 1 ≤ r)
    (S : Ω → kSubsets j (r - 1)) (T : Ω → ℕ) (ω : Ω) :
    floydRoundRank j r hr S T ω =
      setRank (floydTransition j (S ω).1 (T ω % (j + 1))) (T ω % (j + 1)) := by
  rw [floydRoundRank_def, floydRankEquiv_apply_snd, floydRoundDrawFin_val]

/-- When $T(\omega) < j + 1$, `floydRoundRank` is the rank of the original draw $T(\omega)$ in
`floydTransition j (S ω).1 (T ω)`. -/
theorem floydRoundRank_of_lt {Ω : Type*} (j r : ℕ) (hr : 1 ≤ r)
    (S : Ω → kSubsets j (r - 1)) (T : Ω → ℕ) {ω : Ω} (hT : T ω < j + 1) :
    floydRoundRank j r hr S T ω =
      setRank (floydTransition j (S ω).1 (T ω)) (T ω) := by
  rw [floydRoundRank_apply, Nat.mod_eq_of_lt hT]

/-- The recycled rank digit `floydRoundRank` always lies in $[r] = \{0, \ldots, r - 1\}$. -/
theorem floydRoundRank_lt {Ω : Type*} (j r : ℕ) (hr : 1 ≤ r)
    (S : Ω → kSubsets j (r - 1)) (T : Ω → ℕ) (ω : Ω) :
    floydRoundRank j r hr S T ω < r :=
  (floydRankEquiv j r hr (S ω, floydRoundDrawFin j T ω)).2.isLt

/-- Measurability of `floydRoundSet` whenever $S$ and $T$ are measurable. -/
theorem measurable_floydRoundSet {Ω : Type*} [MeasurableSpace Ω] (j r : ℕ) (hr : 1 ≤ r)
    {S : Ω → kSubsets j (r - 1)} {T : Ω → ℕ}
    (hS : Measurable S) (hT : Measurable T) :
    Measurable (floydRoundSet j r hr S T) := by
  let f : kSubsets j (r - 1) × ℕ → kSubsets (j + 1) r := fun p ↦
    (floydRankEquiv j r hr (p.1, ⟨p.2 % (j + 1), Nat.mod_lt _ (Nat.succ_pos j)⟩)).1
  exact (Measurable.of_discrete (f := f)).comp (hS.prodMk hT)

/-- Measurability of `floydRoundRank` whenever $S$ and $T$ are measurable. -/
theorem measurable_floydRoundRank {Ω : Type*} [MeasurableSpace Ω] (j r : ℕ) (hr : 1 ≤ r)
    {S : Ω → kSubsets j (r - 1)} {T : Ω → ℕ}
    (hS : Measurable S) (hT : Measurable T) :
    Measurable (floydRoundRank j r hr S T) := by
  let f : kSubsets j (r - 1) × ℕ → ℕ := fun p ↦
    ((floydRankEquiv j r hr (p.1, ⟨p.2 % (j + 1), Nat.mod_lt _ (Nat.succ_pos j)⟩)).2 : ℕ)
  exact (Measurable.of_discrete (f := f)).comp (hS.prodMk hT)

/-- Round-local joint distribution theorem (Corollary 4 proof, inductive step):
If $S \sim \mathrm{Unif}\binom{[j]}{r - 1}$ and $T \sim \mathrm{Unif}([j + 1])$ are independent,
then by the Floyd rank bijection $\Phi_{j,r}$ (`floydRankEquiv`) and the counting identity
$\binom{j}{r-1}(j+1) = \binom{j+1}{r} r$ (`choose_pred_mul_succ_eq`), the updated subset
$S' = \mathrm{floydRoundSet}(S, T)$ and rank digit $D = \mathrm{floydRoundRank}(S, T)$ are jointly
uniform on $\binom{[j+1]}{r} \times [r]$. -/
theorem floydRound_joint_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {j r : ℕ} (hr : 1 ≤ r)
    {S : Ω → kSubsets j (r - 1)} {T : Ω → ℕ}
    (hS : IsUniformKSubset μ S)
    (hT : IsUniformState μ T (fun _ ↦ j + 1))
    (hTS_indep : IndepFun T S μ)
    (s' : kSubsets (j + 1) r) {d : ℕ} (hd : d < r) :
    μ {ω | floydRoundSet j r hr S T ω = s' ∧ floydRoundRank j r hr S T ω = d} =
      (1 / ((j + 1).choose r : ENNReal)) * (1 / (r : ENNReal)) := by
  obtain ⟨hT_ae, hT_prob⟩ := (isUniformState_const_iff μ T (Nat.succ_pos j)).mp hT
  let q : kSubsets (j + 1) r × Fin r := (s', ⟨d, hd⟩)
  let p := (floydRankEquiv j r hr).symm q
  have hae_eq :
      ({ω | floydRoundSet j r hr S T ω = s' ∧ floydRoundRank j r hr S T ω = d} : Set Ω) =ᵐ[μ]
        (T ⁻¹' {p.2.val} ∩ S ⁻¹' {p.1}) := by
    filter_upwards [hT_ae] with ω hT_lt
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    have hpair :
        floydRoundSet j r hr S T ω = s' ∧ floydRoundRank j r hr S T ω = d ↔
          floydRankEquiv j r hr (S ω, floydRoundDrawFin j T ω) = q := by
      rw [Prod.ext_iff, Fin.ext_iff]
      rfl
    change (floydRoundSet j r hr S T ω = s' ∧ floydRoundRank j r hr S T ω = d) ↔
      (T ω = p.2.val ∧ S ω = p.1)
    rw [hpair, ← (floydRankEquiv j r hr).eq_symm_apply, Prod.ext_iff, Fin.ext_iff]
    change (S ω = p.1 ∧ T ω % (j + 1) = p.2.val) ↔ (T ω = p.2.val ∧ S ω = p.1)
    rw [Nat.mod_eq_of_lt hT_lt, and_comm]
  rw [measure_congr hae_eq,
    hTS_indep.measure_inter_preimage_eq_mul {p.2.val} {p.1}
      (measurableSet_singleton _) (measurableSet_singleton _)]
  change μ {ω | T ω = p.2.val} * μ {ω | S ω = p.1} = _
  rw [hT_prob p.2.val p.2.isLt, hS p.1]
  have hcount : ((j.choose (r - 1) : ENNReal) * ((j + 1 : ℕ) : ENNReal)) =
      (((j + 1).choose r : ENNReal) * (r : ENNReal)) := by
    exact_mod_cast choose_pred_mul_succ_eq j r hr
  rw [one_div, one_div, one_div, one_div,
    ← ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm ((j + 1 : ℕ) : ENNReal), hcount,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]

/-- Marginal uniformity of the updated subset $S'$ (Corollary 4 proof, inductive step):
If $S \sim \mathrm{Unif}\binom{[j]}{r - 1}$ and $T \sim \mathrm{Unif}([j + 1])$ are independent,
then `floydRoundSet j r hr S T` is uniformly distributed on $\binom{[j + 1]}{r}$. -/
theorem floydRound_uniformKSubset {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {j r : ℕ} (hr : 1 ≤ r)
    {S : Ω → kSubsets j (r - 1)} {T : Ω → ℕ}
    (hS : IsUniformKSubset μ S)
    (hT : IsUniformState μ T (fun _ ↦ j + 1))
    (hTS_indep : IndepFun T S μ)
    (hS_meas : Measurable S) (hT_meas : Measurable T) :
    IsUniformKSubset μ (floydRoundSet j r hr S T) := by
  intro s'
  have hS'_meas : Measurable (floydRoundSet j r hr S T) :=
    measurable_floydRoundSet j r hr hS_meas hT_meas
  have hD_meas : Measurable (floydRoundRank j r hr S T) :=
    measurable_floydRoundRank j r hr hS_meas hT_meas
  have hunion :
      {ω | floydRoundSet j r hr S T ω = s'} =
        ⋃ d ∈ Finset.range r,
          {ω | floydRoundSet j r hr S T ω = s' ∧ floydRoundRank j r hr S T ω = d} := by
    ext ω
    simp only [mem_iUnion, Finset.mem_range]
    exact ⟨fun h ↦ ⟨floydRoundRank j r hr S T ω, floydRoundRank_lt j r hr S T ω, h, rfl⟩,
      fun ⟨_, _, h, _⟩ ↦ h⟩
  have hdisj :
      (Finset.range r : Set ℕ).PairwiseDisjoint
        (fun d ↦ {ω | floydRoundSet j r hr S T ω = s' ∧ floydRoundRank j r hr S T ω = d}) := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    intro ω ⟨⟨_, hd₁⟩, ⟨_, hd₂⟩⟩
    exact hne (hd₁.symm.trans hd₂)
  rw [hunion, measure_biUnion_finset hdisj (fun d _ ↦
    (hS'_meas (measurableSet_singleton s')).inter (hD_meas (measurableSet_singleton d)))]
  rw [Finset.sum_congr rfl (fun d hd ↦
    floydRound_joint_eq hr hS hT hTS_indep s' (Finset.mem_range.mp hd))]
  have hr_ne_zero : (r : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_ne_top : (r : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top r
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_left_comm (r : ENNReal), one_div (r : ENNReal),
    ENNReal.mul_inv_cancel hr_ne_zero hr_ne_top, mul_one]

/-- Marginal uniformity of the recycled rank digit $D$ (Corollary 4 proof, inductive step):
If $S \sim \mathrm{Unif}\binom{[j]}{r - 1}$ ($1 \le r$, $r - 1 \le j$) and
$T \sim \mathrm{Unif}([j + 1])$ are independent, then `floydRoundRank j r hr S T` is uniformly
distributed on $[r]$. -/
theorem floydRound_rank_isUniformState {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {j r : ℕ} (hr : 1 ≤ r) (hrj : r - 1 ≤ j)
    {S : Ω → kSubsets j (r - 1)} {T : Ω → ℕ}
    (hS : IsUniformKSubset μ S)
    (hT : IsUniformState μ T (fun _ ↦ j + 1))
    (hTS_indep : IndepFun T S μ)
    (hS_meas : Measurable S) (hT_meas : Measurable T) :
    IsUniformState μ (floydRoundRank j r hr S T) (fun _ ↦ r) := by
  rw [isUniformState_const_iff μ (floydRoundRank j r hr S T) hr]
  refine ⟨Filter.Eventually.of_forall (floydRoundRank_lt j r hr S T), fun d hd ↦ ?_⟩
  have hS'_meas : Measurable (floydRoundSet j r hr S T) :=
    measurable_floydRoundSet j r hr hS_meas hT_meas
  have hD_meas : Measurable (floydRoundRank j r hr S T) :=
    measurable_floydRoundRank j r hr hS_meas hT_meas
  let U : Finset (kSubsets (j + 1) r) := Finset.univ
  have hunion :
      {ω | floydRoundRank j r hr S T ω = d} =
        ⋃ s' ∈ U,
          {ω | floydRoundSet j r hr S T ω = s' ∧ floydRoundRank j r hr S T ω = d} := by
    ext ω
    simp only [U, mem_iUnion, Finset.mem_univ, exists_true_left]
    exact ⟨fun h ↦ ⟨floydRoundSet j r hr S T ω, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  have hdisj :
      (U : Set (kSubsets (j + 1) r)).PairwiseDisjoint
        (fun s' ↦ {ω | floydRoundSet j r hr S T ω = s' ∧ floydRoundRank j r hr S T ω = d}) := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    intro ω ⟨⟨hs₁, _⟩, ⟨hs₂, _⟩⟩
    exact hne (hs₁.symm.trans hs₂)
  rw [hunion, measure_biUnion_finset hdisj (fun s' _ ↦
    (hS'_meas (measurableSet_singleton s')).inter (hD_meas (measurableSet_singleton d)))]
  rw [Finset.sum_congr rfl (fun s' _ ↦ floydRound_joint_eq hr hS hT hTS_indep s' hd)]
  have hchoose_pos : 0 < (j + 1).choose r := Nat.choose_pos (by omega)
  have hchoose_ne_zero : ((j + 1).choose r : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr hchoose_pos.ne'
  have hchoose_ne_top : ((j + 1).choose r : ENNReal) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  rw [Finset.sum_const, Finset.card_univ, fintype_card_kSubsets, nsmul_eq_mul,
    ← mul_assoc, one_div ((j + 1).choose r : ENNReal),
    ENNReal.mul_inv_cancel hchoose_ne_zero hchoose_ne_top, one_mul]

/-- Round-local independence between the recycled rank digit $D$ and the updated subset $S'$
(Corollary 4 proof, inductive step): $D$ and $S'$ are independent under $\mu$. -/
theorem floydRound_indep_rank_set {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {j r : ℕ} (hr : 1 ≤ r) (hrj : r - 1 ≤ j)
    {S : Ω → kSubsets j (r - 1)} {T : Ω → ℕ}
    (hS : IsUniformKSubset μ S)
    (hT : IsUniformState μ T (fun _ ↦ j + 1))
    (hTS_indep : IndepFun T S μ)
    (hS_meas : Measurable S) (hT_meas : Measurable T) :
    IndepFun (floydRoundRank j r hr S T) (floydRoundSet j r hr S T) μ := by
  let S' := floydRoundSet j r hr S T
  let D := floydRoundRank j r hr S T
  have hS'_meas : Measurable S' := measurable_floydRoundSet j r hr hS_meas hT_meas
  have hD_meas : Measurable D := measurable_floydRoundRank j r hr hS_meas hT_meas
  have hS'_unif := floydRound_uniformKSubset hr hS hT hTS_indep hS_meas hT_meas
  have hD_unif := floydRound_rank_isUniformState hr hrj hS hT hTS_indep hS_meas hT_meas
  obtain ⟨_, hD_prob⟩ := (isUniformState_const_iff μ D hr).mp hD_unif
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B _ _
  have hA_union : D ⁻¹' A = ⋃ d : A, D ⁻¹' {(d : ℕ)} := by
    ext ω
    simp
  have hB_union : S' ⁻¹' B = ⋃ s' : B, S' ⁻¹' {(s' : kSubsets (j + 1) r)} := by
    ext ω
    simp
  have hAB_union : D ⁻¹' A ∩ S' ⁻¹' B =
      ⋃ d : A, ⋃ s' : B, (D ⁻¹' {(d : ℕ)} ∩ S' ⁻¹' {(s' : kSubsets (j + 1) r)}) := by
    ext ω
    simp
  have hdisjA : Pairwise (fun d₁ d₂ : A ↦ Disjoint (D ⁻¹' {(d₁ : ℕ)}) (D ⁻¹' {(d₂ : ℕ)})) := by
    intro d₁ d₂ hne
    rw [Set.disjoint_iff]
    intro ω ⟨h₁, h₂⟩
    apply hne
    ext
    simpa using h₁.symm.trans h₂
  have hdisjB : Pairwise (fun s₁ s₂ : B ↦
      Disjoint (S' ⁻¹' {(s₁ : kSubsets (j + 1) r)}) (S' ⁻¹' {(s₂ : kSubsets (j + 1) r)})) := by
    intro s₁ s₂ hne
    rw [Set.disjoint_iff]
    intro ω ⟨h₁, h₂⟩
    apply hne
    ext1
    simpa using h₁.symm.trans h₂
  have hdisjAB_outer : Pairwise (fun d₁ d₂ : A ↦
      Disjoint (⋃ s' : B, (D ⁻¹' {(d₁ : ℕ)} ∩ S' ⁻¹' {(s' : kSubsets (j + 1) r)}))
        (⋃ s' : B, (D ⁻¹' {(d₂ : ℕ)} ∩ S' ⁻¹' {(s' : kSubsets (j + 1) r)}))) := by
    intro d₁ d₂ hne
    rw [Set.disjoint_iff]
    intro ω ⟨h₁, h₂⟩
    simp only [mem_iUnion, mem_inter_iff] at h₁ h₂
    rcases h₁ with ⟨_, hd₁, _⟩
    rcases h₂ with ⟨_, hd₂, _⟩
    exact Set.disjoint_iff.mp (hdisjA hne) ⟨hd₁, hd₂⟩
  have hdisjAB_inner : ∀ d : A, Pairwise (fun s₁ s₂ : B ↦
      Disjoint (D ⁻¹' {(d : ℕ)} ∩ S' ⁻¹' {(s₁ : kSubsets (j + 1) r)})
        (D ⁻¹' {(d : ℕ)} ∩ S' ⁻¹' {(s₂ : kSubsets (j + 1) r)})) := by
    intro d s₁ s₂ hne
    exact (hdisjB hne).mono inter_subset_right inter_subset_right
  have hatom : ∀ (d : ℕ) (s' : kSubsets (j + 1) r),
      μ (D ⁻¹' {d} ∩ S' ⁻¹' {s'}) = μ (D ⁻¹' {d}) * μ (S' ⁻¹' {s'}) := by
    intro d s'
    by_cases hd : d < r
    · have hcomm : (D ⁻¹' {d} ∩ S' ⁻¹' {s'}) = {ω | S' ω = s' ∧ D ω = d} := by
        ext ω
        exact and_comm
      rw [hcomm, floydRound_joint_eq hr hS hT hTS_indep s' hd]
      change _ = μ {ω | D ω = d} * μ {ω | S' ω = s'}
      rw [hD_prob d hd, hS'_unif s', mul_comm]
    · have hempty : D ⁻¹' {d} = ∅ := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        intro h
        exact hd (h ▸ floydRoundRank_lt j r hr S T ω)
      rw [hempty, empty_inter, measure_empty, zero_mul]
  rw [hAB_union,
    measure_iUnion hdisjAB_outer (fun d ↦ MeasurableSet.iUnion fun s' ↦
      (hD_meas (measurableSet_singleton _)).inter (hS'_meas (measurableSet_singleton _)))]
  simp_rw [measure_iUnion (hdisjAB_inner _) (fun s' ↦
    (hD_meas (measurableSet_singleton _)).inter (hS'_meas (measurableSet_singleton _))),
    hatom, ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right,
    hA_union, measure_iUnion hdisjA (fun d ↦ hD_meas (measurableSet_singleton _)),
    hB_union, measure_iUnion hdisjB (fun s' ↦ hS'_meas (measurableSet_singleton _))]

/-- The post-draw residual pool $(Z', M')$ is independent of the pair $(D, S')$ because $(D, S')$
is a deterministic function of $(T, S)$ (Corollary 4 proof, inductive step). -/
theorem floydRound_indep_pool {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (j r : ℕ) (hr : 1 ≤ r)
    {S : Ω → kSubsets j (r - 1)} {T Z' M' : Ω → ℕ}
    (hZM_indep : IsUniformStateIndep μ Z' M' (fun ω ↦ (T ω, S ω))) :
    IndepFun (fun ω ↦ (Z' ω, M' ω))
      (fun ω ↦ (floydRoundRank j r hr S T ω, floydRoundSet j r hr S T ω)) μ := by
  let g : ℕ × kSubsets j (r - 1) → ℕ × kSubsets (j + 1) r := fun p ↦
    let q := floydRankEquiv j r hr (p.2, ⟨p.1 % (j + 1), Nat.mod_lt _ (Nat.succ_pos j)⟩)
    (q.2.val, q.1)
  rcases (isUniformStateIndep_iff μ Z' M' (fun ω ↦ (T ω, S ω))).mp hZM_indep with ⟨_, hindep⟩
  exact hindep.comp measurable_id (Measurable.of_discrete (f := g))

/-- Immediate online rank recycling theorem (Corollary 4 proof, inductive step):
Merging the recycled rank digit $D = \mathrm{floydRoundRank}(S, T)$ into the post-draw residual
state $(Z', M')$ via $\mathrm{Recycle}(D, r)$ produces a uniform state $(rZ' + D, rM')$
independent of the updated subset $S' = \mathrm{floydRoundSet}(S, T)$. -/
theorem floydRound_recycle_uniformStateIndep {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {j r : ℕ} (hr : 1 ≤ r) (hrj : r - 1 ≤ j)
    {S : Ω → kSubsets j (r - 1)} {T Z' M' : Ω → ℕ}
    (hS : IsUniformKSubset μ S)
    (hT : IsUniformState μ T (fun _ ↦ j + 1))
    (hTS_indep : IndepFun T S μ)
    (hZM_indep : IsUniformStateIndep μ Z' M' (fun ω ↦ (T ω, S ω)))
    (hS_meas : Measurable S) (hT_meas : Measurable T)
    (hZ'_meas : Measurable Z') (hM'_meas : Measurable M') :
    IsUniformStateIndep μ
      (fun ω ↦ r * Z' ω + floydRoundRank j r hr S T ω)
      (fun ω ↦ r * M' ω)
      (floydRoundSet j r hr S T) :=
  ((isUniformStateIndep_iff μ Z' M' _).mp hZM_indep).1.recycleDigit_indep hr
    (floydRound_rank_isUniformState hr hrj hS hT hTS_indep hS_meas hT_meas)
    (floydRound_indep_rank_set hr hrj hS hT hTS_indep hS_meas hT_meas)
    (floydRound_indep_pool j r hr hZM_indep)
    hZ'_meas hM'_meas
    (measurable_floydRoundRank j r hr hS_meas hT_meas)
    (measurable_floydRoundSet j r hr hS_meas hT_meas)

/-- Single-round Floyd transition and rank recycling driven by an exact accepted range split
(`acceptedSplit_uniform_and_indep`): when $(j + 1) \mid M(\omega)$ almost surely, splitting
$(Z, M)$ by $j + 1$, applying the Floyd transition, and recycling the rank digit takes
`IsUniformKSubset μ S ∧ IsUniformStateIndep μ Z M S` to
`IsUniformKSubset μ S' ∧ IsUniformStateIndep μ Z_next M_next S'`. -/
theorem floydRound_of_acceptedSplit {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {j r : ℕ} (hr : 1 ≤ r) (hrj : r - 1 ≤ j)
    {S : Ω → kSubsets j (r - 1)} {Z M : Ω → ℕ}
    (hS : IsUniformKSubset μ S)
    (hZMS : IsUniformStateIndep μ Z M S)
    (hdvd : ∀ᵐ ω ∂μ, (j + 1) ∣ M ω)
    (hS_meas : Measurable S) (hZ_meas : Measurable Z) (hM_meas : Measurable M) :
    let T := fun ω ↦ Z ω % (j + 1)
    let Z' := fun ω ↦ Z ω / (j + 1)
    let M' := fun ω ↦ M ω / (j + 1)
    let S' := floydRoundSet j r hr S T
    let D := floydRoundRank j r hr S T
    IsUniformKSubset μ S' ∧
      IsUniformStateIndep μ (fun ω ↦ r * Z' ω + D ω) (fun ω ↦ r * M' ω) S' := by
  dsimp only
  obtain ⟨hT_unif, hTS_indep, hZ'M'_indep⟩ :=
    acceptedSplit_uniform_and_indep hZMS (Nat.succ_pos j) hdvd hZ_meas hM_meas hS_meas
  have hT_meas : Measurable (fun ω ↦ Z ω % (j + 1)) :=
    (Measurable.of_discrete (f := fun z : ℕ ↦ z % (j + 1))).comp hZ_meas
  have hZ'_meas : Measurable (fun ω ↦ Z ω / (j + 1)) :=
    (Measurable.of_discrete (f := fun z : ℕ ↦ z / (j + 1))).comp hZ_meas
  have hM'_meas : Measurable (fun ω ↦ M ω / (j + 1)) :=
    (Measurable.of_discrete (f := fun m : ℕ ↦ m / (j + 1))).comp hM_meas
  exact ⟨floydRound_uniformKSubset hr hS hT_unif hTS_indep hS_meas hT_meas,
    floydRound_recycle_uniformStateIndep hr hrj hS hT_unif hTS_indep hZ'M'_indep
      hS_meas hT_meas hZ'_meas hM'_meas⟩

/-! ### 5. Executable Algorithm 2 (`\label{alg:floyd-recycle}`) and Corollary 4 -/

/-- Full state of Algorithm 2 (`\label{alg:floyd-recycle}`) after $r$ rounds starting from
$(S_0, Z_0, M_0, U_0) = (\varnothing, Z_0, M_0, U_0)$: each round $i + 1$ calls Algorithm 1
(`boundedDrawX`/`Z`/`M`/`Stream` with radix $A$, range $N = n - k + i + 1$, threshold $R$),
updates the subset by `floydRoundSet`, recycles the rank digit `floydRoundRank` into the
post-draw pool $(Z', M')$, and carries forward the remaining unused digit stream. -/
noncomputable def floydOnlineState {Ω : Type*} (A R n k : ℕ)
    (Z₀ M₀ : Ω → ℕ) (U₀ : Ω → ℕ → ℕ) :
    ∀ r : ℕ, Ω → kSubsets (n - k + r) r × ℕ × ℕ × (ℕ → ℕ)
  | 0 => fun ω ↦ (emptyKSubset (n - k), Z₀ ω, M₀ ω, U₀ ω)
  | r + 1 =>
      let prev := floydOnlineState A R n k Z₀ M₀ U₀ r
      let S_prev := fun ω ↦ (prev ω).1
      let Z_prev := fun ω ↦ (prev ω).2.1
      let M_prev := fun ω ↦ (prev ω).2.2.1
      let U_prev := fun ω ↦ (prev ω).2.2.2
      let N := n - k + r + 1
      let T_r := fun ω ↦ boundedDrawX A N R (Z_prev ω) (M_prev ω) (U_prev ω)
      let Z'_r := fun ω ↦ boundedDrawZ A N R (Z_prev ω) (M_prev ω) (U_prev ω)
      let M'_r := fun ω ↦ boundedDrawM A N R (Z_prev ω) (M_prev ω) (U_prev ω)
      let U_next := fun ω ↦ boundedDrawStream A N R (Z_prev ω) (M_prev ω) (U_prev ω)
      have hr1 : 1 ≤ r + 1 := Nat.le_add_left 1 r
      fun ω ↦
        (floydRoundSet (n - k + r) (r + 1) hr1 S_prev T_r ω,
          (r + 1) * Z'_r ω + floydRoundRank (n - k + r) (r + 1) hr1 S_prev T_r ω,
          (r + 1) * M'_r ω,
          U_next ω)

/-- Partial subset $S_r \in \binom{[n - k + r]}{r}$ after $r$ rounds of Algorithm 2. -/
noncomputable def floydOnlineSet {Ω : Type*} (A R n k : ℕ)
    (Z₀ M₀ : Ω → ℕ) (U₀ : Ω → ℕ → ℕ) (r : ℕ) (ω : Ω) : kSubsets (n - k + r) r :=
  (floydOnlineState A R n k Z₀ M₀ U₀ r ω).1

/-- Residual state value $Z_r$ after $r$ rounds of Algorithm 2. -/
noncomputable def floydOnlineZ {Ω : Type*} (A R n k : ℕ)
    (Z₀ M₀ : Ω → ℕ) (U₀ : Ω → ℕ → ℕ) (r : ℕ) (ω : Ω) : ℕ :=
  (floydOnlineState A R n k Z₀ M₀ U₀ r ω).2.1

/-- Residual state modulus $M_r$ after $r$ rounds of Algorithm 2. -/
noncomputable def floydOnlineM {Ω : Type*} (A R n k : ℕ)
    (Z₀ M₀ : Ω → ℕ) (U₀ : Ω → ℕ → ℕ) (r : ℕ) (ω : Ω) : ℕ :=
  (floydOnlineState A R n k Z₀ M₀ U₀ r ω).2.2.1

/-- Unused source-digit stream $U_r$ after $r$ rounds of Algorithm 2. -/
noncomputable def floydOnlineStream {Ω : Type*} (A R n k : ℕ)
    (Z₀ M₀ : Ω → ℕ) (U₀ : Ω → ℕ → ℕ) (r : ℕ) (ω : Ω) : ℕ → ℕ :=
  (floydOnlineState A R n k Z₀ M₀ U₀ r ω).2.2.2

/-- Base case $r = 0$ of `floydOnlineSet`. -/
@[simp, grind =]
theorem floydOnlineSet_zero {Ω : Type*} (A R n k : ℕ) (Z₀ M₀ : Ω → ℕ) (U₀ : Ω → ℕ → ℕ) (ω : Ω) :
    floydOnlineSet A R n k Z₀ M₀ U₀ 0 ω = emptyKSubset (n - k) := by rfl

/-- Base case $r = 0$ of `floydOnlineZ`. -/
@[simp, grind =]
theorem floydOnlineZ_zero {Ω : Type*} (A R n k : ℕ) (Z₀ M₀ : Ω → ℕ) (U₀ : Ω → ℕ → ℕ) (ω : Ω) :
    floydOnlineZ A R n k Z₀ M₀ U₀ 0 ω = Z₀ ω := by rfl

/-- Base case $r = 0$ of `floydOnlineM`. -/
@[simp, grind =]
theorem floydOnlineM_zero {Ω : Type*} (A R n k : ℕ) (Z₀ M₀ : Ω → ℕ) (U₀ : Ω → ℕ → ℕ) (ω : Ω) :
    floydOnlineM A R n k Z₀ M₀ U₀ 0 ω = M₀ ω := by rfl

/-- Base case $r = 0$ of `floydOnlineStream`. -/
@[simp, grind =]
theorem floydOnlineStream_zero {Ω : Type*} (A R n k : ℕ) (Z₀ M₀ : Ω → ℕ) (U₀ : Ω → ℕ → ℕ)
    (ω : Ω) :
    floydOnlineStream A R n k Z₀ M₀ U₀ 0 ω = U₀ ω := by rfl

/-- Successor step of `floydOnlineSet`. -/
@[simp, grind =]
theorem floydOnlineSet_succ {Ω : Type*} (A R n k : ℕ) (Z₀ M₀ : Ω → ℕ) (U₀ : Ω → ℕ → ℕ)
    (r : ℕ) (ω : Ω) :
    floydOnlineSet A R n k Z₀ M₀ U₀ (r + 1) ω =
      floydRoundSet (n - k + r) (r + 1) (Nat.le_add_left 1 r)
        (floydOnlineSet A R n k Z₀ M₀ U₀ r)
        (fun ω' ↦ boundedDrawX A (n - k + r + 1) R
          (floydOnlineZ A R n k Z₀ M₀ U₀ r ω')
          (floydOnlineM A R n k Z₀ M₀ U₀ r ω')
          (floydOnlineStream A R n k Z₀ M₀ U₀ r ω')) ω := by rfl

/-- Successor step of `floydOnlineZ`. -/
@[simp, grind =]
theorem floydOnlineZ_succ {Ω : Type*} (A R n k : ℕ) (Z₀ M₀ : Ω → ℕ) (U₀ : Ω → ℕ → ℕ)
    (r : ℕ) (ω : Ω) :
    floydOnlineZ A R n k Z₀ M₀ U₀ (r + 1) ω =
      (r + 1) * boundedDrawZ A (n - k + r + 1) R
          (floydOnlineZ A R n k Z₀ M₀ U₀ r ω)
          (floydOnlineM A R n k Z₀ M₀ U₀ r ω)
          (floydOnlineStream A R n k Z₀ M₀ U₀ r ω) +
        floydRoundRank (n - k + r) (r + 1) (Nat.le_add_left 1 r)
          (floydOnlineSet A R n k Z₀ M₀ U₀ r)
          (fun ω' ↦ boundedDrawX A (n - k + r + 1) R
            (floydOnlineZ A R n k Z₀ M₀ U₀ r ω')
            (floydOnlineM A R n k Z₀ M₀ U₀ r ω')
            (floydOnlineStream A R n k Z₀ M₀ U₀ r ω')) ω := by rfl

/-- Successor step of `floydOnlineM`. -/
@[simp, grind =]
theorem floydOnlineM_succ {Ω : Type*} (A R n k : ℕ) (Z₀ M₀ : Ω → ℕ) (U₀ : Ω → ℕ → ℕ)
    (r : ℕ) (ω : Ω) :
    floydOnlineM A R n k Z₀ M₀ U₀ (r + 1) ω =
      (r + 1) * boundedDrawM A (n - k + r + 1) R
        (floydOnlineZ A R n k Z₀ M₀ U₀ r ω)
        (floydOnlineM A R n k Z₀ M₀ U₀ r ω)
        (floydOnlineStream A R n k Z₀ M₀ U₀ r ω) := by rfl

/-- Successor step of `floydOnlineStream`. -/
@[simp, grind =]
theorem floydOnlineStream_succ {Ω : Type*} (A R n k : ℕ) (Z₀ M₀ : Ω → ℕ) (U₀ : Ω → ℕ → ℕ)
    (r : ℕ) (ω : Ω) :
    floydOnlineStream A R n k Z₀ M₀ U₀ (r + 1) ω =
      boundedDrawStream A (n - k + r + 1) R
        (floydOnlineZ A R n k Z₀ M₀ U₀ r ω)
        (floydOnlineM A R n k Z₀ M₀ U₀ r ω)
        (floydOnlineStream A R n k Z₀ M₀ U₀ r ω) := by rfl

/-- Measurability of all four components of Algorithm 2 after $r$ rounds. -/
theorem measurable_floydOnline {Ω : Type*} [MeasurableSpace Ω] (A R n k : ℕ)
    {Z₀ M₀ : Ω → ℕ} {U₀ : Ω → ℕ → ℕ}
    (hZ₀ : Measurable Z₀) (hM₀ : Measurable M₀) (hU₀ : Measurable U₀) (r : ℕ) :
    Measurable (floydOnlineSet A R n k Z₀ M₀ U₀ r) ∧
      Measurable (floydOnlineZ A R n k Z₀ M₀ U₀ r) ∧
      Measurable (floydOnlineM A R n k Z₀ M₀ U₀ r) ∧
      Measurable (floydOnlineStream A R n k Z₀ M₀ U₀ r) := by
  induction r with
  | zero => exact ⟨measurable_const, hZ₀, hM₀, hU₀⟩
  | succ r ih =>
    rcases ih with ⟨hS, hZ, hM, hU⟩
    have hT := measurable_boundedDrawX (A := A) (N := n - k + r + 1) (R := R) hZ hM hU
    have hZ' := measurable_boundedDrawZ (A := A) (N := n - k + r + 1) (R := R) hZ hM hU
    have hM' := measurable_boundedDrawM (A := A) (N := n - k + r + 1) (R := R) hZ hM hU
    have hU' := measurable_boundedDrawStream (A := A) (N := n - k + r + 1) (R := R) hZ hM hU
    have hr1 : 1 ≤ r + 1 := Nat.le_add_left 1 r
    have hS' := measurable_floydRoundSet (n - k + r) (r + 1) hr1 hS hT
    have hD' := measurable_floydRoundRank (n - k + r) (r + 1) hr1 hS hT
    have hZ_next : Measurable (floydOnlineZ A R n k Z₀ M₀ U₀ (r + 1)) :=
      (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ (r + 1) * p.1 + p.2)).comp (hZ'.prodMk hD')
    have hM_next : Measurable (floydOnlineM A R n k Z₀ M₀ U₀ (r + 1)) :=
      (Measurable.of_discrete (f := fun m : ℕ ↦ (r + 1) * m)).comp hM'
    exact ⟨hS', hZ_next, hM_next, hU'⟩

/-- Multi-round loop invariant of Algorithm 2 (`\label{alg:floyd-recycle}`, Corollary 4 proof):
from an initial uniform state $(Z_0, M_0)$ and an independent i.i.d. uniform radix-$A$ digit
stream $U_0$ ($A \ge 2$, $R \ge 2$), after $r$ rounds:
1. every bounded-draw call $i < r$ terminates almost surely,
2. the partial subset $S_r$ is uniformly distributed on $\binom{[n - k + r]}{r}$,
3. the recycled pool $(Z_r, M_r)$ is a uniform state independent of $S_r$,
4. the unused source stream $U_r$ is i.i.d. uniform on $[A]$, and
5. $U_r$ is independent of $((Z_r, M_r), S_r)$. -/
theorem floydOnline_loop_invariant {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A R : ℕ} (hA : 2 ≤ A) (hR : 2 ≤ R) (n k : ℕ)
    {Z₀ M₀ : Ω → ℕ} {U₀ : Ω → ℕ → ℕ}
    (hZM₀ : IsUniformState μ Z₀ M₀)
    (hU₀ : IsUniformDigitStream μ A U₀)
    (hIndep₀ : IndepFun (fun ω ↦ (Z₀ ω, M₀ ω)) U₀ μ)
    (hZ₀ : Measurable Z₀) (hM₀ : Measurable M₀) (hU₀_meas : Measurable U₀) (r : ℕ) :
    (∀ᵐ ω ∂μ, ∀ i < r, drawTerminates A (n - k + i + 1) R
      (floydOnlineZ A R n k Z₀ M₀ U₀ i ω)
      (floydOnlineM A R n k Z₀ M₀ U₀ i ω)
      (floydOnlineStream A R n k Z₀ M₀ U₀ i ω)) ∧
    IsUniformKSubset μ (floydOnlineSet A R n k Z₀ M₀ U₀ r) ∧
    IsUniformStateIndep μ
      (floydOnlineZ A R n k Z₀ M₀ U₀ r)
      (floydOnlineM A R n k Z₀ M₀ U₀ r)
      (floydOnlineSet A R n k Z₀ M₀ U₀ r) ∧
    IsUniformDigitStream μ A (floydOnlineStream A R n k Z₀ M₀ U₀ r) ∧
    IndepFun
      (fun ω ↦ ((floydOnlineZ A R n k Z₀ M₀ U₀ r ω, floydOnlineM A R n k Z₀ M₀ U₀ r ω),
        floydOnlineSet A R n k Z₀ M₀ U₀ r ω))
      (floydOnlineStream A R n k Z₀ M₀ U₀ r) μ := by
  induction r with
  | zero =>
    refine ⟨Filter.Eventually.of_forall fun _ _ hi ↦ (Nat.not_lt_zero _ hi).elim,
      isUniformKSubset_emptyKSubset μ (n - k),
      hZM₀.indep_emptyKSubset (n - k), hU₀, ?_⟩
    exact hIndep₀.comp (measurable_id.prodMk measurable_const) measurable_id
  | succ r ih =>
    rcases ih with ⟨hTerm_prev, hS_prev, hZMS_prev, hU_prev, hIndep_prev⟩
    rcases measurable_floydOnline A R n k hZ₀ hM₀ hU₀_meas r with
      ⟨hSr_meas, hZr_meas, hMr_meas, hUr_meas⟩
    obtain ⟨hTerm_r, hT_unif, hTS_indep, hZ'M'_indep, hU_next, hStream_indep⟩ :=
      boundedDraw_contract hA (Nat.succ_pos (n - k + r)) hR hZMS_prev hU_prev hIndep_prev
        hZr_meas hMr_meas hSr_meas hUr_meas
    have hTr_meas :=
      measurable_boundedDrawX (A := A) (N := n - k + r + 1) (R := R) hZr_meas hMr_meas hUr_meas
    have hZ'r_meas :=
      measurable_boundedDrawZ (A := A) (N := n - k + r + 1) (R := R) hZr_meas hMr_meas hUr_meas
    have hM'r_meas :=
      measurable_boundedDrawM (A := A) (N := n - k + r + 1) (R := R) hZr_meas hMr_meas hUr_meas
    have hr1 : 1 ≤ r + 1 := Nat.le_add_left 1 r
    have hrj : (r + 1) - 1 ≤ n - k + r := Nat.le_add_left r (n - k)
    have hTerm_next : ∀ᵐ ω ∂μ, ∀ i < r + 1, drawTerminates A (n - k + i + 1) R
        (floydOnlineZ A R n k Z₀ M₀ U₀ i ω)
        (floydOnlineM A R n k Z₀ M₀ U₀ i ω)
        (floydOnlineStream A R n k Z₀ M₀ U₀ i ω) := by
      filter_upwards [hTerm_prev, hTerm_r] with ω hp hr i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · exact hp i hi'
      · exact hr
    let g : (ℕ × ℕ) × (ℕ × kSubsets (n - k + r) r) →
        (ℕ × ℕ) × kSubsets (n - k + r + 1) (r + 1) := fun p ↦
      let q := floydRankEquiv (n - k + r) (r + 1) hr1
        (p.2.2, ⟨p.2.1 % (n - k + r + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)
      (((r + 1) * p.1.1 + q.2.val, (r + 1) * p.1.2), q.1)
    exact ⟨hTerm_next,
      floydRound_uniformKSubset hr1 hS_prev hT_unif hTS_indep hSr_meas hTr_meas,
      floydRound_recycle_uniformStateIndep hr1 hrj hS_prev hT_unif hTS_indep hZ'M'_indep
        hSr_meas hTr_meas hZ'r_meas hM'r_meas,
      hU_next,
      hStream_indep.comp (Measurable.of_discrete (f := g)) measurable_id⟩

/-- Final returned $m$-subset of $[n]$ produced by Algorithm 2 (`\label{alg:floyd-recycle}`):
runs $k = \min(m, n - m)$ rounds of `floydOnlineState` and applies the output complement branch
`floydOutputEquiv n m hm` (lines 14–17). -/
noncomputable def floydOnlineOutputSet {Ω : Type*} (A R n m : ℕ) (hm : m ≤ n)
    (Z₀ M₀ : Ω → ℕ) (U₀ : Ω → ℕ → ℕ) (ω : Ω) : kSubsets n m :=
  floydOutputEquiv n m hm
    (castKSubsetsEquiv
      (Nat.sub_add_cancel (Nat.le_trans (min_le_left m (n - m)) hm)) rfl
      (floydOnlineSet A R n (min m (n - m)) Z₀ M₀ U₀ (min m (n - m)) ω))

/-- Definitional equation for `floydOnlineOutputSet`. -/
theorem floydOnlineOutputSet_def {Ω : Type*} (A R n m : ℕ) (hm : m ≤ n)
    (Z₀ M₀ : Ω → ℕ) (U₀ : Ω → ℕ → ℕ) (ω : Ω) :
    floydOnlineOutputSet A R n m hm Z₀ M₀ U₀ ω =
      floydOutputEquiv n m hm
        (castKSubsetsEquiv
          (Nat.sub_add_cancel (Nat.le_trans (min_le_left m (n - m)) hm)) rfl
          (floydOnlineSet A R n (min m (n - m)) Z₀ M₀ U₀ (min m (n - m)) ω)) := by rfl

/-- Underlying `Finset ℕ` of `floydOnlineOutputSet`. -/
@[simp, grind =]
theorem floydOnlineOutputSet_coe {Ω : Type*} (A R n m : ℕ) (hm : m ≤ n)
    (Z₀ M₀ : Ω → ℕ) (U₀ : Ω → ℕ → ℕ) (ω : Ω) :
    (floydOnlineOutputSet A R n m hm Z₀ M₀ U₀ ω : Finset ℕ) =
      if min m (n - m) = m then
        (floydOnlineSet A R n (min m (n - m)) Z₀ M₀ U₀ (min m (n - m)) ω : Finset ℕ)
      else
        Finset.range n \
          (floydOnlineSet A R n (min m (n - m)) Z₀ M₀ U₀ (min m (n - m)) ω : Finset ℕ) := by rfl

/-- Corollary 4 (`\label{cor:uniformity}`, *Exactness and output--pool independence*), full
composable form for Algorithm 2 (`\label{alg:floyd-recycle}`) driven by Algorithm 1
(`BoundedDraw`): for any $A \ge 2$, $R \ge 2$, $m \le n$, initial uniform state $(Z_0, M_0)$,
and independent i.i.d. uniform radix-$A$ stream $U_0$:
1. all $k = \min(m, n - m)$ bounded-draw calls terminate almost surely,
2. the returned $m$-subset `floydOnlineOutputSet` is uniformly distributed on $\binom{[n]}{m}$,
3. the final recycled pool $(Z_k, M_k)$ is a uniform state independent of the returned subset,
4. the remaining digit stream $U_k$ is i.i.d. uniform on $[A]$, and
5. $U_k$ is independent of $((Z_k, M_k), S_{\mathrm{out}})$ (enabling sequential reuse). -/
theorem floydOnlineSampler_uniform_and_indep {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A R n m : ℕ}
    (hA : 2 ≤ A) (hR : 2 ≤ R) (hm : m ≤ n)
    {Z₀ M₀ : Ω → ℕ} {U₀ : Ω → ℕ → ℕ}
    (hZM₀ : IsUniformState μ Z₀ M₀)
    (hU₀ : IsUniformDigitStream μ A U₀)
    (hIndep₀ : IndepFun (fun ω ↦ (Z₀ ω, M₀ ω)) U₀ μ)
    (hZ₀ : Measurable Z₀) (hM₀ : Measurable M₀) (hU₀_meas : Measurable U₀) :
    let k := min m (n - m)
    (∀ᵐ ω ∂μ, ∀ i < k, drawTerminates A (n - k + i + 1) R
      (floydOnlineZ A R n k Z₀ M₀ U₀ i ω)
      (floydOnlineM A R n k Z₀ M₀ U₀ i ω)
      (floydOnlineStream A R n k Z₀ M₀ U₀ i ω)) ∧
    IsUniformKSubset μ (floydOnlineOutputSet A R n m hm Z₀ M₀ U₀) ∧
    IsUniformStateIndep μ
      (floydOnlineZ A R n k Z₀ M₀ U₀ k)
      (floydOnlineM A R n k Z₀ M₀ U₀ k)
      (floydOnlineOutputSet A R n m hm Z₀ M₀ U₀) ∧
    IsUniformDigitStream μ A (floydOnlineStream A R n k Z₀ M₀ U₀ k) ∧
    IndepFun
      (fun ω ↦ ((floydOnlineZ A R n k Z₀ M₀ U₀ k ω, floydOnlineM A R n k Z₀ M₀ U₀ k ω),
        floydOnlineOutputSet A R n m hm Z₀ M₀ U₀ ω))
      (floydOnlineStream A R n k Z₀ M₀ U₀ k) μ := by
  intro k
  obtain ⟨hTerm, hunif_k, hindep_k, hU_k, hStream_k⟩ :=
    floydOnline_loop_invariant hA hR n k hZM₀ hU₀ hIndep₀ hZ₀ hM₀ hU₀_meas k
  have hnk : n - k + k = n := Nat.sub_add_cancel (Nat.le_trans (min_le_left m (n - m)) hm)
  have hunif_cast :
      IsUniformKSubset μ
        (fun ω ↦ castKSubsetsEquiv hnk rfl (floydOnlineSet A R n k Z₀ M₀ U₀ k ω)) :=
    hunif_k.map_equiv (castKSubsetsEquiv hnk rfl) (by rw [hnk])
  have hindep_cast :
      IsUniformStateIndep μ
        (floydOnlineZ A R n k Z₀ M₀ U₀ k)
        (floydOnlineM A R n k Z₀ M₀ U₀ k)
        (fun ω ↦ castKSubsetsEquiv hnk rfl (floydOnlineSet A R n k Z₀ M₀ U₀ k ω)) :=
    hindep_k.map_right Measurable.of_discrete
  let fOut : (ℕ × ℕ) × kSubsets (n - k + k) k → (ℕ × ℕ) × kSubsets n m := fun p ↦
    (p.1, floydOutputEquiv n m hm (castKSubsetsEquiv hnk rfl p.2))
  exact ⟨hTerm, hunif_cast.floydOutput hm, hindep_cast.floydOutput hm, hU_k,
    hStream_k.comp (Measurable.of_discrete (f := fOut)) measurable_id⟩

/-- Corollary 4 (`\label{cor:uniformity}`) stated in the paper's exact two-part conclusion
(uniformity of the returned $m$-subset and independence from the final residual pool). -/
theorem floydOnlineSampler_paper {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A R n m : ℕ}
    (hA : 2 ≤ A) (hR : 2 ≤ R) (hm : m ≤ n)
    {Z₀ M₀ : Ω → ℕ} {U₀ : Ω → ℕ → ℕ}
    (hZM₀ : IsUniformState μ Z₀ M₀)
    (hU₀ : IsUniformDigitStream μ A U₀)
    (hIndep₀ : IndepFun (fun ω ↦ (Z₀ ω, M₀ ω)) U₀ μ)
    (hZ₀ : Measurable Z₀) (hM₀ : Measurable M₀) (hU₀_meas : Measurable U₀) :
    let k := min m (n - m)
    IsUniformKSubset μ (floydOnlineOutputSet A R n m hm Z₀ M₀ U₀) ∧
      IsUniformStateIndep μ
        (floydOnlineZ A R n k Z₀ M₀ U₀ k)
        (floydOnlineM A R n k Z₀ M₀ U₀ k)
        (floydOnlineOutputSet A R n m hm Z₀ M₀ U₀) :=
  let ⟨_, h1, h2, _, _⟩ :=
    floydOnlineSampler_uniform_and_indep hA hR hm hZM₀ hU₀ hIndep₀ hZ₀ hM₀ hU₀_meas
  ⟨h1, h2⟩

/-! ### 6. Self-contained multi-round exact-split execution (Section 5, Equation 21) -/

/-- Joint recursive evolution of the partial subset $S_r \in \binom{[n - k + r]}{r}$ and recycled
state value $Z_r \in \mathbb{N}$ across $r$ exact-split rounds of Algorithm 2 starting from
$(S_0, Z_0) = (\varnothing, Z_0)$, where each round $i + 1$ draws
$T_i = Z_i \bmod (n - k + i + 1)$, updates $Z'_i = \lfloor Z_i / (n - k + i + 1) \rfloor$, applies
the Floyd transition, and recycles the rank digit into $Z_{i+1} = (i + 1) Z'_i + D_{i+1}$. -/
def floydExactState {Ω : Type*} (n k : ℕ) (Z₀ : Ω → ℕ) :
    ∀ r : ℕ, Ω → kSubsets (n - k + r) r × ℕ
  | 0 => fun ω ↦ (emptyKSubset (n - k), Z₀ ω)
  | r + 1 =>
      let S_prev := fun ω ↦ (floydExactState n k Z₀ r ω).1
      let Z_prev := fun ω ↦ (floydExactState n k Z₀ r ω).2
      let T_r := fun ω ↦ Z_prev ω % (n - k + r + 1)
      let Z'_r := fun ω ↦ Z_prev ω / (n - k + r + 1)
      have hr1 : 1 ≤ r + 1 := Nat.le_add_left 1 r
      fun ω ↦
        (floydRoundSet (n - k + r) (r + 1) hr1 S_prev T_r ω,
          (r + 1) * Z'_r ω + floydRoundRank (n - k + r) (r + 1) hr1 S_prev T_r ω)

/-- The partial subset $S_r : \Omega \to \binom{[n - k + r]}{r}$ after $r$ exact-split rounds of
Algorithm 2 starting from initial state $Z_0$. -/
def floydExactSet {Ω : Type*} (n k : ℕ) (Z₀ : Ω → ℕ) (r : ℕ) (ω : Ω) :
    kSubsets (n - k + r) r :=
  (floydExactState n k Z₀ r ω).1

/-- Base case $r = 0$ of `floydExactSet`. -/
@[simp, grind =]
theorem floydExactSet_zero {Ω : Type*} (n k : ℕ) (Z₀ : Ω → ℕ) (ω : Ω) :
    floydExactSet n k Z₀ 0 ω = emptyKSubset (n - k) := by
  rfl

/-- The residual state value $Z_r : \Omega \to \mathbb{N}$ after $r$ exact-split rounds of
Algorithm 2 starting from initial state $Z_0$. -/
def floydExactZ {Ω : Type*} (n k : ℕ) (Z₀ : Ω → ℕ) (r : ℕ) (ω : Ω) : ℕ :=
  (floydExactState n k Z₀ r ω).2

/-- Base case $r = 0$ of `floydExactZ`. -/
@[simp, grind =]
theorem floydExactZ_zero {Ω : Type*} (n k : ℕ) (Z₀ : Ω → ℕ) (ω : Ω) :
    floydExactZ n k Z₀ 0 ω = Z₀ ω := by
  rfl

/-- Successor step of `floydExactSet`. -/
@[simp, grind =]
theorem floydExactSet_succ {Ω : Type*} (n k : ℕ) (Z₀ : Ω → ℕ) (r : ℕ) (ω : Ω) :
    floydExactSet n k Z₀ (r + 1) ω =
      floydRoundSet (n - k + r) (r + 1) (Nat.le_add_left 1 r)
        (floydExactSet n k Z₀ r)
        (fun ω' ↦ floydExactZ n k Z₀ r ω' % (n - k + r + 1)) ω := by
  rfl

/-- Successor step of `floydExactZ`. -/
@[simp, grind =]
theorem floydExactZ_succ {Ω : Type*} (n k : ℕ) (Z₀ : Ω → ℕ) (r : ℕ) (ω : Ω) :
    floydExactZ n k Z₀ (r + 1) ω =
      (r + 1) * (floydExactZ n k Z₀ r ω / (n - k + r + 1)) +
        floydRoundRank (n - k + r) (r + 1) (Nat.le_add_left 1 r)
          (floydExactSet n k Z₀ r)
          (fun ω' ↦ floydExactZ n k Z₀ r ω' % (n - k + r + 1)) ω := by
  rfl

/-- The residual modulus $M_r : \Omega \to \mathbb{N}$ after $r$ exact-split rounds of
Algorithm 2 starting from initial modulus $M_0$, satisfying
$M_{i+1} = (i + 1) \lfloor M_i / (n - k + i + 1) \rfloor$. -/
def floydExactM {Ω : Type*} (n k : ℕ) (M₀ : Ω → ℕ) : ℕ → Ω → ℕ
  | 0 => M₀
  | r + 1 => fun ω ↦ (r + 1) * (floydExactM n k M₀ r ω / (n - k + r + 1))

/-- Base case $r = 0$ of `floydExactM`. -/
@[simp, grind =]
theorem floydExactM_zero {Ω : Type*} (n k : ℕ) (M₀ : Ω → ℕ) :
    floydExactM n k M₀ 0 = M₀ := by
  rfl

/-- Successor step of `floydExactM`. -/
@[simp, grind =]
theorem floydExactM_succ {Ω : Type*} (n k : ℕ) (M₀ : Ω → ℕ) (r : ℕ) (ω : Ω) :
    floydExactM n k M₀ (r + 1) ω =
      (r + 1) * (floydExactM n k M₀ r ω / (n - k + r + 1)) := by
  rfl

/-- Measurability of `floydExactSet`, `floydExactZ`, and `floydExactM` at round $r$ when $Z_0$ and
$M_0$ are measurable. -/
theorem measurable_floydExact {Ω : Type*} [MeasurableSpace Ω] (n k : ℕ)
    {Z₀ M₀ : Ω → ℕ} (hZ₀ : Measurable Z₀) (hM₀ : Measurable M₀) (r : ℕ) :
    Measurable (floydExactSet n k Z₀ r) ∧
      Measurable (floydExactZ n k Z₀ r) ∧
      Measurable (floydExactM n k M₀ r) := by
  induction r with
  | zero =>
    exact ⟨measurable_const, hZ₀, hM₀⟩
  | succ r ih =>
    rcases ih with ⟨hS_meas, hZ_meas, hM_meas⟩
    have hT_meas : Measurable (fun ω ↦ floydExactZ n k Z₀ r ω % (n - k + r + 1)) :=
      (Measurable.of_discrete (f := fun z : ℕ ↦ z % (n - k + r + 1))).comp hZ_meas
    have hZ'_meas : Measurable (fun ω ↦ floydExactZ n k Z₀ r ω / (n - k + r + 1)) :=
      (Measurable.of_discrete (f := fun z : ℕ ↦ z / (n - k + r + 1))).comp hZ_meas
    have hM'_meas : Measurable (fun ω ↦ floydExactM n k M₀ r ω / (n - k + r + 1)) :=
      (Measurable.of_discrete (f := fun m : ℕ ↦ m / (n - k + r + 1))).comp hM_meas
    have hr1 : 1 ≤ r + 1 := Nat.le_add_left 1 r
    have hS_next : Measurable (floydExactSet n k Z₀ (r + 1)) :=
      measurable_floydRoundSet (n - k + r) (r + 1) hr1 hS_meas hT_meas
    have hD_next : Measurable (floydRoundRank (n - k + r) (r + 1) hr1
        (floydExactSet n k Z₀ r) (fun ω ↦ floydExactZ n k Z₀ r ω % (n - k + r + 1))) :=
      measurable_floydRoundRank (n - k + r) (r + 1) hr1 hS_meas hT_meas
    have hZ_next : Measurable (floydExactZ n k Z₀ (r + 1)) :=
      (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ (r + 1) * p.1 + p.2)).comp
        (hZ'_meas.prodMk hD_next)
    have hM_next : Measurable (floydExactM n k M₀ (r + 1)) :=
      (Measurable.of_discrete (f := fun m : ℕ ↦ (r + 1) * m)).comp hM'_meas
    exact ⟨hS_next, hZ_next, hM_next⟩

/-- Exact modulus accounting identity (Section 5, Equation 21, `\label{eq:exact-global-product}`):
whenever the falling factorial $P(n - k + r, r) = \prod_{i=0}^{r-1} (n - k + i + 1)$ divides
$M_0(\omega)$, the residual modulus after $r$ exact-split rounds with rank recycling is
$M_r(\omega) = r! \cdot \frac{M_0(\omega)}{P(n - k + r, r)}$. -/
theorem floydExactM_eq_factorial_mul_div {Ω : Type*} (n k : ℕ) (M₀ : Ω → ℕ) (r : ℕ) (ω : Ω)
    (hdvd : (n - k + r).descFactorial r ∣ M₀ ω) :
    floydExactM n k M₀ r ω = r.factorial * (M₀ ω / (n - k + r).descFactorial r) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have hdesc : (n - k + (r + 1)).descFactorial (r + 1) =
        (n - k + r + 1) * (n - k + r).descFactorial r :=
      Nat.succ_descFactorial_succ (n - k + r) r
    rw [hdesc] at hdvd
    have hdvd_prev : (n - k + r).descFactorial r ∣ M₀ ω := dvd_of_mul_left_dvd hdvd
    obtain ⟨q, hq⟩ := hdvd
    have hP_pos : 0 < (n - k + r).descFactorial r :=
      Nat.descFactorial_pos.mpr (Nat.le_add_left r (n - k))
    have hN_pos : 0 < n - k + r + 1 := Nat.succ_pos _
    have hdiv_prev : M₀ ω / (n - k + r).descFactorial r = (n - k + r + 1) * q := by
      have hq' : M₀ ω = ((n - k + r + 1) * q) * (n - k + r).descFactorial r := by
        rw [hq]
        ring
      rw [hq', Nat.mul_div_left _ hP_pos]
    have hdiv_succ : M₀ ω / ((n - k + r + 1) * (n - k + r).descFactorial r) = q := by
      rw [hq, Nat.mul_div_right q (Nat.mul_pos hN_pos hP_pos)]
    rw [floydExactM_succ, ih hdvd_prev, hdiv_prev, hdesc, hdiv_succ]
    have hmul : r.factorial * ((n - k + r + 1) * q) = (r.factorial * q) * (n - k + r + 1) := by
      ring
    rw [hmul, Nat.mul_div_left _ hN_pos, Nat.factorial_succ]
    ring

/-- Under the falling-factorial divisibility condition $P(n - k + r, r) \mid M_0(\omega)$, the
intermediate modulus $M_r(\omega)$ at the start of round $r + 1$ is divisible by the round range
$n - k + r + 1$. -/
theorem dvd_floydExactM_of_descFactorial_dvd {Ω : Type*} (n k : ℕ) (M₀ : Ω → ℕ) (r : ℕ) (ω : Ω)
    (hdvd : (n - k + (r + 1)).descFactorial (r + 1) ∣ M₀ ω) :
    (n - k + r + 1) ∣ floydExactM n k M₀ r ω := by
  have hdesc : (n - k + (r + 1)).descFactorial (r + 1) =
      (n - k + r + 1) * (n - k + r).descFactorial r :=
    Nat.succ_descFactorial_succ (n - k + r) r
  rw [hdesc] at hdvd
  have hdvd_prev : (n - k + r).descFactorial r ∣ M₀ ω := dvd_of_mul_left_dvd hdvd
  obtain ⟨q, hq⟩ := hdvd
  have hP_pos : 0 < (n - k + r).descFactorial r :=
    Nat.descFactorial_pos.mpr (Nat.le_add_left r (n - k))
  rw [floydExactM_eq_factorial_mul_div n k M₀ r ω hdvd_prev]
  have hq' : M₀ ω = ((n - k + r + 1) * q) * (n - k + r).descFactorial r := by
    rw [hq]
    ring
  rw [hq', Nat.mul_div_left _ hP_pos]
  exact ⟨r.factorial * q, by ring⟩

/-- Self-contained multi-round loop invariant under exact range divisibility:
If $(Z_0, M_0)$ is a uniform state and $P(n - k + r, r) \mid M_0(\omega)$ almost surely, then after
$r$ rounds of exact-split Floyd sampling with online rank recycling:
1. `floydExactSet n k Z₀ r` is uniformly distributed on $\binom{[n - k + r]}{r}$, and
2. `(floydExactZ n k Z₀ r, floydExactM n k M₀ r)` is a uniform state independent of
   `floydExactSet n k Z₀ r`. -/
theorem floydExact_loop_invariant {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (n k : ℕ)
    {Z₀ M₀ : Ω → ℕ} (hZM₀ : IsUniformState μ Z₀ M₀)
    (hZ₀_meas : Measurable Z₀) (hM₀_meas : Measurable M₀)
    (r : ℕ) (hdvd : ∀ᵐ ω ∂μ, (n - k + r).descFactorial r ∣ M₀ ω) :
    IsUniformKSubset μ (floydExactSet n k Z₀ r) ∧
      IsUniformStateIndep μ
        (floydExactZ n k Z₀ r)
        (floydExactM n k M₀ r)
        (floydExactSet n k Z₀ r) := by
  induction r with
  | zero =>
    exact ⟨isUniformKSubset_emptyKSubset μ (n - k), hZM₀.indep_emptyKSubset (n - k)⟩
  | succ r ih =>
    have hdvd_prev : ∀ᵐ ω ∂μ, (n - k + r).descFactorial r ∣ M₀ ω := by
      filter_upwards [hdvd] with ω hω
      have hdesc : (n - k + (r + 1)).descFactorial (r + 1) =
          (n - k + r + 1) * (n - k + r).descFactorial r :=
        Nat.succ_descFactorial_succ (n - k + r) r
      rw [hdesc] at hω
      exact dvd_of_mul_left_dvd hω
    obtain ⟨hS_prev, hZMS_prev⟩ := ih hdvd_prev
    have hdvd_round : ∀ᵐ ω ∂μ, (n - k + r + 1) ∣ floydExactM n k M₀ r ω :=
      hdvd.mono (fun ω hω ↦ dvd_floydExactM_of_descFactorial_dvd n k M₀ r ω hω)
    rcases measurable_floydExact n k hZ₀_meas hM₀_meas r with ⟨hSr_meas, hZr_meas, hMr_meas⟩
    exact floydRound_of_acceptedSplit (Nat.le_add_left 1 r) (Nat.le_add_left r (n - k))
      hS_prev hZMS_prev hdvd_round hSr_meas hZr_meas hMr_meas

/-- The final returned $m$-subset of $[n]$ from the self-contained $k$-round exact-split execution
of Algorithm 2 starting from initial state $Z_0$, for $m \le n$ and $k = \min(m, n - m)$. -/
def floydExactOutputSet {Ω : Type*} (n m : ℕ) (hm : m ≤ n) (Z₀ : Ω → ℕ) (ω : Ω) :
    kSubsets n m :=
  floydOutputEquiv n m hm
    (castKSubsetsEquiv
      (Nat.sub_add_cancel (Nat.le_trans (min_le_left m (n - m)) hm)) rfl
      (floydExactSet n (min m (n - m)) Z₀ (min m (n - m)) ω))

/-- Definitional equation for `floydExactOutputSet`. -/
theorem floydExactOutputSet_def {Ω : Type*} (n m : ℕ) (hm : m ≤ n) (Z₀ : Ω → ℕ) (ω : Ω) :
    floydExactOutputSet n m hm Z₀ ω =
      floydOutputEquiv n m hm
        (castKSubsetsEquiv
          (Nat.sub_add_cancel (Nat.le_trans (min_le_left m (n - m)) hm)) rfl
          (floydExactSet n (min m (n - m)) Z₀ (min m (n - m)) ω)) := by
  rfl

/-- Underlying `Finset ℕ` of `floydExactOutputSet n m hm Z₀ ω`. -/
@[simp, grind =]
theorem floydExactOutputSet_coe {Ω : Type*} (n m : ℕ) (hm : m ≤ n) (Z₀ : Ω → ℕ) (ω : Ω) :
    (floydExactOutputSet n m hm Z₀ ω : Finset ℕ) =
      if min m (n - m) = m then
        (floydExactSet n (min m (n - m)) Z₀ (min m (n - m)) ω : Finset ℕ)
      else
        Finset.range n \ (floydExactSet n (min m (n - m)) Z₀ (min m (n - m)) ω : Finset ℕ) := by
  rfl

/-- Self-contained divisible specialization of Corollary 4 (`\label{cor:uniformity}`) and
Section 5 Equation 21 (`\label{eq:exact-global-product}`):
For any $m \le n$, $k = \min(m, n - m)$, and initial uniform state $(Z_0, M_0)$ whose modulus is
almost surely divisible by $P(n, k) = \mathrm{descFactorial}(n, k)$, the $k$-round exact-split
execution of Algorithm 2 returns an $m$-subset `floydExactOutputSet n m hm Z₀` of $[n]$ that is
uniformly distributed on $\binom{[n]}{m}$ and independent of the final residual uniform state
`(floydExactZ n k Z₀ k, floydExactM n k M₀ k)`. -/
theorem floydExact_uniform_and_indep {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n m : ℕ} (hm : m ≤ n)
    {Z₀ M₀ : Ω → ℕ} (hZM₀ : IsUniformState μ Z₀ M₀)
    (hZ₀_meas : Measurable Z₀) (hM₀_meas : Measurable M₀)
    (hdvd : ∀ᵐ ω ∂μ, n.descFactorial (min m (n - m)) ∣ M₀ ω) :
    let k := min m (n - m)
    IsUniformKSubset μ (floydExactOutputSet n m hm Z₀) ∧
      IsUniformStateIndep μ
        (floydExactZ n k Z₀ k)
        (floydExactM n k M₀ k)
        (floydExactOutputSet n m hm Z₀) := by
  intro k
  have hnk : n - k + k = n := Nat.sub_add_cancel (Nat.le_trans (min_le_left m (n - m)) hm)
  have hdvd' : ∀ᵐ ω ∂μ, (n - k + k).descFactorial k ∣ M₀ ω := by
    simpa only [hnk] using hdvd
  obtain ⟨hunif_k, hindep_k⟩ :=
    floydExact_loop_invariant n k hZM₀ hZ₀_meas hM₀_meas k hdvd'
  have hunif_cast :
      IsUniformKSubset μ
        (fun ω ↦ castKSubsetsEquiv hnk rfl (floydExactSet n k Z₀ k ω)) :=
    hunif_k.map_equiv (castKSubsetsEquiv hnk rfl) (by rw [hnk])
  have hindep_cast :
      IsUniformStateIndep μ
        (floydExactZ n k Z₀ k)
        (floydExactM n k M₀ k)
        (fun ω ↦ castKSubsetsEquiv hnk rfl (floydExactSet n k Z₀ k ω)) :=
    hindep_k.map_right Measurable.of_discrete
  exact ⟨hunif_cast.floydOutput hm, hindep_cast.floydOutput hm⟩

/-! ### 7. Intended-domain non-vacuity witnesses -/

/-- Full intended-domain non-vacuity witness for Algorithm 2 and Corollary 4
(`floydOnlineSampler_uniform_and_indep`): for arbitrary $M_0 \ge 1$ (including $M_0 = 1$, starting
from an empty pool), $A \ge 2$, $R \ge 2$, and $m \le n$, all hypotheses hold jointly on the
canonical product probability space `canonSamplerMeasure M₀ A`, so Algorithm 2 terminates almost
surely and returns a uniform $m$-subset of $[n]$ independent of the final residual uniform state
and remaining i.i.d. digit stream. -/
theorem nonvacuity_floydOnlineSampler {M₀ A R n m : ℕ}
    (hM₀ : 0 < M₀) (hA : 2 ≤ A) (hR : 2 ≤ R) (hm : m ≤ n) :
    let μ := canonSamplerMeasure M₀ A
    let Z₀ : Fin M₀ × (ℕ → ℕ) → ℕ := fun ω ↦ ω.1.val
    let M₀f : Fin M₀ × (ℕ → ℕ) → ℕ := fun _ ↦ M₀
    let U₀ : Fin M₀ × (ℕ → ℕ) → ℕ → ℕ := Prod.snd
    let k := min m (n - m)
    IsProbabilityMeasure μ ∧ IsUniformState μ Z₀ M₀f ∧ IsUniformDigitStream μ A U₀ ∧
    IndepFun (fun ω ↦ (Z₀ ω, M₀f ω)) U₀ μ ∧
    (∀ᵐ ω ∂μ, ∀ i < k, drawTerminates A (n - k + i + 1) R
      (floydOnlineZ A R n k Z₀ M₀f U₀ i ω)
      (floydOnlineM A R n k Z₀ M₀f U₀ i ω)
      (floydOnlineStream A R n k Z₀ M₀f U₀ i ω)) ∧
    IsUniformKSubset μ (floydOnlineOutputSet A R n m hm Z₀ M₀f U₀) ∧
    IsUniformStateIndep μ
      (floydOnlineZ A R n k Z₀ M₀f U₀ k)
      (floydOnlineM A R n k Z₀ M₀f U₀ k)
      (floydOnlineOutputSet A R n m hm Z₀ M₀f U₀) := by
  have hApos : 0 < A := lt_of_lt_of_le Nat.zero_lt_two hA; have : Nonempty (Fin M₀) := ⟨⟨0, hM₀⟩⟩
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin M₀))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure (streamMeasure A) := isProbabilityMeasure_streamMeasure hApos
  have hprob := isProbabilityMeasure_canonSamplerMeasure hM₀ hApos
  let μ := canonSamplerMeasure M₀ A; let Z₀ : Fin M₀ × (ℕ → ℕ) → ℕ := fun ω ↦ ω.1.val
  let M₀f : Fin M₀ × (ℕ → ℕ) → ℕ := fun _ ↦ M₀; let U₀ : Fin M₀ × (ℕ → ℕ) → ℕ → ℕ := Prod.snd
  have hZ₀_meas : Measurable Z₀ := (Measurable.of_discrete (f := Fin.val)).comp measurable_fst
  have hZM₀ : IsUniformState μ Z₀ M₀f := (isUniformState_const_iff μ Z₀ hM₀).mpr
    ⟨Filter.Eventually.of_forall fun ω ↦ ω.1.isLt, fun z hz ↦ by
      rw [show {ω : Fin M₀ × (ℕ → ℕ) | Z₀ ω = z} = ({⟨z, hz⟩} : Set (Fin M₀)) ×ˢ univ by
          ext ⟨a, u⟩; simp [Z₀, Fin.ext_iff]]
      rw [show μ = canonSamplerMeasure M₀ A from rfl, canonSamplerMeasure_def, Measure.prod_prod,
        measure_univ, mul_one,
        show ({⟨z, hz⟩} : Set (Fin M₀)) = (↑({⟨z, hz⟩} : Finset (Fin M₀)) : Set (Fin M₀)) by simp,
        show (univ : Set (Fin M₀)) = (↑(Finset.univ : Finset (Fin M₀)) : Set (Fin M₀)) by simp,
        ProbabilityTheory.uniformOn_apply_finset]; simp [Fintype.card_fin]⟩
  have hU₀ : IsUniformDigitStream μ A U₀ := isUniformDigitStream_of_map_eq_streamMeasure hApos
    measurable_snd (by simp [μ, U₀, canonSamplerMeasure_def, Measure.map_snd_prod])
  have hfst_snd : IndepFun (Prod.fst : Fin M₀ × (ℕ → ℕ) → Fin M₀) Prod.snd μ := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
    rw [show (Prod.fst ⁻¹' s : Set (Fin M₀ × (ℕ → ℕ))) ∩ Prod.snd ⁻¹' t = s ×ˢ t by
        ext ⟨a, b⟩; simp,
      show (Prod.fst ⁻¹' s : Set (Fin M₀ × (ℕ → ℕ))) = s ×ˢ univ by ext ⟨a, b⟩; simp,
      show (Prod.snd ⁻¹' t : Set (Fin M₀ × (ℕ → ℕ))) = univ ×ˢ t by ext ⟨a, b⟩; simp]
    simp [μ, canonSamplerMeasure_def, Measure.prod_prod]
  have hIndep₀ : IndepFun (fun ω ↦ (Z₀ ω, M₀f ω)) U₀ μ :=
    hfst_snd.comp (Measurable.of_discrete (f := fun a : Fin M₀ ↦ (a.val, M₀))) measurable_id
  obtain ⟨hTerm, hUnif, hIndepOut, _, _⟩ := floydOnlineSampler_uniform_and_indep hA hR hm hZM₀ hU₀
    hIndep₀ hZ₀_meas measurable_const measurable_snd
  exact ⟨hprob, hZM₀, hU₀, hIndep₀, hTerm, hUnif, hIndepOut⟩

private lemma finUniform_witness {N : ℕ} (hN : 0 < N) :
    let μ : Measure (Fin N) := (N : ENNReal)⁻¹ • Measure.count
    IsProbabilityMeasure μ ∧ IsUniformState μ (fun ω : Fin N ↦ ω.val) (fun _ ↦ N) := by
  let μ : Measure (Fin N) := (N : ENNReal)⁻¹ • Measure.count
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp [μ, Measure.count_univ, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne')
      (ENNReal.natCast_ne_top N)]⟩
  refine ⟨hprob, (isUniformState_const_iff μ _ hN).mpr
    ⟨Filter.Eventually.of_forall (fun ω ↦ ω.isLt), fun z hz ↦ ?_⟩⟩
  rw [show {ω : Fin N | ω.val = z} = {⟨z, hz⟩} by
    ext ω; exact ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩]
  simp [μ, one_div]

/-- Single-round non-vacuity witness for `floydRound_of_acceptedSplit` for arbitrary $1 \le r$,
$r - 1 \le j$, and $1 \le q$ on the uniform product space
$\binom{[j]}{r - 1} \times \mathrm{Fin}(q(j + 1))$. -/
theorem nonvacuity_floydRound_of_acceptedSplit {j r q : ℕ}
    (hr : 1 ≤ r) (hrj : r - 1 ≤ j) (hq : 1 ≤ q) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (S : Ω → kSubsets j (r - 1)) (Z M : Ω → ℕ),
      IsUniformKSubset μ S ∧ IsUniformStateIndep μ Z M S ∧ (∀ᵐ ω ∂μ, (j + 1) ∣ M ω) ∧
      IsUniformKSubset μ (floydRoundSet j r hr S (fun ω ↦ Z ω % (j + 1))) ∧
      IsUniformStateIndep μ
        (fun ω ↦ r * (Z ω / (j + 1)) + floydRoundRank j r hr S (fun ω ↦ Z ω % (j + 1)) ω)
        (fun ω ↦ r * (M ω / (j + 1)))
        (floydRoundSet j r hr S (fun ω ↦ Z ω % (j + 1))) := by
  let α := kSubsets j (r - 1); let N := q * (j + 1)
  have hN_pos : 0 < N := Nat.mul_pos hq (Nat.succ_pos j)
  have hc_pos : 0 < j.choose (r - 1) := Nat.choose_pos hrj
  let μ₁ : Measure α := (j.choose (r - 1) : ENNReal)⁻¹ • Measure.count
  have hprob₁ : IsProbabilityMeasure μ₁ := ⟨by
    simp only [μ₁, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      ENat.toENNReal_coe, α, fintype_card_kSubsets]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hc_pos.ne') (ENNReal.natCast_ne_top _)⟩
  obtain ⟨hprob₂, _⟩ := finUniform_witness hN_pos
  let μ₂ : Measure (Fin N) := (N : ENNReal)⁻¹ • Measure.count
  let μ : Measure (α × Fin N) := μ₁.prod μ₂; have hprob : IsProbabilityMeasure μ := inferInstance
  have hS : IsUniformKSubset μ (Prod.fst : α × Fin N → α) := fun s ↦ by
    rw [show {ω : α × Fin N | ω.1 = s} = {s} ×ˢ univ by ext ⟨a, b⟩; simp]
    simp [μ, μ₁, Measure.prod_prod, one_div]
  have hZM : IsUniformState μ (fun ω : α × Fin N ↦ ω.2.val) (fun _ ↦ N) :=
    (isUniformState_const_iff μ _ hN_pos).mpr ⟨Filter.Eventually.of_forall fun ω ↦ ω.2.isLt,
      fun z hz ↦ by
        rw [show {ω : α × Fin N | ω.2.val = z} = univ ×ˢ {⟨z, hz⟩} by ext p; simp [Fin.ext_iff]]
        simp [μ, μ₂, Measure.prod_prod, one_div]⟩
  have hprod : IndepFun (Prod.snd : α × Fin N → Fin N) Prod.fst μ := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
    rw [show (Prod.snd ⁻¹' s : Set (α × Fin N)) ∩ Prod.fst ⁻¹' t = t ×ˢ s by
        ext ⟨a, b⟩; simp [and_comm],
      show (Prod.snd ⁻¹' s : Set (α × Fin N)) = univ ×ˢ s by ext ⟨a, b⟩; simp,
      show (Prod.fst ⁻¹' t : Set (α × Fin N)) = t ×ˢ univ by ext ⟨a, b⟩; simp]
    simp [μ, Measure.prod_prod, mul_comm]
  have hZMS : IsUniformStateIndep μ (fun ω : α × Fin N ↦ ω.2.val) (fun _ ↦ N) Prod.fst :=
    (isUniformStateIndep_iff _ _ _ _).mpr
      ⟨hZM, hprod.comp (Measurable.of_discrete (f := fun a : Fin N ↦ (a.val, N))) measurable_id⟩
  have hdvd : ∀ᵐ ω ∂μ, (j + 1) ∣ (fun _ : α × Fin N ↦ N) ω :=
    Filter.Eventually.of_forall fun _ ↦ dvd_mul_left (j + 1) q
  have hres := floydRound_of_acceptedSplit hr hrj hS hZMS hdvd
    Measurable.of_discrete Measurable.of_discrete measurable_const
  exact ⟨α × Fin N, inferInstance, μ, hprob, Prod.fst, fun ω ↦ ω.2.val,
    fun _ ↦ N, hS, hZMS, hdvd, hres.1, hres.2⟩

/-- Full multi-round non-vacuity witness for the exact-split specialization
(`floydExact_uniform_and_indep`) on $\mathrm{Fin}(P(n, \min(m, n - m)))$. -/
theorem nonvacuity_floydExact_uniform_and_indep {n m : ℕ} (hm : m ≤ n) :
    let k := min m (n - m)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Z₀ M₀ : Ω → ℕ),
      IsUniformState μ Z₀ M₀ ∧ (∀ᵐ ω ∂μ, n.descFactorial k ∣ M₀ ω) ∧
      IsUniformKSubset μ (floydExactOutputSet n m hm Z₀) ∧
      IsUniformStateIndep μ
        (floydExactZ n k Z₀ k) (floydExactM n k M₀ k) (floydExactOutputSet n m hm Z₀) := by
  intro k; let N := n.descFactorial k
  have hN_pos : 0 < N := Nat.descFactorial_pos.mpr (Nat.le_trans (min_le_left m (n - m)) hm)
  obtain ⟨hprob, hZM₀⟩ := finUniform_witness hN_pos
  let μ : Measure (Fin N) := (N : ENNReal)⁻¹ • Measure.count
  have hdvd : ∀ᵐ ω ∂μ, n.descFactorial k ∣ (fun _ : Fin N ↦ N) ω :=
    Filter.Eventually.of_forall fun _ ↦ dvd_rfl
  have hc := floydExact_uniform_and_indep hm hZM₀ Measurable.of_discrete measurable_const hdvd
  exact ⟨Fin N, inferInstance, μ, hprob, Fin.val, fun _ ↦ N, hZM₀, hdvd, hc.1, hc.2⟩

end Papers.arxiv_2607_14302
end
