module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ol'ga Sipacheva,
"Closed discrete bases in countable-dimensional topological vector spaces",
arXiv:2604.07948v3, https://arxiv.org/abs/2604.07948.
Original paper copyright (c) 2026 Ol'ga Sipacheva, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2604.07948/README.md.
-/

public import Mathlib.Analysis.Normed.Group.Completion
public import Papers.arxiv_2604_07948.MinNormBasis

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Maximum-Index Map and Completion Lemmas for Minimum-Norm Bases

This module formalizes the $1$-based maximum basis index map $\max : G \to \mathbb{N}$ and the
metric-completion properties of the minimum-norm basis $\mathscr{E}'$ in Ol'ga Sipacheva,
*Closed discrete bases in countable-dimensional topological vector spaces* (`arXiv:2604.07948v3`,
https://arxiv.org/abs/2604.07948, `base.tex` lines 91--97 and 234--266), under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2604.07948».maxBasisIndex`,
  `Papers.«arxiv-2604.07948».maxBasisIndex_add_le`,
  `Papers.«arxiv-2604.07948».maxBasisIndex_add_eq_right_of_lt`,
  `Papers.«arxiv-2604.07948».maxBasisIndex_sum_strictMono`,
  `Papers.«arxiv-2604.07948».finite_setOf_maxBasisIndex_le`,
  `Papers.«arxiv-2604.07948».maxBasisIndex_le_iff_mem_span_lt`: the $1$-based maximum basis index
  $\max : G \to \mathbb{N}$ and its ultrametric and finiteness properties.
- `Papers.«arxiv-2604.07948».isBooleanAddGroup_completion`,
  `Papers.«arxiv-2604.07948».isClosed_image_range_minNormBasis_union_zero`,
  `Papers.«arxiv-2604.07948».zero_mem_closure_range_minNormBasis_of_not_isClosed`,
  `Papers.«arxiv-2604.07948».exists_mem_completion_notMem_range_coe`: closure of
  $\mathscr{E}' \cup \{\mathbf{0}\}$ in the norm completion $\widehat{G}$ and existence of a
  limit point $a \in \widehat{G} \setminus G$ when $\mathscr{E}'$ is non-closed.

## Source correspondence

- Maximum-index map (`base.tex` lines 234--242):
  `Papers.«arxiv-2604.07948».maxBasisIndex`,
  `Papers.«arxiv-2604.07948».maxBasisIndex_add_le`,
  `Papers.«arxiv-2604.07948».maxBasisIndex_finset_sum_le`,
  `Papers.«arxiv-2604.07948».maxBasisIndex_add_eq_right_of_lt`,
  `Papers.«arxiv-2604.07948».maxBasisIndex_add_eq_left_of_lt`,
  `Papers.«arxiv-2604.07948».maxBasisIndex_sum_strictMono`,
  `Papers.«arxiv-2604.07948».finite_setOf_maxBasisIndex_le`,
  `Papers.«arxiv-2604.07948».maxBasisIndex_le_iff_mem_span_lt`.
- Completion properties (`base.tex` lines 91--97 and 248--266):
  `Papers.«arxiv-2604.07948».isBooleanAddGroup_completion`,
  `Papers.«arxiv-2604.07948».isClosed_image_range_minNormBasis_union_zero`,
  `Papers.«arxiv-2604.07948».zero_mem_closure_range_minNormBasis_of_not_isClosed`,
  `Papers.«arxiv-2604.07948».exists_mem_completion_notMem_range_coe`.
-/

@[expose] public section

namespace Papers.arxiv_2604_07948

open AddGroup Filter Function Metric Set Topology

/-! ### 1. Maximum-Index Map $\max : G \to \mathbb{N}$ -/

section MaxBasisIndex

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]

/-- The $1$-based maximum basis index $\max(g) \in \mathbb{N}$ of $g \in G$ with respect to an
$\mathbb{N}$-indexed `ZMod 2`-basis $b'$, equal to $0$ at $g = 0$ and $n + 1$ at $b'(n)$. -/
def maxBasisIndex (b' : Module.Basis ℕ (ZMod 2) G) (g : G) : ℕ :=
  ((b'.repr g).support).sup (· + 1)

/-- Definitional expansion of `maxBasisIndex`. -/
lemma maxBasisIndex_def (b' : Module.Basis ℕ (ZMod 2) G) (g : G) :
    maxBasisIndex b' g = ((b'.repr g).support).sup (· + 1) := rfl

@[simp]
theorem maxBasisIndex_zero (b' : Module.Basis ℕ (ZMod 2) G) : maxBasisIndex b' 0 = 0 := by
  simp [maxBasisIndex]

@[simp]
theorem maxBasisIndex_eq_zero_iff (b' : Module.Basis ℕ (ZMod 2) G) {g : G} :
    maxBasisIndex b' g = 0 ↔ g = 0 := by
  rw [maxBasisIndex, ← Nat.bot_eq_zero, Finset.sup_eq_bot_iff]
  simp only [Nat.bot_eq_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, Finsupp.mem_support_iff,
    imp_false, not_not]
  exact ⟨fun h ↦ EmbeddingLike.map_eq_zero_iff.mp (Finsupp.ext h), fun h ↦ by subst h; simp⟩

@[simp]
theorem maxBasisIndex_basis_apply (b' : Module.Basis ℕ (ZMod 2) G) (n : ℕ) :
    maxBasisIndex b' (b' n) = n + 1 := by simp [maxBasisIndex]

/-- Ultrametric inequality for `maxBasisIndex`: $\max(g + h) \le \max(\max(g), \max(h))$. -/
theorem maxBasisIndex_add_le (b' : Module.Basis ℕ (ZMod 2) G) (g h : G) :
    maxBasisIndex b' (g + h) ≤ max (maxBasisIndex b' g) (maxBasisIndex b' h) := by
  simp only [maxBasisIndex, map_add]
  exact (Finset.sup_mono Finsupp.support_add).trans Finset.sup_union.le

/-- Finite-sum ultrametric bound for `maxBasisIndex`. -/
theorem maxBasisIndex_finset_sum_le {α : Type*} (b' : Module.Basis ℕ (ZMod 2) G)
    (s : Finset α) (f : α → G) :
    maxBasisIndex b' (∑ a ∈ s, f a) ≤ s.sup (fun a ↦ maxBasisIndex b' (f a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (maxBasisIndex_add_le b' _ _).trans (sup_le_sup_left ih _)

/-- Strict ultrametric equality: if $\max(g) < \max(h)$, then $\max(g + h) = \max(h)$. -/
theorem maxBasisIndex_add_eq_right_of_lt (b' : Module.Basis ℕ (ZMod 2) G) {g h : G}
    (hlt : maxBasisIndex b' g < maxBasisIndex b' h) :
    maxBasisIndex b' (g + h) = maxBasisIndex b' h := by
  refine le_antisymm ((maxBasisIndex_add_le b' g h).trans (max_eq_right hlt.le).le) ?_
  have hle : maxBasisIndex b' h ≤ max (maxBasisIndex b' g) (maxBasisIndex b' (g + h)) :=
    calc maxBasisIndex b' h
        = maxBasisIndex b' (g + (g + h)) := by rw [← add_assoc, ZModModule.add_self, zero_add]
      _ ≤ max (maxBasisIndex b' g) (maxBasisIndex b' (g + h)) := maxBasisIndex_add_le b' g (g + h)
  exact (le_max_iff.mp hle).resolve_left hlt.not_ge

/-- Strict ultrametric equality on the left: if $\max(h) < \max(g)$, then
$\max(g + h) = \max(g)$. -/
theorem maxBasisIndex_add_eq_left_of_lt (b' : Module.Basis ℕ (ZMod 2) G) {g h : G}
    (hlt : maxBasisIndex b' h < maxBasisIndex b' g) :
    maxBasisIndex b' (g + h) = maxBasisIndex b' g := by
  rw [add_comm, maxBasisIndex_add_eq_right_of_lt b' hlt]

/-- For a strictly increasing map $\mathrm{idx} : \mathrm{Fin}\,(k + 1) \to \mathbb{N}$, the
$1$-based maximum index of $\sum_{j : \mathrm{Fin}\,(k + 1)} b'(\mathrm{idx}(j))$ is
$\mathrm{idx}(k) + 1$. -/
theorem maxBasisIndex_sum_strictMono (b' : Module.Basis ℕ (ZMod 2) G) {k : ℕ}
    {idx : Fin (k + 1) → ℕ} (hidx : StrictMono idx) :
    maxBasisIndex b' (∑ j : Fin (k + 1), b' (idx j)) = idx (Fin.last k) + 1 := by
  have hsupp : (b'.repr (∑ j : Fin (k + 1), b' (idx j))).support = Finset.univ.image idx := by
    rw [← Finset.sum_image (f := b') (fun _ _ _ _ h ↦ hidx.injective h), support_repr_sum_finset]
  rw [maxBasisIndex, hsupp, Finset.sup_image]
  refine le_antisymm
    (Finset.sup_le fun j _ ↦ Nat.add_le_add_right (hidx.monotone (Fin.le_last j)) 1)
    (Finset.le_sup (f := fun j ↦ idx j + 1) (Finset.mem_univ (Fin.last k)))

/-- For every bound $M \in \mathbb{N}$, only finitely many elements $g \in G$ satisfy
`maxBasisIndex b' g ≤ M`. -/
theorem finite_setOf_maxBasisIndex_le (b' : Module.Basis ℕ (ZMod 2) G) (M : ℕ) :
    {g : G | maxBasisIndex b' g ≤ M}.Finite := by
  let S : Finset G := by
    classical exact (Finset.range M).powerset.image (fun s ↦ ∑ i ∈ s, b' i)
  refine S.finite_toSet.subset fun g hg ↦ ?_
  classical
  simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_powerset]
  refine ⟨(b'.repr g).support, fun i hi ↦ ?_, sum_support_repr_zmod_two b' g⟩
  exact Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self i)
    ((Finset.le_sup (f := (· + 1)) hi).trans hg))

/-- An element $g \in G$ satisfies `maxBasisIndex b' g ≤ M` if and only if $g$ belongs to the
`ZMod 2`-span of $\{b'(m) \mid m < M\}$. -/
theorem maxBasisIndex_le_iff_mem_span_lt (b' : Module.Basis ℕ (ZMod 2) G) (g : G) (M : ℕ) :
    maxBasisIndex b' g ≤ M ↔ g ∈ Submodule.span (ZMod 2) (b' '' {m | m < M}) := by
  refine ⟨fun hle ↦ ?_, fun hmem ↦ ?_⟩
  · rw [← sum_support_repr_zmod_two b' g]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.subset_span ⟨i, ?_, rfl⟩
    have hi_le : i + 1 ≤ M := (Finset.le_sup (f := (· + 1)) hi).trans hle
    exact Nat.lt_of_succ_le hi_le
  · induction hmem using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨m, hm, rfl⟩
      rw [maxBasisIndex_basis_apply]
      exact Nat.succ_le_of_lt hm
    | zero => simp
    | add x y _ _ ihx ihy => exact (maxBasisIndex_add_le b' x y).trans (max_le ihx ihy)
    | smul c x _ ihx =>
      by_cases hc : c = 0
      · subst hc; simp
      · have hc1 : c = 1 := by revert c hc; decide
        subst hc1; simpa using ihx

end MaxBasisIndex

/-! ### 2. Norm Completion $\widehat{G}$ and Closure Properties of $\mathscr{E}'$ -/

section CompletionProperties

variable {G : Type*} [NormedAddCommGroup G] [Module (ZMod 2) G]

/-- The metric completion $\widehat{G}$ of a normed Boolean group $G$ is again a Boolean additive
group. -/
theorem isBooleanAddGroup_completion : IsBooleanAddGroup (UniformSpace.Completion G) := by
  have hG : IsBooleanAddGroup G := isBooleanAddGroup_of_module_zmod_two G
  refine isBooleanAddGroup_iff.mpr fun z ↦ ?_
  have heq : (fun w : UniformSpace.Completion G ↦ 2 • w) =
      fun _ ↦ (0 : UniformSpace.Completion G) :=
    (UniformSpace.Completion.denseRange_coe).equalizer
      (continuous_id.nsmul 2) continuous_const (funext fun x ↦ by
        simp [two_nsmul, ← UniformSpace.Completion.coe_add, hG.add_self])
  exact congrFun heq z

/-- The image of $\mathscr{E}' \cup \{0\}$ inside the norm completion $\widehat{G}$ is closed
in $\widehat{G}$ (`base.tex` lines 249--250). -/
theorem isClosed_image_range_minNormBasis_union_zero (b : Module.Basis ℕ (ZMod 2) G) :
    IsClosed (((↑) : G → UniformSpace.Completion G) '' Set.range (minNormBasis b) ∪ {0}) := by
  let ι : G → UniformSpace.Completion G := (↑)
  refine isSeqClosed_iff_isClosed.mp fun y l hy_mem hy_lim ↦ ?_
  by_cases hfreq0 : ∃ᶠ k in atTop, y k = 0
  · right; rw [mem_singleton_iff]
    exact tendsto_nhds_unique_of_frequently_eq hy_lim tendsto_const_nhds hfreq0
  · rw [Filter.not_frequently] at hfreq0
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hfreq0
    have htail_mem : ∀ k : ℕ, y (k + N) ∈ ι '' Set.range (minNormBasis b) := fun k ↦
      (hy_mem (k + N)).resolve_right fun h0 ↦ hN (k + N) (Nat.le_add_left N k) h0
    choose u hu_range hu_eq using htail_mem
    have hu_lim : Tendsto (fun k ↦ ι (u k)) atTop (𝓝 l) := by
      simp_rw [hu_eq]
      exact hy_lim.comp (tendsto_add_atTop_nat N)
    have hu_cauchy : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hu_lim.cauchySeq ε hε
      exact ⟨M, fun m hm n hn ↦ by
        simpa [ι, UniformSpace.Completion.dist_eq] using hM m hm n hn⟩
    have hu_len : ∀ k, u k ∈ reducedLengthEqSet (minNormBasis b) 1 := fun k ↦ by
      rw [reducedLengthEqSet_one]; exact hu_range k
    rcases eventually_const_or_tendsto_zero_of_cauchySeq_minNormBasis b hu_len hu_cauchy with
      ⟨x, hx_range, hev⟩ | hzero
    · left
      have hev_ι : ∀ᶠ k in atTop, ι (u k) = ι x := hev.mono fun k hk ↦ congrArg ι hk
      have hlx : l = ι x := tendsto_nhds_unique_of_frequently_eq hu_lim tendsto_const_nhds
        hev_ι.frequently
      exact ⟨x, hx_range, hlx.symm⟩
    · right
      have hzero_ι : Tendsto (fun k ↦ ι (u k)) atTop (𝓝 0) :=
        ((UniformSpace.Completion.continuous_coe G).continuousAt.tendsto.comp hzero : _)
      rw [mem_singleton_iff]
      exact tendsto_nhds_unique hu_lim hzero_ι

/-- If $\mathscr{E}' = \mathrm{range}(\mathrm{minNormBasis}\,b)$ is not closed in $G$, then $0$
is a limit point of $\mathscr{E}'$ in $G$ (`base.tex` lines 251--253). -/
theorem zero_mem_closure_range_minNormBasis_of_not_isClosed
    (b : Module.Basis ℕ (ZMod 2) G) (hnc : ¬ IsClosed (Set.range (minNormBasis b))) :
    (0 : G) ∈ closure (Set.range (minNormBasis b)) := by
  have hsub_ne : (closure (Set.range (minNormBasis b)) \ Set.range (minNormBasis b)).Nonempty := by
    rw [Set.sdiff_nonempty]; exact fun hsub ↦ hnc (isClosed_of_closure_subset hsub)
  obtain ⟨g, hg_cl, hg_not⟩ := hsub_ne
  obtain ⟨u, hu_range, hu_lim⟩ := mem_closure_iff_seq_limit.mp hg_cl
  have hnot_const : ¬ ∃ x, ∀ᶠ k in atTop, u k = x := fun ⟨x, hx⟩ ↦ by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hx
    have hgx : g = x :=
      tendsto_nhds_unique hu_lim (tendsto_const_nhds.congr' (hx.mono fun _ hk ↦ hk.symm))
    exact hg_not (hgx ▸ hN N le_rfl ▸ hu_range N)
  have hu_len : ∀ k, u k ∈ reducedLengthEqSet (minNormBasis b) 1 := fun k ↦ by
    rw [reducedLengthEqSet_one]; exact hu_range k
  have hzero : Tendsto u atTop (𝓝 0) :=
    tendsto_zero_of_cauchySeq_minNormBasis_of_not_eventually_const b hu_len hu_lim.cauchySeq
      hnot_const
  have hg0 : g = 0 := tendsto_nhds_unique hu_lim hzero
  rwa [← hg0]

/-- If $G$ is countable and $\mathscr{E}'$ is not closed in $G$, then $G$ is incomplete: there
exists $a \in \widehat{G} \setminus G$ (`base.tex` lines 253--254). -/
theorem exists_mem_completion_notMem_range_coe [Countable G]
    (b : Module.Basis ℕ (ZMod 2) G) (hnc : ¬ IsClosed (Set.range (minNormBasis b))) :
    ∃ a : UniformSpace.Completion G, a ∉ Set.range ((↑) : G → UniformSpace.Completion G) := by
  by_contra hall
  push Not at hall
  let ι : G → UniformSpace.Completion G := (↑)
  have hsurj : Surjective ι := hall
  have _ : Countable (UniformSpace.Completion G) := hsurj.countable
  have h0_cl : (0 : G) ∈ closure (Set.range (minNormBasis b)) :=
    zero_mem_closure_range_minNormBasis_of_not_isClosed b hnc
  have hdense_compl : ∀ z : UniformSpace.Completion G,
      Dense ({z}ᶜ : Set (UniformSpace.Completion G)) := fun z ↦ by
    rw [← interior_eq_empty_iff_dense_compl, eq_empty_iff_forall_notMem]
    intro w hw
    have hwz : w = z := mem_singleton_iff.mp (interior_subset hw)
    subst hwz
    obtain ⟨g, rfl⟩ := hall w
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (ι g) hw
    obtain ⟨y, hy_range, hy_dist⟩ := Metric.mem_closure_iff.mp h0_cl ε hε
    have hy_ne : y ≠ 0 := fun h0 ↦ (isBooleanBasis_range_minNormBasis b).zero_notMem (h0 ▸ hy_range)
    have hgy_mem : ι (g + y) ∈ Metric.ball (ι g) ε := by
      rw [Metric.mem_ball, UniformSpace.Completion.dist_eq, dist_eq_norm, add_sub_cancel_left]
      simpa [dist_zero_left] using hy_dist
    have hgy_eq : ι (g + y) = ι g := mem_singleton_iff.mp (interior_subset (hball hgy_mem))
    have hgy_g : g + y = g := UniformSpace.Completion.coe_injective (α := G) hgy_eq
    exact hy_ne (add_eq_left.mp hgy_g)
  have hdense_iInter :
      Dense (⋂ z : UniformSpace.Completion G, ({z}ᶜ : Set (UniformSpace.Completion G))) :=
    dense_iInter_of_isOpen (fun _ ↦ isClosed_singleton.isOpen_compl) hdense_compl
  have hempty :
      (⋂ z : UniformSpace.Completion G, ({z}ᶜ : Set (UniformSpace.Completion G))) = ∅ := by
    ext z; simp
  rw [hempty] at hdense_iInter
  exact not_nonempty_iff_eq_empty.mpr rfl hdense_iInter.nonempty

end CompletionProperties

end Papers.arxiv_2604_07948
