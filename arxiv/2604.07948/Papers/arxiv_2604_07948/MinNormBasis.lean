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

public import Papers.arxiv_2604_07948.BooleanBasis

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Minimum-Norm Bases and Word-Length Strata

This module formalizes the five preparatory lemmas of Ol'ga Sipacheva,
*Closed discrete bases in countable-dimensional topological vector spaces* (`arXiv:2604.07948v3`,
https://arxiv.org/abs/2604.07948, `base.tex` lines 111--232), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2604.07948».minNormBasisVec`,
  `Papers.«arxiv-2604.07948».minNormBasis`,
  `Papers.«arxiv-2604.07948».span_minNormBasisVec_le`,
  `Papers.«arxiv-2604.07948».norm_minNormBasis_max'_le_sum`,
  `Papers.«arxiv-2604.07948».norm_minNormBasis_last_le_sum`: inductive minimum-norm basis
  $\mathscr{E}'$ and leading-index norm minimality.
- `Papers.«arxiv-2604.07948».norm_minNormBasis_mem_le_two_pow_filter`,
  `Papers.«arxiv-2604.07948».norm_minNormBasis_mem_le_two_pow_pred_card`,
  `Papers.«arxiv-2604.07948».norm_minNormBasis_le_two_pow_mul`: exponential letter-norm bounds.
- `Papers.«arxiv-2604.07948».reducedLength`,
  `Papers.«arxiv-2604.07948».reducedLengthEqSet`,
  `Papers.«arxiv-2604.07948».reducedLengthLESet`,
  `Papers.«arxiv-2604.07948».odd_reducedLength_add_basis_iff`,
  `Papers.«arxiv-2604.07948».isDiscrete_reducedLengthEqSet_minNormBasis`,
  `Papers.«arxiv-2604.07948».isClosed_reducedLengthLESet_minNormBasis`: strata $G_{=n}$ and
  $G_{\le k}$.
- `Papers.«arxiv-2604.07948».eventually_const_or_tendsto_zero_of_cauchySeq_minNormBasis`,
  `Papers.«arxiv-2604.07948».tendsto_zero_of_cauchySeq_minNormBasis_of_not_eventually_const`,
  `Papers.«arxiv-2604.07948».DyadicBooleanGroup`,
  `Papers.«arxiv-2604.07948».dyadicStdBasis`,
  `Papers.«arxiv-2604.07948».exists_cauchySeq_mem_reducedLengthEqSet_one_not_tendsto_zero`: Cauchy
  dichotomy in $G_{=1} = \mathscr{E}'$ and concrete dyadic normed Boolean group counterexample.

## Source correspondence

- Lemma 1 (`base.tex` lines 111--146):
  `Papers.«arxiv-2604.07948».minNormBasisVec`,
  `Papers.«arxiv-2604.07948».span_minNormBasisVec_le`,
  `Papers.«arxiv-2604.07948».span_minNormBasisVec_lt`,
  `Papers.«arxiv-2604.07948».linearIndependent_minNormBasisVec`,
  `Papers.«arxiv-2604.07948».span_range_minNormBasisVec`,
  `Papers.«arxiv-2604.07948».minNormBasis`,
  `Papers.«arxiv-2604.07948».isBooleanBasis_range_minNormBasis`,
  `Papers.«arxiv-2604.07948».norm_minNormBasis_max'_le_sum`,
  `Papers.«arxiv-2604.07948».norm_minNormBasis_last_le_sum`.
- Lemma 2 (`base.tex` lines 152--175):
  `Papers.«arxiv-2604.07948».norm_minNormBasis_le_two_pow_mul`,
  `Papers.«arxiv-2604.07948».norm_minNormBasis_mem_le_two_pow_filter`,
  `Papers.«arxiv-2604.07948».norm_minNormBasis_mem_le_two_pow_pred_card`.
- Lemma 3 (`base.tex` lines 178--203):
  `Papers.«arxiv-2604.07948».reducedLength`,
  `Papers.«arxiv-2604.07948».reducedLengthEqSet`,
  `Papers.«arxiv-2604.07948».reducedLengthLESet`,
  `Papers.«arxiv-2604.07948».reducedLengthLESet_eq_biUnion`,
  `Papers.«arxiv-2604.07948».reducedLengthEqSet_one`,
  `Papers.«arxiv-2604.07948».isDiscrete_reducedLengthEqSet_minNormBasis`,
  `Papers.«arxiv-2604.07948».isDiscrete_range_minNormBasis`.
- Lemma 4 (`base.tex` lines 205--219):
  `Papers.«arxiv-2604.07948».isClosed_reducedLengthLESet_minNormBasis`.
- Lemma 5 (`base.tex` lines 221--232):
  `Papers.«arxiv-2604.07948».eventually_const_or_tendsto_zero_of_cauchySeq_minNormBasis`,
  `Papers.«arxiv-2604.07948».tendsto_zero_of_cauchySeq_minNormBasis_of_not_eventually_const`,
  `Papers.«arxiv-2604.07948».tendsto_zero_of_cauchySeq_minNormBasis_of_infinite_range`,
  `Papers.«arxiv-2604.07948».tendsto_zero_of_cauchySeq_minNormBasis_of_injective`,
  `Papers.«arxiv-2604.07948».DyadicBooleanGroup`,
  `Papers.«arxiv-2604.07948».dyadicStdBasis`,
  `Papers.«arxiv-2604.07948».exists_cauchySeq_mem_reducedLengthEqSet_one_not_tendsto_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2604_07948

open AddGroup Filter Function Set Topology

private lemma zmod_two_eq_zero_or_one' (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma finsupp_finset_sum_apply' {α ι R : Type*} [AddCommMonoid R] (s : Finset α)
    (f : α → ι →₀ R) (j : ι) : (∑ a ∈ s, f a) j = ∑ a ∈ s, f a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

private lemma symmDiff_singleton_of_mem {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∈ s) : symmDiff s {a} = s.erase a := by
  ext x; rcases eq_or_ne x a with rfl | hne
  · simp [Finset.mem_symmDiff, ha]
  · simp [Finset.mem_symmDiff, hne]

private lemma symmDiff_singleton_of_notMem {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∉ s) : symmDiff s {a} = insert a s := by
  ext x; rcases eq_or_ne x a with rfl | hne
  · simp [Finset.mem_symmDiff, ha]
  · simp [Finset.mem_symmDiff, hne]

/-! ### 1. Inductive Minimum-Norm Basis $\mathscr{E}'$ -/

section MinNormBasis

variable {G : Type*} [NormedAddCommGroup G] [Module (ZMod 2) G]

/-- Inductive sequence of minimum-norm basis vectors $e'_0, e'_1, \dots$ constructed from a
countable `ZMod 2`-basis $b$: $e'_0 = b(0)$, and $e'_{n+1}$ is chosen of minimum norm among all
sums $b(n+1) + \sum_{i \in s} e'_i$ over subsets $s \subseteq \{0, \dots, n\}$. -/
noncomputable def minNormBasisVec (b : Module.Basis ℕ (ZMod 2) G) : ℕ → G
  | 0 => b 0
  | n + 1 =>
    let prev : Fin (n + 1) → G := fun i ↦ minNormBasisVec b i.val
    let _ : DecidableEq G := Classical.decEq G
    let cand : Finset G :=
      Finset.univ.image (fun s : Finset (Fin (n + 1)) ↦ b (n + 1) + ∑ i ∈ s, prev i)
    have hne : cand.Nonempty := ⟨b (n + 1), Finset.mem_image.mpr ⟨∅, Finset.mem_univ _, by simp⟩⟩
    (cand.exists_min_image (‖·‖) hne).choose

@[simp]
theorem minNormBasisVec_zero (b : Module.Basis ℕ (ZMod 2) G) : minNormBasisVec b 0 = b 0 := by
  rw [minNormBasisVec]

private lemma minNormBasisVec_succ_spec (b : Module.Basis ℕ (ZMod 2) G) (n : ℕ) :
    (∃ s : Finset (Fin (n + 1)),
      minNormBasisVec b (n + 1) = b (n + 1) + ∑ i ∈ s, minNormBasisVec b i.val) ∧
      ∀ s : Finset (Fin (n + 1)),
        ‖minNormBasisVec b (n + 1)‖ ≤ ‖b (n + 1) + ∑ i ∈ s, minNormBasisVec b i.val‖ := by
  rw [minNormBasisVec]
  let prev : Fin (n + 1) → G := fun i ↦ minNormBasisVec b i.val
  let _ : DecidableEq G := Classical.decEq G
  let cand : Finset G :=
    Finset.univ.image (fun s : Finset (Fin (n + 1)) ↦ b (n + 1) + ∑ i ∈ s, prev i)
  have hne : cand.Nonempty := ⟨b (n + 1), Finset.mem_image.mpr ⟨∅, Finset.mem_univ _, by simp⟩⟩
  have hspec := (cand.exists_min_image (‖·‖) hne).choose_spec
  rcases Finset.mem_image.mp hspec.1 with ⟨s₀, _, hs₀⟩
  exact ⟨⟨s₀, hs₀.symm⟩, fun s ↦ hspec.2 _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩)⟩

/-- For every $n \in \mathbb{N}$, the `ZMod 2`-span of $\{e'_0, \dots, e'_n\}$ coincides with the
`ZMod 2`-span of $\{b(0), \dots, b(n)\}$. -/
theorem span_minNormBasisVec_le (b : Module.Basis ℕ (ZMod 2) G) (n : ℕ) :
    Submodule.span (ZMod 2) (minNormBasisVec b '' {k | k ≤ n}) =
      Submodule.span (ZMod 2) (b '' {k | k ≤ n}) := by
  induction n with
  | zero =>
    have hset : {k : ℕ | k ≤ 0} = {0} := by ext k; simp
    rw [hset]; simp
  | succ n ih =>
    have hset : {k : ℕ | k ≤ n + 1} = insert (n + 1) {k : ℕ | k ≤ n} := by
      ext k; simp [Nat.le_succ_iff, or_comm]
    rw [hset, Set.image_insert_eq, Set.image_insert_eq]
    obtain ⟨s, hs⟩ := (minNormBasisVec_succ_spec b n).1
    have hu_mem : (∑ i ∈ s, minNormBasisVec b i.val) ∈
        Submodule.span (ZMod 2) (minNormBasisVec b '' {k | k ≤ n}) :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i.val, Nat.lt_succ_iff.mp i.isLt, rfl⟩
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro x (rfl | hx)
      · rw [hs]
        exact add_mem (Submodule.subset_span (Set.mem_insert _ _))
          (Submodule.span_mono (Set.subset_insert _ _) (ih ▸ hu_mem))
      · exact Submodule.span_mono (Set.subset_insert _ _) (ih ▸ Submodule.subset_span hx)
    · rintro x (rfl | hx)
      · have hb_eq : b (n + 1) =
            minNormBasisVec b (n + 1) + ∑ i ∈ s, minNormBasisVec b i.val := by
          rw [hs, add_assoc, ZModModule.add_self, add_zero]
        rw [hb_eq]
        exact add_mem (Submodule.subset_span (Set.mem_insert _ _))
          (Submodule.span_mono (Set.subset_insert _ _) hu_mem)
      · exact Submodule.span_mono (Set.subset_insert _ _) (ih.symm ▸ Submodule.subset_span hx)

/-- Strict-prefix span invariance: for every $n \in \mathbb{N}$, the `ZMod 2`-span of
$\{e'_k \mid k < n\}$ equals the `ZMod 2`-span of $\{b(k) \mid k < n\}$. -/
theorem span_minNormBasisVec_lt (b : Module.Basis ℕ (ZMod 2) G) (n : ℕ) :
    Submodule.span (ZMod 2) (minNormBasisVec b '' {k | k < n}) =
      Submodule.span (ZMod 2) (b '' {k | k < n}) := by
  cases n with
  | zero => simp
  | succ m =>
    have hlt : {k : ℕ | k < m + 1} = {k : ℕ | k ≤ m} := by ext k; exact Nat.lt_succ_iff
    rw [hlt, span_minNormBasisVec_le]

private lemma repr_minNormBasisVec_self_and_gt (b : Module.Basis ℕ (ZMod 2) G) :
    ∀ n : ℕ, b.repr (minNormBasisVec b n) n = 1 ∧
      ∀ m : ℕ, n < m → b.repr (minNormBasisVec b n) m = 0 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨by simp, fun m hm ↦ by simp [Finsupp.single_eq_of_ne hm.ne']⟩
    | succ k =>
      obtain ⟨s, hs⟩ := (minNormBasisVec_succ_spec b k).1
      have hvanish : ∀ m : ℕ, k + 1 ≤ m →
          b.repr (∑ i ∈ s, minNormBasisVec b i.val) m = 0 := fun m hm ↦ by
        rw [map_sum, finsupp_finset_sum_apply']
        exact Finset.sum_eq_zero fun i _ ↦ (ih i.val i.isLt).2 m (lt_of_lt_of_le i.isLt hm)
      refine ⟨?_, fun m hm ↦ ?_⟩
      · rw [hs, LinearEquiv.map_add, Finsupp.coe_add, Pi.add_apply, Module.Basis.repr_self,
          Finsupp.single_eq_same, hvanish (k + 1) le_rfl, add_zero]
      · rw [hs, LinearEquiv.map_add, Finsupp.coe_add, Pi.add_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne hm.ne', hvanish m hm.le, add_zero]

/-- The sequence `minNormBasisVec b` is linearly independent over `ZMod 2`. -/
theorem linearIndependent_minNormBasisVec (b : Module.Basis ℕ (ZMod 2) G) :
    LinearIndependent (ZMod 2) (minNormBasisVec b) := by
  rw [linearIndependent_iff']; intro s c hc i hi; by_contra hci
  let t := s.filter (fun j ↦ c j ≠ 0)
  have ht_ne : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  let M := t.max' ht_ne
  have hM_mem : M ∈ t := Finset.max'_mem t ht_ne
  have hsum_t : (∑ j ∈ t, c j • minNormBasisVec b j) = 0 := by
    rw [← hc]
    exact Finset.sum_subset (Finset.filter_subset _ s) fun j hj hjt ↦ by
      have hcj : c j = 0 := by simpa [t, hj] using hjt
      simp [hcj]
  have happ := congrArg (fun x ↦ b.repr x M) hsum_t
  rw [map_sum, map_zero, Finsupp.coe_zero, Pi.zero_apply, finsupp_finset_sum_apply',
    Finset.sum_eq_single M] at happ
  · rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      (repr_minNormBasisVec_self_and_gt b M).1, mul_one] at happ
    exact (Finset.mem_filter.mp hM_mem).2 happ
  · intro j hjt hjM
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      (repr_minNormBasisVec_self_and_gt b j).2 M (lt_of_le_of_ne (Finset.le_max' t j hjt) hjM),
      mul_zero]
  · exact fun hnotMem ↦ absurd hM_mem hnotMem

/-- The sequence `minNormBasisVec b` spans $G$ over `ZMod 2`. -/
theorem span_range_minNormBasisVec (b : Module.Basis ℕ (ZMod 2) G) :
    Submodule.span (ZMod 2) (Set.range (minNormBasisVec b)) = ⊤ := by
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]; rintro _ ⟨n, rfl⟩
  have hmem : b n ∈ Submodule.span (ZMod 2) (b '' {k | k ≤ n}) :=
    Submodule.subset_span ⟨n, Set.mem_ofPred.mpr le_rfl, rfl⟩
  rw [← span_minNormBasisVec_le b n] at hmem
  exact Submodule.span_mono (Set.image_subset_range _ _) hmem

/-- Bundled `ZMod 2`-basis $\mathscr{E}' = \{e'_0, e'_1, \dots\}$ obtained from $b$ by inductive
norm minimization. -/
noncomputable def minNormBasis (b : Module.Basis ℕ (ZMod 2) G) : Module.Basis ℕ (ZMod 2) G :=
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  Module.Basis.mk (linearIndependent_minNormBasisVec b) (span_range_minNormBasisVec b).ge

@[simp]
theorem minNormBasis_apply (b : Module.Basis ℕ (ZMod 2) G) (n : ℕ) :
    minNormBasis b n = minNormBasisVec b n := by simp [minNormBasis]

/-- The range of `minNormBasis b` is a Boolean basis of $G$. -/
theorem isBooleanBasis_range_minNormBasis (b : Module.Basis ℕ (ZMod 2) G) :
    IsBooleanBasis (Set.range (minNormBasis b)) :=
  isBooleanBasis_range (minNormBasis b)

/-- Finite-set form of the leading-index norm inequality: for any nonempty finite set
$s \subseteq \mathbb{N}$ with maximum $M$, $\|e'_M\| \le \|\sum_{i \in s} e'_i\|$. -/
theorem norm_minNormBasis_max'_le_sum (b : Module.Basis ℕ (ZMod 2) G) {s : Finset ℕ}
    (hs : s.Nonempty) : ‖minNormBasis b (s.max' hs)‖ ≤ ‖∑ i ∈ s, minNormBasis b i‖ := by
  have hG : IsBooleanAddGroup G := isBooleanAddGroup_of_module_zmod_two G
  generalize hM : s.max' hs = M
  have hM_mem : M ∈ s := hM ▸ Finset.max'_mem s hs
  have hle_M : ∀ i ∈ s, i ≤ M := fun i hi ↦ hM ▸ Finset.le_max' s i hi
  cases M with
  | zero =>
    have hs_eq : s = {0} := by
      ext i; exact ⟨fun hi ↦ Finset.mem_singleton.mpr (Nat.eq_zero_of_le_zero (hle_M i hi)),
        fun hi ↦ Finset.mem_singleton.mp hi ▸ hM_mem⟩
    simp [hs_eq]
  | succ n =>
    obtain ⟨s₀, hs₀⟩ := (minNormBasisVec_succ_spec b n).1
    let s₁ : Finset (Fin (n + 1)) :=
      Finset.univ.filter (fun j : Fin (n + 1) ↦ j.val ∈ s.erase (n + 1))
    have hrest : (∑ i ∈ s.erase (n + 1), minNormBasisVec b i) =
        ∑ j ∈ s₁, minNormBasisVec b j.val :=
      (Finset.sum_bij (fun j _ ↦ j.val) (fun _ hj ↦ (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ hval ↦ Fin.ext hval)
        (fun i hi ↦ ⟨⟨i, lt_of_le_of_ne (hle_M i (Finset.mem_of_mem_erase hi))
          (Finset.ne_of_mem_erase hi)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    have htotal : (∑ i ∈ s, minNormBasis b i) =
        b (n + 1) + ∑ j ∈ symmDiff s₀ s₁, minNormBasisVec b j.val := by
      simp_rw [minNormBasis_apply]
      rw [← Finset.add_sum_erase s _ hM_mem, hs₀, hrest, add_assoc,
        ← sum_symmDiff_of_isBooleanAddGroup hG]
    rw [minNormBasis_apply, htotal]
    exact (minNormBasisVec_succ_spec b n).2 (symmDiff s₀ s₁)

/-- Strictly increasing indexed form of the leading-index norm inequality: if
$\mathrm{idx} : \mathrm{Fin}\,(k + 1) \to \mathbb{N}$ is strictly monotone, then
$\|e'_{\mathrm{idx}(k)}\| \le \|\sum_{j : \mathrm{Fin}\,(k + 1)} e'_{\mathrm{idx}(j)}\|$. -/
theorem norm_minNormBasis_last_le_sum (b : Module.Basis ℕ (ZMod 2) G) {k : ℕ}
    {idx : Fin (k + 1) → ℕ} (hidx : StrictMono idx) :
    ‖minNormBasis b (idx (Fin.last k))‖ ≤ ‖∑ j : Fin (k + 1), minNormBasis b (idx j)‖ := by
  let s : Finset ℕ := Finset.univ.image idx
  have hs : s.Nonempty := ⟨idx (Fin.last k), Finset.mem_image_of_mem idx (Finset.mem_univ _)⟩
  have hmax : s.max' hs = idx (Fin.last k) := by
    rw [Finset.max'_eq_iff]
    refine ⟨Finset.mem_image_of_mem idx (Finset.mem_univ _), fun m hm ↦ ?_⟩
    rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩; exact hidx.monotone (Fin.le_last j)
  rw [← hmax, ← Finset.sum_image (f := minNormBasis b) (fun _ _ _ _ h ↦ hidx.injective h)]
  exact norm_minNormBasis_max'_le_sum b hs

/-! ### 2. Exponential Norm Bounds for Reduced-Word Letters -/

private lemma geom_sum_two_add_one :
    ∀ k : ℕ, (∑ r ∈ Finset.range k, (2 : ℝ) ^ r) + 1 = (2 : ℝ) ^ k
  | 0 => by simp
  | k + 1 => by rw [Finset.sum_range_succ, pow_succ]; linarith [geom_sum_two_add_one k]

/-- Finite-set filter form of the exponential letter-norm inequality: for every finite subset
$s \subseteq \mathbb{N}$ and every $m \in s$,
$\|e'_m\| \le 2^{|\{i \in s \mid m < i\}|} \cdot \|\sum_{i \in s} e'_i\|$. -/
theorem norm_minNormBasis_mem_le_two_pow_filter (b : Module.Basis ℕ (ZMod 2) G) {s : Finset ℕ}
    {m : ℕ} (hm : m ∈ s) :
    ‖minNormBasis b m‖ ≤
      (2 : ℝ) ^ (s.filter (m < ·)).card * ‖∑ i ∈ s, minNormBasis b i‖ := by
  let w : G := ∑ i ∈ s, minNormBasis b i
  suffices ∀ k : ℕ, ∀ x ∈ s, (s.filter (x < ·)).card = k →
      ‖minNormBasis b x‖ ≤ (2 : ℝ) ^ k * ‖w‖ from this _ m hm rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x hx hk
    let L := s.filter (· ≤ x)
    let U := s.filter (x < ·)
    have hdisj : Disjoint L U := Finset.disjoint_filter.mpr fun _ _ hle hlt ↦ not_lt_of_ge hle hlt
    have hunion : L ∪ U = s := by
      ext i; simp only [L, U, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hi ↦ (le_or_gt i x).imp (⟨hi, ·⟩) (⟨hi, ·⟩)⟩
    have hw_split : (∑ i ∈ L, minNormBasis b i) = w + ∑ i ∈ U, minNormBasis b i := by
      have hw_eq : w = (∑ i ∈ L, minNormBasis b i) + ∑ i ∈ U, minNormBasis b i := by
        rw [← Finset.sum_union hdisj, hunion]
      rw [hw_eq, add_assoc, ZModModule.add_self, add_zero]
    have hxL : x ∈ L := Finset.mem_filter.mpr ⟨hx, le_rfl⟩
    have hL_ne : L.Nonempty := ⟨x, hxL⟩
    have hmaxL : L.max' hL_ne = x :=
      le_antisymm (Finset.max'_le L hL_ne x fun i hi ↦ (Finset.mem_filter.mp hi).2)
        (Finset.le_max' L x hxL)
    have hstep1 : ‖minNormBasis b x‖ ≤ ‖w‖ + ∑ i ∈ U, ‖minNormBasis b i‖ :=
      calc ‖minNormBasis b x‖
          = ‖minNormBasis b (L.max' hL_ne)‖ := by rw [hmaxL]
        _ ≤ ‖∑ i ∈ L, minNormBasis b i‖ := norm_minNormBasis_max'_le_sum b hL_ne
        _ = ‖w + ∑ i ∈ U, minNormBasis b i‖ := by rw [hw_split]
        _ ≤ ‖w‖ + ‖∑ i ∈ U, minNormBasis b i‖ := norm_add_le _ _
        _ ≤ ‖w‖ + ∑ i ∈ U, ‖minNormBasis b i‖ := by gcongr; exact norm_sum_le _ _
    let e := U.orderEmbOfFin hk
    have hsum_U : (∑ i ∈ U, ‖minNormBasis b i‖) = ∑ j : Fin k, ‖minNormBasis b (e j)‖ := by
      conv_lhs => rw [← Finset.map_orderEmbOfFin_univ U hk, Finset.sum_map]
      rfl
    have hterm_le : ∀ j : Fin k, ‖minNormBasis b (e j)‖ ≤ (2 : ℝ) ^ (k - 1 - j.val) * ‖w‖ := by
      intro j
      have hej_U : e j ∈ U := Finset.orderEmbOfFin_mem U hk j
      have hsub_eq : s.filter (e j < ·) = (Finset.univ.filter (j < ·)).map e.toEmbedding := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
          RelEmbedding.coe_toEmbedding]
        refine ⟨fun ⟨hys, hlt⟩ ↦ ?_, fun ⟨j', hjj', hy⟩ ↦ ?_⟩
        · have hyU : y ∈ U :=
            Finset.mem_filter.mpr ⟨hys, lt_trans (Finset.mem_filter.mp hej_U).2 hlt⟩
          have hy_map : y ∈ Finset.map e.toEmbedding Finset.univ := by
            rwa [Finset.map_orderEmbOfFin_univ U hk]
          rcases Finset.mem_map.mp hy_map with ⟨j', _, rfl⟩
          exact ⟨j', e.lt_iff_lt.mp hlt, rfl⟩
        · subst hy
          exact ⟨(Finset.mem_filter.mp (Finset.orderEmbOfFin_mem U hk j')).1, e.strictMono hjj'⟩
      have hcard_above : (s.filter (e j < ·)).card = k - 1 - j.val := by
        rw [hsub_eq, Finset.card_map]
        have hIoi : Finset.univ.filter (j < ·) = Finset.Ioi j := by ext; simp
        rw [hIoi, Fin.card_Ioi]
      exact ih (k - 1 - j.val) (by omega) (e j) (Finset.mem_filter.mp hej_U).1 hcard_above
    have hrev : (∑ j : Fin k, (2 : ℝ) ^ (k - 1 - j.val)) = ∑ r ∈ Finset.range k, (2 : ℝ) ^ r := by
      rw [← Fin.sum_univ_eq_sum_range (fun r ↦ (2 : ℝ) ^ r) k]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
        (Equiv.sum_comp Fin.revPerm (fun j : Fin k ↦ (2 : ℝ) ^ j.val))
      congr 1; simp only [Fin.revPerm_apply, Fin.val_rev]; omega
    calc ‖minNormBasis b x‖
        ≤ ‖w‖ + ∑ j : Fin k, ‖minNormBasis b (e j)‖ := by rwa [hsum_U] at hstep1
      _ ≤ ‖w‖ + ∑ j : Fin k, (2 : ℝ) ^ (k - 1 - j.val) * ‖w‖ := by gcongr with j; exact hterm_le j
      _ = ((∑ r ∈ Finset.range k, (2 : ℝ) ^ r) + 1) * ‖w‖ := by rw [← Finset.sum_mul, hrev]; ring
      _ = (2 : ℝ) ^ k * ‖w‖ := by rw [geom_sum_two_add_one]

/-- Cardinality-bound form of the exponential letter-norm inequality: for every finite subset
$s \subseteq \mathbb{N}$ and every $m \in s$,
$\|e'_m\| \le 2^{|s| - 1} \cdot \|\sum_{i \in s} e'_i\|$. -/
theorem norm_minNormBasis_mem_le_two_pow_pred_card (b : Module.Basis ℕ (ZMod 2) G) {s : Finset ℕ}
    {m : ℕ} (hm : m ∈ s) :
    ‖minNormBasis b m‖ ≤ (2 : ℝ) ^ (s.card - 1) * ‖∑ i ∈ s, minNormBasis b i‖ := by
  have hsub : s.filter (m < ·) ⊆ s.erase m := fun i hi ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2.ne', (Finset.mem_filter.mp hi).1⟩
  have hcard : (s.filter (m < ·)).card ≤ s.card - 1 := by
    rw [← Finset.card_erase_of_mem hm]; exact Finset.card_le_card hsub
  exact (norm_minNormBasis_mem_le_two_pow_filter b hm).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hcard) (norm_nonneg _))

/-- Strictly increasing indexed form of the exponential letter-norm inequality: if
$\mathrm{idx} : \mathrm{Fin}\,n \to \mathbb{N}$ is strictly monotone and $k < n$, then
$\|e'_{\mathrm{idx}(n - 1 - k)}\| \le 2^k \|\sum_{j : \mathrm{Fin}\,n} e'_{\mathrm{idx}(j)}\|$. -/
theorem norm_minNormBasis_le_two_pow_mul (b : Module.Basis ℕ (ZMod 2) G) {n : ℕ}
    {idx : Fin n → ℕ} (hidx : StrictMono idx) {k : ℕ} (hk : k < n) :
    ‖minNormBasis b (idx ⟨n - 1 - k, by omega⟩)‖ ≤
      (2 : ℝ) ^ k * ‖∑ j : Fin n, minNormBasis b (idx j)‖ := by
  let j₀ : Fin n := ⟨n - 1 - k, by omega⟩
  let s : Finset ℕ := Finset.univ.image idx
  have hm : idx j₀ ∈ s := Finset.mem_image_of_mem idx (Finset.mem_univ j₀)
  have hsum : (∑ i ∈ s, minNormBasis b i) = ∑ j : Fin n, minNormBasis b (idx j) :=
    Finset.sum_image fun _ _ _ _ h ↦ hidx.injective h
  have hcard : (s.filter (idx j₀ < ·)).card = k := by
    have hflt : s.filter (idx j₀ < ·) = (Finset.Ioi j₀).image idx := by
      ext y
      simp only [s, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Ioi]
      exact ⟨fun ⟨⟨j, hjeq⟩, hlt⟩ ↦ ⟨j, hidx.lt_iff_lt.mp (hjeq ▸ hlt), hjeq⟩,
        fun ⟨j, hj, hjeq⟩ ↦ ⟨⟨j, hjeq⟩, hjeq ▸ hidx hj⟩⟩
    rw [hflt, Finset.card_image_of_injective _ hidx.injective, Fin.card_Ioi]; dsimp [j₀]; omega
  have hmain := norm_minNormBasis_mem_le_two_pow_filter b hm
  rwa [hcard, hsum] at hmain

end MinNormBasis

/-! ### 3. Reduced Word Length and Strata $G_{=k}$, $G_{\le k}$ -/

section ReducedLengthAlgebraic

variable {ι G : Type*} [AddCommGroup G] [Module (ZMod 2) G]

/-- The reduced word length of $g \in G$ with respect to a `ZMod 2`-basis $b'$, equal to the
cardinality of the support of `b'.repr g`. -/
def reducedLength (b' : Module.Basis ι (ZMod 2) G) (g : G) : ℕ := (b'.repr g).support.card

/-- Definitional expansion of `reducedLength`. -/
lemma reducedLength_def (b' : Module.Basis ι (ZMod 2) G) (g : G) :
    reducedLength b' g = (b'.repr g).support.card := rfl

@[simp]
theorem reducedLength_zero (b' : Module.Basis ι (ZMod 2) G) : reducedLength b' 0 = 0 := by
  simp [reducedLength]

@[simp]
theorem reducedLength_eq_zero_iff (b' : Module.Basis ι (ZMod 2) G) {g : G} :
    reducedLength b' g = 0 ↔ g = 0 := by simp [reducedLength]

@[simp]
theorem reducedLength_basis_apply (b' : Module.Basis ι (ZMod 2) G) (i : ι) :
    reducedLength b' (b' i) = 1 := by simp [reducedLength]

@[simp]
theorem reducedLength_neg (b' : Module.Basis ι (ZMod 2) G) (g : G) :
    reducedLength b' (-g) = reducedLength b' g := by rw [ZModModule.neg_eq_self]

@[simp]
theorem reducedLength_sum_finset (b' : Module.Basis ι (ZMod 2) G) (s : Finset ι) :
    reducedLength b' (∑ i ∈ s, b' i) = s.card := by rw [reducedLength, support_repr_sum_finset]

/-- Subadditivity of reduced word length under addition in $G$. -/
theorem reducedLength_add_le (b' : Module.Basis ι (ZMod 2) G) (g h : G) :
    reducedLength b' (g + h) ≤ reducedLength b' g + reducedLength b' h := by
  classical
  simp only [reducedLength, map_add]
  exact (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)

/-- Parity of reduced word length is additive modulo $2$: `Odd (reducedLength b' (g + h))` holds if
and only if `Odd (reducedLength b' g)` and `Odd (reducedLength b' h)` have opposite truth values. -/
theorem odd_reducedLength_add_iff (b' : Module.Basis ι (ZMod 2) G) (g h : G) :
    Odd (reducedLength b' (g + h)) ↔ ¬ (Odd (reducedLength b' g) ↔ Odd (reducedLength b' h)) := by
  classical
  have hcard : (symmDiff (b'.repr g).support (b'.repr h).support).card +
      2 * ((b'.repr g).support ∩ (b'.repr h).support).card =
      (b'.repr g).support.card + (b'.repr h).support.card := by
    have hdisj : Disjoint (symmDiff (b'.repr g).support (b'.repr h).support)
        ((b'.repr g).support ∩ (b'.repr h).support) := by
      rw [Finset.symmDiff_def, Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
          (Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).2,
        Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
          (Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).1⟩
    have hunion : symmDiff (b'.repr g).support (b'.repr h).support ∪
        ((b'.repr g).support ∩ (b'.repr h).support) =
        (b'.repr g).support ∪ (b'.repr h).support := by
      ext x; simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]; tauto
    calc (symmDiff (b'.repr g).support (b'.repr h).support).card +
            2 * ((b'.repr g).support ∩ (b'.repr h).support).card
        = ((symmDiff (b'.repr g).support (b'.repr h).support).card +
            ((b'.repr g).support ∩ (b'.repr h).support).card) +
            ((b'.repr g).support ∩ (b'.repr h).support).card := by ring
      _ = ((b'.repr g).support ∪ (b'.repr h).support).card +
            ((b'.repr g).support ∩ (b'.repr h).support).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
      _ = (b'.repr g).support.card + (b'.repr h).support.card :=
          Finset.card_union_add_card_inter _ _
  have hlen : reducedLength b' (g + h) +
      2 * ((b'.repr g).support ∩ (b'.repr h).support).card =
      reducedLength b' g + reducedLength b' h := by
    rw [reducedLength, reducedLength, reducedLength, support_repr_add_zmod_two]; exact hcard
  have hpar := congrArg Odd hlen
  simp only [Nat.odd_add, even_two_mul, iff_true, ← Nat.not_odd_iff_even] at hpar
  tauto

/-- Adding a single basis element flips the parity of `reducedLength` from even to odd. -/
theorem odd_reducedLength_add_basis_iff (b' : Module.Basis ι (ZMod 2) G) (g : G) (i : ι) :
    Odd (reducedLength b' (g + b' i)) ↔ Even (reducedLength b' g) := by
  classical
  have hsingle : (b'.repr (b' i)).support = {i} := by simp
  rw [reducedLength, reducedLength, support_repr_add_zmod_two, hsingle]
  by_cases hi : i ∈ (b'.repr g).support
  · rw [symmDiff_singleton_of_mem hi, ← Finset.card_erase_add_one hi, Nat.even_add_one,
      Nat.not_even_iff_odd]
  · rw [symmDiff_singleton_of_notMem hi, Finset.card_insert_of_notMem hi, ← Nat.not_even_iff_odd,
      Nat.even_add_one, not_not]

/-- Adding a single basis element flips the parity of `reducedLength` from odd to even. -/
theorem even_reducedLength_add_basis_iff (b' : Module.Basis ι (ZMod 2) G) (g : G) (i : ι) :
    Even (reducedLength b' (g + b' i)) ↔ Odd (reducedLength b' g) := by
  rw [← Nat.not_odd_iff_even, odd_reducedLength_add_basis_iff, Nat.not_even_iff_odd]

/-- The stratum $G_{=k}$ of elements of $G$ of reduced word length exactly $k$ with respect to
$b'$. -/
def reducedLengthEqSet (b' : Module.Basis ι (ZMod 2) G) (k : ℕ) : Set G :=
  {g : G | reducedLength b' g = k}

/-- Definitional expansion of `reducedLengthEqSet`. -/
lemma reducedLengthEqSet_def (b' : Module.Basis ι (ZMod 2) G) (k : ℕ) :
    reducedLengthEqSet b' k = {g : G | reducedLength b' g = k} := rfl

@[simp, grind =]
theorem mem_reducedLengthEqSet_iff {b' : Module.Basis ι (ZMod 2) G} {k : ℕ} {g : G} :
    g ∈ reducedLengthEqSet b' k ↔ reducedLength b' g = k := Iff.rfl

/-- The stratum $G_{\le k}$ of elements of $G$ of reduced word length at most $k$ with respect to
$b'$. -/
def reducedLengthLESet (b' : Module.Basis ι (ZMod 2) G) (k : ℕ) : Set G :=
  {g : G | reducedLength b' g ≤ k}

/-- Definitional expansion of `reducedLengthLESet`. -/
lemma reducedLengthLESet_def (b' : Module.Basis ι (ZMod 2) G) (k : ℕ) :
    reducedLengthLESet b' k = {g : G | reducedLength b' g ≤ k} := rfl

@[simp, grind =]
theorem mem_reducedLengthLESet_iff {b' : Module.Basis ι (ZMod 2) G} {k : ℕ} {g : G} :
    g ∈ reducedLengthLESet b' k ↔ reducedLength b' g ≤ k := Iff.rfl

@[simp]
theorem reducedLengthEqSet_zero (b' : Module.Basis ι (ZMod 2) G) :
    reducedLengthEqSet b' 0 = {0} := by ext g; simp

@[simp]
theorem reducedLengthLESet_zero (b' : Module.Basis ι (ZMod 2) G) :
    reducedLengthLESet b' 0 = {0} := by ext g; simp

/-- Decomposition $G_{\le k} = \bigcup_{m \le k} G_{=m}$. -/
theorem reducedLengthLESet_eq_biUnion (b' : Module.Basis ι (ZMod 2) G) (k : ℕ) :
    reducedLengthLESet b' k = ⋃ m ≤ k, reducedLengthEqSet b' m := by
  ext g; simp only [mem_reducedLengthLESet_iff, Set.mem_iUnion, mem_reducedLengthEqSet_iff,
    exists_prop]
  exact ⟨fun h ↦ ⟨reducedLength b' g, h, rfl⟩, fun ⟨_, hm, heq⟩ ↦ heq ▸ hm⟩

/-- The unit-length stratum $G_{=1}$ equals the range of the basis $b'$. -/
theorem reducedLengthEqSet_one (b' : Module.Basis ι (ZMod 2) G) :
    reducedLengthEqSet b' 1 = Set.range b' := by
  ext g; simp only [mem_reducedLengthEqSet_iff, Set.mem_range]
  refine ⟨fun h1 ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ reducedLength_basis_apply b' i⟩
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
  exact ⟨i, by simpa [hi] using sum_support_repr_zmod_two b' g⟩

end ReducedLengthAlgebraic

section StrataTopology

variable {G : Type*} [NormedAddCommGroup G] [Module (ZMod 2) G]

private lemma exists_pos_forall_le_dist_of_reducedLength_le
    (b : Module.Basis ℕ (ZMod 2) G) {w : G} (hw : w ≠ 0) :
    ∃ ε > 0, ∀ w' : G,
      reducedLength (minNormBasis b) w' ≤ reducedLength (minNormBasis b) w →
        w' ≠ w → ε ≤ dist w' w := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let b' := minNormBasis b
  let s := (b'.repr w).support
  let n := reducedLength b' w
  have hs_ne : s.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, ne_eq, Finsupp.support_eq_empty,
      EmbeddingLike.map_eq_zero_iff]
  let norms : Finset ℝ := s.image (fun i ↦ ‖b' i‖)
  have hnorms_ne : norms.Nonempty := hs_ne.image _
  let m₀ : ℝ := norms.min' hnorms_ne
  have hm₀_pos : 0 < m₀ := by
    rcases Finset.mem_image.mp (Finset.min'_mem norms hnorms_ne) with ⟨i, _, hi⟩
    change 0 < norms.min' hnorms_ne; rw [← hi, norm_pos_iff]; exact b'.ne_zero i
  refine ⟨m₀ / (2 : ℝ) ^ (2 * n), div_pos hm₀_pos (by positivity), fun w' hw'_le hw'_ne ↦ ?_⟩
  have hnot_sub : ¬ s ⊆ (b'.repr w').support := fun hsub ↦ by
    have heq_supp : (b'.repr w).support = (b'.repr w').support :=
      Finset.eq_of_subset_of_card_le hsub hw'_le
    have hw_eq : w = w' := by
      rw [← sum_support_repr_zmod_two b' w, ← sum_support_repr_zmod_two b' w', heq_supp]
    exact hw'_ne hw_eq.symm
  obtain ⟨i, hi_s, hi_not⟩ := Finset.not_subset.mp hnot_sub
  have hi_diff : i ∈ (b'.repr (w' + w)).support := by
    rw [support_repr_add_zmod_two]; exact Finset.mem_symmDiff.mpr (Or.inr ⟨hi_s, hi_not⟩)
  have hcard_le : (b'.repr (w' + w)).support.card ≤ 2 * n := by
    have hle := reducedLength_add_le b' w' w
    change (b'.repr w').support.card ≤ (b'.repr w).support.card at hw'_le
    dsimp [reducedLength, n] at hle ⊢; omega
  have hm₀_le : m₀ ≤ ‖b' i‖ := Finset.min'_le norms _ (Finset.mem_image_of_mem _ hi_s)
  have hbound : ‖b' i‖ ≤ ‖w' + w‖ * (2 : ℝ) ^ (2 * n) := by
    have h1 := norm_minNormBasis_mem_le_two_pow_pred_card b hi_diff
    rw [sum_support_repr_zmod_two b' (w' + w)] at h1
    have hpow : (2 : ℝ) ^ ((b'.repr (w' + w)).support.card - 1) ≤ (2 : ℝ) ^ (2 * n) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [h1.trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))]
  rw [dist_eq_norm, ZModModule.sub_eq_add, div_le_iff₀ (by positivity)]
  exact hm₀_le.trans hbound

/-- Every exact reduced-length stratum $G_{=n}$ with respect to `minNormBasis b` is discrete in
$G$. -/
theorem isDiscrete_reducedLengthEqSet_minNormBasis (b : Module.Basis ℕ (ZMod 2) G) (n : ℕ) :
    IsDiscrete (reducedLengthEqSet (minNormBasis b) n) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]; intro w hw
  rcases eq_or_ne w 0 with rfl | hw_ne
  · have hn0 : n = 0 := by simpa using hw.symm
    subst hn0; exact ⟨Set.univ, isOpen_univ, by simp⟩
  · obtain ⟨ε, hε_pos, hsep⟩ := exists_pos_forall_le_dist_of_reducedLength_le b hw_ne
    refine ⟨Metric.ball w ε, Metric.isOpen_ball, ?_⟩
    ext w'
    simp only [Set.mem_inter_iff, Metric.mem_ball, mem_reducedLengthEqSet_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨hdist, hlen⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨by simpa using hε_pos, hw⟩⟩
    by_contra hne
    have hle : reducedLength (minNormBasis b) w' ≤ reducedLength (minNormBasis b) w := by
      rw [hlen, mem_reducedLengthEqSet_iff.mp hw]
    exact (not_le_of_gt hdist) (hsep w' hle hne)

/-- The minimum-norm basis $\mathscr{E}' = \mathrm{range}(\mathrm{minNormBasis}\,b)$ is discrete in
$G$. -/
theorem isDiscrete_range_minNormBasis (b : Module.Basis ℕ (ZMod 2) G) :
    IsDiscrete (Set.range (minNormBasis b)) := by
  rw [← reducedLengthEqSet_one]; exact isDiscrete_reducedLengthEqSet_minNormBasis b 1

/-- Every bounded reduced-length stratum $G_{\le k}$ with respect to `minNormBasis b` is closed in
$G$. -/
theorem isClosed_reducedLengthLESet_minNormBasis (b : Module.Basis ℕ (ZMod 2) G) (k : ℕ) :
    IsClosed (reducedLengthLESet (minNormBasis b) k) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro w hw
  have hgt : k < reducedLength (minNormBasis b) w :=
    not_le.mp (by simpa [mem_reducedLengthLESet_iff] using hw)
  have hw_ne : w ≠ 0 := by rintro rfl; simp at hgt
  obtain ⟨ε, hε_pos, hsep⟩ := exists_pos_forall_le_dist_of_reducedLength_le b hw_ne
  refine ⟨ε, hε_pos, fun w' hw'_ball hw'_mem ↦ ?_⟩
  have hw'_lt : reducedLength (minNormBasis b) w' < reducedLength (minNormBasis b) w :=
    lt_of_le_of_lt (mem_reducedLengthLESet_iff.mp hw'_mem) hgt
  exact (not_le_of_gt (Metric.mem_ball.mp hw'_ball))
    (hsep w' hw'_lt.le fun h ↦ hw'_lt.ne (congrArg _ h))

/-! ### 4. Cauchy Sequences in $G_{=1} = \mathscr{E}'$ and the Dyadic Normed Boolean Group -/

/-- **Sharp Cauchy dichotomy in $G_{=1} = \mathscr{E}'$**: every Cauchy sequence in
$G_{=1} = \mathrm{range}(\mathrm{minNormBasis}\,b)$ is either eventually constant or converges to
$0$. -/
theorem eventually_const_or_tendsto_zero_of_cauchySeq_minNormBasis
    (b : Module.Basis ℕ (ZMod 2) G) {u : ℕ → G}
    (hu : ∀ k, u k ∈ reducedLengthEqSet (minNormBasis b) 1) (hc : CauchySeq u) :
    (∃ x ∈ Set.range (minNormBasis b), ∀ᶠ k in atTop, u k = x) ∨ Tendsto u atTop (𝓝 0) := by
  by_cases hconst : ∃ x ∈ Set.range (minNormBasis b), ∀ᶠ k in atTop, u k = x
  · exact Or.inl hconst
  · right
    have hu_range : ∀ k, u k ∈ Set.range (minNormBasis b) := by
      simpa [reducedLengthEqSet_one] using hu
    choose idx hidx using fun k ↦ hu_range k
    have hnot_freq : ∀ m : ℕ, ¬ ∃ᶠ k in atTop, idx k = m := fun m hfreq ↦ by
      let x := minNormBasis b m
      have htend : Tendsto u atTop (𝓝 x) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc ε hε
        obtain ⟨q, hqN, hqm⟩ := Filter.frequently_atTop.mp hfreq N
        have huq : u q = x := by rw [← hidx q, hqm]
        exact ⟨N, fun p hp ↦ huq ▸ hN p hp q hqN⟩
      obtain ⟨U, hUo, hUx⟩ :=
        isDiscrete_iff_forall_mem_exists_isOpen.mp (isDiscrete_range_minNormBasis b) x ⟨m, rfl⟩
      have hxU : x ∈ U := (hUx.symm ▸ Set.mem_singleton x : x ∈ U ∩ _).1
      have hev_eq : ∀ᶠ k in atTop, u k = x := by
        filter_upwards [htend.eventually (hUo.mem_nhds hxU)] with k hkU
        have hkUS : u k ∈ U ∩ Set.range (minNormBasis b) := ⟨hkU, hu_range k⟩
        rwa [hUx, Set.mem_singleton_iff] at hkUS
      exact hconst ⟨x, ⟨m, rfl⟩, hev_eq⟩
    have htend_idx : Tendsto idx atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
      have hev_all : ∀ᶠ k in atTop, ∀ m ∈ Finset.range M, idx k ≠ m :=
        (Filter.eventually_all_finset (Finset.range M)).mpr fun m _ ↦ by
          simpa [Filter.not_frequently] using hnot_freq m
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_all
      exact ⟨N, fun k hk ↦ not_lt.mp fun hlt ↦ hN k hk (idx k) (Finset.mem_range.mpr hlt) rfl⟩
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc ε hε
    obtain ⟨N', hN'⟩ := (tendsto_atTop_atTop.mp htend_idx) (idx N + 1)
    refine ⟨max N N', fun k hk ↦ ?_⟩
    have hkN : N ≤ k := le_trans (le_max_left N N') hk
    have hk_gt : idx N < idx k := Nat.lt_of_succ_le (hN' k (le_trans (le_max_right N N') hk))
    let pair : Fin 2 → ℕ := ![idx N, idx k]
    have hpair_mono : StrictMono pair := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i; simpa [pair] using hk_gt
    have hle_norm : ‖u k‖ ≤ dist (u k) (u N) := by
      have hlast := norm_minNormBasis_last_le_sum b (k := 1) hpair_mono
      have hsum2 : (∑ j : Fin 2, minNormBasis b (pair j)) = u N + u k := by
        rw [Fin.sum_univ_two]; dsimp [pair]; rw [hidx N, hidx k]
      have hlast_eq : minNormBasis b (pair (Fin.last 1)) = u k := by
        dsimp [pair, Fin.last]; exact hidx k
      rw [hlast_eq, hsum2] at hlast
      rwa [dist_eq_norm, ZModModule.sub_eq_add, add_comm]
    rw [dist_zero_right]; exact lt_of_le_of_lt hle_norm (hN k hkN N le_rfl)

/-- Every Cauchy sequence in $G_{=1} = \mathscr{E}'$ that is not eventually constant converges to
$0$. -/
theorem tendsto_zero_of_cauchySeq_minNormBasis_of_not_eventually_const
    (b : Module.Basis ℕ (ZMod 2) G) {u : ℕ → G}
    (hu : ∀ k, u k ∈ reducedLengthEqSet (minNormBasis b) 1) (hc : CauchySeq u)
    (hne : ¬ ∃ x, ∀ᶠ k in atTop, u k = x) : Tendsto u atTop (𝓝 0) :=
  (eventually_const_or_tendsto_zero_of_cauchySeq_minNormBasis b hu hc).resolve_left
    fun ⟨x, _, hx⟩ ↦ hne ⟨x, hx⟩

/-- Every Cauchy sequence in $G_{=1} = \mathscr{E}'$ with infinite range converges to $0$. -/
theorem tendsto_zero_of_cauchySeq_minNormBasis_of_infinite_range
    (b : Module.Basis ℕ (ZMod 2) G) {u : ℕ → G}
    (hu : ∀ k, u k ∈ reducedLengthEqSet (minNormBasis b) 1) (hc : CauchySeq u)
    (hinf : (Set.range u).Infinite) : Tendsto u atTop (𝓝 0) := by
  refine tendsto_zero_of_cauchySeq_minNormBasis_of_not_eventually_const b hu hc fun ⟨x, hx⟩ ↦ ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hx
  have hsub : Set.range u ⊆ insert x (u '' ↑(Finset.range N)) := by
    rintro _ ⟨k, rfl⟩
    rcases lt_or_ge k N with hk | hk
    · exact Set.mem_insert_of_mem x ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk), rfl⟩
    · exact Set.mem_insert_iff.mpr (Or.inl (hN k hk))
  exact hinf (((Finset.finite_toSet (Finset.range N)).image u).insert x |>.subset hsub)

/-- Every injective Cauchy sequence in $G_{=1} = \mathscr{E}'$ converges to $0$. -/
theorem tendsto_zero_of_cauchySeq_minNormBasis_of_injective
    (b : Module.Basis ℕ (ZMod 2) G) {u : ℕ → G}
    (hu : ∀ k, u k ∈ reducedLengthEqSet (minNormBasis b) 1) (hc : CauchySeq u)
    (hinj : Injective u) : Tendsto u atTop (𝓝 0) :=
  tendsto_zero_of_cauchySeq_minNormBasis_of_infinite_range b hu hc
    (Set.infinite_range_of_injective hinj)

end StrataTopology

/-- Countably infinite normed Boolean group consisting of finitely supported sequences
$\mathbb{N} \to_0 \mathbb{Z}/2\mathbb{Z}$ equipped with the dyadic norm
$\|f\| = \sum_{k \in \mathrm{supp}(f)} (1/2)^{k+1}$. -/
@[ext]
structure DyadicBooleanGroup where
  /-- Underlying finitely supported sequence $\mathbb{N} \to_0 \mathbb{Z}/2\mathbb{Z}$. -/
  toFinsupp : ℕ →₀ ZMod 2

/-- Normed additive commutative group structure on `DyadicBooleanGroup` with norm
$\|f\| = \sum_{k \in \mathrm{supp}(f)} (1/2)^{k+1}$. -/
noncomputable instance instNormedAddCommGroupDyadicBooleanGroup :
    NormedAddCommGroup DyadicBooleanGroup :=
  let grp : AddCommGroup DyadicBooleanGroup :=
    { zero := ⟨0⟩, add := fun f g ↦ ⟨f.toFinsupp + g.toFinsupp⟩, neg := fun f ↦ ⟨-f.toFinsupp⟩,
      sub := fun f g ↦ ⟨f.toFinsupp - g.toFinsupp⟩, nsmul := fun n f ↦ ⟨n • f.toFinsupp⟩,
      zsmul := fun z f ↦ ⟨z • f.toFinsupp⟩,
      add_assoc := fun _ _ _ ↦ DyadicBooleanGroup.ext (add_assoc _ _ _),
      zero_add := fun _ ↦ DyadicBooleanGroup.ext (zero_add _),
      add_zero := fun _ ↦ DyadicBooleanGroup.ext (add_zero _),
      nsmul_zero := fun _ ↦ DyadicBooleanGroup.ext (zero_nsmul _),
      nsmul_succ := fun _ _ ↦ DyadicBooleanGroup.ext (succ_nsmul _ _),
      neg_add_cancel := fun _ ↦ DyadicBooleanGroup.ext (neg_add_cancel _),
      sub_eq_add_neg := fun _ _ ↦ DyadicBooleanGroup.ext (sub_eq_add_neg _ _),
      zsmul_zero' := fun _ ↦ DyadicBooleanGroup.ext (zero_zsmul _),
      zsmul_succ' := fun _ _ ↦ DyadicBooleanGroup.ext (SubNegMonoid.zsmul_succ' _ _),
      zsmul_neg' := fun _ _ ↦ DyadicBooleanGroup.ext (SubNegMonoid.zsmul_neg' _ _),
      add_comm := fun _ _ ↦ DyadicBooleanGroup.ext (add_comm _ _) }
  let nrm : @AddGroupNorm DyadicBooleanGroup grp.toAddGroup := by
    let _ : AddCommGroup DyadicBooleanGroup := grp
    exact
      { toFun := fun f ↦ ∑ k ∈ f.toFinsupp.support, (1 / 2 : ℝ) ^ (k + 1)
        map_zero' := by change ∑ k ∈ (0 : ℕ →₀ ZMod 2).support, _ = 0; simp
        add_le' := fun f g ↦ by
          let w : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
          have hsdiff : (∑ k ∈ g.toFinsupp.support \ f.toFinsupp.support, w k) ≤
              ∑ k ∈ g.toFinsupp.support, w k :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ by positivity
          calc (∑ k ∈ (f.toFinsupp + g.toFinsupp).support, w k)
              ≤ ∑ k ∈ f.toFinsupp.support ∪ g.toFinsupp.support, w k :=
                Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_add fun _ _ _ ↦ by positivity
            _ = (∑ k ∈ f.toFinsupp.support, w k) +
                  ∑ k ∈ g.toFinsupp.support \ f.toFinsupp.support, w k := by
                rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
            _ ≤ (∑ k ∈ f.toFinsupp.support, w k) + ∑ k ∈ g.toFinsupp.support, w k := by linarith
        neg' := fun f ↦ by change ∑ k ∈ (-f.toFinsupp).support, _ = _; simp
        eq_zero_of_map_eq_zero' := fun f hf ↦ by
          have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hf
          ext k; by_contra hk
          exact (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1)).ne'
            (hall k (Finsupp.mem_support_iff.mpr hk)) }
  @AddGroupNorm.toNormedAddCommGroup DyadicBooleanGroup grp nrm

@[simp] theorem DyadicBooleanGroup.toFinsupp_zero : (0 : DyadicBooleanGroup).toFinsupp = 0 := rfl
@[simp] theorem DyadicBooleanGroup.toFinsupp_add (f g : DyadicBooleanGroup) :
    (f + g).toFinsupp = f.toFinsupp + g.toFinsupp := rfl
@[simp] theorem DyadicBooleanGroup.toFinsupp_neg (f : DyadicBooleanGroup) :
    (-f).toFinsupp = -f.toFinsupp := rfl
@[simp] theorem DyadicBooleanGroup.toFinsupp_sub (f g : DyadicBooleanGroup) :
    (f - g).toFinsupp = f.toFinsupp - g.toFinsupp := rfl

/-- Explicit formula for the norm on `DyadicBooleanGroup`. -/
theorem DyadicBooleanGroup.norm_def (f : DyadicBooleanGroup) :
    ‖f‖ = ∑ k ∈ f.toFinsupp.support, (1 / 2 : ℝ) ^ (k + 1) := rfl

/-- Canonical `ZMod 2`-module structure on `DyadicBooleanGroup`. -/
noncomputable instance instModuleZModTwoDyadicBooleanGroup :
    Module (ZMod 2) DyadicBooleanGroup where
  smul c f := ⟨c • f.toFinsupp⟩
  one_smul _ := DyadicBooleanGroup.ext (one_smul _ _)
  mul_smul _ _ _ := DyadicBooleanGroup.ext (mul_smul _ _ _)
  smul_zero _ := DyadicBooleanGroup.ext (smul_zero _)
  smul_add _ _ _ := DyadicBooleanGroup.ext (smul_add _ _ _)
  add_smul _ _ _ := DyadicBooleanGroup.ext (add_smul _ _ _)
  zero_smul _ := DyadicBooleanGroup.ext (zero_smul (ZMod 2) _)

@[simp]
theorem DyadicBooleanGroup.toFinsupp_smul (c : ZMod 2) (f : DyadicBooleanGroup) :
    (c • f).toFinsupp = c • f.toFinsupp := rfl

/-- `ZMod 2`-linear equivalence between `DyadicBooleanGroup` and `ℕ →₀ ZMod 2`. -/
noncomputable def DyadicBooleanGroup.toFinsuppLinearEquiv :
    DyadicBooleanGroup ≃ₗ[ZMod 2] (ℕ →₀ ZMod 2) :=
  { toFun := DyadicBooleanGroup.toFinsupp, invFun := fun f ↦ ⟨f⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem DyadicBooleanGroup.toFinsupp_sum {α : Type*} (s : Finset α)
    (f : α → DyadicBooleanGroup) : (∑ a ∈ s, f a).toFinsupp = ∑ a ∈ s, (f a).toFinsupp :=
  map_sum DyadicBooleanGroup.toFinsuppLinearEquiv f s

/-- `DyadicBooleanGroup` is a Boolean additive group. -/
theorem isBooleanAddGroup_dyadicBooleanGroup : IsBooleanAddGroup DyadicBooleanGroup :=
  isBooleanAddGroup_of_module_zmod_two DyadicBooleanGroup

/-- `DyadicBooleanGroup` is countable. -/
instance instCountableDyadicBooleanGroup : Countable DyadicBooleanGroup := by
  refine Injective.countable (f := fun f : DyadicBooleanGroup ↦ f.toFinsupp.support)
    fun f g hfg ↦ ?_
  ext k; have hmem := Finset.ext_iff.mp hfg k; simp only [Finsupp.mem_support_iff] at hmem
  rcases zmod_two_eq_zero_or_one' (f.toFinsupp k) with hf | hf <;>
    rcases zmod_two_eq_zero_or_one' (g.toFinsupp k) with hg | hg <;> simp_all

/-- `DyadicBooleanGroup` is infinite. -/
instance instInfiniteDyadicBooleanGroup : Infinite DyadicBooleanGroup :=
  Infinite.of_injective (fun n : ℕ ↦ (⟨Finsupp.single n 1⟩ : DyadicBooleanGroup)) fun m n h ↦ by
    have happ := congrArg (fun f : DyadicBooleanGroup ↦ f.toFinsupp m) h
    simp only [Finsupp.single_eq_same] at happ
    by_contra hne; simp [Ne.symm hne] at happ

/-- Standard countable `ZMod 2`-basis $(e_n)_{n \in \mathbb{N}}$ of `DyadicBooleanGroup`, where
$e_n$ is the $n$-th coordinate unit vector of norm $(1/2)^{n+1}$. -/
noncomputable def dyadicStdBasis : Module.Basis ℕ (ZMod 2) DyadicBooleanGroup :=
  Finsupp.basisSingleOne.map DyadicBooleanGroup.toFinsuppLinearEquiv.symm

@[simp]
theorem dyadicStdBasis_toFinsupp (n : ℕ) :
    (dyadicStdBasis n).toFinsupp = Finsupp.single n 1 := by
  simp [dyadicStdBasis, DyadicBooleanGroup.toFinsuppLinearEquiv]

@[simp]
theorem dyadicStdBasis_repr_apply (f : DyadicBooleanGroup) :
    dyadicStdBasis.repr f = f.toFinsupp := by
  ext n; simp [dyadicStdBasis, DyadicBooleanGroup.toFinsuppLinearEquiv]

@[simp]
theorem norm_dyadicStdBasis (n : ℕ) : ‖dyadicStdBasis n‖ = (1 / 2 : ℝ) ^ (n + 1) := by
  simp [DyadicBooleanGroup.norm_def]

/-- On `DyadicBooleanGroup`, inductive norm minimization leaves `dyadicStdBasis` unchanged:
`minNormBasis dyadicStdBasis = dyadicStdBasis`. -/
@[simp]
theorem minNormBasis_dyadicStdBasis : minNormBasis dyadicStdBasis = dyadicStdBasis := by
  suffices ∀ n : ℕ, minNormBasisVec dyadicStdBasis n = dyadicStdBasis n by ext n; simp [this]
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact minNormBasisVec_zero dyadicStdBasis
    | succ m =>
      obtain ⟨s₀, hs₀⟩ := (minNormBasisVec_succ_spec dyadicStdBasis m).1
      have hsub_ih : (∑ i ∈ s₀, minNormBasisVec dyadicStdBasis i.val) =
          ∑ i ∈ s₀, dyadicStdBasis i.val := Finset.sum_congr rfl fun i _ ↦ ih i.val i.isLt
      have hle : ‖minNormBasisVec dyadicStdBasis (m + 1)‖ ≤ (1 / 2 : ℝ) ^ (m + 2) := by
        simpa [norm_dyadicStdBasis] using (minNormBasisVec_succ_spec dyadicStdBasis m).2 ∅
      let idxSet : Finset ℕ := insert (m + 1) (s₀.image Fin.val)
      have hnotMem : m + 1 ∉ s₀.image Fin.val := by
        rintro hmem; rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩; exact i.isLt.ne hi
      have hsupp : (minNormBasisVec dyadicStdBasis (m + 1)).toFinsupp.support = idxSet := by
        have hvec : minNormBasisVec dyadicStdBasis (m + 1) = ∑ k ∈ idxSet, dyadicStdBasis k := by
          rw [hs₀, hsub_ih, Finset.sum_insert hnotMem,
            Finset.sum_image fun _ _ _ _ h ↦ Fin.ext h]
        rw [hvec, ← dyadicStdBasis_repr_apply]; exact support_repr_sum_finset dyadicStdBasis idxSet
      have hnorm_eq : ‖minNormBasisVec dyadicStdBasis (m + 1)‖ =
          (1 / 2 : ℝ) ^ (m + 2) + ∑ i ∈ s₀, (1 / 2 : ℝ) ^ (i.val + 1) := by
        rw [DyadicBooleanGroup.norm_def, hsupp, Finset.sum_insert hnotMem,
          Finset.sum_image fun _ _ _ _ h ↦ Fin.ext h]
      have hs₀_empty : s₀ = ∅ := by
        by_contra hne
        obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hpos : 0 < ∑ i ∈ s₀, (1 / 2 : ℝ) ^ (i.val + 1) :=
          Finset.sum_pos (fun _ _ ↦ by positivity) ⟨i₀, hi₀⟩
        linarith
      rw [hs₀, hs₀_empty, Finset.sum_empty, add_zero]

/-- The standard basis vectors `dyadicStdBasis n` converge to $0$ as $n \to \infty$. -/
theorem tendsto_dyadicStdBasis_atTop_zero : Tendsto dyadicStdBasis atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [norm_dyadicStdBasis, pow_succ']
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (1 / 2 : ℝ)

/-- Zero lies in the closure of `Set.range (minNormBasis dyadicStdBasis)`. -/
theorem zero_mem_closure_range_minNormBasis_dyadicStdBasis :
    (0 : DyadicBooleanGroup) ∈ closure (Set.range (minNormBasis dyadicStdBasis)) := by
  rw [minNormBasis_dyadicStdBasis]
  exact mem_closure_of_tendsto tendsto_dyadicStdBasis_atTop_zero
    (Filter.Eventually.of_forall fun n ↦ ⟨n, rfl⟩)

/-- `DyadicBooleanGroup` is non-discrete, providing a countably infinite non-discrete normed Boolean
topological group. -/
theorem not_discreteTopology_dyadicBooleanGroup : ¬ DiscreteTopology DyadicBooleanGroup :=
  fun _ ↦ (isBooleanBasis_range_minNormBasis dyadicStdBasis).zero_notMem
    ((isClosed_discrete (Set.range (minNormBasis dyadicStdBasis))).closure_eq ▸
      zero_mem_closure_range_minNormBasis_dyadicStdBasis)

/-- On the countably infinite non-discrete normed Boolean group `DyadicBooleanGroup`, there exists a
Cauchy sequence in $G_{=1} = \mathscr{E}'$ that does not converge to $0$, showing that the
non-eventually-constant hypothesis is essential for convergence to $0$. -/
theorem exists_cauchySeq_mem_reducedLengthEqSet_one_not_tendsto_zero :
    ∃ u : ℕ → DyadicBooleanGroup,
      (∀ k, u k ∈ reducedLengthEqSet (minNormBasis dyadicStdBasis) 1) ∧
        CauchySeq u ∧ ¬ Tendsto u atTop (𝓝 0) := by
  refine ⟨fun _ ↦ dyadicStdBasis 0, fun _ ↦ ?_, cauchySeq_const (dyadicStdBasis 0), fun htend ↦ ?_⟩
  · rw [minNormBasis_dyadicStdBasis, mem_reducedLengthEqSet_iff, reducedLength_basis_apply]
  · have hn := congrArg (‖·‖) (tendsto_nhds_unique tendsto_const_nhds htend)
    rw [norm_dyadicStdBasis, norm_zero] at hn; norm_num at hn

end Papers.arxiv_2604_07948
