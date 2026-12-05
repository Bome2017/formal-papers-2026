module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron De Clercq, Merijn Moody, Clélia de
   Mulatier, "Modeling Discrete Data with High-Order Vector Potts Models", arXiv:2606.03429
   (v1), https://arxiv.org/abs/2606.03429. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03429.LoopExpansion
public import Papers.arxiv_2606_03429.ModelRankDim

/-!
# Independent Spin Models, Weak Independence, and Cluster Expansions

This module formalizes independent $q$-state spin models, real-valued independent and weakly
independent models, self-loop-reduced loop expansions, and cluster expansions of the complex and
real partition functions from Section 3.3 (Sections 3.3.1–3.3.3) of Aaron De Clercq, Merijn Moody,
and Clélia de Mulatier, *"Modeling Discrete Data with High-Order Vector Potts Models"*
(`arXiv:2606.03429v1`).

## Main declarations

* `IsIndependentOpFamily`, `isIndependentOpFamily_iff_loopSet_eq_singleton_zero`,
  `isIndependentOpFamily_iff_linearIndependent`, `indepApproxPartitionFunction`,
  `indexedPartitionFunction_of_isIndependent`, `indexedPartitionFunction_of_isIndependent_q_two`,
  `indexedPartitionFunction_cluster_expansion`: independent operator families and complex
  cluster expansions around $Z_{\mathcal{M}}^{\mathrm{ind}}(\boldsymbol{g})$.
* `IsRealIndependentDecomp`, `isRealIndependentDecomp_iff_linearIndependent`,
  `isRealIndependentDecomp_K₀_eq_zero_of_gt_two`,
  `reducedLoopSet_eq_singleton_zero_of_isRealIndependentDecomp`, `corollary1_counterexample_q_four`,
  `isRealIndependentDecomp_iff_reducedLoopSet_of_isEmpty`,
  `isRealIndependentDecomp_iff_reducedLoopSet_and_q_two_or_empty`,
  `realIndepApproxPartitionFunction`, `realModel_partitionFunction_of_isRealIndependent`,
  `realModel_cluster_expansion_no_selfConj`, `realModel_cluster_expansion_general`:
  real-valued independent models, sharp characterizations of Corollary 1, and cluster expansions
  around $Z_{\mathcal{M}}^{\mathrm{Rind}}(\boldsymbol{g})$.
* `selfReducedLoopSet`, `realModel_selfReduced_loop_expansion`, `IsWeaklyIndependentDecomp`,
  `isWeaklyIndependentDecomp_iff_selfReducedLoopSet_eq_singleton_zero`, `selfReducedComboHom`,
  `isWeaklyIndependentDecomp_iff_injective_comboHom`, `weakIndepApproxPartitionFunction`,
  `realModel_partitionFunction_of_isWeaklyIndependent`, `realModel_weak_cluster_expansion`,
  `singleSelfDepPair_partitionFunction_q_six`: self-loop removal, weak independence, and composite
  $q = 6$ cluster expansions.

## Source correspondence

* Section 3.3.1 (`def:independent:operators`, `def:independent:model:real`, `eq:Z:Mind:q`,
  `eq:Z:cluster-expansion:complex`): `IsIndependentOpFamily`, `indepApproxPartitionFunction`,
  `indexedPartitionFunction_of_isIndependent`, `indexedPartitionFunction_cluster_expansion`.
* Section 3.3.2 (`def:strongindependent:model`, Corollary 1, `eq:Z:loop-expansion:V3:ind:q-prime`,
  `eq:Z:cluster-expansion`, `eq:Z:cluster-expansion:general`): `IsRealIndependentDecomp`,
  `reducedLoopSet_eq_singleton_zero_of_isRealIndependentDecomp`, `corollary1_counterexample_q_four`,
  `isRealIndependentDecomp_iff_reducedLoopSet_and_q_two_or_empty`,
  `realModel_partitionFunction_of_isRealIndependent`, `realModel_cluster_expansion_no_selfConj`,
  `realModel_cluster_expansion_general`.
* Section 3.3.3 (`sec:cluster:q-non-prime`, `eq:Z:loop-expansion:V4`, `eq:loop:V4`,
  `eq:Z:loop-expansion:V4:ind`, `eq:Z:cluster-expansion:V4`, `eq:Ex:Zwind:q6`):
  `selfReducedLoopSet`, `realModel_selfReduced_loop_expansion`, `IsWeaklyIndependentDecomp`,
  `selfReducedComboHom`, `weakIndepApproxPartitionFunction`,
  `realModel_partitionFunction_of_isWeaklyIndependent`, `realModel_weak_cluster_expansion`,
  `singleSelfDepPair_partitionFunction_q_six`.

## Formalization Notes

* In Section 3.3.2 (Corollary 1), the forward implication (`IsRealIndependentDecomp μ₀ μ₁`
  implies `reducedLoopSet μ₀ μ₁ = {(0, 0)}`) holds for all $q \ge 2$, and the converse holds
  whenever $q = 2$ or $\mathcal{M}_0 = \emptyset$ (in particular for all odd/prime $q$). However,
  for composite even $q > 2$ when $\mathcal{M}_0 \neq \emptyset$, the literal converse fails
  (`corollary1_counterexample_q_four` at $q = 4, n = 1, \mathcal{M}_0 = \{(2)\}$); the exact
  characterization is `isRealIndependentDecomp_iff_reducedLoopSet_and_q_two_or_empty`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2606_03429

/-! ### Section 3.3.1: Independent models and complex cluster expansions -/

/-- An indexed family of interaction vectors $\boldsymbol{\mu}_1, \dots, \boldsymbol{\mu}_K \in
(\mathbb{Z}/q\mathbb{Z})^n$ is independent if $\sum_{k=1}^K r_k \boldsymbol{\mu}_k = \boldsymbol{0}$
implies $r_k = 0$ for all $k$. -/
def IsIndependentOpFamily {q n K : ℕ} (μ : Fin K → InteractionVec q n) : Prop :=
  ∀ r : Fin K → ZMod q, (∑ k : Fin K, r k • μ k = 0) → r = 0

theorem IsIndependentOpFamily_def {q n K : ℕ} (μ : Fin K → InteractionVec q n) :
    IsIndependentOpFamily μ ↔ ∀ r : Fin K → ZMod q, (∑ k : Fin K, r k • μ k = 0) → r = 0 :=
  Iff.rfl

/-- An operator family $\boldsymbol{\mu}_1, \dots, \boldsymbol{\mu}_K$ is independent if and only if
its loop set contains only the null vector: $\mathcal{L}_q(\mathcal{M}) = \{\boldsymbol{0}\}$. -/
theorem isIndependentOpFamily_iff_loopSet_eq_singleton_zero {q n K : ℕ} [NeZero q]
    (μ : Fin K → InteractionVec q n) :
    IsIndependentOpFamily μ ↔ loopSet μ = {0} := by
  refine ⟨fun h ↦ ?_, fun h r hr ↦ ?_⟩
  · ext ℓ; rw [mem_loopSet_iff, Finset.mem_singleton]; exact ⟨h ℓ, by rintro rfl; simp⟩
  · have hmem : r ∈ loopSet μ := (mem_loopSet_iff μ r).mpr hr
    rwa [h, Finset.mem_singleton] at hmem

/-- `IsIndependentOpFamily μ` is equivalent to `LinearIndependent (ZMod q) μ`. -/
theorem isIndependentOpFamily_iff_linearIndependent {q n K : ℕ}
    (μ : Fin K → InteractionVec q n) :
    IsIndependentOpFamily μ ↔ LinearIndependent (ZMod q) μ := by
  rw [IsIndependentOpFamily_def, Fintype.linearIndependent_iff]; simp [funext_iff]

/-- For an injective indexing $\boldsymbol{\mu} : \mathrm{Fin}\,K \to (\mathbb{Z}/q\mathbb{Z})^n$,
`IsIndependentOpFamily μ` coincides with `IsIndependentOpSet` on its image. -/
theorem isIndependentOpFamily_iff_isIndependentOpSet_image {q n K : ℕ}
    {μ : Fin K → InteractionVec q n} (hinj : Function.Injective μ) :
    IsIndependentOpFamily μ ↔ IsIndependentOpSet (Finset.univ.image μ) := by
  rw [isIndependentOpFamily_iff_linearIndependent, IsIndependentOpSet_def]
  let e : Fin K ≃ (Finset.univ.image μ) :=
    Equiv.ofBijective (fun k ↦ ⟨μ k, Finset.mem_image_of_mem μ (Finset.mem_univ k)⟩)
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        rcases Finset.mem_image.mp hy with ⟨k, _, hk⟩; exact ⟨k, Subtype.ext hk⟩⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : LinearIndependent (ZMod q) (fun x : Finset.univ.image μ ↦ (μ (e.symm x))) :=
      h.comp e.symm e.symm.injective
    have hfun : (fun x : Finset.univ.image μ ↦ μ (e.symm x)) =
        fun x : Finset.univ.image μ ↦ (x : InteractionVec q n) :=
      funext fun x ↦ congrArg Subtype.val (e.apply_symm_apply x)
    rw [← hfun]; exact h'
  · exact h.comp e e.injective

/-- The independent-model approximation $Z_{\mathcal{M}}^{\mathrm{ind}}(\boldsymbol{g}) =
q^n \prod_{k=1}^K c_0(g_k)$ to the complex partition function. -/
noncomputable def indepApproxPartitionFunction {q n K : ℕ} (g : Fin K → ℂ) : ℂ :=
  (q : ℂ) ^ n * ∏ k : Fin K, eulerCoeff q 0 (g k)

theorem indepApproxPartitionFunction_def {q n K : ℕ} (g : Fin K → ℂ) :
    indepApproxPartitionFunction (q := q) (n := n) g =
      (q : ℂ) ^ n * ∏ k : Fin K, eulerCoeff q 0 (g k) := by rfl

/-- Partition function of an independent $q$-state spin model:
$Z_{\mathcal{M}_{\mathrm{ind}}}(\boldsymbol{g}) = q^n \prod_{k=1}^K c_0(g_k)$. -/
theorem indexedPartitionFunction_of_isIndependent {q n K : ℕ} [NeZero q]
    {μ : Fin K → InteractionVec q n} (hμ : IsIndependentOpFamily μ) (g : Fin K → ℂ) :
    indexedPartitionFunction μ g = (q : ℂ) ^ n * ∏ k : Fin K, eulerCoeff q 0 (g k) := by
  rw [indexedPartitionFunction_loop_expansion,
    (isIndependentOpFamily_iff_loopSet_eq_singleton_zero μ).mp hμ, Finset.sum_singleton]
  simp only [Pi.zero_apply, ZMod.val_zero]

/-- Partition function of an independent binary ($q = 2$) spin model:
$Z_{\mathcal{M}_{\mathrm{ind}}}(\boldsymbol{g}) = 2^n \prod_{k=1}^K \cosh(g_k)$. -/
theorem indexedPartitionFunction_of_isIndependent_q_two {n K : ℕ}
    {μ : Fin K → InteractionVec 2 n} (hμ : IsIndependentOpFamily μ) (g : Fin K → ℂ) :
    indexedPartitionFunction μ g = (2 : ℂ) ^ n * ∏ k : Fin K, Complex.cosh (g k) := by
  rw [indexedPartitionFunction_of_isIndependent hμ g]; simp

private theorem cluster_sum_factor {α : Type*} [DecidableEq α] (s : Finset α) {z₀ : α}
    (hz₀ : z₀ ∈ s) (q_pow P₀ : ℂ) (F G : α → ℂ) (hF₀ : F z₀ = P₀)
    (hFG : ∀ x ∈ s.erase z₀, P₀ * G x = F x) :
    q_pow * (∑ x ∈ s, F x) = (q_pow * P₀) * (1 + ∑ x ∈ s.erase z₀, G x) := by
  rw [← Finset.add_sum_erase _ _ hz₀, hF₀, mul_add, mul_add, mul_one, mul_assoc]
  refine congrArg (q_pow * P₀ + ·) (congrArg (q_pow * ·) ?_)
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x hx ↦ (hFG x hx).symm

/-- Cluster expansion of the complex partition function of a $q$-state spin model around the
independent-model partition function $Z_{\mathcal{M}}^{\mathrm{ind}}(\boldsymbol{g})$. -/
theorem indexedPartitionFunction_cluster_expansion {q n K : ℕ} [NeZero q]
    (μ : Fin K → InteractionVec q n) (g : Fin K → ℂ)
    (hg : ∀ k : Fin K, eulerCoeff q 0 (g k) ≠ 0) :
    indexedPartitionFunction μ g = indepApproxPartitionFunction (q := q) (n := n) g *
      (1 + ∑ ℓ ∈ (loopSet μ).erase 0,
        ∏ k : Fin K, (eulerCoeff q (ℓ k).val (g k) / eulerCoeff q 0 (g k))) := by
  rw [indexedPartitionFunction_loop_expansion, indepApproxPartitionFunction_def]
  refine cluster_sum_factor (loopSet μ) (zero_mem_loopSet μ) ((q : ℂ) ^ n)
    (∏ k : Fin K, eulerCoeff q 0 (g k)) _ _ (by simp) fun ℓ _ ↦ ?_
  rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun k _ ↦ mul_div_cancel₀ _ (hg k)

/-! ### Section 3.3.2: Real-valued independent models and Corollary 1 -/

/-- A decomposed real-valued spin model $\mathcal{M} = \mathcal{M}_0 \cup \mathcal{M}_1 \cup
\mathcal{M}_1^*$ is independent if the combined family $\mathcal{M}_0 \cup \mathcal{M}_1$ is
linearly independent over $\mathbb{Z}/q\mathbb{Z}$. -/
def IsRealIndependentDecomp {q n K₀ K₁ : ℕ}
    (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n) : Prop :=
  ∀ (r₀ : Fin K₀ → ZMod q) (r₁ : Fin K₁ → ZMod q),
    (∑ i : Fin K₀, r₀ i • μ₀ i) + (∑ j : Fin K₁, r₁ j • μ₁ j) = 0 → r₀ = 0 ∧ r₁ = 0

theorem IsRealIndependentDecomp_def {q n K₀ K₁ : ℕ}
    (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n) :
    IsRealIndependentDecomp μ₀ μ₁ ↔
      ∀ (r₀ : Fin K₀ → ZMod q) (r₁ : Fin K₁ → ZMod q),
        (∑ i : Fin K₀, r₀ i • μ₀ i) + (∑ j : Fin K₁, r₁ j • μ₁ j) = 0 → r₀ = 0 ∧ r₁ = 0 :=
  Iff.rfl

/-- `IsRealIndependentDecomp μ₀ μ₁` is equivalent to linear independence of
`Sum.elim μ₀ μ₁ : Fin K₀ ⊕ Fin K₁ → InteractionVec q n` over $\mathbb{Z}/q\mathbb{Z}$. -/
theorem isRealIndependentDecomp_iff_linearIndependent {q n K₀ K₁ : ℕ}
    (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n) :
    IsRealIndependentDecomp μ₀ μ₁ ↔ LinearIndependent (ZMod q) (Sum.elim μ₀ μ₁) := by
  rw [IsRealIndependentDecomp_def, Fintype.linearIndependent_iff]
  refine ⟨fun h g hg ↦ ?_, fun h r₀ r₁ hr ↦ ?_⟩
  · rw [Fintype.sum_sum_type] at hg
    have h0 := h (fun i ↦ g (Sum.inl i)) (fun j ↦ g (Sum.inr j)) hg
    rintro (i | j)
    · exact congrFun h0.1 i
    · exact congrFun h0.2 j
  · let g : Fin K₀ ⊕ Fin K₁ → ZMod q := Sum.elim r₀ r₁
    have hg : (∑ x : Fin K₀ ⊕ Fin K₁, g x • Sum.elim μ₀ μ₁ x) = 0 := by
      rw [Fintype.sum_sum_type]; exact hr
    exact ⟨funext fun i ↦ h g hg (Sum.inl i), funext fun j ↦ h g hg (Sum.inr j)⟩

/-- For $q > 2$, any self-conjugate interaction vector $-\boldsymbol{\mu} = \boldsymbol{\mu}$
satisfies $2\boldsymbol{\mu} = \boldsymbol{0}$ with $2 \neq 0$ in $\mathbb{Z}/q\mathbb{Z}$. -/
theorem not_isIndependent_of_selfConj_gt_two {q n : ℕ} (hq : 2 < q)
    {μ : InteractionVec q n} (hμ : -μ = μ) :
    (2 : ZMod q) ≠ 0 ∧ (2 : ZMod q) • μ = 0 := by
  have : NeZero q := ⟨by omega⟩
  have h2ne : (2 : ZMod q) ≠ 0 := fun h0 ↦ by
    have hval : ((2 : ℕ) : ZMod q).val = 0 := by
      change (2 : ZMod q).val = 0; rw [h0, ZMod.val_zero]
    rw [ZMod.val_natCast_of_lt hq] at hval; omega
  refine ⟨h2ne, ?_⟩
  ext j; simp only [Pi.smul_apply, smul_eq_mul, two_mul, Pi.zero_apply]
  have hj : -μ j = μ j := congrFun hμ j
  calc μ j + μ j = -μ j + μ j := by nth_rw 1 [← hj]
    _ = 0 := neg_add_cancel (μ j)

/-- For $q > 2$, any real-valued independent decomposed model must have $\mathcal{M}_0 = \emptyset$
($K_0 = 0$). -/
theorem isRealIndependentDecomp_K₀_eq_zero_of_gt_two {q n K₀ K₁ : ℕ} (hq : 2 < q)
    {μ₀ : Fin K₀ → InteractionVec q n} {μ₁ : Fin K₁ → InteractionVec q n}
    (hμ₀ : ∀ i : Fin K₀, -μ₀ i = μ₀ i) (hind : IsRealIndependentDecomp μ₀ μ₁) :
    K₀ = 0 := by
  by_contra hK₀
  let i₀ : Fin K₀ := ⟨0, Nat.pos_of_ne_zero hK₀⟩
  rcases not_isIndependent_of_selfConj_gt_two hq (hμ₀ i₀) with ⟨h2ne, h2mu⟩
  have : NeZero q := ⟨by omega⟩
  let r₀ : Fin K₀ → ZMod q := Pi.single i₀ 2
  have hsum :
      (∑ i : Fin K₀, r₀ i • μ₀ i) + (∑ j : Fin K₁, (0 : Fin K₁ → ZMod q) j • μ₁ j) = 0 := by
    rw [Finset.sum_eq_single i₀]
    · simp [r₀, h2mu]
    · intro i _ hi; simp [r₀, Pi.single_eq_of_ne hi]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  have h20 : r₀ i₀ = 0 := congrFun (hind r₀ 0 hsum).1 i₀
  simp only [r₀, Pi.single_eq_same] at h20; exact h2ne h20

/-- Every real-valued independent decomposed model has trivial reduced loop set
$\mathcal{L}_q^{cc}(\mathcal{M}_0, \mathcal{M}_1) = \{(\boldsymbol{0}, \boldsymbol{0})\}$. -/
theorem reducedLoopSet_eq_singleton_zero_of_isRealIndependentDecomp {q n K₀ K₁ : ℕ} [NeZero q]
    {μ₀ : Fin K₀ → InteractionVec q n} {μ₁ : Fin K₁ → InteractionVec q n}
    (hq : 2 ≤ q) (hind : IsRealIndependentDecomp μ₀ μ₁) :
    reducedLoopSet μ₀ μ₁ = {(0, 0)} := by
  ext ⟨ℓ₀, ℓ₁⟩; rw [mem_reducedLoopSet_iff, Finset.mem_singleton, Prod.mk.injEq]
  refine ⟨fun hsum ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  have hcast :
      (∑ i : Fin K₀, ((ℓ₀ i).val : ZMod q) • μ₀ i) + (∑ j : Fin K₁, ℓ₁ j • μ₁ j) = 0 := by
    have h0 : (∑ i : Fin K₀, ((ℓ₀ i).val : ZMod q) • μ₀ i) = ∑ i : Fin K₀, (ℓ₀ i).val • μ₀ i :=
      Finset.sum_congr rfl fun i _ ↦ by ext k; simp
    rw [h0]; exact hsum
  rcases hind (fun i ↦ ((ℓ₀ i).val : ZMod q)) ℓ₁ hcast with ⟨h0, h1⟩
  refine ⟨?_, h1⟩
  ext i
  have hi := congrArg ZMod.val (congrFun h0 i)
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (ZMod.val_lt (ℓ₀ i)) hq), Pi.zero_apply,
    ZMod.val_zero] at hi
  exact (ZMod.val_eq_zero (ℓ₀ i)).mp hi

private theorem zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [left; right] <;> rfl

/-- Counterexample showing that triviality of the reduced loop set does not imply linear
independence for even $q > 2$ when $\mathcal{M}_0 \neq \emptyset$: for $q = 4, n = 1, K_0 = 1,
K_1 = 0$, and $\boldsymbol{\mu}_0(0) = (2) \in (\mathbb{Z}/4\mathbb{Z})^1$, the reduced loop set is
$\mathcal{L}_4^{cc}(\mathcal{M}_0, \emptyset) = \{(\boldsymbol{0}, \boldsymbol{0})\}$, yet
$\mathcal{M}_0 \cup \mathcal{M}_1$ is not linearly independent over $\mathbb{Z}/4\mathbb{Z}$. -/
theorem corollary1_counterexample_q_four :
    let μ₀ : Fin 1 → InteractionVec 4 1 := fun _ ↦ ![2]
    let μ₁ : Fin 0 → InteractionVec 4 1 := Fin.elim0
    (∀ i, μ₀ i ≠ 0 ∧ -μ₀ i = μ₀ i) ∧
      reducedLoopSet μ₀ μ₁ = {(0, 0)} ∧ ¬IsRealIndependentDecomp μ₀ μ₁ := by
  intro μ₀ μ₁; refine ⟨fun i ↦ ⟨fun h ↦ ?_, by ext j; fin_cases j; decide⟩, ?_, fun hind ↦ ?_⟩
  · have h0 : μ₀ i 0 = 0 := congrFun h 0; revert h0; decide
  · ext ⟨ℓ₀, ℓ₁⟩; rw [mem_reducedLoopSet_iff, Finset.mem_singleton, Prod.mk.injEq]
    have hℓ₁ : ℓ₁ = 0 := funext fun j ↦ Fin.elim0 j
    simp only [hℓ₁, and_true, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
    refine ⟨fun h ↦ ?_, by rintro rfl; rfl⟩
    ext i; fin_cases i
    rcases zmod_two_eq_zero_or_one (ℓ₀ 0) with h0 | h1
    · exact h0
    · exfalso; rw [h1] at h
      have hval : ((1 : ZMod 2).val • μ₀ 0) 0 = 0 := congrFun h 0
      revert hval; decide
  · have := isRealIndependentDecomp_K₀_eq_zero_of_gt_two (q := 4) (by omega)
      (fun i ↦ by ext j; fin_cases j; decide) hind
    omega

/-- When $\mathcal{M}_0 = \emptyset$ ($K_0 = 0$), a decomposed real-valued model is independent if
and only if its reduced loop set is $\mathcal{L}_q^{cc}(\emptyset, \mathcal{M}_1) =
\{(\boldsymbol{0}, \boldsymbol{0})\}$. -/
theorem isRealIndependentDecomp_iff_reducedLoopSet_of_isEmpty {q n K₀ K₁ : ℕ} [NeZero q]
    [IsEmpty (Fin K₀)] (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n) :
    IsRealIndependentDecomp μ₀ μ₁ ↔ reducedLoopSet μ₀ μ₁ = {(0, 0)} := by
  refine ⟨fun hind ↦ ?_, fun hred r₀ r₁ hsum ↦ ⟨Subsingleton.elim _ _, ?_⟩⟩
  · ext ⟨ℓ₀, ℓ₁⟩; rw [mem_reducedLoopSet_iff, Finset.mem_singleton, Prod.mk.injEq]
    have hℓ₀ : ℓ₀ = 0 := Subsingleton.elim _ _
    simp only [hℓ₀, true_and, Fintype.sum_empty, zero_add]
    exact ⟨fun h ↦ (hind 0 ℓ₁ (by simpa using h)).2, by rintro rfl; simp⟩
  · have hmem : ((0 : Fin K₀ → ZMod 2), r₁) ∈ reducedLoopSet μ₀ μ₁ := by
      rw [mem_reducedLoopSet_iff]; simpa [Fintype.sum_empty] using hsum
    rw [hred, Finset.mem_singleton, Prod.mk.injEq] at hmem; exact hmem.2

/-- Sharp characterization of real-valued independent decomposed models for all $q \ge 2$:
assuming every $\boldsymbol{\mu}_{0,i} \in \mathcal{M}_0$ is self-conjugate,
`IsRealIndependentDecomp μ₀ μ₁` holds if and only if
`reducedLoopSet μ₀ μ₁ = {(0, 0)}` and `(q = 2 ∨ K₀ = 0)`. -/
theorem isRealIndependentDecomp_iff_reducedLoopSet_and_q_two_or_empty {q n K₀ K₁ : ℕ} [NeZero q]
    (hq : 2 ≤ q) (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n)
    (hμ₀ : ∀ i : Fin K₀, -μ₀ i = μ₀ i) :
    IsRealIndependentDecomp μ₀ μ₁ ↔
      reducedLoopSet μ₀ μ₁ = {(0, 0)} ∧ (q = 2 ∨ K₀ = 0) := by
  refine ⟨fun hind ↦ ⟨reducedLoopSet_eq_singleton_zero_of_isRealIndependentDecomp hq hind, ?_⟩, ?_⟩
  · rcases eq_or_lt_of_le hq with rfl | hgt
    · left; rfl
    · right; exact isRealIndependentDecomp_K₀_eq_zero_of_gt_two hgt hμ₀ hind
  · rintro ⟨hred, rfl | hK₀⟩
    · intro r₀ r₁ hsum
      have hmem : (r₀, r₁) ∈ reducedLoopSet μ₀ μ₁ := by
        rw [mem_reducedLoopSet_iff]
        have h0 : (∑ i : Fin K₀, (r₀ i).val • μ₀ i) = ∑ i : Fin K₀, r₀ i • μ₀ i :=
          Finset.sum_congr rfl fun i _ ↦ by ext k; simp
        rw [h0]; exact hsum
      rwa [hred, Finset.mem_singleton, Prod.mk.injEq] at hmem
    · subst hK₀; exact (isRealIndependentDecomp_iff_reducedLoopSet_of_isEmpty μ₀ μ₁).mpr hred

/-- The real-valued independent-model approximation
$Z_{\mathcal{M}}^{\mathrm{Rind}}(\boldsymbol{g}_1) =
q^n \prod_{j=1}^{K_1} \sum_{m=0}^{q-1} \|c_m(g_{1,j})\|^2$. -/
noncomputable def realIndepApproxPartitionFunction {q n K₁ : ℕ} [NeZero q]
    (g₁ : Fin K₁ → ℂ) : ℂ :=
  (q : ℂ) ^ n * ∏ j : Fin K₁, ∑ m : ZMod q, ((‖eulerCoeff q m.val (g₁ j)‖ ^ 2 : ℝ) : ℂ)

theorem realIndepApproxPartitionFunction_def {q n K₁ : ℕ} [NeZero q] (g₁ : Fin K₁ → ℂ) :
    realIndepApproxPartitionFunction (q := q) (n := n) g₁ =
      (q : ℂ) ^ n * ∏ j : Fin K₁, ∑ m : ZMod q, ((‖eulerCoeff q m.val (g₁ j)‖ ^ 2 : ℝ) : ℂ) := by
  rfl

theorem realIndepApproxPartitionFunction_eq_prod_coeffB_zero {q n K₁ : ℕ} [NeZero q]
    (g₁ : Fin K₁ → ℂ) :
    realIndepApproxPartitionFunction (q := q) (n := n) g₁ =
      (q : ℂ) ^ n * ∏ j : Fin K₁, coeffB q 0 (g₁ j) := by
  unfold realIndepApproxPartitionFunction; congr 1
  exact Finset.prod_congr rfl fun j _ ↦ (coeffB_zero_eq_sum_normSq (g₁ j)).symm

/-- Partition function of a real-valued independent $q$-state spin model for $q > 2$:
$Z_{\mathcal{M}_{\mathrm{Rind}}}(\boldsymbol{g}) =
q^n \prod_{j=1}^{K_1} \left[\sum_{m=0}^{q-1} \|c_m(g_{1,j})\|^2\right]$. -/
theorem realModel_partitionFunction_of_isRealIndependent {q n K₀ K₁ : ℕ} [NeZero q]
    (hq : 2 < q) {μ₀ : Fin K₀ → InteractionVec q n} {μ₁ : Fin K₁ → InteractionVec q n}
    (hμ₀ : ∀ i : Fin K₀, -μ₀ i = μ₀ i) (hind : IsRealIndependentDecomp μ₀ μ₁)
    (g₀ : Fin K₀ → ℂ) (g₁ : Fin K₁ → ℂ) :
    decomposedPartitionFunction μ₀ μ₁ g₀ g₁ =
      realIndepApproxPartitionFunction (q := q) (n := n) g₁ := by
  have hK₀ : K₀ = 0 := isRealIndependentDecomp_K₀_eq_zero_of_gt_two hq hμ₀ hind
  subst hK₀
  rw [realModel_reduced_loop_expansion μ₀ μ₁ hμ₀ g₀ g₁,
    reducedLoopSet_eq_singleton_zero_of_isRealIndependentDecomp (by omega) hind,
    Finset.sum_singleton, Fintype.prod_empty, one_mul,
    realIndepApproxPartitionFunction_eq_prod_coeffB_zero]; rfl

/-- Cluster expansion of the partition function of a real-valued $q$-state spin model with
$\mathcal{M}_0 = \emptyset$ ($\mathcal{M} = \mathcal{M}_1 \cup \mathcal{M}_1^*$). -/
theorem realModel_cluster_expansion_no_selfConj {q n K₁ : ℕ} [NeZero q]
    (μ₁ : Fin K₁ → InteractionVec q n) (g₁ : Fin K₁ → ℂ)
    (hg₁ : ∀ j : Fin K₁, coeffB q 0 (g₁ j) ≠ 0) :
    decomposedPartitionFunction (Fin.elim0 : Fin 0 → InteractionVec q n) μ₁ Fin.elim0 g₁ =
      realIndepApproxPartitionFunction (q := q) (n := n) g₁ *
        (1 + ∑ ℓ₁ ∈ (loopSet μ₁).erase 0,
          ∏ j : Fin K₁, (coeffB q (ℓ₁ j) (g₁ j) / coeffB q 0 (g₁ j))) := by
  rw [realModel_reduced_loop_expansion (Fin.elim0 : Fin 0 → InteractionVec q n) μ₁
    (fun i ↦ Fin.elim0 i) Fin.elim0 g₁]
  have hbij : (∑ p ∈ reducedLoopSet (Fin.elim0 : Fin 0 → InteractionVec q n) μ₁,
      (∏ i : Fin 0, coeffA q (p.1 i) (Fin.elim0 i)) * (∏ j : Fin K₁, coeffB q (p.2 j) (g₁ j))) =
      ∑ ℓ₁ ∈ loopSet μ₁, ∏ j : Fin K₁, coeffB q (ℓ₁ j) (g₁ j) :=
    Finset.sum_bij (fun p _ ↦ p.2)
      (fun p hp ↦ by rw [mem_reducedLoopSet_iff] at hp; rw [mem_loopSet_iff]; simpa using hp)
      (fun _ _ _ _ h ↦ Prod.ext (Subsingleton.elim _ _) h)
      (fun ℓ₁ hℓ₁ ↦ ⟨(0, ℓ₁), by
        rw [mem_reducedLoopSet_iff]; rw [mem_loopSet_iff] at hℓ₁; simpa using hℓ₁, rfl⟩)
      (fun _ _ ↦ by simp)
  rw [hbij, realIndepApproxPartitionFunction_eq_prod_coeffB_zero]
  refine cluster_sum_factor (loopSet μ₁) (zero_mem_loopSet μ₁) ((q : ℂ) ^ n)
    (∏ j : Fin K₁, coeffB q 0 (g₁ j)) _ _ (by simp) fun ℓ₁ _ ↦ ?_
  rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ mul_div_cancel₀ _ (hg₁ j)

/-- General cluster expansion of a decomposed real-valued $q$-state spin model
$\mathcal{M} = \mathcal{M}_0 \cup \mathcal{M}_1 \cup \mathcal{M}_1^*$. -/
theorem realModel_cluster_expansion_general {q n K₀ K₁ : ℕ} [NeZero q]
    (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n)
    (hμ₀ : ∀ i : Fin K₀, -μ₀ i = μ₀ i) (g₀ : Fin K₀ → ℂ) (g₁ : Fin K₁ → ℂ)
    (hg₀ : ∀ i : Fin K₀, coeffA q 0 (g₀ i) ≠ 0)
    (hg₁ : ∀ j : Fin K₁, coeffB q 0 (g₁ j) ≠ 0) :
    decomposedPartitionFunction μ₀ μ₁ g₀ g₁ =
      (indepApproxPartitionFunction (q := 2) (n := n) g₀ / (2 : ℂ) ^ n) *
        realIndepApproxPartitionFunction (q := q) (n := n) g₁ *
        (1 + ∑ p ∈ (reducedLoopSet μ₀ μ₁).erase (0, 0),
          (∏ i : Fin K₀, (coeffA q (p.1 i) (g₀ i) / coeffA q 0 (g₀ i))) *
            (∏ j : Fin K₁, (coeffB q (p.2 j) (g₁ j) / coeffB q 0 (g₁ j)))) := by
  have h2pow : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hind0 : indepApproxPartitionFunction (q := 2) (n := n) g₀ / (2 : ℂ) ^ n =
      ∏ i : Fin K₀, coeffA q 0 (g₀ i) := by
    rw [indepApproxPartitionFunction_def, Nat.cast_ofNat, mul_div_cancel_left₀ _ h2pow]; simp
  rw [hind0, realIndepApproxPartitionFunction_eq_prod_coeffB_zero,
    realModel_reduced_loop_expansion μ₀ μ₁ hμ₀ g₀ g₁]
  have hfactor :
      (∏ i : Fin K₀, coeffA q 0 (g₀ i)) * ((q : ℂ) ^ n * ∏ j : Fin K₁, coeffB q 0 (g₁ j)) =
        (q : ℂ) ^ n * ((∏ i : Fin K₀, coeffA q 0 (g₀ i)) * ∏ j : Fin K₁, coeffB q 0 (g₁ j)) := by
    ring
  rw [hfactor]
  refine cluster_sum_factor (reducedLoopSet μ₀ μ₁) (zero_mem_reducedLoopSet μ₀ μ₁) ((q : ℂ) ^ n)
    ((∏ i : Fin K₀, coeffA q 0 (g₀ i)) * ∏ j : Fin K₁, coeffB q 0 (g₁ j)) _ _ (by simp)
    fun p _ ↦ ?_
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact congr_arg₂ (· * ·)
    (Finset.prod_congr rfl fun i _ ↦ mul_div_cancel₀ _ (hg₀ i))
    (Finset.prod_congr rfl fun j _ ↦ mul_div_cancel₀ _ (hg₁ j))

/-! ### Section 3.3.3: Composite-$q$ self-loops and weakly independent models -/

/-- The self-loop-reduced loop set $\mathcal{L}_q^{cc,s}(\mathcal{M}_0, \mathcal{M}_1)$ where
$\eta_j = \mathrm{opOrder}(\boldsymbol{\mu}_{1,j})$. -/
noncomputable def selfReducedLoopSet {q n K₀ K₁ : ℕ} [NeZero q]
    (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n) :
    Finset ((Fin K₀ → ZMod 2) × ((j : Fin K₁) → ZMod (opOrder (μ₁ j)))) :=
  Finset.univ.filter fun p ↦
    (∑ i : Fin K₀, (p.1 i).val • μ₀ i) + (∑ j : Fin K₁, (p.2 j).val • μ₁ j) = 0

theorem selfReducedLoopSet_def {q n K₀ K₁ : ℕ} [NeZero q]
    (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n) :
    selfReducedLoopSet μ₀ μ₁ = Finset.univ.filter fun p ↦
      (∑ i : Fin K₀, (p.1 i).val • μ₀ i) + (∑ j : Fin K₁, (p.2 j).val • μ₁ j) = 0 := by rfl

@[simp] theorem mem_selfReducedLoopSet_iff {q n K₀ K₁ : ℕ} [NeZero q]
    (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n)
    (p : (Fin K₀ → ZMod 2) × ((j : Fin K₁) → ZMod (opOrder (μ₁ j)))) :
    p ∈ selfReducedLoopSet μ₀ μ₁ ↔
      (∑ i : Fin K₀, (p.1 i).val • μ₀ i) + (∑ j : Fin K₁, (p.2 j).val • μ₁ j) = 0 := by
  simp [selfReducedLoopSet]

theorem zero_mem_selfReducedLoopSet {q n K₀ K₁ : ℕ} [NeZero q]
    (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n) :
    ((0 : Fin K₀ → ZMod 2), (0 : (j : Fin K₁) → ZMod (opOrder (μ₁ j)))) ∈
      selfReducedLoopSet μ₀ μ₁ := by simp [selfReducedLoopSet]

/-- Loop expansion of the partition function of a real-valued $q$-state spin model without trivial
complex-conjugate loops and without self-loops. -/
theorem realModel_selfReduced_loop_expansion {q n K₀ K₁ : ℕ} [NeZero q]
    (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n)
    (hμ₀ : ∀ i : Fin K₀, -μ₀ i = μ₀ i) (g₀ : Fin K₀ → ℂ) (g₁ : Fin K₁ → ℂ) :
    decomposedPartitionFunction μ₀ μ₁ g₀ g₁ = (q : ℂ) ^ n * ∑ p ∈ selfReducedLoopSet μ₀ μ₁,
      (∏ i : Fin K₀, coeffA q (p.1 i) (g₀ i)) *
        (∏ j : Fin K₁, coeffC q (opOrder (μ₁ j)) (p.2 j).val (g₁ j)) := by
  rw [decomposedPartitionFunction_def, selfReducedLoopSet_def]
  rw [← sum_prod_spinOp_loop_expansion (ι := fun j ↦ ZMod (opOrder (μ₁ j))) μ₀
    (fun i r ↦ coeffA q r (g₀ i))
    (fun j (r : ZMod (opOrder (μ₁ j))) ↦ coeffC q (opOrder (μ₁ j)) r.val (g₁ j))
    (fun j (r : ZMod (opOrder (μ₁ j))) ↦ r.val • μ₁ j)]
  refine Finset.sum_congr rfl fun α _ ↦ congr_arg₂ (· * ·)
    (Finset.prod_congr rfl fun i _ ↦ exp_selfConj_spinOp_eq_sum_coeffA (g₀ i) (hμ₀ i) α)
    (Finset.prod_congr rfl fun j _ ↦ exp_conjPair_spinOp_eq_sum_coeffC_zmod (g₁ j) (μ₁ j) α)

/-- A decomposed real-valued spin model $\mathcal{M} = \mathcal{M}_0 \cup \mathcal{M}_1 \cup
\mathcal{M}_1^*$ is weakly independent if
$\mathcal{L}_q^{cc,s}(\mathcal{M}_0, \mathcal{M}_1) = \{(\boldsymbol{0}, \boldsymbol{0})\}$. -/
def IsWeaklyIndependentDecomp {q n K₀ K₁ : ℕ}
    (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n) : Prop :=
  ∀ (ℓ₀ : Fin K₀ → ZMod 2) (ℓ₁ : (j : Fin K₁) → ZMod (opOrder (μ₁ j))),
    (∑ i : Fin K₀, (ℓ₀ i).val • μ₀ i) + (∑ j : Fin K₁, (ℓ₁ j).val • μ₁ j) = 0 →
      ℓ₀ = 0 ∧ ℓ₁ = 0

theorem IsWeaklyIndependentDecomp_def {q n K₀ K₁ : ℕ}
    (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n) :
    IsWeaklyIndependentDecomp μ₀ μ₁ ↔
      ∀ (ℓ₀ : Fin K₀ → ZMod 2) (ℓ₁ : (j : Fin K₁) → ZMod (opOrder (μ₁ j))),
        (∑ i : Fin K₀, (ℓ₀ i).val • μ₀ i) + (∑ j : Fin K₁, (ℓ₁ j).val • μ₁ j) = 0 →
          ℓ₀ = 0 ∧ ℓ₁ = 0 := Iff.rfl

/-- A decomposed real-valued model is weakly independent if and only if its self-loop-reduced loop
set contains only the empty loop. -/
theorem isWeaklyIndependentDecomp_iff_selfReducedLoopSet_eq_singleton_zero
    {q n K₀ K₁ : ℕ} [NeZero q]
    (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n) :
    IsWeaklyIndependentDecomp μ₀ μ₁ ↔ selfReducedLoopSet μ₀ μ₁ = {(0, 0)} := by
  refine ⟨fun h ↦ ?_, fun h ℓ₀ ℓ₁ hsum ↦ ?_⟩
  · ext ⟨ℓ₀, ℓ₁⟩; rw [mem_selfReducedLoopSet_iff, Finset.mem_singleton, Prod.mk.injEq]
    exact ⟨h ℓ₀ ℓ₁, by rintro ⟨rfl, rfl⟩; simp⟩
  · have hmem : (ℓ₀, ℓ₁) ∈ selfReducedLoopSet μ₀ μ₁ :=
      (mem_selfReducedLoopSet_iff μ₀ μ₁ (ℓ₀, ℓ₁)).mpr hsum
    rwa [h, Finset.mem_singleton, Prod.mk.injEq] at hmem

private theorem zmod_val_add_nsmul_eq {q n m : ℕ} [NeZero m] {ν : InteractionVec q n}
    (hν : m • ν = 0) (a b : ZMod m) :
    (a + b).val • ν = a.val • ν + b.val • ν := by
  rw [ZMod.val_add, ← add_nsmul]
  have hdiv : (a.val + b.val) % m + m * ((a.val + b.val) / m) = a.val + b.val :=
    Nat.mod_add_div (a.val + b.val) m
  nth_rw 2 [← hdiv]; rw [add_nsmul, mul_comm m _, mul_nsmul', hν, smul_zero, add_zero]

/-- The additive group homomorphism
$(\mathbb{Z}/2\mathbb{Z})^{K_0} \times \prod_{j=1}^{K_1} (\mathbb{Z}/\eta_j\mathbb{Z}) \to
(\mathbb{Z}/q\mathbb{Z})^n$ mapping $(\boldsymbol{\ell}_0, \boldsymbol{\ell}_1)$ to
$\sum_i \ell_{0,i}\boldsymbol{\mu}_{0,i} + \sum_j \ell_{1,j}\boldsymbol{\mu}_{1,j}$. -/
noncomputable def selfReducedComboHom {q n K₀ K₁ : ℕ} [NeZero q]
    (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n)
    (hμ₀ : ∀ i : Fin K₀, -μ₀ i = μ₀ i) :
    ((Fin K₀ → ZMod 2) × ((j : Fin K₁) → ZMod (opOrder (μ₁ j)))) →+ InteractionVec q n where
  toFun p := (∑ i : Fin K₀, (p.1 i).val • μ₀ i) + (∑ j : Fin K₁, (p.2 j).val • μ₁ j)
  map_zero' := by simp
  map_add' p₁ p₂ := by
    have h2 : ∀ i : Fin K₀, 2 • μ₀ i = 0 := fun i ↦ by
      rw [two_nsmul, ← sub_neg_eq_add, hμ₀ i, sub_self]
    have h0 : (∑ i : Fin K₀, (p₁.1 i + p₂.1 i).val • μ₀ i) =
        (∑ i : Fin K₀, (p₁.1 i).val • μ₀ i) + (∑ i : Fin K₀, (p₂.1 i).val • μ₀ i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ zmod_val_add_nsmul_eq (h2 i) (p₁.1 i) (p₂.1 i)
    have h1 : (∑ j : Fin K₁, (p₁.2 j + p₂.2 j).val • μ₁ j) =
        (∑ j : Fin K₁, (p₁.2 j).val • μ₁ j) + (∑ j : Fin K₁, (p₂.2 j).val • μ₁ j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦
        zmod_val_add_nsmul_eq (opOrder_nsmul_eq_zero (μ₁ j)) (p₁.2 j) (p₂.2 j)
    dsimp; rw [h0, h1]; abel

/-- Direct-sum / module-length characterization of weak independence: a decomposed real-valued model
is weakly independent if and only if `selfReducedComboHom` is injective. -/
theorem isWeaklyIndependentDecomp_iff_injective_comboHom {q n K₀ K₁ : ℕ} [NeZero q]
    (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n)
    (hμ₀ : ∀ i : Fin K₀, -μ₀ i = μ₀ i) :
    IsWeaklyIndependentDecomp μ₀ μ₁ ↔ Function.Injective (selfReducedComboHom μ₀ μ₁ hμ₀) := by
  rw [injective_iff_map_eq_zero]
  refine ⟨fun h p hp ↦ Prod.ext (h p.1 p.2 hp).1 (h p.1 p.2 hp).2, fun h ℓ₀ ℓ₁ hsum ↦ ?_⟩
  exact Prod.mk.injEq ℓ₀ ℓ₁ 0 0 ▸ h (ℓ₀, ℓ₁) hsum

/-- Any weakly independent model has reduced loops consisting solely of self-loop multiples
$(0, (k_j \eta_j)_j)$ coming from self-dependent operators $\eta_j \boldsymbol{\mu}_{1,j} = 0$
(Section 3.3.3 Corollary). -/
theorem mem_reducedLoopSet_of_isWeaklyIndependent {q n K₀ K₁ : ℕ} [NeZero q]
    {μ₀ : Fin K₀ → InteractionVec q n} {μ₁ : Fin K₁ → InteractionVec q n}
    (hwind : IsWeaklyIndependentDecomp μ₀ μ₁)
    {ℓ₀ : Fin K₀ → ZMod 2} {ℓ₁ : Fin K₁ → ZMod q}
    (hmem : (ℓ₀, ℓ₁) ∈ reducedLoopSet μ₀ μ₁) :
    ℓ₀ = 0 ∧ ∀ j : Fin K₁, opOrder (μ₁ j) ∣ (ℓ₁ j).val := by
  rw [mem_reducedLoopSet_iff] at hmem
  let ℓ₁' : (j : Fin K₁) → ZMod (opOrder (μ₁ j)) := fun j ↦ ((ℓ₁ j).val : ZMod (opOrder (μ₁ j)))
  have hsum' : (∑ i : Fin K₀, (ℓ₀ i).val • μ₀ i) + (∑ j : Fin K₁, (ℓ₁' j).val • μ₁ j) = 0 := by
    have hcongr : (∑ j : Fin K₁, (ℓ₁' j).val • μ₁ j) = ∑ j : Fin K₁, ℓ₁ j • μ₁ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [ℓ₁']; rw [ZMod.val_natCast]
      have hdiv := Nat.mod_add_div (ℓ₁ j).val (opOrder (μ₁ j))
      have hlhs : (ℓ₁ j).val • μ₁ j =
          ((ℓ₁ j).val % opOrder (μ₁ j) + opOrder (μ₁ j) * ((ℓ₁ j).val / opOrder (μ₁ j))) •
            μ₁ j := congrArg (· • μ₁ j) hdiv.symm
      rw [add_nsmul, mul_comm (opOrder (μ₁ j)) _, mul_nsmul', opOrder_nsmul_eq_zero, smul_zero,
        add_zero] at hlhs
      rw [← hlhs]; ext k; simp [nsmul_eq_mul]
    rw [hcongr]; exact hmem
  rcases hwind ℓ₀ ℓ₁' hsum' with ⟨rfl, h1⟩
  refine ⟨rfl, fun j ↦ ?_⟩
  have hj := congrFun h1 j
  dsimp [ℓ₁'] at hj
  exact (ZMod.natCast_eq_zero_iff (ℓ₁ j).val (opOrder (μ₁ j))).mp hj

/-- Any model with $\mathcal{M}_0 = \emptyset$ and a single conjugate pair
$\mathcal{M}_1 = \{\boldsymbol{\mu}\}$ ($K_0 = 0, K_1 = 1$) is weakly independent. -/
theorem isWeaklyIndependentDecomp_single_pair {q n : ℕ} [NeZero q] (μ : InteractionVec q n) :
    IsWeaklyIndependentDecomp (Fin.elim0 : Fin 0 → InteractionVec q n) ![μ] := by
  intro ℓ₀ ℓ₁ hsum; refine ⟨Subsingleton.elim _ _, ?_⟩
  simp only [Fin.sum_univ_zero, zero_add, Fin.sum_univ_one, Matrix.cons_val_zero] at hsum
  have hdvd : opOrder μ ∣ (ℓ₁ 0).val := by
    rw [opOrder_def]; exact addOrderOf_dvd_of_nsmul_eq_zero hsum
  have h0 : ℓ₁ 0 = 0 :=
    (ZMod.val_eq_zero (ℓ₁ 0)).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt (ℓ₁ 0)))
  ext j; fin_cases j; exact h0

/-- The weakly independent model approximation
$Z_{\mathcal{M}}^{\mathrm{wind}}(\boldsymbol{g}) =
q^n \left(\prod_{i=1}^{K_0} \cosh(g_{0,i})\right)
\left(\prod_{j=1}^{K_1} C^{\eta_j}_0(g_{1,j})\right)$. -/
noncomputable def weakIndepApproxPartitionFunction {q n K₀ K₁ : ℕ} [NeZero q]
    (μ₁ : Fin K₁ → InteractionVec q n) (g₀ : Fin K₀ → ℂ) (g₁ : Fin K₁ → ℂ) : ℂ :=
  (q : ℂ) ^ n * (∏ i : Fin K₀, Complex.cosh (g₀ i)) *
    (∏ j : Fin K₁, coeffC q (opOrder (μ₁ j)) 0 (g₁ j))

theorem weakIndepApproxPartitionFunction_def {q n K₀ K₁ : ℕ} [NeZero q]
    (μ₁ : Fin K₁ → InteractionVec q n) (g₀ : Fin K₀ → ℂ) (g₁ : Fin K₁ → ℂ) :
    weakIndepApproxPartitionFunction (q := q) (n := n) μ₁ g₀ g₁ =
      (q : ℂ) ^ n * (∏ i : Fin K₀, Complex.cosh (g₀ i)) *
        (∏ j : Fin K₁, coeffC q (opOrder (μ₁ j)) 0 (g₁ j)) := by rfl

/-- Partition function of a weakly independent real-valued $q$-state spin model:
$Z_{\mathcal{M}_{\mathrm{wind}}}(\boldsymbol{g}) =
q^n \left(\prod_{i=1}^{K_0} \cosh(g_{0,i})\right)
\left(\prod_{j=1}^{K_1} C^{\eta_j}_0(g_{1,j})\right)$. -/
theorem realModel_partitionFunction_of_isWeaklyIndependent {q n K₀ K₁ : ℕ} [NeZero q]
    {μ₀ : Fin K₀ → InteractionVec q n} {μ₁ : Fin K₁ → InteractionVec q n}
    (hμ₀ : ∀ i : Fin K₀, -μ₀ i = μ₀ i) (hwind : IsWeaklyIndependentDecomp μ₀ μ₁)
    (g₀ : Fin K₀ → ℂ) (g₁ : Fin K₁ → ℂ) :
    decomposedPartitionFunction μ₀ μ₁ g₀ g₁ =
      weakIndepApproxPartitionFunction (q := q) (n := n) μ₁ g₀ g₁ := by
  rw [realModel_selfReduced_loop_expansion μ₀ μ₁ hμ₀ g₀ g₁,
    (isWeaklyIndependentDecomp_iff_selfReducedLoopSet_eq_singleton_zero μ₀ μ₁).mp hwind,
    Finset.sum_singleton, weakIndepApproxPartitionFunction_def]; simp [mul_assoc]

/-- Cluster expansion of the partition function of a decomposed real-valued $q$-state spin model
around the weakly independent model partition function
$Z_{\mathcal{M}}^{\mathrm{wind}}(\boldsymbol{g})$. -/
theorem realModel_weak_cluster_expansion {q n K₀ K₁ : ℕ} [NeZero q]
    (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n)
    (hμ₀ : ∀ i : Fin K₀, -μ₀ i = μ₀ i) (g₀ : Fin K₀ → ℂ) (g₁ : Fin K₁ → ℂ)
    (hg₀ : ∀ i : Fin K₀, coeffA q 0 (g₀ i) ≠ 0)
    (hg₁ : ∀ j : Fin K₁, coeffC q (opOrder (μ₁ j)) 0 (g₁ j) ≠ 0) :
    decomposedPartitionFunction μ₀ μ₁ g₀ g₁ =
      weakIndepApproxPartitionFunction (q := q) (n := n) μ₁ g₀ g₁ *
        (1 + ∑ p ∈ (selfReducedLoopSet μ₀ μ₁).erase (0, 0),
          (∏ i : Fin K₀, (coeffA q (p.1 i) (g₀ i) / coeffA q 0 (g₀ i))) *
            (∏ j : Fin K₁,
              (coeffC q (opOrder (μ₁ j)) (p.2 j).val (g₁ j) /
                coeffC q (opOrder (μ₁ j)) 0 (g₁ j)))) := by
  rw [realModel_selfReduced_loop_expansion μ₀ μ₁ hμ₀ g₀ g₁,
    weakIndepApproxPartitionFunction_def, mul_assoc ((q : ℂ) ^ n)]
  refine cluster_sum_factor (selfReducedLoopSet μ₀ μ₁) (zero_mem_selfReducedLoopSet μ₀ μ₁)
    ((q : ℂ) ^ n) ((∏ i : Fin K₀, Complex.cosh (g₀ i)) *
      ∏ j : Fin K₁, coeffC q (opOrder (μ₁ j)) 0 (g₁ j)) _ _ (by simp) fun p _ ↦ ?_
  have hA0 : (∏ i : Fin K₀, Complex.cosh (g₀ i)) = ∏ i : Fin K₀, coeffA q 0 (g₀ i) := by simp
  rw [hA0, mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact congr_arg₂ (· * ·)
    (Finset.prod_congr rfl fun i _ ↦ mul_div_cancel₀ _ (hg₀ i))
    (Finset.prod_congr rfl fun j _ ↦ mul_div_cancel₀ _ (hg₁ j))

/-- For $q = 6$, the partition function of a single self-dependent conjugate pair
$\mathcal{M} = \{\boldsymbol{\mu}, -\boldsymbol{\mu}\}$ of additive order
$\eta_{\boldsymbol{\mu}} = 3$ (such as $\boldsymbol{\mu} = (2)$) is
$Z_{\mathcal{M}}(g) = 6^n [B_0(g) + B_3(g)]$. -/
theorem singleSelfDepPair_partitionFunction_q_six {n : ℕ} {μ : InteractionVec 6 n}
    (hord : opOrder μ = 3) (g : ℂ) :
    decomposedPartitionFunction (Fin.elim0 : Fin 0 → InteractionVec 6 n) ![μ] Fin.elim0 ![g] =
      (6 : ℂ) ^ n * (coeffB 6 0 g + coeffB 6 3 g) := by
  rw [realModel_partitionFunction_of_isWeaklyIndependent (fun i ↦ Fin.elim0 i)
    (isWeaklyIndependentDecomp_single_pair μ) Fin.elim0 ![g]]
  rw [weakIndepApproxPartitionFunction_def]
  simp only [Fintype.prod_empty, mul_one, Fin.prod_univ_one, Matrix.cons_val_zero, hord]
  rw [coeffC_def]
  have hdiv : (6 : ℕ) / 3 = 2 := rfl
  rw [hdiv, Finset.sum_range_succ, Finset.sum_range_one]; simp

end Papers.arxiv_2606_03429
