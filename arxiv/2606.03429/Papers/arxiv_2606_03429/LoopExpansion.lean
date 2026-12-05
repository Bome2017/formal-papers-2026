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

public import Mathlib.Tactic.FinCases
public import Papers.arxiv_2606_03429.EulerCoefficients

/-!
# Loop Expansions of the Complex and Real Partition Functions

This module formalizes the loop set $\mathcal{L}_q(\mathcal{M})$, the complex loop expansion,
the conjugate-pair decomposition $\mathcal{M} = \mathcal{M}_0 \cup \mathcal{M}_1 \cup
\mathcal{M}_1^*$, the reduced loop set $\mathcal{L}_q^{cc}(\mathcal{M}_0, \mathcal{M}_1)$,
and the reduced loop expansion of real-valued $q$-state spin models from Sections 3.1–3.2 and
Appendices B.4–B.5 of Aaron De Clercq, Merijn Moody, and Clélia de Mulatier, *"Modeling Discrete
Data with High-Order Vector Potts Models"* (`arXiv:2606.03429v1`).

## Main declarations

* `spinOp_sum`, `loopSet`, `mem_loopSet_iff`, `zero_mem_loopSet`, `add_mem_loopSet`,
  `neg_mem_loopSet`, `smul_mem_loopSet`: the loop set $\mathcal{L}_q(\mathcal{M}) \subseteq
  (\mathbb{Z}/q\mathbb{Z})^K$ and its $\mathbb{Z}/q\mathbb{Z}$-submodule closure laws.
* `indexedPartitionFunction`, `partitionFunction_eq_indexedPartitionFunction`,
  `indexedPartitionFunction_loop_expansion`, `indexedPartitionFunction_loop_expansion_q_two`,
  `indexedPartitionFunction_loop_expansion_q_two_tanh`, `loopSet_singleConjPair_q_three`,
  `singleConjPair_partitionFunction_q_three`: loop expansion of the complex partition function,
  binary Ising specialization, and $q = 3$ conjugate-pair benchmark.
* `ModelConjugateDecomp`, `canonicalConjugateDecomp`, `ModelConjugateDecomp.M₀_eq_empty_of_odd`,
  `decomposedPartitionFunction`, `partitionFunction_eq_decomposedPartitionFunction`,
  `reducedLoopSet`, `sum_prod_spinOp_loop_expansion`, `realModel_reduced_loop_expansion`:
  conjugate-pair model decomposition and reduced loop expansion over
  $\mathcal{L}_q^{cc}(\mathcal{M}_0, \mathcal{M}_1)$.

## Source correspondence

* Section 3.1 (`ppty:Z:loop-expansion`, `eq:Z:loop-expansion:V2`, `eq:loop:V2`, `eq:Z:Ising`) &
  Appendix B.4 (`app:Z:loops:V1`): `loopSet`, `indexedPartitionFunction_loop_expansion`,
  `indexedPartitionFunction_loop_expansion_q_two`, `singleConjPair_partitionFunction_q_three`.
* Section 3.2 (`def:M:M0-M1`, `ppty:LoopExpansion:R-Model`, `eq:Z:loop-expansion:V3`,
  `eq:loop:V3`) & Appendix B.5 (`app:ClusterExpansion`): `ModelConjugateDecomp`,
  `canonicalConjugateDecomp`, `reducedLoopSet`, `decomposedPartitionFunction`,
  `realModel_reduced_loop_expansion`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2606_03429

/-! ### Section 3.1 & Appendix B.4: Loop set and loop expansion of the complex partition function -/

/-- The complex spin operator of a finite sum of interaction vectors is the product of the
individual spin operators. -/
theorem spinOp_sum {q n : ℕ} [NeZero q] {ι : Type*} (s : Finset ι)
    (f : ι → InteractionVec q n) (α : ColorState q n) :
    spinOp (∑ i ∈ s, f i) α = ∏ i ∈ s, spinOp (f i) α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, spinOp_add, ih, Finset.prod_insert hi]

/-- The loop set $\mathcal{L}_q(\mathcal{M}) = \{\boldsymbol{\ell} \in (\mathbb{Z}/q\mathbb{Z})^K
\mid \sum_{k=1}^K \ell_k \boldsymbol{\mu}_k = \boldsymbol{0}\}$ of an indexed family of $K$
interaction vectors. -/
def loopSet {q n K : ℕ} [NeZero q] (μ : Fin K → InteractionVec q n) :
    Finset (Fin K → ZMod q) :=
  Finset.univ.filter fun ℓ ↦ ∑ k : Fin K, ℓ k • μ k = 0

theorem loopSet_def {q n K : ℕ} [NeZero q] (μ : Fin K → InteractionVec q n) :
    loopSet μ = Finset.univ.filter fun ℓ ↦ ∑ k : Fin K, ℓ k • μ k = 0 := by rfl

@[simp] theorem mem_loopSet_iff {q n K : ℕ} [NeZero q] (μ : Fin K → InteractionVec q n)
    (ℓ : Fin K → ZMod q) : ℓ ∈ loopSet μ ↔ ∑ k : Fin K, ℓ k • μ k = 0 := by simp [loopSet]

/-- The null vector $\boldsymbol{\ell} = \boldsymbol{0}$ (empty loop) always belongs to the loop
set $\mathcal{L}_q(\mathcal{M})$. -/
theorem zero_mem_loopSet {q n K : ℕ} [NeZero q] (μ : Fin K → InteractionVec q n) :
    (0 : Fin K → ZMod q) ∈ loopSet μ := by simp [loopSet]

/-- The loop set $\mathcal{L}_q(\mathcal{M})$ is closed under addition. -/
theorem add_mem_loopSet {q n K : ℕ} [NeZero q] {μ : Fin K → InteractionVec q n}
    {ℓ₁ ℓ₂ : Fin K → ZMod q} (h₁ : ℓ₁ ∈ loopSet μ) (h₂ : ℓ₂ ∈ loopSet μ) :
    ℓ₁ + ℓ₂ ∈ loopSet μ := by
  rw [mem_loopSet_iff] at h₁ h₂ ⊢
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, h₁, h₂, add_zero]

/-- The loop set $\mathcal{L}_q(\mathcal{M})$ is closed under negation. -/
theorem neg_mem_loopSet {q n K : ℕ} [NeZero q] {μ : Fin K → InteractionVec q n}
    {ℓ : Fin K → ZMod q} (h : ℓ ∈ loopSet μ) : -ℓ ∈ loopSet μ := by
  rw [mem_loopSet_iff] at h ⊢
  simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, h, neg_zero]

/-- The loop set $\mathcal{L}_q(\mathcal{M})$ is closed under scalar multiplication by
$c \in \mathbb{Z}/q\mathbb{Z}$. -/
theorem smul_mem_loopSet {q n K : ℕ} [NeZero q] {μ : Fin K → InteractionVec q n}
    (c : ZMod q) {ℓ : Fin K → ZMod q} (h : ℓ ∈ loopSet μ) : c • ℓ ∈ loopSet μ := by
  rw [mem_loopSet_iff] at h ⊢
  have hEq : (∑ k : Fin K, (c • ℓ) k • μ k) = c • ∑ k : Fin K, ℓ k • μ k := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [Pi.smul_apply, smul_smul]
  rw [hEq, h, smul_zero]

/-- The complex partition function $Z_{\mathcal{M}}(\boldsymbol{g}) =
\sum_{\boldsymbol{\alpha} \in (\mathbb{Z}/q\mathbb{Z})^n}
\exp\left(\sum_{k=1}^K g_k \phi^{\boldsymbol{\mu}_k}(\boldsymbol{\alpha})\right)$ of an indexed
$q$-state spin model. -/
noncomputable def indexedPartitionFunction {q n K : ℕ} [NeZero q]
    (μ : Fin K → InteractionVec q n) (g : Fin K → ℂ) : ℂ :=
  ∑ α : ColorState q n, Complex.exp (∑ k : Fin K, g k * spinOp (μ k) α)

theorem indexedPartitionFunction_def {q n K : ℕ} [NeZero q] (μ : Fin K → InteractionVec q n)
    (g : Fin K → ℂ) :
    indexedPartitionFunction μ g =
      ∑ α : ColorState q n, Complex.exp (∑ k : Fin K, g k * spinOp (μ k) α) := by rfl

/-- Any enumeration $e : \mathrm{Fin}\,K \simeq \mathcal{M}$ of a finite operator set
$\mathcal{M} \subseteq (\mathbb{Z}/q\mathbb{Z})^n$ identifies `partitionFunction M g` with
`indexedPartitionFunction`. -/
theorem partitionFunction_eq_indexedPartitionFunction {q n K : ℕ} [NeZero q]
    (M : Finset (InteractionVec q n)) (g : InteractionVec q n → ℂ) (e : Fin K ≃ M) :
    partitionFunction M g =
      indexedPartitionFunction (fun k ↦ (e k : InteractionVec q n)) (fun k ↦ g (e k)) := by
  rw [partitionFunction_def, indexedPartitionFunction_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [complexEnergy_def]; congr 1
  rw [← Finset.sum_coe_sort M (fun x ↦ g x * spinOp x α)]
  exact (Equiv.sum_comp e (fun x : M ↦ g x * spinOp x α)).symm

/-- Loop expansion of the complex partition function of a $q$-state spin model:
$Z_{\mathcal{M}}(\boldsymbol{g}) = q^n \sum_{\boldsymbol{\ell} \in \mathcal{L}_q(\mathcal{M})}
\prod_{k=1}^K c_{\ell_k}(g_{\boldsymbol{\mu}_k})$. -/
theorem indexedPartitionFunction_loop_expansion {q n K : ℕ} [NeZero q]
    (μ : Fin K → InteractionVec q n) (g : Fin K → ℂ) :
    indexedPartitionFunction μ g =
      (q : ℂ) ^ n * ∑ ℓ ∈ loopSet μ, ∏ k : Fin K, eulerCoeff q (ℓ k).val (g k) := by
  unfold indexedPartitionFunction
  have hstate : ∀ α : ColorState q n, Complex.exp (∑ k : Fin K, g k * spinOp (μ k) α) =
      ∑ ℓ : Fin K → ZMod q, (∏ k : Fin K, eulerCoeff q (ℓ k).val (g k)) *
        spinOp (∑ k : Fin K, ℓ k • μ k) α := fun α ↦ by
    rw [Complex.exp_sum]
    have hprod : (∏ k : Fin K, Complex.exp (g k * spinOp (μ k) α)) =
        ∏ k : Fin K, ∑ r : ZMod q, eulerCoeff q r.val (g k) * spinOp (r • μ k) α :=
      Finset.prod_congr rfl fun k _ ↦ exp_mul_spinOp_eq_sum_eulerCoeff (g k) (μ k) α
    rw [hprod, Fintype.prod_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [Finset.prod_mul_distrib, spinOp_sum]
  simp_rw [hstate]; rw [Finset.sum_comm]
  have hsum : (∑ ℓ : Fin K → ZMod q, ∑ α : ColorState q n,
      (∏ k : Fin K, eulerCoeff q (ℓ k).val (g k)) * spinOp (∑ k : Fin K, ℓ k • μ k) α) =
      ∑ ℓ : Fin K → ZMod q, if ∑ k : Fin K, ℓ k • μ k = 0 then
        (q : ℂ) ^ n * ∏ k : Fin K, eulerCoeff q (ℓ k).val (g k) else 0 :=
    Finset.sum_congr rfl fun ℓ _ ↦ by rw [← Finset.mul_sum, sum_spinOp]; split_ifs <;> ring
  rw [hsum, ← Finset.sum_filter, ← Finset.mul_sum]; rfl

private theorem zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [left; right] <;> rfl

private theorem zmod_three_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x; · left; rfl
  · right; left; rfl
  · right; right; rfl

/-- Loop expansion of the partition function in the binary Ising case ($q = 2$) in terms of
$\cosh(g_k)$ and $\sinh(g_k)$. -/
theorem indexedPartitionFunction_loop_expansion_q_two {n K : ℕ}
    (μ : Fin K → InteractionVec 2 n) (g : Fin K → ℂ) :
    indexedPartitionFunction μ g = (2 : ℂ) ^ n * ∑ ℓ ∈ loopSet μ,
      ∏ k : Fin K, if ℓ k = 0 then Complex.cosh (g k) else Complex.sinh (g k) := by
  rw [indexedPartitionFunction_loop_expansion]
  refine congrArg ((2 : ℂ) ^ n * ·)
    (Finset.sum_congr rfl fun ℓ _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_)
  rcases zmod_two_eq_zero_or_one (ℓ k) with hk | hk
  · rw [hk]; simp
  · rw [hk]
    change eulerCoeff 2 1 (g k) =
      if (1 : ZMod 2) = 0 then Complex.cosh (g k) else Complex.sinh (g k)
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [h10]

/-- Loop expansion of the binary ($q = 2$) high-order Ising partition function in factored
$\cosh / \tanh$ form. -/
theorem indexedPartitionFunction_loop_expansion_q_two_tanh {n K : ℕ}
    (μ : Fin K → InteractionVec 2 n) (g : Fin K → ℂ)
    (hg : ∀ k : Fin K, Complex.cosh (g k) ≠ 0) :
    indexedPartitionFunction μ g = (2 : ℂ) ^ n * (∏ k : Fin K, Complex.cosh (g k)) *
      ∑ ℓ ∈ loopSet μ,
        ∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ ℓ k = 1), Complex.tanh (g k) := by
  rw [indexedPartitionFunction_loop_expansion_q_two, mul_assoc]
  refine congrArg ((2 : ℂ) ^ n * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hfilt : (∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ ℓ k = 1), Complex.tanh (g k)) =
      ∏ k : Fin K, if ℓ k = 1 then Complex.tanh (g k) else 1 := Finset.prod_filter _ _
  rw [hfilt, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rcases zmod_two_eq_zero_or_one (ℓ k) with hk | hk
  · rw [hk]; simp
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rw [hk]; simp [h10, Complex.tanh, mul_div_cancel₀ _ (hg k)]

/-- For $q = 3$, a model consisting of a single non-zero conjugate pair
$\mathcal{M} = \{\boldsymbol{\mu}, -\boldsymbol{\mu}\}$ has loop set
$\mathcal{L}_3(\mathcal{M}) = \{(0, 0), (1, 1), (2, 2)\}$. -/
theorem loopSet_singleConjPair_q_three {n : ℕ} {μ₀ : InteractionVec 3 n} (hμ₀ : μ₀ ≠ 0) :
    loopSet ![μ₀, -μ₀] = {![0, 0], ![1, 1], ![2, 2]} := by
  ext ℓ; rw [mem_loopSet_iff, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_neg, ← sub_eq_add_neg,
    ← sub_smul, Finset.mem_insert, Finset.mem_singleton]
  have hsmul : (ℓ 0 - ℓ 1) • μ₀ = 0 ↔ ℓ 0 = ℓ 1 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, sub_self, zero_smul]⟩
    by_contra hne
    rcases isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne) with ⟨u, hu⟩
    apply hμ₀
    calc
      μ₀ = ((↑u⁻¹ : ZMod 3) * (↑u : ZMod 3)) • μ₀ := by rw [Units.inv_mul, one_smul]
      _ = (↑u⁻¹ : ZMod 3) • ((ℓ 0 - ℓ 1) • μ₀) := by rw [hu, smul_smul]
      _ = 0 := by rw [h, smul_zero]
  rw [hsmul]
  refine ⟨fun hEq ↦ ?_, by rintro (rfl | rfl | rfl) <;> rfl⟩
  have hext : ℓ = ![ℓ 0, ℓ 0] := by ext i; fin_cases i <;> simp [hEq]
  rcases zmod_three_cases (ℓ 0) with h0 | h1 | h2
  · left; rwa [h0] at hext
  · right; left; rwa [h1] at hext
  · right; right; rwa [h2] at hext

/-- Partition function of a $q = 3$ model with a single conjugate pair
$\mathcal{M} = \{\boldsymbol{\mu}, -\boldsymbol{\mu}\}$ and parameters $(g, g^*)$:
$Z_{\mathcal{M}}(g, g^*) = 3^n [c_0(g)c_0(g^*) + c_1(g)c_1(g^*) + c_2(g)c_2(g^*)]$. -/
theorem singleConjPair_partitionFunction_q_three {n : ℕ} {μ₀ : InteractionVec 3 n}
    (hμ₀ : μ₀ ≠ 0) (g₀ : ℂ) :
    indexedPartitionFunction ![μ₀, -μ₀] ![g₀, starRingEnd ℂ g₀] = (3 : ℂ) ^ n *
      (eulerCoeff 3 0 g₀ * eulerCoeff 3 0 (starRingEnd ℂ g₀) +
        eulerCoeff 3 1 g₀ * eulerCoeff 3 1 (starRingEnd ℂ g₀) +
        eulerCoeff 3 2 g₀ * eulerCoeff 3 2 (starRingEnd ℂ g₀)) := by
  rw [indexedPartitionFunction_loop_expansion, loopSet_singleConjPair_q_three hμ₀]
  have hmem0 : (![0, 0] : Fin 2 → ZMod 3) ∉ ({![1, 1], ![2, 2]} : Finset (Fin 2 → ZMod 3)) := by
    decide
  have hmem1 : (![1, 1] : Fin 2 → ZMod 3) ∉ ({![2, 2]} : Finset (Fin 2 → ZMod 3)) := by decide
  rw [Finset.sum_insert hmem0, Finset.sum_insert hmem1, Finset.sum_singleton]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (3 : ℂ) ^ n * (eulerCoeff 3 0 g₀ * eulerCoeff 3 0 (starRingEnd ℂ g₀) +
    (eulerCoeff 3 1 g₀ * eulerCoeff 3 1 (starRingEnd ℂ g₀) +
      eulerCoeff 3 2 g₀ * eulerCoeff 3 2 (starRingEnd ℂ g₀))) = _
  ring

/-! ### Section 3.2 & Appendix B.5: Conjugate-pair decomposition and reduced loop expansion -/

/-- Decomposition of a conjugate-closed interaction set $\mathcal{M} \subseteq
(\mathbb{Z}/q\mathbb{Z})^n$ into three disjoint subsets $\mathcal{M}_0$, $\mathcal{M}_1$, and
$\mathcal{M}_1^* = -\mathcal{M}_1$. -/
structure ModelConjugateDecomp {q n : ℕ} (M : Finset (InteractionVec q n)) where
  /-- The subset of self-conjugate interaction vectors ($\boldsymbol{\mu} = -\boldsymbol{\mu}$). -/
  M₀ : Finset (InteractionVec q n)
  /-- One representative from each non-self-conjugate pair
  $(\boldsymbol{\mu}, -\boldsymbol{\mu})$. -/
  M₁ : Finset (InteractionVec q n)
  /-- Every vector in $\mathcal{M}_0$ is self-conjugate. -/
  hM₀_selfConj : ∀ μ ∈ M₀, -μ = μ
  /-- No vector in $\mathcal{M}_1$ is self-conjugate. -/
  hM₁_not_selfConj : ∀ μ ∈ M₁, -μ ≠ μ
  /-- $\mathcal{M}_0$ and $\mathcal{M}_1$ are disjoint. -/
  hDisj₀₁ : Disjoint M₀ M₁
  /-- $\mathcal{M}_1$ and $\mathcal{M}_1^* = -\mathcal{M}_1$ are disjoint. -/
  hDisj₁_neg : Disjoint M₁ (M₁.image (-·))
  /-- $\mathcal{M}$ is the union $\mathcal{M}_0 \cup \mathcal{M}_1 \cup (-\mathcal{M}_1)$. -/
  hUnion : M = M₀ ∪ M₁ ∪ M₁.image (-·)

/-- Canonical decomposition $\mathcal{M} = \mathcal{M}_0 \cup \mathcal{M}_1 \cup \mathcal{M}_1^*$
of any conjugate-closed model $\mathcal{M}$ using the base-$q$ integer ordering. -/
def canonicalConjugateDecomp {q n : ℕ} [NeZero q] (M : Finset (InteractionVec q n))
    (hM : IsConjugateClosed M) : ModelConjugateDecomp M where
  M₀ := M.filter fun μ ↦ -μ = μ
  M₁ := M.filter fun μ ↦ baseQVal μ < baseQVal (-μ)
  hM₀_selfConj := fun _ hμ ↦ (Finset.mem_filter.mp hμ).2
  hM₁_not_selfConj := fun μ hμ hEq ↦ by
    have hlt := (Finset.mem_filter.mp hμ).2; rw [hEq] at hlt; exact Nat.lt_irrefl _ hlt
  hDisj₀₁ := by
    rw [Finset.disjoint_left]; intro μ h0 h1
    have hlt := (Finset.mem_filter.mp h1).2
    rw [(Finset.mem_filter.mp h0).2] at hlt; exact Nat.lt_irrefl _ hlt
  hDisj₁_neg := by
    rw [Finset.disjoint_left]; intro μ h1 hneg
    rcases Finset.mem_image.mp hneg with ⟨ν, hν, rfl⟩
    have hlt1 := (Finset.mem_filter.mp h1).2
    have hlt2 := (Finset.mem_filter.mp hν).2
    rw [neg_neg] at hlt1; omega
  hUnion := by
    have hM' := (IsConjugateClosed_def M).mp hM
    ext μ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    constructor
    · intro hμ
      rcases lt_trichotomy (baseQVal μ) (baseQVal (-μ)) with hlt | hEq | hgt
      · left; right; exact ⟨hμ, hlt⟩
      · left; left; exact ⟨hμ, (baseQVal_injective hEq).symm⟩
      · right; exact ⟨-μ, ⟨hM' μ hμ, by simpa [neg_neg] using hgt⟩, neg_neg μ⟩
    · rintro ((⟨hμ, _⟩ | ⟨hμ, _⟩) | ⟨ν, ⟨hν, _⟩, rfl⟩)
      · exact hμ
      · exact hμ
      · exact hM' ν hν

/-- For odd $q$, any decomposition $\mathcal{M} = \mathcal{M}_0 \cup \mathcal{M}_1 \cup
\mathcal{M}_1^*$ of a model avoiding $\boldsymbol{0} \notin \mathcal{M}$ has
$\mathcal{M}_0 = \emptyset$. -/
theorem ModelConjugateDecomp.M₀_eq_empty_of_odd {q n : ℕ} {M : Finset (InteractionVec q n)}
    (d : ModelConjugateDecomp M) (hq : Odd q) (h0 : (0 : InteractionVec q n) ∉ M) :
    d.M₀ = ∅ := by
  ext μ; simp only [Finset.notMem_empty, iff_false]; intro hμ₀
  have hzero : μ = 0 := selfConj_eq_zero_of_odd hq (d.hM₀_selfConj μ hμ₀)
  subst hzero; apply h0; rw [d.hUnion]; simp [hμ₀]

/-- The complex partition function of a decomposed real-valued spin model
$\mathcal{M} = \mathcal{M}_0 \cup \mathcal{M}_1 \cup \mathcal{M}_1^*$. -/
noncomputable def decomposedPartitionFunction {q n K₀ K₁ : ℕ} [NeZero q]
    (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n)
    (g₀ : Fin K₀ → ℂ) (g₁ : Fin K₁ → ℂ) : ℂ :=
  ∑ α : ColorState q n, (∏ i : Fin K₀, Complex.exp (g₀ i * spinOp (μ₀ i) α)) *
    (∏ j : Fin K₁, Complex.exp (g₁ j * spinOp (μ₁ j) α + starRingEnd ℂ (g₁ j) * spinOp (-μ₁ j) α))

theorem decomposedPartitionFunction_def {q n K₀ K₁ : ℕ} [NeZero q]
    (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n)
    (g₀ : Fin K₀ → ℂ) (g₁ : Fin K₁ → ℂ) :
    decomposedPartitionFunction μ₀ μ₁ g₀ g₁ =
      ∑ α : ColorState q n, (∏ i : Fin K₀, Complex.exp (g₀ i * spinOp (μ₀ i) α)) *
        (∏ j : Fin K₁,
          Complex.exp (g₁ j * spinOp (μ₁ j) α + starRingEnd ℂ (g₁ j) * spinOp (-μ₁ j) α)) := by rfl

/-- Given a decomposition $d : \mathrm{ModelConjugateDecomp}\,\mathcal{M}$ and conjugate-symmetric
parameters $g_{-\boldsymbol{\mu}} = g_{\boldsymbol{\mu}}^*$, `partitionFunction M g` coincides with
`decomposedPartitionFunction`. -/
theorem partitionFunction_eq_decomposedPartitionFunction {q n K₀ K₁ : ℕ} [NeZero q]
    {M : Finset (InteractionVec q n)} (d : ModelConjugateDecomp M)
    {g : InteractionVec q n → ℂ} (hg : IsConjugateParam g)
    (e₀ : Fin K₀ ≃ d.M₀) (e₁ : Fin K₁ ≃ d.M₁) :
    partitionFunction M g =
      decomposedPartitionFunction (fun i ↦ (e₀ i : InteractionVec q n))
        (fun j ↦ (e₁ j : InteractionVec q n)) (fun i ↦ g (e₀ i)) (fun j ↦ g (e₁ j)) := by
  have hDisj₀_neg : Disjoint d.M₀ (d.M₁.image (-·)) := by
    rw [Finset.disjoint_left]; intro μ h0 hneg
    rcases Finset.mem_image.mp hneg with ⟨ν, hν, hνμ⟩
    have hν0 : ν ∈ d.M₀ := by
      have hEq : -μ = ν := by rw [← hνμ, neg_neg]
      rw [← hEq, d.hM₀_selfConj μ h0]; exact h0
    exact Finset.disjoint_left.mp d.hDisj₀₁ hν0 hν
  have hDisjUnion : Disjoint (d.M₀ ∪ d.M₁) (d.M₁.image (-·)) :=
    Finset.disjoint_union_left.mpr ⟨hDisj₀_neg, d.hDisj₁_neg⟩
  rw [partitionFunction_def, decomposedPartitionFunction_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hsumM : (∑ μ ∈ M, g μ * spinOp μ α) =
      ∑ μ ∈ d.M₀ ∪ d.M₁ ∪ d.M₁.image (-·), g μ * spinOp μ α := by congr 1; exact d.hUnion
  rw [complexEnergy_def, hsumM, Finset.sum_union hDisjUnion, Finset.sum_union d.hDisj₀₁,
    Finset.sum_image (fun _ _ _ _ h ↦ neg_inj.mp h), add_assoc, ← Finset.sum_add_distrib,
    Complex.exp_add, Complex.exp_sum, Complex.exp_sum]
  congr 1
  · rw [← Finset.prod_coe_sort d.M₀ (fun x ↦ Complex.exp (g x * spinOp x α))]
    exact (Equiv.prod_comp e₀ (fun x : d.M₀ ↦ Complex.exp (g x * spinOp x α))).symm
  · have hpair : (∏ x ∈ d.M₁, Complex.exp (g x * spinOp x α + g (-x) * spinOp (-x) α)) =
        ∏ x ∈ d.M₁, Complex.exp (g x * spinOp x α + starRingEnd ℂ (g x) * spinOp (-x) α) :=
      Finset.prod_congr rfl fun x _ ↦ by rw [(IsConjugateParam_def g).mp hg x]
    rw [hpair, ← Finset.prod_coe_sort d.M₁
      (fun x ↦ Complex.exp (g x * spinOp x α + starRingEnd ℂ (g x) * spinOp (-x) α))]
    exact (Equiv.prod_comp e₁ (fun x : d.M₁ ↦ Complex.exp
      (g x * spinOp x α + starRingEnd ℂ (g x) * spinOp (-(x : InteractionVec q n)) α))).symm

/-- The reduced loop set $\mathcal{L}_q^{cc}(\mathcal{M}_0, \mathcal{M}_1)$ obtained after removing
trivial loops due to complex-conjugate operator pairs. -/
def reducedLoopSet {q n K₀ K₁ : ℕ} [NeZero q]
    (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n) :
    Finset ((Fin K₀ → ZMod 2) × (Fin K₁ → ZMod q)) :=
  Finset.univ.filter fun p ↦
    (∑ i : Fin K₀, (p.1 i).val • μ₀ i) + (∑ j : Fin K₁, p.2 j • μ₁ j) = 0

theorem reducedLoopSet_def {q n K₀ K₁ : ℕ} [NeZero q]
    (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n) :
    reducedLoopSet μ₀ μ₁ = Finset.univ.filter fun p ↦
      (∑ i : Fin K₀, (p.1 i).val • μ₀ i) + (∑ j : Fin K₁, p.2 j • μ₁ j) = 0 := by rfl

@[simp] theorem mem_reducedLoopSet_iff {q n K₀ K₁ : ℕ} [NeZero q]
    (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n)
    (p : (Fin K₀ → ZMod 2) × (Fin K₁ → ZMod q)) :
    p ∈ reducedLoopSet μ₀ μ₁ ↔
      (∑ i : Fin K₀, (p.1 i).val • μ₀ i) + (∑ j : Fin K₁, p.2 j • μ₁ j) = 0 := by
  simp [reducedLoopSet]

theorem zero_mem_reducedLoopSet {q n K₀ K₁ : ℕ} [NeZero q]
    (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n) :
    ((0 : Fin K₀ → ZMod 2), (0 : Fin K₁ → ZMod q)) ∈ reducedLoopSet μ₀ μ₁ := by
  simp [reducedLoopSet]

/-- General product-sum loop expansion kernel used for both reduced and self-loop-reduced
partition functions. -/
theorem sum_prod_spinOp_loop_expansion {q n K₀ K₁ : ℕ} [NeZero q]
    {ι : Fin K₁ → Type*} [∀ j, Fintype (ι j)] (μ₀ : Fin K₀ → InteractionVec q n)
    (A : Fin K₀ → ZMod 2 → ℂ) (C : (j : Fin K₁) → ι j → ℂ)
    (w : (j : Fin K₁) → ι j → InteractionVec q n) :
    (∑ α : ColorState q n, (∏ i : Fin K₀, ∑ r : ZMod 2, A i r * spinOp (r.val • μ₀ i) α) *
      (∏ j : Fin K₁, ∑ r : ι j, C j r * spinOp (w j r) α)) = (q : ℂ) ^ n *
      ∑ p ∈ Finset.univ.filter (fun p : (Fin K₀ → ZMod 2) × ((j : Fin K₁) → ι j) ↦
        (∑ i : Fin K₀, (p.1 i).val • μ₀ i) + (∑ j : Fin K₁, w j (p.2 j)) = 0),
        (∏ i : Fin K₀, A i (p.1 i)) * (∏ j : Fin K₁, C j (p.2 j)) := by
  have hstate : ∀ α : ColorState q n,
      (∏ i : Fin K₀, ∑ r : ZMod 2, A i r * spinOp (r.val • μ₀ i) α) *
        (∏ j : Fin K₁, ∑ r : ι j, C j r * spinOp (w j r) α) =
      ∑ p : (Fin K₀ → ZMod 2) × ((j : Fin K₁) → ι j),
        ((∏ i : Fin K₀, A i (p.1 i)) * (∏ j : Fin K₁, C j (p.2 j))) *
          spinOp ((∑ i : Fin K₀, (p.1 i).val • μ₀ i) + (∑ j : Fin K₁, w j (p.2 j))) α := fun α ↦ by
    rw [Fintype.prod_sum, Fintype.prod_sum, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ₀ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← spinOp_sum, ← spinOp_sum, spinOp_add]
    ring
  simp_rw [hstate]; rw [Finset.sum_comm]
  have hsum : (∑ p : (Fin K₀ → ZMod 2) × ((j : Fin K₁) → ι j), ∑ α : ColorState q n,
      ((∏ i : Fin K₀, A i (p.1 i)) * (∏ j : Fin K₁, C j (p.2 j))) *
        spinOp ((∑ i : Fin K₀, (p.1 i).val • μ₀ i) + (∑ j : Fin K₁, w j (p.2 j))) α) =
      ∑ p : (Fin K₀ → ZMod 2) × ((j : Fin K₁) → ι j),
        if (∑ i : Fin K₀, (p.1 i).val • μ₀ i) + (∑ j : Fin K₁, w j (p.2 j)) = 0 then
          (q : ℂ) ^ n * ((∏ i : Fin K₀, A i (p.1 i)) * (∏ j : Fin K₁, C j (p.2 j))) else 0 :=
    Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.mul_sum, sum_spinOp]; split_ifs <;> ring
  rw [hsum, ← Finset.sum_filter, ← Finset.mul_sum]

/-- Loop expansion of the partition function of a real-valued $q$-state spin model over the reduced
loop set $\mathcal{L}_q^{cc}(\mathcal{M}_0, \mathcal{M}_1)$. -/
theorem realModel_reduced_loop_expansion {q n K₀ K₁ : ℕ} [NeZero q]
    (μ₀ : Fin K₀ → InteractionVec q n) (μ₁ : Fin K₁ → InteractionVec q n)
    (hμ₀ : ∀ i : Fin K₀, -μ₀ i = μ₀ i) (g₀ : Fin K₀ → ℂ) (g₁ : Fin K₁ → ℂ) :
    decomposedPartitionFunction μ₀ μ₁ g₀ g₁ = (q : ℂ) ^ n * ∑ p ∈ reducedLoopSet μ₀ μ₁,
      (∏ i : Fin K₀, coeffA q (p.1 i) (g₀ i)) * (∏ j : Fin K₁, coeffB q (p.2 j) (g₁ j)) := by
  unfold decomposedPartitionFunction reducedLoopSet
  rw [← sum_prod_spinOp_loop_expansion (ι := fun _ ↦ ZMod q) μ₀
    (fun i r ↦ coeffA q r (g₀ i)) (fun j r ↦ coeffB q r (g₁ j)) (fun j r ↦ r • μ₁ j)]
  refine Finset.sum_congr rfl fun α _ ↦ congr_arg₂ (· * ·)
    (Finset.prod_congr rfl fun i _ ↦ exp_selfConj_spinOp_eq_sum_coeffA (g₀ i) (hμ₀ i) α)
    (Finset.prod_congr rfl fun j _ ↦ exp_conjPair_spinOp_eq_sum_coeffB (g₁ j) (μ₁ j) α)

end Papers.arxiv_2606_03429
