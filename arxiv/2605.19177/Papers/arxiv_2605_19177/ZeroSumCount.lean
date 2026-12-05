module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Ángel Martínez-Avelar and Mario Pineda-Ruelas, "A formula
of counting divisors in integers rings: a generalization of the divisor function
$d_0(n)$", arXiv:2605.19177v1 (2026-05-18), https://arxiv.org/abs/2605.19177v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2605_19177/README.md. -/

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

/-!
# Counting Zero-Sum Subsequences via Character Orthogonality

This module formalizes the subsequence counting formula for finite abelian groups from Section 3 of
Ángel Martínez-Avelar and Mario Pineda-Ruelas, *A formula of counting divisors in integers rings:
a generalization of the divisor function $d_0(n)$* (`arXiv:2605.19177`).

Given a finite family of elements $r : \iota \to G$ with prescribed multiplicities
$e : \iota \to \mathbb{N}$, subsequences of $S = (r_1^{e_1}, \dots, r_g^{e_g})$ are represented by
bounded exponent tuples $f : \iota \to \mathbb{N}$ satisfying $0 \le f_i \le e_i$ for all $i$.
Distinct index slots $i \neq j$ remain distinct even when $r_i = r_j$, matching prime-ideal
factorizations $I = \mathfrak{p}_1^{e_1} \cdots \mathfrak{p}_g^{e_g}$ in which distinct prime ideals
may share the same ideal class in $\mathrm{Cl}(K)$. When $r$ is injective, bounded zero-sum exponent
tuples correspond bijectively to zero-sum submultisets of $\sum_i \mathrm{replicate}(e_i, r_i)$.

Using column orthogonality of complex characters, the number $n(S)$ of zero-sum exponent tuples of
$S$ in a finite abelian group $G$ equals
$$n(S) = \frac{1}{|G|} \sum_{\chi \in \hat{G}} \prod_{i} \sum_{k=0}^{e_i} \chi(r_i)^k,$$
developed in both additive (`AddChar G ℂ`) and multiplicative (`G →* ℂˣ`) form, together with the
trivial-group collapse to $\prod_i (e_i + 1)$ and a concrete evaluation on $\mathbb{Z}/4\mathbb{Z}$.

## Main declarations

* **Additive zero-sum exponent tuples, counts, and multiset bijection**:
  `AddCommMonoid.zeroSumSubseqTuples`, `AddCommMonoid.zeroSumSubseqTuples_def`,
  `AddCommMonoid.zeroSumSubseqTuples_eq_filter`, `AddCommMonoid.mem_zeroSumSubseqTuples`,
  `AddCommMonoid.zero_mem_zeroSumSubseqTuples`, `AddCommMonoid.self_mem_zeroSumSubseqTuples`,
  `AddCommMonoid.zeroSumSubseqTuples_nonempty`, `AddCommMonoid.zeroSumMultCount`,
  `AddCommMonoid.zeroSumMultCount_def`, `AddCommMonoid.zeroSumMultCount_pos`,
  `AddCommMonoid.one_le_zeroSumMultCount`, `AddCommMonoid.two_le_zeroSumMultCount`,
  `AddCommMonoid.zeroSumMultCount_of_isEmpty`, `AddCommMonoid.zeroSumMultCount_zero_right`,
  `AddCommMonoid.zeroSumMultCount_of_subsingleton`, `AddEquiv.zeroSumSubseqTuples_comp`,
  `AddEquiv.zeroSumMultCount_comp`, `Equiv.zeroSumMultCount_comp`,
  `AddCommMonoid.zeroSumSubseqTuplesEquivSubmultisets`,
  `AddCommMonoid.zeroSumMultCount_eq_card_submultisets`,
  `AddCommMonoid.zeroSumMultCount_zmod_four_example`.
* **Multiplicative unit-product exponent tuples and additive--multiplicative transfer**:
  `CommMonoid.oneProdSubseqTuples`, `CommMonoid.oneProdSubseqTuples_def`,
  `CommMonoid.oneProdSubseqTuples_eq_filter`, `CommMonoid.mem_oneProdSubseqTuples`,
  `CommMonoid.zero_mem_oneProdSubseqTuples`, `CommMonoid.self_mem_oneProdSubseqTuples`,
  `CommMonoid.oneProdSubseqTuples_nonempty`, `CommMonoid.zeroSumSubseqTuples_ofMul_eq`,
  `CommMonoid.oneProdSubseqTuples_ofAdd_eq`, `CommMonoid.oneProdMultCount`,
  `CommMonoid.oneProdMultCount_def`, `CommMonoid.oneProdMultCount_pos`,
  `CommMonoid.one_le_oneProdMultCount`, `CommMonoid.two_le_oneProdMultCount`,
  `CommMonoid.oneProdMultCount_of_isEmpty`, `CommMonoid.oneProdMultCount_zero_right`,
  `CommMonoid.zeroSumMultCount_ofMul_eq`, `CommMonoid.oneProdMultCount_ofAdd_eq`,
  `CommMonoid.oneProdMultCount_of_subsingleton`, `MulEquiv.oneProdSubseqTuples_comp`,
  `MulEquiv.oneProdMultCount_comp`, `Equiv.oneProdMultCount_comp`.
* **Character-sum subsequence counting formula and trivial-group reduction**:
  `AddCommGroup.zeroSumMultCount_eq_character_sum_fintype`,
  `AddCommGroup.zeroSumMultCount_eq_character_sum_finite`,
  `AddCommGroup.zeroSumMultCount_eq_character_sum`,
  `AddCommGroup.character_sum_of_subsingleton`,
  `CommGroup.monoidHomComplexUnitsEquivAddChar`,
  `CommGroup.oneProdMultCount_eq_character_sum`,
  `CommGroup.oneProdMultCount_eq_character_sum_fin`,
  `CommGroup.character_sum_of_subsingleton`.

## Source correspondence

Corresponds to `angel-mario.tex` Section 3 (lines 262–322) and
Section 2 `\label{ej1}` (lines 206–258):
* `\label{teo2}` (Subsequence Counting Formula and proof, lines 266–292):
  `AddCommMonoid.zeroSumSubseqTuples`, `AddCommMonoid.zeroSumMultCount`,
  `CommMonoid.oneProdSubseqTuples`, `CommMonoid.oneProdMultCount`,
  `AddCommGroup.zeroSumMultCount_eq_character_sum_fintype`,
  `AddCommGroup.zeroSumMultCount_eq_character_sum`,
  `CommGroup.monoidHomComplexUnitsEquivAddChar`,
  `CommGroup.oneProdMultCount_eq_character_sum`.
* Trivial-group reduction (Section 3, second corollary proof, lines 311–321):
  `AddCommMonoid.zeroSumMultCount_of_subsingleton`,
  `CommMonoid.oneProdMultCount_of_subsingleton`,
  `AddCommGroup.character_sum_of_subsingleton`,
  `CommGroup.character_sum_of_subsingleton`.
* `\label{ej1}` ($\mathbb{Z}/4\mathbb{Z}$ prime-factor class count, lines 206–258):
  `AddCommMonoid.zeroSumMultCount_zmod_four_example`.
-/

public section

namespace Papers.arxiv_2605_19177

open scoped Finset

/-! ### 1. Zero-sum multiplicity subsequence tuples and counts (`AddCommMonoid`) -/

namespace AddCommMonoid

section SubseqTuples

variable {ι G : Type*} [Fintype ι] [AddCommMonoid G]

/-- For a finite family $r : \iota \to G$ in an additive commutative monoid $G$ with multiplicity
bounds $e : \iota \to \mathbb{N}$, `zeroSumSubseqTuples r e` is the finite set of exponent tuples
$f : \iota \to \mathbb{N}$ satisfying $f_i \le e_i$ for every $i$ and $\sum_i f_i \cdot r_i = 0$. -/
noncomputable def zeroSumSubseqTuples (r : ι → G) (e : ι → ℕ) : Finset (ι → ℕ) :=
  let _ : DecidableEq ι := Classical.decEq ι
  @Finset.filter (ι → ℕ) (fun f ↦ ∑ i, f i • r i = 0) (Classical.decPred _)
    (Fintype.piFinset fun i ↦ Finset.Iic (e i))

/-- Definitional unfolding of `AddCommMonoid.zeroSumSubseqTuples`. -/
theorem zeroSumSubseqTuples_def (r : ι → G) (e : ι → ℕ) :
    zeroSumSubseqTuples r e =
      let _ : DecidableEq ι := Classical.decEq ι
      @Finset.filter (ι → ℕ) (fun f ↦ ∑ i, f i • r i = 0) (Classical.decPred _)
        (Fintype.piFinset fun i ↦ Finset.Iic (e i)) := by
  rfl

/-- Explicit `Finset.filter` representation of `AddCommMonoid.zeroSumSubseqTuples` when decidable
equality is available on `ι` and `G`. -/
theorem zeroSumSubseqTuples_eq_filter [DecidableEq ι] [DecidableEq G] (r : ι → G) (e : ι → ℕ) :
    zeroSumSubseqTuples r e =
      (Fintype.piFinset fun i ↦ Finset.Iic (e i)).filter (fun f ↦ ∑ i, f i • r i = 0) := by
  ext f
  simp [zeroSumSubseqTuples_def]

@[simp, grind =]
theorem mem_zeroSumSubseqTuples {r : ι → G} {e : ι → ℕ} {f : ι → ℕ} :
    f ∈ zeroSumSubseqTuples r e ↔ (∀ i, f i ≤ e i) ∧ ∑ i, f i • r i = 0 := by
  simp [zeroSumSubseqTuples_def]

/-- The zero exponent tuple always belongs to `AddCommMonoid.zeroSumSubseqTuples r e`. -/
theorem zero_mem_zeroSumSubseqTuples (r : ι → G) (e : ι → ℕ) :
    (0 : ι → ℕ) ∈ zeroSumSubseqTuples r e := by
  simp

/-- When the full multiplicity-weighted sum $\sum_i e_i \cdot r_i$ vanishes, the upper-bound tuple
$e$ itself belongs to `AddCommMonoid.zeroSumSubseqTuples r e`. -/
theorem self_mem_zeroSumSubseqTuples {r : ι → G} {e : ι → ℕ} (hsum : ∑ i, e i • r i = 0) :
    e ∈ zeroSumSubseqTuples r e :=
  mem_zeroSumSubseqTuples.mpr ⟨fun _ ↦ le_rfl, hsum⟩

/-- The finite set `AddCommMonoid.zeroSumSubseqTuples r e` is always nonempty because it contains
the zero tuple. -/
theorem zeroSumSubseqTuples_nonempty (r : ι → G) (e : ι → ℕ) :
    (zeroSumSubseqTuples r e).Nonempty :=
  ⟨0, zero_mem_zeroSumSubseqTuples r e⟩

/-- The number $n(S)$ of zero-sum subsequence exponent tuples $f : \iota \to \mathbb{N}$ satisfying
$0 \le f_i \le e_i$ for all $i$ and $\sum_i f_i \cdot r_i = 0$. -/
noncomputable def zeroSumMultCount (r : ι → G) (e : ι → ℕ) : ℕ :=
  #(zeroSumSubseqTuples r e)

/-- Definitional unfolding of `AddCommMonoid.zeroSumMultCount`. -/
theorem zeroSumMultCount_def (r : ι → G) (e : ι → ℕ) :
    zeroSumMultCount r e = #(zeroSumSubseqTuples r e) := by
  rfl

/-- Every multiplicity sequence has a positive number of zero-sum subsequence tuples. -/
theorem zeroSumMultCount_pos (r : ι → G) (e : ι → ℕ) : 0 < zeroSumMultCount r e := by
  rw [zeroSumMultCount_def]
  exact Finset.card_pos.mpr (zeroSumSubseqTuples_nonempty r e)

/-- At least one zero-sum subsequence tuple (namely the empty tuple `0`) exists for any
multiplicity sequence. -/
theorem one_le_zeroSumMultCount (r : ι → G) (e : ι → ℕ) : 1 ≤ zeroSumMultCount r e :=
  zeroSumMultCount_pos r e

/-- Any nonzero multiplicity tuple $e \neq 0$ whose full weighted sum $\sum_i e_i \cdot r_i$
vanishes admits at least two zero-sum subsequence tuples (`0` and `e`). -/
theorem two_le_zeroSumMultCount {r : ι → G} {e : ι → ℕ} (he : e ≠ 0)
    (hsum : ∑ i, e i • r i = 0) : 2 ≤ zeroSumMultCount r e := by
  rw [zeroSumMultCount_def]
  exact Finset.one_lt_card.mpr
    ⟨0, zero_mem_zeroSumSubseqTuples r e, e, self_mem_zeroSumSubseqTuples hsum, he.symm⟩

/-- Over an empty index type, the unique exponent tuple has empty sum `0`, so the zero-sum
multiplicity count equals `1`. -/
@[simp]
theorem zeroSumMultCount_of_isEmpty [IsEmpty ι] (r : ι → G) (e : ι → ℕ) :
    zeroSumMultCount r e = 1 := by
  rw [zeroSumMultCount_def, Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext f
  simp [Subsingleton.elim f 0]

/-- When all multiplicity bounds are zero, only the zero exponent tuple is admissible, so the
zero-sum multiplicity count equals `1`. -/
@[simp]
theorem zeroSumMultCount_zero_right (r : ι → G) : zeroSumMultCount r 0 = 1 := by
  rw [zeroSumMultCount_def, Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext f
  simp only [mem_zeroSumSubseqTuples, Pi.zero_apply, Nat.le_zero, Finset.mem_singleton, funext_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩

/-- Over a subsingleton additive commutative monoid, every bounded exponent tuple sums to `0`, so
the zero-sum multiplicity count equals $\prod_i (e_i + 1)$. -/
theorem zeroSumMultCount_of_subsingleton [Subsingleton G] (r : ι → G) (e : ι → ℕ) :
    zeroSumMultCount r e = ∏ i, (e i + 1) := by
  classical
  have heq : zeroSumSubseqTuples r e = Fintype.piFinset fun i ↦ Finset.Iic (e i) := by
    ext f
    simp [Subsingleton.elim (∑ i, f i • r i) 0]
  rw [zeroSumMultCount_def, heq, Fintype.card_piFinset]
  simp [Nat.card_Iic]

end SubseqTuples

/-! ### 2. Multiset bijection for injective base families -/

section MultisetBridge

private lemma multiset_sum_finset_sum {α G : Type*} [AddCommMonoid G] (s : Finset α)
    (m : α → Multiset G) : (∑ a ∈ s, m a).sum = ∑ a ∈ s, (m a).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.sum_add, Finset.sum_insert ha, ih]

private lemma count_sum_replicate_apply {ι G : Type*} [Fintype ι] [DecidableEq G]
    {r : ι → G} (hr : Function.Injective r) (c : ι → ℕ) (i : ι) :
    Multiset.count (r i) (∑ j, Multiset.replicate (c j) (r j)) = c i := by
  classical
  rw [Multiset.count_sum']
  simp_rw [Multiset.count_replicate, hr.eq_iff]
  simp

private lemma count_sum_replicate_of_forall_ne {ι G : Type*} [Fintype ι] [DecidableEq G]
    (r : ι → G) (c : ι → ℕ) {x : G} (hx : ∀ j, r j ≠ x) :
    Multiset.count x (∑ j, Multiset.replicate (c j) (r j)) = 0 := by
  rw [Multiset.count_sum']
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Multiset.count_replicate, ite_eq_right (hx j)]

/-- When $r : \iota \to G$ is injective, zero-sum exponent tuples $f \in
\mathrm{zeroSumSubseqTuples}(r, e)$ correspond bijectively to zero-sum submultisets
$T \le \sum_i \mathrm{replicate}(e_i, r_i)$ via $f \mapsto \sum_i \mathrm{replicate}(f_i, r_i)$. -/
noncomputable def zeroSumSubseqTuplesEquivSubmultisets {ι G : Type*} [Fintype ι]
    [AddCommMonoid G] {r : ι → G} (hr : Function.Injective r) (e : ι → ℕ) :
    {f : ι → ℕ // f ∈ zeroSumSubseqTuples r e} ≃
      {T : Multiset G // T ≤ ∑ i, Multiset.replicate (e i) (r i) ∧ T.sum = 0} :=
  let _ : DecidableEq G := Classical.decEq G
  { toFun := fun f ↦
      ⟨∑ i, Multiset.replicate (f.1 i) (r i), by
        rcases mem_zeroSumSubseqTuples.mp f.2 with ⟨hle, hsum⟩
        refine ⟨Multiset.le_iff_count.mpr fun a ↦ ?_, ?_⟩
        · rw [Multiset.count_sum', Multiset.count_sum']
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simp only [Multiset.count_replicate]
          split_ifs
          · exact hle i
          · exact le_rfl
        · simpa [multiset_sum_finset_sum, Multiset.sum_replicate] using hsum⟩
    invFun := fun T ↦
      ⟨fun i ↦ Multiset.count (r i) T.1, by
        have hT_eq : ∑ i, Multiset.replicate (Multiset.count (r i) T.1) (r i) = T.1 := by
          ext a
          by_cases ha : ∃ i, r i = a
          · rcases ha with ⟨i, rfl⟩
            exact count_sum_replicate_apply hr _ i
          · push Not at ha
            rw [count_sum_replicate_of_forall_ne r _ ha]
            have hle := Multiset.le_iff_count.mp T.2.1 a
            rw [count_sum_replicate_of_forall_ne r e ha, Nat.le_zero] at hle
            exact hle.symm
        refine mem_zeroSumSubseqTuples.mpr ⟨fun i ↦ ?_, ?_⟩
        · simpa [count_sum_replicate_apply hr e i] using Multiset.le_iff_count.mp T.2.1 (r i)
        · have hsum : (∑ i, Multiset.replicate (Multiset.count (r i) T.1) (r i)).sum = 0 := by
            rw [hT_eq, T.2.2]
          simpa [multiset_sum_finset_sum, Multiset.sum_replicate] using hsum⟩
    left_inv := fun f ↦ by
      ext i
      exact count_sum_replicate_apply hr f.1 i
    right_inv := fun T ↦ by
      ext a
      by_cases ha : ∃ i, r i = a
      · rcases ha with ⟨i, rfl⟩
        exact count_sum_replicate_apply hr _ i
      · push Not at ha
        rw [count_sum_replicate_of_forall_ne r _ ha]
        have hle := Multiset.le_iff_count.mp T.2.1 a
        rw [count_sum_replicate_of_forall_ne r e ha, Nat.le_zero] at hle
        exact hle.symm }

@[simp]
theorem zeroSumSubseqTuplesEquivSubmultisets_apply {ι G : Type*} [Fintype ι] [AddCommMonoid G]
    {r : ι → G} (hr : Function.Injective r) (e : ι → ℕ)
    (f : {f : ι → ℕ // f ∈ zeroSumSubseqTuples r e}) :
    (zeroSumSubseqTuplesEquivSubmultisets hr e f : Multiset G) =
      ∑ i, Multiset.replicate (f.1 i) (r i) := by
  rfl

@[simp]
theorem zeroSumSubseqTuplesEquivSubmultisets_symm_apply {ι G : Type*} [Fintype ι] [AddCommMonoid G]
    [DecidableEq G] {r : ι → G} (hr : Function.Injective r) (e : ι → ℕ)
    (T : {T : Multiset G // T ≤ ∑ i, Multiset.replicate (e i) (r i) ∧ T.sum = 0}) (i : ι) :
    ((zeroSumSubseqTuplesEquivSubmultisets hr e).symm T : ι → ℕ) i = Multiset.count (r i) T.1 := by
  change @Multiset.count G (Classical.decEq G) (r i) T.1 = Multiset.count (r i) T.1
  congr!

/-- When $r : \iota \to G$ is injective, `zeroSumMultCount r e` equals the cardinality of the type
of submultisets $T \le \sum_i \mathrm{replicate}(e_i, r_i)$ satisfying $\sum T = 0$. -/
theorem zeroSumMultCount_eq_card_submultisets {ι G : Type*} [Fintype ι] [AddCommMonoid G]
    {r : ι → G} (hr : Function.Injective r) (e : ι → ℕ) :
    zeroSumMultCount r e =
      Nat.card {T : Multiset G // T ≤ ∑ i, Multiset.replicate (e i) (r i) ∧ T.sum = 0} := by
  rw [← Nat.card_congr (zeroSumSubseqTuplesEquivSubmultisets hr e), Nat.card_eq_fintype_card,
    Fintype.card_coe, zeroSumMultCount_def]

end MultisetBridge

end AddCommMonoid

/-! ### 3. Invariance under additive and index equivalences -/

namespace AddEquiv

/-- Postcomposing a base family with an additive equivalence preserves the finite set of zero-sum
subsequence exponent tuples. -/
theorem zeroSumSubseqTuples_comp {ι G H : Type*} [Fintype ι] [AddCommMonoid G] [AddCommMonoid H]
    (eG : G ≃+ H) (r : ι → G) (e : ι → ℕ) :
    AddCommMonoid.zeroSumSubseqTuples (eG ∘ r) e = AddCommMonoid.zeroSumSubseqTuples r e := by
  ext f
  simp only [AddCommMonoid.mem_zeroSumSubseqTuples, Function.comp_apply]
  refine and_congr_right' ?_
  simp_rw [← map_nsmul, ← map_sum]
  rw [← map_zero eG, eG.injective.eq_iff]

/-- Postcomposing a base family with an additive equivalence preserves the zero-sum multiplicity
subsequence count. -/
theorem zeroSumMultCount_comp {ι G H : Type*} [Fintype ι] [AddCommMonoid G] [AddCommMonoid H]
    (eG : G ≃+ H) (r : ι → G) (e : ι → ℕ) :
    AddCommMonoid.zeroSumMultCount (eG ∘ r) e = AddCommMonoid.zeroSumMultCount r e := by
  rw [AddCommMonoid.zeroSumMultCount_def, AddCommMonoid.zeroSumMultCount_def,
    zeroSumSubseqTuples_comp]

end AddEquiv

namespace Equiv

/-- Reindexing both the base family and multiplicity bounds along a bijection preserves the
zero-sum multiplicity subsequence count. -/
theorem zeroSumMultCount_comp {ι κ G : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid G]
    (eι : κ ≃ ι) (r : ι → G) (e : ι → ℕ) :
    AddCommMonoid.zeroSumMultCount (r ∘ eι) (e ∘ eι) = AddCommMonoid.zeroSumMultCount r e := by
  rw [AddCommMonoid.zeroSumMultCount_def, AddCommMonoid.zeroSumMultCount_def]
  refine Finset.card_bij (fun f _ ↦ f ∘ eι.symm) (fun f hf ↦ ?_) (fun f₁ _ f₂ _ h ↦ ?_)
    fun g hg ↦ ?_
  · rcases AddCommMonoid.mem_zeroSumSubseqTuples.mp hf with ⟨hle, hsum⟩
    refine AddCommMonoid.mem_zeroSumSubseqTuples.mpr ⟨fun i ↦ ?_, ?_⟩
    · simpa using hle (eι.symm i)
    · rw [← eι.sum_comp]
      simpa [Function.comp_apply] using hsum
  · ext k
    simpa using congr_fun h (eι k)
  · rcases AddCommMonoid.mem_zeroSumSubseqTuples.mp hg with ⟨hle, hsum⟩
    refine ⟨g ∘ eι, AddCommMonoid.mem_zeroSumSubseqTuples.mpr ⟨fun k ↦ hle (eι k), ?_⟩, ?_⟩
    · simpa [Function.comp_apply] using (eι.sum_comp (fun i ↦ g i • r i)).trans hsum
    · ext i
      simp

end Equiv

/-! ### 4. Multiplicative unit-product subsequence tuples and counts (`CommMonoid`) -/

namespace CommMonoid

section SubseqTuples

variable {ι G : Type*} [Fintype ι] [CommMonoid G]

/-- For a finite family $r : \iota \to G$ in a commutative monoid $G$ with multiplicity bounds
$e : \iota \to \mathbb{N}$, `oneProdSubseqTuples r e` is the finite set of exponent tuples
$f : \iota \to \mathbb{N}$ satisfying $f_i \le e_i$ for every $i$ and $\prod_i r_i^{f_i} = 1$. -/
noncomputable def oneProdSubseqTuples (r : ι → G) (e : ι → ℕ) : Finset (ι → ℕ) :=
  let _ : DecidableEq ι := Classical.decEq ι
  @Finset.filter (ι → ℕ) (fun f ↦ ∏ i, r i ^ f i = 1) (Classical.decPred _)
    (Fintype.piFinset fun i ↦ Finset.Iic (e i))

/-- Definitional unfolding of `CommMonoid.oneProdSubseqTuples`. -/
theorem oneProdSubseqTuples_def (r : ι → G) (e : ι → ℕ) :
    oneProdSubseqTuples r e =
      let _ : DecidableEq ι := Classical.decEq ι
      @Finset.filter (ι → ℕ) (fun f ↦ ∏ i, r i ^ f i = 1) (Classical.decPred _)
        (Fintype.piFinset fun i ↦ Finset.Iic (e i)) := by
  rfl

/-- Explicit `Finset.filter` representation of `CommMonoid.oneProdSubseqTuples` when decidable
equality is available on `ι` and `G`. -/
theorem oneProdSubseqTuples_eq_filter [DecidableEq ι] [DecidableEq G] (r : ι → G) (e : ι → ℕ) :
    oneProdSubseqTuples r e =
      (Fintype.piFinset fun i ↦ Finset.Iic (e i)).filter (fun f ↦ ∏ i, r i ^ f i = 1) := by
  ext f
  simp [oneProdSubseqTuples_def]

@[simp, grind =]
theorem mem_oneProdSubseqTuples {r : ι → G} {e : ι → ℕ} {f : ι → ℕ} :
    f ∈ oneProdSubseqTuples r e ↔ (∀ i, f i ≤ e i) ∧ ∏ i, r i ^ f i = 1 := by
  simp [oneProdSubseqTuples_def]

/-- The zero exponent tuple always belongs to `CommMonoid.oneProdSubseqTuples r e`. -/
theorem zero_mem_oneProdSubseqTuples (r : ι → G) (e : ι → ℕ) :
    (0 : ι → ℕ) ∈ oneProdSubseqTuples r e := by
  simp

/-- When the full product $\prod_i r_i^{e_i}$ equals `1`, the upper-bound tuple $e$ itself belongs
to `CommMonoid.oneProdSubseqTuples r e`. -/
theorem self_mem_oneProdSubseqTuples {r : ι → G} {e : ι → ℕ} (hprod : ∏ i, r i ^ e i = 1) :
    e ∈ oneProdSubseqTuples r e :=
  mem_oneProdSubseqTuples.mpr ⟨fun _ ↦ le_rfl, hprod⟩

/-- The finite set `CommMonoid.oneProdSubseqTuples r e` is always nonempty because it contains the
zero tuple. -/
theorem oneProdSubseqTuples_nonempty (r : ι → G) (e : ι → ℕ) :
    (oneProdSubseqTuples r e).Nonempty :=
  ⟨0, zero_mem_oneProdSubseqTuples r e⟩

@[simp]
theorem zeroSumSubseqTuples_ofMul_eq (r : ι → G) (e : ι → ℕ) :
    AddCommMonoid.zeroSumSubseqTuples (fun i ↦ Additive.ofMul (r i)) e =
      oneProdSubseqTuples r e := by
  ext f
  simp [← ofMul_pow, ← ofMul_prod]

@[simp]
theorem oneProdSubseqTuples_ofAdd_eq {A : Type*} [AddCommMonoid A] (r : ι → A) (e : ι → ℕ) :
    oneProdSubseqTuples (fun i ↦ Multiplicative.ofAdd (r i)) e =
      AddCommMonoid.zeroSumSubseqTuples r e := by
  ext f
  simp [← ofAdd_nsmul, ← ofAdd_sum]

/-- The number of unit-product subsequence exponent tuples $f : \iota \to \mathbb{N}$ satisfying
$0 \le f_i \le e_i$ for all $i$ and $\prod_i r_i^{f_i} = 1$. -/
noncomputable def oneProdMultCount (r : ι → G) (e : ι → ℕ) : ℕ :=
  #(oneProdSubseqTuples r e)

/-- Definitional unfolding of `CommMonoid.oneProdMultCount`. -/
theorem oneProdMultCount_def (r : ι → G) (e : ι → ℕ) :
    oneProdMultCount r e = #(oneProdSubseqTuples r e) := by
  rfl

@[simp]
theorem zeroSumMultCount_ofMul_eq (r : ι → G) (e : ι → ℕ) :
    AddCommMonoid.zeroSumMultCount (fun i ↦ Additive.ofMul (r i)) e = oneProdMultCount r e := by
  rw [AddCommMonoid.zeroSumMultCount_def, oneProdMultCount_def, zeroSumSubseqTuples_ofMul_eq]

@[simp]
theorem oneProdMultCount_ofAdd_eq {A : Type*} [AddCommMonoid A] (r : ι → A) (e : ι → ℕ) :
    oneProdMultCount (fun i ↦ Multiplicative.ofAdd (r i)) e =
      AddCommMonoid.zeroSumMultCount r e := by
  rw [oneProdMultCount_def, AddCommMonoid.zeroSumMultCount_def, oneProdSubseqTuples_ofAdd_eq]

/-- Every multiplicity sequence in a commutative monoid has a positive number of unit-product
subsequence tuples. -/
theorem oneProdMultCount_pos (r : ι → G) (e : ι → ℕ) : 0 < oneProdMultCount r e := by
  rw [oneProdMultCount_def]
  exact Finset.card_pos.mpr (oneProdSubseqTuples_nonempty r e)

/-- At least one unit-product subsequence tuple (namely the empty tuple `0`) exists for any
multiplicity sequence. -/
theorem one_le_oneProdMultCount (r : ι → G) (e : ι → ℕ) : 1 ≤ oneProdMultCount r e :=
  oneProdMultCount_pos r e

/-- Any nonzero multiplicity tuple $e \neq 0$ whose full product $\prod_i r_i^{e_i}$ equals `1`
admits at least two unit-product subsequence tuples (`0` and `e`). -/
theorem two_le_oneProdMultCount {r : ι → G} {e : ι → ℕ} (he : e ≠ 0)
    (hprod : ∏ i, r i ^ e i = 1) : 2 ≤ oneProdMultCount r e := by
  rw [oneProdMultCount_def]
  exact Finset.one_lt_card.mpr
    ⟨0, zero_mem_oneProdSubseqTuples r e, e, self_mem_oneProdSubseqTuples hprod, he.symm⟩

@[simp]
theorem oneProdMultCount_of_isEmpty [IsEmpty ι] (r : ι → G) (e : ι → ℕ) :
    oneProdMultCount r e = 1 := by
  rw [← zeroSumMultCount_ofMul_eq, AddCommMonoid.zeroSumMultCount_of_isEmpty]

@[simp]
theorem oneProdMultCount_zero_right (r : ι → G) : oneProdMultCount r 0 = 1 := by
  rw [← zeroSumMultCount_ofMul_eq, AddCommMonoid.zeroSumMultCount_zero_right]

/-- Over a subsingleton commutative monoid, every bounded exponent tuple has product `1`, so the
unit-product multiplicity count equals $\prod_i (e_i + 1)$. -/
theorem oneProdMultCount_of_subsingleton [Subsingleton G] (r : ι → G) (e : ι → ℕ) :
    oneProdMultCount r e = ∏ i, (e i + 1) := by
  rw [← zeroSumMultCount_ofMul_eq]
  exact AddCommMonoid.zeroSumMultCount_of_subsingleton _ e

end SubseqTuples

end CommMonoid

namespace MulEquiv

/-- Postcomposing a base family with a multiplicative equivalence preserves the finite set of
unit-product subsequence exponent tuples. -/
theorem oneProdSubseqTuples_comp {ι G H : Type*} [Fintype ι] [CommMonoid G] [CommMonoid H]
    (eG : G ≃* H) (r : ι → G) (e : ι → ℕ) :
    CommMonoid.oneProdSubseqTuples (eG ∘ r) e = CommMonoid.oneProdSubseqTuples r e := by
  ext f
  simp only [CommMonoid.mem_oneProdSubseqTuples, Function.comp_apply]
  refine and_congr_right' ?_
  simp_rw [← map_pow, ← map_prod]
  rw [← map_one eG, eG.injective.eq_iff]

/-- Postcomposing a base family with a multiplicative equivalence preserves the unit-product
multiplicity subsequence count. -/
theorem oneProdMultCount_comp {ι G H : Type*} [Fintype ι] [CommMonoid G] [CommMonoid H]
    (eG : G ≃* H) (r : ι → G) (e : ι → ℕ) :
    CommMonoid.oneProdMultCount (eG ∘ r) e = CommMonoid.oneProdMultCount r e := by
  rw [CommMonoid.oneProdMultCount_def, CommMonoid.oneProdMultCount_def,
    oneProdSubseqTuples_comp]

end MulEquiv

namespace Equiv

/-- Reindexing both the base family and multiplicity bounds along a bijection preserves the
unit-product multiplicity subsequence count. -/
theorem oneProdMultCount_comp {ι κ G : Type*} [Fintype ι] [Fintype κ] [CommMonoid G]
    (eι : κ ≃ ι) (r : ι → G) (e : ι → ℕ) :
    CommMonoid.oneProdMultCount (r ∘ eι) (e ∘ eι) = CommMonoid.oneProdMultCount r e := by
  rw [← CommMonoid.zeroSumMultCount_ofMul_eq, ← CommMonoid.zeroSumMultCount_ofMul_eq]
  exact Equiv.zeroSumMultCount_comp eι (fun i ↦ Additive.ofMul (r i)) e

end Equiv

/-! ### 5. Character-sum subsequence counting formula (`AddCommGroup` and `CommGroup`) -/

namespace AddCommGroup

/-- **Subsequence counting formula (`Fintype` form)**: for a finite family $r : \iota \to G$ with
multiplicity bounds $e : \iota \to \mathbb{N}$ in a finite additive commutative group $G$, the
number of zero-sum subsequence exponent tuples equals
$|G|^{-1} \sum_{\chi \in \hat{G}} \prod_i \sum_{k=0}^{e_i} \chi(r_i)^k$. -/
theorem zeroSumMultCount_eq_character_sum_fintype {ι G : Type*} [Fintype ι] [AddCommGroup G]
    [Fintype G] (r : ι → G) (e : ι → ℕ) :
    (AddCommMonoid.zeroSumMultCount r e : ℂ) =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ χ : AddChar G ℂ, ∏ i, ∑ k ∈ Finset.range (e i + 1), (χ (r i)) ^ k := by
  classical
  have hrange : (fun i ↦ Finset.Iic (e i)) = fun i ↦ Finset.range (e i + 1) := by
    ext i k
    simp
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hind (a : G) :
      (if a = 0 then (1 : ℂ) else 0) = (Fintype.card G : ℂ)⁻¹ * ∑ χ : AddChar G ℂ, χ a := by
    rw [AddChar.sum_apply_eq_ite]
    split_ifs
    · exact (inv_mul_cancel₀ hcard_ne).symm
    · simp
  rw [AddCommMonoid.zeroSumMultCount_def, AddCommMonoid.zeroSumSubseqTuples_eq_filter, hrange,
    Finset.card_filter, Nat.cast_sum]
  simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hind, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hprod := map_prod χ.toMonoidHom (fun i ↦ Multiplicative.ofAdd (f i • r i)) Finset.univ
  rw [← ofAdd_sum] at hprod
  simp only [AddChar.toMonoidHom_apply, toAdd_ofAdd, χ.map_nsmul_eq_pow] at hprod
  exact hprod

/-- **Subsequence counting formula (`Finite` / `Nat.card` form)**: for a finite index type $\iota$
and a finite additive commutative group $G$, the count `AddCommMonoid.zeroSumMultCount r e` equals
$(\mathrm{Nat.card}\,G)^{-1} \sum_{\chi \in \hat{G}} \prod_i \sum_{k=0}^{e_i} \chi(r_i)^k$. -/
theorem zeroSumMultCount_eq_character_sum_finite {ι G : Type*} [Fintype ι] [AddCommGroup G]
    [Finite G] (r : ι → G) (e : ι → ℕ) :
    (AddCommMonoid.zeroSumMultCount r e : ℂ) =
      (Nat.card G : ℂ)⁻¹ *
        ∑ χ : AddChar G ℂ, ∏ i, ∑ k ∈ Finset.range (e i + 1), (χ (r i)) ^ k := by
  cases nonempty_fintype G
  rw [Nat.card_eq_fintype_card, zeroSumMultCount_eq_character_sum_fintype]

/-- **Subsequence counting formula (`Fin g` sequence form)**: for a finite additive commutative
group $G$ and a multiplicity sequence $S = (r_1^{e_1}, \dots, r_g^{e_g})$ indexed by `Fin g`, the
number of zero-sum subsequence tuples equals
$(\mathrm{Nat.card}\,G)^{-1} \sum_{\chi \in \hat{G}} \prod_{i=1}^g \sum_{k=0}^{e_i} \chi(r_i)^k$. -/
theorem zeroSumMultCount_eq_character_sum {G : Type*} [AddCommGroup G] [Finite G] {g : ℕ}
    (r : Fin g → G) (e : Fin g → ℕ) :
    (AddCommMonoid.zeroSumMultCount r e : ℂ) =
      (Nat.card G : ℂ)⁻¹ *
        ∑ χ : AddChar G ℂ, ∏ i : Fin g, ∑ k ∈ Finset.range (e i + 1), (χ (r i)) ^ k :=
  zeroSumMultCount_eq_character_sum_finite r e

/-- Over a trivial (`Subsingleton`) additive commutative group $G$, the dual group `AddChar G ℂ`
consists solely of the trivial character sending every element to $1$, and the character-sum
counting expression simplifies directly to $\prod_i (e_i + 1)$. -/
theorem character_sum_of_subsingleton {ι G : Type*} [Fintype ι] [AddCommGroup G] [Subsingleton G]
    (r : ι → G) (e : ι → ℕ) :
    (Nat.card G : ℂ)⁻¹ *
        ∑ χ : AddChar G ℂ, ∏ i, ∑ k ∈ Finset.range (e i + 1), (χ (r i)) ^ k =
      ∏ i, ((e i : ℂ) + 1) := by
  have huniv : (Finset.univ : Finset (AddChar G ℂ)) = {0} := by
    ext χ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext x
    rw [Subsingleton.elim x 0, AddChar.map_zero_eq_one, AddChar.zero_apply]
  have hcard : Nat.card G = 1 := Nat.card_eq_one_iff_unique.mpr ⟨‹Subsingleton G›, ⟨0⟩⟩
  rw [hcard, Nat.cast_one, inv_one, one_mul, huniv, Finset.sum_singleton]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

end AddCommGroup

namespace CommGroup

/-- Multiplicative isomorphism between the complex character group `G →* ℂˣ` of a commutative group
$G$ and `Multiplicative (AddChar (Additive G) ℂ)`. Every `ψ : AddChar (Additive G) ℂ` takes values
in `ℂˣ` because $\psi(x) \psi(x^{-1}) = \psi(1) = 1$. -/
def monoidHomComplexUnitsEquivAddChar {G : Type*} [CommGroup G] :
    (G →* ℂˣ) ≃* Multiplicative (AddChar (Additive G) ℂ) where
  toFun χ :=
    Multiplicative.ofAdd
      { toFun := fun a ↦ (χ (Additive.toMul a) : ℂ)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun a b ↦ by simp [toMul_add] }
  invFun ψ :=
    { toFun := fun x ↦
        { val := (Multiplicative.toAdd ψ) (Additive.ofMul x)
          inv := (Multiplicative.toAdd ψ) (Additive.ofMul x⁻¹)
          val_inv := by
            rw [← (Multiplicative.toAdd ψ).map_add_eq_mul, ← ofMul_mul, mul_inv_cancel, ofMul_one,
              (Multiplicative.toAdd ψ).map_zero_eq_one]
          inv_val := by
            rw [← (Multiplicative.toAdd ψ).map_add_eq_mul, ← ofMul_mul, inv_mul_cancel, ofMul_one,
              (Multiplicative.toAdd ψ).map_zero_eq_one] }
      map_one' := by
        ext
        simp
      map_mul' := fun x y ↦ by
        ext
        simp [ofMul_mul, AddChar.map_add_eq_mul] }
  left_inv χ := by
    ext x
    rfl
  right_inv ψ := by
    apply Multiplicative.toAdd.injective
    ext a
    rfl
  map_mul' χ₁ χ₂ := by
    apply Multiplicative.toAdd.injective
    ext a
    rfl

@[simp, grind =]
theorem monoidHomComplexUnitsEquivAddChar_apply {G : Type*} [CommGroup G] (χ : G →* ℂˣ)
    (a : Additive G) :
    (Multiplicative.toAdd (monoidHomComplexUnitsEquivAddChar χ)) a =
      (χ (Additive.toMul a) : ℂ) := by
  rfl

@[simp, grind =]
theorem coe_monoidHomComplexUnitsEquivAddChar_symm_apply {G : Type*} [CommGroup G]
    (ψ : Multiplicative (AddChar (Additive G) ℂ)) (x : G) :
    ((monoidHomComplexUnitsEquivAddChar.symm ψ x : ℂˣ) : ℂ) =
      (Multiplicative.toAdd ψ) (Additive.ofMul x) := by
  rfl

/-- **Multiplicative subsequence counting formula**: for a finite family $r : \iota \to G$ with
multiplicity bounds $e : \iota \to \mathbb{N}$ in a finite commutative group $G$, the number of
unit-product subsequence exponent tuples equals
$(\mathrm{Nat.card}\,G)^{-1} \sum_{\chi : G \to^* \mathbb{C}^\times}
\prod_i \sum_{k=0}^{e_i} \chi(r_i)^k$. -/
theorem oneProdMultCount_eq_character_sum {ι G : Type*} [Fintype ι] [CommGroup G] [Finite G]
    (r : ι → G) (e : ι → ℕ) :
    (CommMonoid.oneProdMultCount r e : ℂ) =
      (Nat.card G : ℂ)⁻¹ *
        ∑ χ : G →* ℂˣ, ∏ i, ∑ k ∈ Finset.range (e i + 1), ((χ (r i) : ℂˣ) : ℂ) ^ k := by
  rw [← CommMonoid.zeroSumMultCount_ofMul_eq, AddCommGroup.zeroSumMultCount_eq_character_sum_finite]
  have hcard : Nat.card (Additive G) = Nat.card G := Nat.card_congr Additive.toMul
  rw [hcard]
  congr 1
  refine Fintype.sum_equiv
    (Multiplicative.ofAdd.trans monoidHomComplexUnitsEquivAddChar.symm.toEquiv) _ _ fun ψ ↦ ?_
  simp

/-- `Fin g`-indexed specialization of `CommGroup.oneProdMultCount_eq_character_sum`. -/
theorem oneProdMultCount_eq_character_sum_fin {G : Type*} [CommGroup G] [Finite G] {g : ℕ}
    (r : Fin g → G) (e : Fin g → ℕ) :
    (CommMonoid.oneProdMultCount r e : ℂ) =
      (Nat.card G : ℂ)⁻¹ *
        ∑ χ : G →* ℂˣ, ∏ i : Fin g, ∑ k ∈ Finset.range (e i + 1), ((χ (r i) : ℂˣ) : ℂ) ^ k :=
  oneProdMultCount_eq_character_sum r e

/-- Over a trivial (`Subsingleton`) commutative group $G$, the character group `G →* ℂˣ` consists
solely of the trivial homomorphism `1`, and the character-sum counting expression simplifies
directly to $\prod_i (e_i + 1)$. -/
theorem character_sum_of_subsingleton {ι G : Type*} [Fintype ι] [CommGroup G] [Subsingleton G]
    (r : ι → G) (e : ι → ℕ) :
    (Nat.card G : ℂ)⁻¹ *
        ∑ χ : G →* ℂˣ, ∏ i, ∑ k ∈ Finset.range (e i + 1), ((χ (r i) : ℂˣ) : ℂ) ^ k =
      ∏ i, ((e i : ℂ) + 1) := by
  classical
  have huniv : (Finset.univ : Finset (G →* ℂˣ)) = {1} := by
    ext χ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext x
    rw [Subsingleton.elim x 1, map_one, MonoidHom.one_apply]
  have hcard : Nat.card G = 1 := Nat.card_eq_one_iff_unique.mpr ⟨‹Subsingleton G›, ⟨1⟩⟩
  rw [hcard, Nat.cast_one, inv_one, one_mul, huniv, Finset.sum_singleton]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

end CommGroup

/-! ### 6. Concrete benchmark on `ZMod 4` -/

namespace AddCommMonoid

/-- For the four prime-factor classes $(2, 2, 3, 1)$ in $\mathbb{Z}/4\mathbb{Z}$ with unit
multiplicities $(1, 1, 1, 1)$ — where two distinct prime factors lie in the order-$2$ class $2$ and
two lie in the inverse order-$4$ classes $3$ and $1$ — there are exactly $4$ zero-sum subsequence
tuples: $(0,0,0,0)$, $(1,1,0,0)$, $(0,0,1,1)$, and $(1,1,1,1)$. -/
theorem zeroSumMultCount_zmod_four_example :
    zeroSumMultCount ![2, 2, 3, (1 : ZMod 4)] ![1, 1, 1, 1] = 4 := by
  rw [zeroSumMultCount_def, zeroSumSubseqTuples_eq_filter]
  decide

end AddCommMonoid

end Papers.arxiv_2605_19177

end
