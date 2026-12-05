module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilong Hu, "A note on The asymptotic
   uniform distribution of subset sums", arXiv:2604.23787, https://arxiv.org/abs/2604.23787.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Li-Wan Explicit Subset-Sum Formula on Finite Abelian Groups

This file formalizes the Li-Wan explicit formula for the number of $k$-element subsets of a
finite abelian group $G$ summing to a prescribed target element $b \in G$, together with its
coordinate formulation on $\prod_{i=1}^s \mathbb{Z}/m_i\mathbb{Z}$, the main-term isolation at
$r = 1$, and sharp character-sum and divisor bounds on the error terms in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2604_23787.subsetSumCount`: the number $N(k, b)$ of $k$-element subsets of $G$
  whose elements sum to $b$.
* `Papers.arxiv_2604_23787.subsetSumPhi`: the intrinsic Möbius-cotorsion sum $\Phi(r, b)$ over
  divisors $d \mid r$ with $b \in d \cdot G$.
* `Papers.arxiv_2604_23787.coordSubsetSumPhi`: the coordinate Möbius-gcd sum $\Phi(r, b)$ on a
  finite product $\prod_{i=1}^s \mathbb{Z}/m_i\mathbb{Z}$.
* `Papers.arxiv_2604_23787.exists_addEquiv_pi_zmod`: structure theorem decomposing any finite
  abelian group as $\prod_{i=1}^s \mathbb{Z}/m_i\mathbb{Z}$ with $m_i > 0$.
* `Papers.arxiv_2604_23787.subsetSumPhi_eq_coordSubsetSumPhi`: equivalence between the intrinsic
  and coordinate definitions of $\Phi(r, b)$ under any additive isomorphism
  $G \simeq_+ \prod_{i=1}^s \mathbb{Z}/m_i\mathbb{Z}$.
* `Papers.arxiv_2604_23787.subsetSumPhi_eq_sum_addChar_of_orderOf`: character-order identity
  $\Phi(r, b) = \sum_{\psi, \mathrm{ord}(\psi) = r} \psi(-b)$.
* `Papers.arxiv_2604_23787.card_mul_subsetSumCount_eq_sum_divisors`: integer form of the Li-Wan
  explicit subset-sum formula.
* `Papers.arxiv_2604_23787.subsetSumCount_eq_explicit_formula`: real form of the Li-Wan explicit
  subset-sum formula on any finite abelian group $G$.
* `Papers.arxiv_2604_23787.subsetSumCount_eq_coord_explicit_formula`: real coordinate form of
  the Li-Wan explicit subset-sum formula on $G \simeq_+ \prod_{i=1}^s \mathbb{Z}/m_i\mathbb{Z}$.
* `Papers.arxiv_2604_23787.subsetSumCount_sub_main_term`: isolation of the $r = 1$ main term
  $\binom{n}{k} / n$ from the $r \ge 2$ divisor sum.
* `Papers.arxiv_2604_23787.abs_subsetSumPhi_le_card` and
  `Papers.arxiv_2604_23787.sum_erase_one_abs_subsetSumPhi_le`: upper bounds on $|\Phi(r, b)|$
  and on $\sum_{r \mid \gcd(n, k), r \ge 2} |\Phi(r, b)|$.

## Source correspondence

* Lines 140, 148-151: definition of $N(k, b)$, cyclic-factor decomposition
  $G \cong \mathbb{Z}_{n_1} \times \dots \times \mathbb{Z}_{n_s}$, definition of $\Phi(r, b)$, and
  the explicit subset-sum formula of Li and Wan.
* Line 153: identification of the $r = 1$ term as $\binom{n}{k}/n$ and upper bounds on the $r \ge 2$
  terms.

## Formalization Notes

* Line 140 contains a minor typographical slip writing "$k$-subsets of $A$" instead of "$k$-subsets
  of $G$"; `subsetSumCount` takes $k$-element subsets of $G$.
-/

public section

open scoped BigOperators ArithmeticFunction.Moebius DirectSum

namespace Papers.arxiv_2604_23787

/-! ### Subset-sum counting function -/

/-- The number of $k$-element subsets of a finite abelian group $G$ whose elements sum to $b$. -/
noncomputable def subsetSumCount (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ) (b : G) : ℕ := by
  classical
  exact ((Finset.univ.powersetCard k).filter (fun S : Finset G ↦ S.sum id = b)).card

/-- Unfolding characterization of `subsetSumCount` under decidable equality on $G$. -/
lemma subsetSumCount_def (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) (b : G) :
    subsetSumCount G k b =
      ((Finset.univ.powersetCard k).filter (fun S : Finset G ↦ S.sum id = b)).card := by
  unfold subsetSumCount
  congr 1
  ext S
  simp

/-- For $k = 0$, the empty subset sums to $0$, so $N(0, b)$ is $1$ at $b = 0$ and $0$ otherwise. -/
@[simp]
lemma subsetSumCount_zero (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (b : G) :
    subsetSumCount G 0 b = if b = 0 then 1 else 0 := by
  rw [subsetSumCount_def, Finset.powersetCard_zero]
  split_ifs with hb
  · subst hb
    have hflt : ({∅} : Finset (Finset G)).filter (fun S : Finset G ↦ S.sum id = 0) = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl
      simp
    rw [hflt, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS
    rw [Finset.mem_singleton] at hS
    subst hS
    exact Ne.symm hb

/-- At $b = 0$ and $k = 0$, there is exactly one subset (the empty set) summing to $0$. -/
@[simp]
lemma subsetSumCount_zero_zero (G : Type*) [AddCommGroup G] [Fintype G] :
    subsetSumCount G 0 0 = 1 := by
  classical
  simp [subsetSumCount_zero]

/-- When $k > |G|$, there are no $k$-element subsets of $G$, so $N(k, b) = 0$. -/
@[simp]
lemma subsetSumCount_of_gt_card {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ}
    (hk : Fintype.card G < k) (b : G) :
    subsetSumCount G k b = 0 := by
  classical
  rw [subsetSumCount_def]
  have hemp : (Finset.univ : Finset G).powersetCard k = ∅ := by
    rw [Finset.powersetCard_eq_empty, Finset.card_univ]
    exact hk
  simp [hemp]

/-- Summing $N(k, b)$ over all targets $b \in G$ counts all $k$-element subsets of $G$. -/
lemma sum_subsetSumCount_eq_choose (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ) :
    ∑ b : G, subsetSumCount G k b = (Fintype.card G).choose k := by
  classical
  simp_rw [subsetSumCount_def]
  rw [← Finset.card_biUnion]
  · have hbi :
        Finset.univ.biUnion
          (fun b : G ↦ (Finset.univ.powersetCard k).filter (fun S : Finset G ↦ S.sum id = b)) =
          Finset.univ.powersetCard k := by
      ext S
      simp
    rw [hbi, Finset.card_powersetCard, Finset.card_univ]
  · intro b₁ _ b₂ _ hne
    change Disjoint ((Finset.univ.powersetCard k).filter (fun S : Finset G ↦ S.sum id = b₁))
      ((Finset.univ.powersetCard k).filter (fun S : Finset G ↦ S.sum id = b₂))
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    rw [Finset.mem_filter] at hS₁ hS₂
    exact hne (hS₁.2.symm.trans hS₂.2)

/-- Subset-sum counts are invariant under additive group isomorphisms. -/
lemma subsetSumCount_equiv {G H : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] (e : G ≃+ H) (k : ℕ) (b : G) :
    subsetSumCount H k (e b) = subsetSumCount G k b := by
  classical
  rw [subsetSumCount_def, subsetSumCount_def]
  symm
  refine Finset.card_bij (fun S _ ↦ S.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_map, hS.1.2]
    · rw [Finset.sum_map]
      change ∑ x ∈ S, e x = e b
      rw [← map_sum e, ← hS.2]
      rfl
  · intro S₁ _ S₂ _ hEq
    exact Finset.map_injective e.toEquiv.toEmbedding hEq
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    refine ⟨T.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_map, hT.1.2]
      · rw [Finset.sum_map]
        change ∑ y ∈ T, e.symm y = b
        rw [← map_sum e.symm]
        have hsum : ∑ y ∈ T, y = e b := hT.2
        rw [hsum, e.symm_apply_apply]
    · ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hy
        exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

/-- Complementation symmetry: replacing each $k$-subset by its complement bijects subsets summing
to $b$ with $(|G| - k)$-subsets summing to $\sum_{x \in G} x - b$. -/
lemma subsetSumCount_card_sub (G : Type*) [AddCommGroup G] [Fintype G] {k : ℕ}
    (hk : k ≤ Fintype.card G) (b : G) :
    subsetSumCount G (Fintype.card G - k) ((∑ x : G, x) - b) = subsetSumCount G k b := by
  classical
  rw [subsetSumCount_def, subsetSumCount_def]
  symm
  refine Finset.card_bij (fun S _ ↦ Finset.univ \ S) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hS.1.2]
    · have hunion : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset hS.1.1
      have hdisj : Disjoint S (Finset.univ \ S) := Finset.disjoint_sdiff
      have hsum := Finset.sum_union hdisj (f := (id : G → G))
      rw [hunion] at hsum
      have hSsum : S.sum id = b := hS.2
      rw [hSsum] at hsum
      exact eq_sub_of_add_eq' hsum.symm
  · intro S₁ _ S₂ _ hEq
    have h₁ : Finset.univ \ (Finset.univ \ S₁) = S₁ := by simp
    have h₂ : Finset.univ \ (Finset.univ \ S₂) = S₂ := by simp
    rw [← h₁, hEq, h₂]
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    refine ⟨Finset.univ \ T, ?_, by simp⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hT.1.2,
        Nat.sub_sub_self hk]
    · have hunion : T ∪ (Finset.univ \ T) = Finset.univ := Finset.union_sdiff_of_subset hT.1.1
      have hdisj : Disjoint T (Finset.univ \ T) := Finset.disjoint_sdiff
      have hsum := Finset.sum_union hdisj (f := (id : G → G))
      rw [hunion] at hsum
      have hTsum : T.sum id = (∑ x : G, x) - b := hT.2
      rw [hTsum] at hsum
      have hsum' : ((∑ x : G, x) - b) + (Finset.univ \ T).sum id = ∑ x : G, x := hsum.symm
      calc
        (Finset.univ \ T).sum id = (∑ x : G, x) - ((∑ x : G, x) - b) := eq_sub_of_add_eq' hsum'
        _ = b := sub_sub_cancel _ _

/-! ### Intrinsic and coordinate Möbius-cotorsion sums -/

/-- The intrinsic Möbius-cotorsion sum $\Phi(r, b)$ on a finite abelian group $G$: the sum over
divisors $d \mid r$ such that $b \in d \cdot G$ of $\mu(r / d)$ times the $d$-torsion cardinality
$|\{x \in G : d \cdot x = 0\}|$. -/
noncomputable def subsetSumPhi (G : Type*) [AddCommGroup G] [Fintype G] (r : ℕ) (b : G) : ℤ := by
  classical
  exact ∑ d ∈ r.divisors,
    if b ∈ (nsmulAddMonoidHom d : G →+ G).range then
      ArithmeticFunction.moebius (r / d) *
        ((Finset.univ.filter (fun x : G ↦ d • x = 0)).card : ℤ)
    else 0

/-- Unfolding lemma for `subsetSumPhi` under decidable equality on $G$. -/
lemma subsetSumPhi_def (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (r : ℕ) (b : G) :
    subsetSumPhi G r b =
      ∑ d ∈ r.divisors,
        if ∃ y : G, d • y = b then
          ArithmeticFunction.moebius (r / d) *
            ((Finset.univ.filter (fun x : G ↦ d • x = 0)).card : ℤ)
        else 0 := by
  unfold subsetSumPhi
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hmem : b ∈ (nsmulAddMonoidHom d : G →+ G).range ↔ ∃ y : G, d • y = b := Iff.rfl
  by_cases hb : ∃ y : G, d • y = b
  · rw [ite_eq_left (hmem.mpr hb), ite_eq_left hb]
    congr 3
    ext x
    simp
  · have hnb : b ∉ (nsmulAddMonoidHom d : G →+ G).range := fun h ↦ hb (hmem.mp h)
    rw [ite_eq_right hnb, ite_eq_right hb]

/-- At $r = 1$, $\Phi(1, b) = 1$ for every $b \in G$. -/
@[simp]
lemma subsetSumPhi_one (G : Type*) [AddCommGroup G] [Fintype G] (b : G) :
    subsetSumPhi G 1 b = 1 := by
  classical
  unfold subsetSumPhi
  rw [Nat.divisors_one, Finset.sum_singleton]
  have hmem : b ∈ (nsmulAddMonoidHom 1 : G →+ G).range := ⟨b, one_smul ℕ b⟩
  rw [ite_eq_left hmem, Nat.div_self zero_lt_one, ArithmeticFunction.moebius_apply_one, one_mul]
  have hcard : (Finset.univ.filter (fun x : G ↦ (1 : ℕ) • x = 0)) = {0} := by
    ext x
    simp
  rw [hcard, Finset.card_singleton, Nat.cast_one]

/-- The intrinsic Möbius-cotorsion sum $\Phi(r, b)$ is invariant under additive isomorphisms. -/
lemma subsetSumPhi_equiv {G H : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] (e : G ≃+ H) (r : ℕ) (b : G) :
    subsetSumPhi H r (e b) = subsetSumPhi G r b := by
  classical
  unfold subsetSumPhi
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hrange : e b ∈ (nsmulAddMonoidHom d : H →+ H).range ↔
      b ∈ (nsmulAddMonoidHom d : G →+ G).range := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨e.symm y, ?_⟩
      apply e.injective
      change e (d • e.symm y) = e b
      rw [map_nsmul, e.apply_symm_apply]
      exact hy
    · rintro ⟨x, hx⟩
      refine ⟨e x, ?_⟩
      change d • e x = e b
      rw [← map_nsmul]
      exact congrArg e hx
  have hker : (Finset.univ.filter (fun y : H ↦ d • y = 0)).card =
      (Finset.univ.filter (fun x : G ↦ d • x = 0)).card := by
    symm
    refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← map_nsmul, hx.2, map_zero]
    · intro x₁ _ x₂ _ hEq
      exact e.injective hEq
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← map_nsmul, hy.2, map_zero]
  by_cases hb : b ∈ (nsmulAddMonoidHom d : G →+ G).range
  · have heb : e b ∈ (nsmulAddMonoidHom d : H →+ H).range := hrange.mpr hb
    rw [ite_eq_left heb, ite_eq_left hb, hker]
  · have heb : e b ∉ (nsmulAddMonoidHom d : H →+ H).range := fun h ↦ hb (hrange.mp h)
    rw [ite_eq_right heb, ite_eq_right hb]

/-- The coordinate Möbius-gcd sum $\Phi(r, b)$ on $\prod_{i=1}^s \mathbb{Z}/m_i\mathbb{Z}$. -/
def coordSubsetSumPhi {s : ℕ} (m : Fin s → ℕ) (r : ℕ) (b : ∀ i : Fin s, ZMod (m i)) : ℤ :=
  ∑ d ∈ r.divisors,
    if ∀ i : Fin s, Nat.gcd (m i) d ∣ (b i).val then
      ArithmeticFunction.moebius (r / d) * (∏ i : Fin s, (Nat.gcd (m i) d : ℤ))
    else 0

/-- Unfolding lemma for `coordSubsetSumPhi`. -/
lemma coordSubsetSumPhi_def {s : ℕ} (m : Fin s → ℕ) (r : ℕ) (b : ∀ i : Fin s, ZMod (m i)) :
    coordSubsetSumPhi m r b =
      ∑ d ∈ r.divisors,
        if ∀ i : Fin s, Nat.gcd (m i) d ∣ (b i).val then
          ArithmeticFunction.moebius (r / d) * (∏ i : Fin s, (Nat.gcd (m i) d : ℤ))
        else 0 := by
  rfl

/-- Every finite abelian group decomposes as a finite product
$\prod_{i=1}^s \mathbb{Z}/m_i\mathbb{Z}$ with positive moduli $m_i > 0$. -/
theorem exists_addEquiv_pi_zmod (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ (s : ℕ) (m : Fin s → ℕ), (∀ i, 0 < m i) ∧ Nonempty (G ≃+ ∀ i : Fin s, ZMod (m i)) := by
  obtain ⟨ι, hι, n, hn, ⟨e₁⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let m : Fin (Fintype.card ι) → ℕ := fun i ↦ n (σ.symm i)
  have hm : ∀ i, 0 < m i := fun i ↦ Nat.lt_trans zero_lt_one (hn (σ.symm i))
  let e₂ : (⨁ i : ι, ZMod (n i)) ≃+ (∀ i : ι, ZMod (n i)) := DirectSum.addEquivProd _
  let eqv : (∀ j : Fin (Fintype.card ι), ZMod (m j)) ≃ (∀ i : ι, ZMod (n i)) :=
    Equiv.piCongrLeft (fun i ↦ ZMod (n i)) σ.symm
  let e₃ : (∀ i : ι, ZMod (n i)) ≃+ (∀ j : Fin (Fintype.card ι), ZMod (m j)) :=
    { toFun := eqv.symm
      invFun := eqv
      left_inv := eqv.right_inv
      right_inv := eqv.left_inv
      map_add' := fun f₁ f₂ ↦ by
        ext j
        exact Equiv.piCongrLeft_symm_apply (fun i ↦ ZMod (n i)) σ.symm (f₁ + f₂) j }
  exact ⟨Fintype.card ι, m, hm, ⟨e₁.trans (e₂.trans e₃)⟩⟩

/-- In $\mathbb{Z}/m\mathbb{Z}$ with $m > 0$, an element $x$ lies in
$d \cdot (\mathbb{Z}/m\mathbb{Z})$ if and only if $\gcd(m, d)$ divides `x.val`. -/
private lemma zmod_mem_range_nsmul_iff {m : ℕ} (hm : 0 < m) (d : ℕ) (x : ZMod m) :
    x ∈ (nsmulAddMonoidHom d : ZMod m →+ ZMod m).range ↔ Nat.gcd m d ∣ x.val := by
  have : NeZero m := ⟨hm.ne'⟩
  constructor
  · rintro ⟨y, hy⟩
    change d • y = x at hy
    have hcast : ((d * y.val : ℕ) : ZMod m) = ((x.val : ℕ) : ZMod m) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hy]
    rw [ZMod.natCast_eq_natCast_iff] at hcast
    have hdvd : (Nat.gcd m d : ℤ) ∣ (x.val : ℤ) := by
      have hmod := hcast.symm.dvd
      have h1 : (Nat.gcd m d : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m d)
      have h2 : (Nat.gcd m d : ℤ) ∣ (d * y.val : ℤ) := by
        refine dvd_mul_of_dvd_left ?_ _
        exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m d)
      have hsub : (Nat.gcd m d : ℤ) ∣ (d * y.val : ℤ) - (x.val : ℤ) := dvd_trans h1 hmod
      exact (Int.dvd_iff_dvd_of_dvd_sub hsub).mp h2
    exact Int.natCast_dvd_natCast.mp hdvd
  · rintro ⟨k, hk⟩
    let u : ℤ := Nat.gcdA m d
    let v : ℤ := Nat.gcdB m d
    have hbez : (Nat.gcd m d : ℤ) = (m : ℤ) * u + (d : ℤ) * v := Nat.gcd_eq_gcd_ab m d
    refine ⟨((v * k : ℤ) : ZMod m), ?_⟩
    change d • ((v * k : ℤ) : ZMod m) = x
    have hx : (x : ZMod m) = ((x.val : ℕ) : ZMod m) := (ZMod.natCast_zmod_val x).symm
    rw [hx, hk]
    have hbez_k : ((Nat.gcd m d * k : ℕ) : ℤ) = (m : ℤ) * (u * k) + (d : ℤ) * (v * k) := by
      push_cast
      rw [hbez]
      ring
    have hzmod := congrArg (Int.cast : ℤ → ZMod m) hbez_k
    push_cast at hzmod
    rw [ZMod.natCast_self, zero_mul, zero_add] at hzmod
    rw [nsmul_eq_mul]
    push_cast
    exact hzmod.symm

/-- In $\mathbb{Z}/m\mathbb{Z}$ with $m > 0$, the subgroup of $d$-torsion elements has cardinality
$\gcd(m, d)$. -/
private lemma zmod_card_torsion_eq_gcd {m : ℕ} [NeZero m] (d : ℕ) :
    (Finset.univ.filter (fun x : ZMod m ↦ d • x = 0)).card = Nat.gcd m d := by
  have hm : 0 < m := NeZero.pos m
  rcases eq_or_ne d 0 with rfl | hd
  · simp [ZMod.card]
  · let q := m / Nat.gcd m d
    have hq_dvd : Nat.gcd m d ∣ m := Nat.gcd_dvd_left m d
    have hmq : q * Nat.gcd m d = m := Nat.div_mul_cancel hq_dvd
    have hq_pos : 0 < q := by
      by_contra hle
      rw [Nat.not_lt, Nat.le_zero] at hle
      rw [hle, zero_mul] at hmq
      exact hm.ne hmq
    have hbij : (Finset.univ.filter (fun x : ZMod m ↦ d • x = 0)) =
        (Finset.range (Nat.gcd m d)).image (fun j : ℕ ↦ ((j * q : ℕ) : ZMod m)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx
        have hcast : ((d * x.val : ℕ) : ZMod m) = 0 := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hx]
        rw [ZMod.natCast_eq_zero_iff] at hcast
        have hdiv_dvd : q ∣ x.val := by
          have hd' : d = (d / Nat.gcd m d) * Nat.gcd m d :=
            (Nat.div_mul_cancel (Nat.gcd_dvd_right m d)).symm
          have hcop : Nat.Coprime q (d / Nat.gcd m d) :=
            Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left d hm)
          have hmul_dvd : q * Nat.gcd m d ∣ ((d / Nat.gcd m d) * x.val) * Nat.gcd m d := by
            rw [hmq]
            have hrew : ((d / Nat.gcd m d) * x.val) * Nat.gcd m d = d * x.val := by
              calc
                (d / Nat.gcd m d) * x.val * Nat.gcd m d =
                    ((d / Nat.gcd m d) * Nat.gcd m d) * x.val := by ring
                _ = d * x.val := by rw [← hd']
            rwa [hrew]
          have hqd : q ∣ (d / Nat.gcd m d) * x.val :=
            Nat.dvd_of_mul_dvd_mul_right (Nat.gcd_pos_of_pos_left d hm) hmul_dvd
          exact hcop.dvd_of_dvd_mul_left hqd
        obtain ⟨j, hj⟩ := hdiv_dvd
        have hj_lt : j < Nat.gcd m d := by
          by_contra hge
          rw [Nat.not_lt] at hge
          have hval_ge : m ≤ x.val := by
            calc
              m = Nat.gcd m d * q := by rw [mul_comm, hmq]
              _ ≤ j * q := Nat.mul_le_mul_right q hge
              _ = x.val := by rw [hj, mul_comm]
          exact (not_le_of_gt x.val_lt) hval_ge
        refine ⟨j, hj_lt, ?_⟩
        rw [mul_comm j q, ← hj, ZMod.natCast_zmod_val]
      · rintro ⟨j, _, rfl⟩
        rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        have hd_gcd : Nat.gcd m d ∣ d := Nat.gcd_dvd_right m d
        obtain ⟨c, hc⟩ := hd_gcd
        use c * j
        calc
          d * (j * q) = (Nat.gcd m d * c) * (j * q) := by
            nth_rw 1 [hc]
          _ = (q * Nat.gcd m d) * (c * j) := by ring
          _ = m * (c * j) := by rw [hmq]
    have hcard_eq := congrArg Finset.card hbij
    rw [hcard_eq, Finset.card_image_of_injOn, Finset.card_range]
    intro j₁ hj₁ j₂ hj₂ hEq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hlt₁ : j₁ * q < m := by
      calc
        j₁ * q < Nat.gcd m d * q := Nat.mul_lt_mul_of_pos_right hj₁ hq_pos
        _ = m := by rw [mul_comm, hmq]
    have hlt₂ : j₂ * q < m := by
      calc
        j₂ * q < Nat.gcd m d * q := Nat.mul_lt_mul_of_pos_right hj₂ hq_pos
        _ = m := by rw [mul_comm, hmq]
    have hval := congrArg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    exact Nat.eq_of_mul_eq_mul_right hq_pos hval

/-- Under any additive isomorphism $G \simeq_+ \prod_{i=1}^s \mathbb{Z}/m_i\mathbb{Z}$ with
positive moduli $m_i > 0$, the intrinsic Möbius-cotorsion sum `subsetSumPhi` coincides with the
coordinate formula `coordSubsetSumPhi`. -/
theorem subsetSumPhi_eq_coordSubsetSumPhi (G : Type*) [AddCommGroup G] [Fintype G]
    {s : ℕ} (m : Fin s → ℕ) (hm : ∀ i, 0 < m i) (e : G ≃+ ∀ i : Fin s, ZMod (m i))
    (r : ℕ) (b : G) :
    subsetSumPhi G r b = coordSubsetSumPhi m r (e b) := by
  have : ∀ i, NeZero (m i) := fun i ↦ ⟨(hm i).ne'⟩
  rw [← subsetSumPhi_equiv e, subsetSumPhi_def]
  unfold coordSubsetSumPhi
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hmem : (∃ y : ∀ i : Fin s, ZMod (m i), d • y = e b) ↔
      ∀ i : Fin s, Nat.gcd (m i) d ∣ (e b i).val := by
    constructor
    · rintro ⟨y, hy⟩ i
      refine (zmod_mem_range_nsmul_iff (hm i) d (e b i)).mp ⟨y i, ?_⟩
      exact congrFun hy i
    · intro h
      have hex : ∀ i, ∃ y : ZMod (m i), d • y = e b i := fun i ↦
        (zmod_mem_range_nsmul_iff (hm i) d (e b i)).mpr (h i)
      choose y hy using hex
      refine ⟨y, ?_⟩
      ext i
      exact hy i
  by_cases hc : ∀ i : Fin s, Nat.gcd (m i) d ∣ (e b i).val
  · rw [ite_eq_left (hmem.mpr hc), ite_eq_left hc]
    congr 1
    let F : ∀ i : Fin s, Finset (ZMod (m i)) :=
      fun i ↦ Finset.univ.filter (fun z : ZMod (m i) ↦ d • z = 0)
    have hset :
        (Finset.univ.filter (fun x : ∀ i : Fin s, ZMod (m i) ↦ d • x = 0)) =
          Fintype.piFinset F := by
      ext x
      simp [F, funext_iff]
    rw [hset, Fintype.card_piFinset, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [zmod_card_torsion_eq_gcd (m := m i) d]
  · have hnc : ¬∃ y : ∀ i : Fin s, ZMod (m i), d • y = e b := fun h ↦ hc (hmem.mp h)
    rw [ite_eq_right hnc, ite_eq_right hc]

/-! ### Character-order identity and Möbius inversion -/

/-- The quotient of a finite abelian group $G$ by $d \cdot G$ has `Nat.card` equal to the
$d$-torsion cardinality $|\{x \in G : d \cdot x = 0\}|$. -/
private lemma natCard_quotient_range_nsmul_eq_card_torsion (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] (d : ℕ) :
    Nat.card (G ⧸ (nsmulAddMonoidHom d : G →+ G).range) =
      (Finset.univ.filter (fun x : G ↦ d • x = 0)).card := by
  let φ : G →+ G := nsmulAddMonoidHom d
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.range
  have h2 := AddSubgroup.card_ker_mul_card_range φ
  have hr_pos : 0 < Nat.card φ.range := Nat.card_pos
  have hq_eq_ker : Nat.card (G ⧸ φ.range) = Nat.card φ.ker :=
    Nat.eq_of_mul_eq_mul_right hr_pos (h1.symm.trans h2.symm)
  rw [hq_eq_ker, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine Fintype.card_of_bijective (f := fun x : φ.ker ↦ (⟨x.1, ?_⟩ :
      {x : G // x ∈ Finset.univ.filter (fun x : G ↦ d • x = 0)})) ?_
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, x.2⟩
  · refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
    · exact Subtype.ext (Subtype.mk.inj h)
    · have hy := (Finset.mem_filter.mp y.2).2
      exact ⟨⟨y.1, hy⟩, rfl⟩

/-- Summing $\psi(-b)$ over all characters $\psi \in \widehat{G}$ satisfying $\psi^d = 1$ yields
$[G : d \cdot G]$ when $b \in d \cdot G$ and $0$ otherwise. -/
private lemma sum_addChar_pow_eq_one (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (d : ℕ) (b : G) :
    (∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ ↦ ψ ^ d = 1), ψ (-b)) =
      if ∃ y : G, d • y = b then
        ((Finset.univ.filter (fun x : G ↦ d • x = 0)).card : ℂ)
      else 0 := by
  let H : AddSubgroup G := (nsmulAddMonoidHom d : G →+ G).range
  let mkQ : G →+ G ⧸ H := QuotientAddGroup.mk' H
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let _ : DecidableEq (G ⧸ H) := Classical.decEq (G ⧸ H)
  have hpow : ∀ ψ : AddChar G ℂ, ψ ^ d = 1 ↔ H ≤ ψ.toAddMonoidHom.ker := by
    intro ψ
    rw [AddChar.eq_one_iff]
    constructor
    · intro h x hx
      rcases hx with ⟨y, rfl⟩
      change Additive.ofMul (ψ (d • y)) = 0
      rw [AddChar.map_nsmul_eq_pow, ← pow_apply, h y]
      rfl
    · intro h y
      rw [pow_apply, ← AddChar.map_nsmul_eq_pow]
      have hy : d • y ∈ H := ⟨y, rfl⟩
      have hker := h hy
      exact Additive.ofMul.injective hker
  have hbij :
      (∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ ↦ ψ ^ d = 1), ψ (-b)) =
        ∑ χ : AddChar (G ⧸ H) ℂ, χ (mkQ (-b)) := by
    symm
    refine Finset.sum_bij (fun χ _ ↦ χ.compAddMonoidHom mkQ) ?_ ?_ ?_ ?_
    · intro χ _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (hpow _).mpr ?_⟩
      intro x hx
      change Additive.ofMul (χ (mkQ x)) = 0
      have hmk : mkQ x = 0 := (QuotientAddGroup.eq_zero_iff x).mpr hx
      rw [hmk, AddChar.map_zero_eq_one]
      rfl
    · intro χ₁ _ χ₂ _ hEq
      exact AddChar.compAddMonoidHom_injective_left mkQ (QuotientAddGroup.mk'_surjective H) hEq
    · intro ψ hψ
      rw [Finset.mem_filter] at hψ
      have hker : H ≤ ψ.toAddMonoidHom.ker := (hpow ψ).mp hψ.2
      let fQ : G ⧸ H →+ Additive ℂ := QuotientAddGroup.lift H ψ.toAddMonoidHom hker
      let χ : AddChar (G ⧸ H) ℂ := AddChar.toAddMonoidHomEquiv.symm fQ
      refine ⟨χ, Finset.mem_univ _, ?_⟩
      ext x
      rfl
    · intro χ _
      rfl
  rw [hbij, AddChar.sum_apply_eq_ite]
  have hmk_zero : mkQ (-b) = 0 ↔ ∃ y : G, d • y = b := by
    rw [map_neg, neg_eq_zero]
    exact QuotientAddGroup.eq_zero_iff b
  have hcardQ : Fintype.card (G ⧸ H) = (Finset.univ.filter (fun x : G ↦ d • x = 0)).card := by
    rw [← Nat.card_eq_fintype_card, natCard_quotient_range_nsmul_eq_card_torsion G d]
  classical
  by_cases hb : ∃ y : G, d • y = b
  · rw [ite_eq_left (hmk_zero.mpr hb), ite_eq_left hb, hcardQ]
  · have hnb : mkQ (-b) ≠ 0 := fun h ↦ hb (hmk_zero.mp h)
    rw [ite_eq_right hnb, ite_eq_right hb]

/-- By Möbius inversion, the complex cast of `subsetSumPhi G r b` equals the sum of $\psi(-b)$ over
all complex additive characters $\psi \in \widehat{G}$ of exact order $r$. -/
theorem subsetSumPhi_eq_sum_addChar_of_orderOf (G : Type*) [AddCommGroup G] [Fintype G]
    {r : ℕ} (hr : 0 < r) (b : G) :
    (subsetSumPhi G r b : ℂ) =
      ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = r), ψ (-b) := by
  classical
  let f : ℕ → ℂ := fun m ↦
    ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = m), ψ (-b)
  let g : ℕ → ℂ := fun d ↦
    if ∃ y : G, d • y = b then
      ((Finset.univ.filter (fun x : G ↦ d • x = 0)).card : ℂ)
    else 0
  have hfg : ∀ d > 0, ∑ m ∈ d.divisors, f m = g d := by
    intro d hd
    have hbi :
        (d.divisors.biUnion (fun m ↦ Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = m))) =
          Finset.univ.filter (fun ψ : AddChar G ℂ ↦ ψ ^ d = 1) := by
      ext ψ
      simp only [Finset.mem_biUnion, Nat.mem_divisors, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨m, ⟨hmd, _⟩, rfl⟩
        exact orderOf_dvd_iff_pow_eq_one.mp hmd
      · intro hpow
        exact ⟨orderOf ψ, ⟨orderOf_dvd_iff_pow_eq_one.mpr hpow, hd.ne'⟩, rfl⟩
    have hdisj :
        (d.divisors : Set ℕ).PairwiseDisjoint
          (fun m ↦ Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = m)) := by
      intro m₁ _ m₂ _ hne
      change Disjoint (Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = m₁))
        (Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = m₂))
      rw [Finset.disjoint_left]
      intro ψ h₁ h₂
      rw [Finset.mem_filter] at h₁ h₂
      exact hne (h₁.2.symm.trans h₂.2)
    change ∑ m ∈ d.divisors,
        (∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = m), ψ (-b)) = g d
    rw [← Finset.sum_biUnion hdisj, hbi]
    exact sum_addChar_pow_eq_one G d b
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ)).mp hfg r hr
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ (μ x : ℂ) * g y)] at hinv
  change _ = f r
  rw [← hinv, subsetSumPhi_def]
  push_cast
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  dsimp [g]
  split_ifs <;> ring

/-! ### Character-coset polynomial identity and explicit formula -/

/-- For a primitive $r$-th root of unity $\zeta \in \mathbb{C}$, the polynomial product
$\prod_{j=0}^{r-1} (1 + \zeta^j X)$ equals $1 - (-X)^r$. -/
private lemma prod_one_add_primitiveRoot_mul_X {r : ℕ} (hr : 0 < r) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) :
    ∏ j ∈ Finset.range r, (1 + Polynomial.C (ζ ^ j) * Polynomial.X) =
      (1 : Polynomial ℂ) - (-Polynomial.X) ^ r := by
  classical
  have : NeZero r := ⟨hr.ne'⟩
  have hroots : Polynomial.nthRootsFinset r (1 : ℂ) = (Finset.range r).image (fun j ↦ ζ ^ j) := by
    ext z
    rw [Polynomial.mem_nthRootsFinset hr, Finset.mem_image]
    constructor
    · intro hz
      obtain ⟨j, hj, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
      exact ⟨j, Finset.mem_range.mpr hj, rfl⟩
    · rintro ⟨j, _, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hinj : Set.InjOn (fun j : ℕ ↦ ζ ^ j) (Finset.range r) := by
    intro i hi j hj hij
    exact hζ.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  have hXpow : (Polynomial.X : Polynomial ℂ) ^ r - 1 =
      ∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (ζ ^ j)) := by
    rw [Polynomial.X_pow_sub_one_eq_prod hr hζ, hroots, Finset.prod_image hinj]
  apply Polynomial.eq_of_infinite_eval_eq
  have hset : (Set.univ \ ({0} : Set ℂ)) ⊆
      {x : ℂ | Polynomial.eval x (∏ j ∈ Finset.range r, (1 + Polynomial.C (ζ ^ j) * Polynomial.X)) =
        Polynomial.eval x ((1 : Polynomial ℂ) - (-Polynomial.X) ^ r)} := by
    intro x hx
    have hx0 : x ≠ 0 := hx.2
    simp only [Set.mem_ofPred_eq]
    rw [Polynomial.eval_prod]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_neg]
    have hnx : -x ≠ 0 := neg_ne_zero.mpr hx0
    have hfactor : ∀ j ∈ Finset.range r, 1 + ζ ^ j * x = (-x) * ((-x)⁻¹ - ζ ^ j) := by
      intro j _
      field_simp [hnx]
      ring
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range]
    have heval := congrArg (Polynomial.eval (-x)⁻¹) hXpow
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod] at heval
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at heval
    rw [← heval, mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hnx, one_pow]
  exact (Set.infinite_univ.sdiff (Set.finite_singleton 0)).mono hset

/-- If $\psi \in \widehat{G}$ has order $r$, then its values partition $G$ into $|G|/r$ fibers of
equal size over the $r$-th roots of unity, giving $\prod_{g \in G} (1 + \psi(g) X) =
(1 - (-X)^r)^{|G|/r}$. -/
private lemma prod_one_add_addChar_mul_X (G : Type*) [AddCommGroup G] [Fintype G]
    (ψ : AddChar G ℂ) :
    ∏ g : G, (1 + Polynomial.C (ψ g) * Polynomial.X) =
      ((1 : Polynomial ℂ) - (-Polynomial.X) ^ orderOf ψ) ^ (Fintype.card G / orderOf ψ) := by
  classical
  let r := orderOf ψ
  have hr_pos : 0 < r := orderOf_pos ψ
  have : NeZero r := ⟨hr_pos.ne'⟩
  let _ : Fintype (rootsOfUnity r ℂ) := Fintype.ofFinite (rootsOfUnity r ℂ)
  -- View `ψ` as a group homomorphism from `Multiplicative G` into `rootsOfUnity r ℂ`.
  let φ : Multiplicative G →* rootsOfUnity r ℂ :=
    { toFun := fun g ↦
        rootsOfUnity.mkOfPowEq (ψ (Multiplicative.toAdd g)) (by
          rw [← pow_apply, pow_orderOf_eq_one, one_apply])
      map_one' := by
        ext
        simp
      map_mul' := fun x y ↦ by
        ext
        simp [AddChar.map_add_eq_mul] }
  -- Show `φ` is surjective because `rootsOfUnity r ℂ` has cardinality `r` and `φ.range` has
  -- exponent `r`.
  have hsurj : Function.Surjective φ := by
    have hcard_top : Nat.card (rootsOfUnity r ℂ) = r :=
      (Complex.isPrimitiveRoot_exp r hr_pos.ne').card_rootsOfUnity
    let m := Nat.card φ.range
    have hm_pos : 0 < m := Nat.card_pos
    have hpow_m : ∀ x : Multiplicative G, (φ x) ^ m = 1 := by
      intro x
      have hx : (⟨φ x, ⟨x, rfl⟩⟩ : φ.range) ^ m = 1 := pow_card_eq_one'
      exact congrArg Subtype.val hx
    have hψ_m : ψ ^ m = 1 := by
      ext g
      rw [pow_apply, one_apply]
      have hg := congrArg (fun u : rootsOfUnity r ℂ ↦ ((u : ℂˣ) : ℂ))
        (hpow_m (Multiplicative.ofAdd g))
      simpa [φ] using hg
    have hr_le_m : r ≤ m := Nat.le_of_dvd hm_pos (orderOf_dvd_of_pow_eq_one hψ_m)
    have hm_le_r : m ≤ r := by
      rw [← hcard_top]
      exact Subgroup.card_le_card_group φ.range
    have hm_eq : m = r := le_antisymm hm_le_r hr_le_m
    have hrange_top : φ.range = ⊤ :=
      Subgroup.eq_top_of_card_eq φ.range (hm_eq.trans hcard_top.symm)
    exact MonoidHom.range_eq_top.mp hrange_top
  -- Count each fiber of `φ`: every fiber is a coset of `φ.ker` of size `|G| / r`.
  have hker_mul : Fintype.card φ.ker * r = Fintype.card G := by
    have h := Subgroup.card_ker_mul_card_of_surjective hsurj
    have hcard_roots : Nat.card (rootsOfUnity r ℂ) = r :=
      (Complex.isPrimitiveRoot_exp r hr_pos.ne').card_rootsOfUnity
    rw [hcard_roots, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative] at h
    exact h
  have hker_card : Fintype.card φ.ker = Fintype.card G / r := by
    rw [← hker_mul, Nat.mul_div_cancel _ hr_pos]
  have hfiber_card : ∀ u : rootsOfUnity r ℂ,
      (Finset.univ.filter (fun g : G ↦ φ (Multiplicative.ofAdd g) = u)).card =
        Fintype.card G / r := by
    intro u
    obtain ⟨g₀, hg₀⟩ := hsurj u
    rw [← hker_card]
    symm
    refine Finset.card_bij (fun k _ ↦ Multiplicative.toAdd (g₀ * k.1)) ?_ ?_ ?_
    · intro k _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hk : φ k.1 = 1 := k.2
      simp [map_mul, hg₀, hk]
    · intro k₁ _ k₂ _ hEq
      have hEq' : g₀ * k₁.1 = g₀ * k₂.1 := Multiplicative.toAdd.injective hEq
      exact Subtype.ext (mul_left_cancel hEq')
    · intro g hg
      rw [Finset.mem_filter] at hg
      refine ⟨⟨g₀⁻¹ * Multiplicative.ofAdd g, ?_⟩, Finset.mem_univ _, ?_⟩
      · rw [MonoidHom.mem_ker, map_mul, map_inv, hg₀, hg.2, inv_mul_cancel]
      · simp
  -- Partition the product over `G` by fibers of `φ`.
  have hpart :
      ∏ g : G, (1 + Polynomial.C (ψ g) * Polynomial.X) =
        ∏ u : rootsOfUnity r ℂ,
          (1 + Polynomial.C (((u : ℂˣ) : ℂ)) * Polynomial.X) ^ (Fintype.card G / r) := by
    have hbi :
        (Finset.univ : Finset G) =
          (Finset.univ : Finset (rootsOfUnity r ℂ)).biUnion
            (fun u : rootsOfUnity r ℂ ↦
              Finset.univ.filter (fun g : G ↦ φ (Multiplicative.ofAdd g) = u)) := by
      ext g
      simp
    have hdisj :
        ((Finset.univ : Finset (rootsOfUnity r ℂ)) : Set (rootsOfUnity r ℂ)).PairwiseDisjoint
          (fun u ↦ Finset.univ.filter (fun g : G ↦ φ (Multiplicative.ofAdd g) = u)) := by
      intro u₁ _ u₂ _ hne
      change Disjoint (Finset.univ.filter (fun g : G ↦ φ (Multiplicative.ofAdd g) = u₁))
        (Finset.univ.filter (fun g : G ↦ φ (Multiplicative.ofAdd g) = u₂))
      rw [Finset.disjoint_left]
      intro g h₁ h₂
      rw [Finset.mem_filter] at h₁ h₂
      exact hne (h₁.2.symm.trans h₂.2)
    conv_lhs => rw [hbi]
    rw [Finset.prod_biUnion hdisj]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    have hconst : ∀ g ∈ Finset.univ.filter (fun g : G ↦ φ (Multiplicative.ofAdd g) = u),
        (1 + Polynomial.C (ψ g) * Polynomial.X) =
          (1 + Polynomial.C (((u : ℂˣ) : ℂ)) * Polynomial.X) := by
      intro g hg
      rw [Finset.mem_filter] at hg
      have hval := congrArg (fun v : rootsOfUnity r ℂ ↦ ((v : ℂˣ) : ℂ)) hg.2
      dsimp [φ] at hval
      rw [hval]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, hfiber_card u]
  rw [hpart]
  have hpow_prod :
      ∏ u : rootsOfUnity r ℂ,
        (1 + Polynomial.C (((u : ℂˣ) : ℂ)) * Polynomial.X) ^ (Fintype.card G / r) =
      (∏ u : rootsOfUnity r ℂ,
        (1 + Polynomial.C (((u : ℂˣ) : ℂ)) * Polynomial.X)) ^ (Fintype.card G / r) :=
    Finset.prod_pow _ _ _
  rw [hpow_prod]
  congr 1
  -- Identify the product over `rootsOfUnity r ℂ` with `∏ j ∈ range r, (1 + ζ^j X)`.
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)
  have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r hr_pos.ne'
  rw [← prod_one_add_primitiveRoot_mul_X hr_pos hζ]
  symm
  refine Finset.prod_bij (fun j _ ↦ rootsOfUnity.mkOfPowEq (ζ ^ j) (by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro i hi j hj hEq
    have hval : ζ ^ i = ζ ^ j :=
      congrArg (fun v : rootsOfUnity r ℂ ↦ ((v : ℂˣ) : ℂ)) hEq
    exact hζ.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hval
  · intro u _
    have hu : (((u : ℂˣ) : ℂ)) ^ r = 1 := (mem_rootsOfUnity' r u.1).mp u.2
    obtain ⟨j, hj, hpow⟩ := hζ.eq_pow_of_pow_eq_one hu
    refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
    ext
    exact hpow
  · intro j _
    rfl

/-- Extracting the $X^k$ coefficient of $(1 - (-X)^r)^m$: it vanishes unless $r \mid k$, in which
case it equals $(-1)^{k + k/r} \binom{m}{k/r}$. -/
private lemma coeff_one_sub_neg_X_pow_pow {r : ℕ} (hr : 0 < r) (m k : ℕ) :
    (((1 : Polynomial ℂ) - (-Polynomial.X) ^ r) ^ m).coeff k =
      if r ∣ k then (-1 : ℂ) ^ (k + k / r) * (m.choose (k / r) : ℂ) else 0 := by
  have hrew : ((1 : Polynomial ℂ) - (-Polynomial.X) ^ r) =
      (-((-Polynomial.X : Polynomial ℂ) ^ r)) + 1 := by ring
  rw [hrew, add_pow]
  simp only [one_pow, mul_one]
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ j : ℕ,
      ((-((-Polynomial.X : Polynomial ℂ) ^ r)) ^ j * (m.choose j : Polynomial ℂ)).coeff k =
        if k = r * j then (-1 : ℂ) ^ (j + r * j) * (m.choose j : ℂ) else 0 := by
    intro j
    have hp : (-((-Polynomial.X : Polynomial ℂ) ^ r)) ^ j * (m.choose j : Polynomial ℂ) =
        Polynomial.C ((-1 : ℂ) ^ (j + r * j) * (m.choose j : ℂ)) * Polynomial.X ^ (r * j) := by
      have hX : (-Polynomial.X : Polynomial ℂ) = Polynomial.C (-1 : ℂ) * Polynomial.X := by simp
      rw [hX, mul_pow, ← Polynomial.C_pow]
      have hneg : -(Polynomial.C ((-1 : ℂ) ^ r) * Polynomial.X ^ r) =
          Polynomial.C (-((-1 : ℂ) ^ r)) * Polynomial.X ^ r := by simp
      rw [hneg, mul_pow, ← Polynomial.C_pow, ← pow_mul]
      have hc : (-((-1 : ℂ) ^ r)) ^ j = (-1 : ℂ) ^ (j + r * j) := by
        calc
          (-((-1 : ℂ) ^ r)) ^ j = ((-1 : ℂ) * (-1 : ℂ) ^ r) ^ j := by ring
          _ = (-1 : ℂ) ^ j * ((-1 : ℂ) ^ r) ^ j := by rw [mul_pow]
          _ = (-1 : ℂ) ^ j * (-1 : ℂ) ^ (r * j) := by rw [← pow_mul]
          _ = (-1 : ℂ) ^ (j + r * j) := by rw [← pow_add]
      have hmcast : (m.choose j : Polynomial ℂ) = Polynomial.C (m.choose j : ℂ) := by simp
      rw [hc, hmcast]
      calc
        Polynomial.C ((-1 : ℂ) ^ (j + r * j)) * Polynomial.X ^ (r * j) *
            Polynomial.C (m.choose j : ℂ)
          = (Polynomial.C ((-1 : ℂ) ^ (j + r * j)) * Polynomial.C (m.choose j : ℂ)) *
              Polynomial.X ^ (r * j) := by ring
        _ = Polynomial.C ((-1 : ℂ) ^ (j + r * j) * (m.choose j : ℂ)) *
              Polynomial.X ^ (r * j) := by rw [Polynomial.C_mul]
    rw [hp, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hEq : k = r * j
    · rw [ite_eq_left hEq, ite_eq_left hEq, mul_one]
    · rw [ite_eq_right hEq, ite_eq_right hEq, mul_zero]
  simp_rw [hterm]
  by_cases hdvd : r ∣ k
  · rw [ite_eq_left hdvd]
    obtain ⟨q, hq⟩ := hdvd
    have hq_div : k / r = q := by rw [hq, Nat.mul_div_cancel_left q hr]
    rw [hq_div]
    by_cases hqm : q ≤ m
    · rw [Finset.sum_eq_single q]
      · rw [ite_eq_left hq]
        have hexp : q + k = k + q := add_comm q k
        rw [← hq, hexp]
      · intro j _ hjq
        rw [ite_eq_right]
        intro hkj
        rw [hq] at hkj
        exact hjq (Nat.eq_of_mul_eq_mul_left hr hkj.symm)
      · intro hnotmem
        exact (hnotmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hqm))).elim
    · rw [Nat.not_le] at hqm
      rw [Nat.choose_eq_zero_of_lt hqm, Nat.cast_zero, mul_zero]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [ite_eq_right]
      intro hkj
      rw [hq] at hkj
      have hjq : q = j := Nat.eq_of_mul_eq_mul_left hr hkj
      omega
  · rw [ite_eq_right hdvd]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right]
    intro hkj
    exact hdvd ⟨j, hkj⟩

/-- Expanding $\prod_{g \in G} (1 + \psi(g) X)$ over subsets shows its $X^k$ coefficient is the sum
of $\psi(\sum_{x \in S} x)$ over all $k$-element subsets $S \subseteq G$. -/
private lemma coeff_prod_one_add_addChar_mul_X (G : Type*) [AddCommGroup G] [Fintype G]
    (ψ : AddChar G ℂ) (k : ℕ) :
    (∏ g : G, (1 + Polynomial.C (ψ g) * Polynomial.X)).coeff k =
      ∑ S ∈ (Finset.univ : Finset G).powersetCard k, ψ (S.sum id) := by
  classical
  rw [Finset.prod_one_add, Polynomial.finsetSum_coeff]
  have hsub : ∀ S : Finset G,
      (∏ g ∈ S, (Polynomial.C (ψ g) * Polynomial.X)) =
        Polynomial.C (ψ (S.sum id)) * Polynomial.X ^ S.card := by
    intro S
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, ih, Finset.sum_cons, Finset.card_cons, id_eq, AddChar.map_add_eq_mul,
        Polynomial.C_mul, pow_succ]
      ring
  simp_rw [hsub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.powersetCard_eq_filter]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : S.card = k
  · simp [hS]
  · have hS' : ¬(k = S.card) := fun h ↦ hS h.symm
    simp [hS, hS']

/-- Character-sum evaluation for a single character $\psi \in \widehat{G}$: the sum of
$\psi(\sum_{x \in S} x)$ over $k$-element subsets $S \subseteq G$ vanishes unless
$\mathrm{ord}(\psi)$ divides $k$, in which case it equals $(-1)^{k + k/r} \binom{|G|/r}{k/r}$ where
$r = \mathrm{ord}(\psi)$. -/
lemma sum_powersetCard_addChar_eq (G : Type*) [AddCommGroup G] [Fintype G]
    (ψ : AddChar G ℂ) (k : ℕ) :
    (∑ S ∈ (Finset.univ : Finset G).powersetCard k, ψ (S.sum id)) =
      if orderOf ψ ∣ k then
        (-1 : ℂ) ^ (k + k / orderOf ψ) *
          (((Fintype.card G / orderOf ψ).choose (k / orderOf ψ) : ℕ) : ℂ)
      else 0 := by
  rw [← coeff_prod_one_add_addChar_mul_X, prod_one_add_addChar_mul_X,
    coeff_one_sub_neg_X_pow_pow (orderOf_pos ψ)]

/-- Integer form of the Li-Wan explicit subset-sum formula:
$|G| \cdot N(k, b) = \sum_{r \mid \gcd(|G|, k)} (-1)^{k + k/r} \binom{|G|/r}{k/r} \Phi(r, b)$
for every finite abelian group $G$, every $k \in \mathbb{N}$, and every $b \in G$. -/
theorem card_mul_subsetSumCount_eq_sum_divisors (G : Type*) [AddCommGroup G] [Fintype G]
    (k : ℕ) (b : G) :
    (Fintype.card G : ℤ) * (subsetSumCount G k b : ℤ) =
      ∑ r ∈ (Nat.gcd (Fintype.card G) k).divisors,
        (-1 : ℤ) ^ (k + k / r) *
          (((Fintype.card G / r).choose (k / r) : ℕ) : ℤ) *
          subsetSumPhi G r b := by
  classical
  -- Prove the identity in `ℂ` by character orthogonality, then inject `ℤ ↪ ℂ`.
  apply Int.cast_injective (α := ℂ)
  -- Left-hand side via orthogonality of additive characters on `G`.
  have horth :
      (((Fintype.card G : ℤ) * (subsetSumCount G k b : ℤ) : ℤ) : ℂ) =
        ∑ ψ : AddChar G ℂ, ψ (-b) *
          ∑ S ∈ (Finset.univ : Finset G).powersetCard k, ψ (S.sum id) := by
    simp_rw [Finset.mul_sum, ← AddChar.map_add_eq_mul]
    rw [Finset.sum_comm]
    have hS : ∀ S : Finset G,
        (∑ ψ : AddChar G ℂ, ψ (-b + S.sum id)) =
          if S.sum id = b then (Fintype.card G : ℂ) else 0 := by
      intro S
      rw [AddChar.sum_apply_eq_ite]
      have hzero : -b + S.sum id = 0 ↔ S.sum id = b := by
        rw [add_comm, ← sub_eq_add_neg, sub_eq_zero]
      by_cases hEq : S.sum id = b
      · rw [ite_eq_left (hzero.mpr hEq), ite_eq_left hEq]
      · have hne : -b + S.sum id ≠ 0 := fun h ↦ hEq (hzero.mp h)
        rw [ite_eq_right hne, ite_eq_right hEq]
    simp_rw [hS]
    rw [← Finset.sum_filter, Finset.sum_const, subsetSumCount_def, nsmul_eq_mul]
    push_cast
    ring
  rw [horth]
  simp_rw [sum_powersetCard_addChar_eq]
  -- Group the character sum by `r = orderOf ψ` over `r ∈ (Fintype.card G).divisors`.
  let n := Fintype.card G
  have hn_pos : 0 < n := Fintype.card_pos
  have hord_mem : ∀ ψ : AddChar G ℂ, orderOf ψ ∈ n.divisors := by
    intro ψ
    rw [Nat.mem_divisors]
    refine ⟨?_, hn_pos.ne'⟩
    have hdvd : orderOf ψ ∣ Fintype.card (AddChar G ℂ) := orderOf_dvd_card
    rwa [AddChar.card_eq] at hdvd
  have hbi :
      (Finset.univ : Finset (AddChar G ℂ)) =
        n.divisors.biUnion (fun r ↦ Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = r)) := by
    ext ψ
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact ⟨orderOf ψ, hord_mem ψ, rfl⟩
  have hdisj :
      (n.divisors : Set ℕ).PairwiseDisjoint
        (fun r ↦ Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = r)) := by
    intro r₁ _ r₂ _ hne
    change Disjoint (Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = r₁))
      (Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = r₂))
    rw [Finset.disjoint_left]
    intro ψ h₁ h₂
    rw [Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  conv_lhs => rw [hbi]
  rw [Finset.sum_biUnion hdisj]
  have hinner : ∀ r ∈ n.divisors,
      (∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = r),
        ψ (-b) *
          (if orderOf ψ ∣ k then
            (-1 : ℂ) ^ (k + k / orderOf ψ) * (((n / orderOf ψ).choose (k / orderOf ψ) : ℕ) : ℂ)
          else 0)) =
        if r ∣ k then
          (-1 : ℂ) ^ (k + k / r) * (((n / r).choose (k / r) : ℕ) : ℂ) * (subsetSumPhi G r b : ℂ)
        else 0 := by
    intro r hr
    have hr_pos : 0 < r := Nat.pos_of_mem_divisors hr
    have hcongr : ∀ ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = r),
        ψ (-b) *
          (if orderOf ψ ∣ k then
            (-1 : ℂ) ^ (k + k / orderOf ψ) * (((n / orderOf ψ).choose (k / orderOf ψ) : ℕ) : ℂ)
          else 0) =
        (if r ∣ k then
          (-1 : ℂ) ^ (k + k / r) * (((n / r).choose (k / r) : ℕ) : ℂ)
        else 0) * ψ (-b) := by
      intro ψ hψ
      rw [Finset.mem_filter] at hψ
      rw [hψ.2, mul_comm]
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum,
      ← subsetSumPhi_eq_sum_addChar_of_orderOf G hr_pos b]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  have hdiv_eq : n.divisors.filter (fun r ↦ r ∣ k) = (Nat.gcd n k).divisors := by
    ext r
    simp only [Finset.mem_filter, Nat.mem_divisors]
    have hgcd_ne : Nat.gcd n k ≠ 0 := (Nat.gcd_pos_of_pos_left k hn_pos).ne'
    constructor
    · rintro ⟨⟨hrn, _⟩, hrk⟩
      exact ⟨Nat.dvd_gcd hrn hrk, hgcd_ne⟩
    · rintro ⟨hrg, _⟩
      exact ⟨⟨dvd_trans hrg (Nat.gcd_dvd_left n k), hn_pos.ne'⟩,
        dvd_trans hrg (Nat.gcd_dvd_right n k)⟩
  rw [hdiv_eq]
  push_cast
  rfl

/-- Real form of the Li-Wan explicit subset-sum formula on a finite abelian group $G$:
$N(k, b) = \frac{1}{|G|} \sum_{r \mid \gcd(|G|, k)} (-1)^{k + k/r} \binom{|G|/r}{k/r} \Phi(r, b)$.
-/
theorem subsetSumCount_eq_explicit_formula (G : Type*) [AddCommGroup G] [Fintype G]
    (k : ℕ) (b : G) :
    (subsetSumCount G k b : ℝ) =
      (1 / (Fintype.card G : ℝ)) *
        ∑ r ∈ (Nat.gcd (Fintype.card G) k).divisors,
          (-1 : ℝ) ^ (k + k / r) *
            (((Fintype.card G / r).choose (k / r) : ℕ) : ℝ) *
            (subsetSumPhi G r b : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hZ := congrArg (Int.cast : ℤ → ℝ) (card_mul_subsetSumCount_eq_sum_divisors G k b)
  push_cast at hZ
  rw [← hZ]
  field_simp [hn_pos.ne']

/-- Coordinate form of the Li-Wan explicit subset-sum formula under an additive isomorphism
$G \simeq_+ \prod_{i=1}^s \mathbb{Z}/m_i\mathbb{Z}$ with positive moduli $m_i > 0$. -/
theorem subsetSumCount_eq_coord_explicit_formula (G : Type*) [AddCommGroup G] [Fintype G]
    {s : ℕ} (m : Fin s → ℕ) (hm : ∀ i, 0 < m i) (e : G ≃+ ∀ i : Fin s, ZMod (m i))
    (k : ℕ) (b : G) :
    (subsetSumCount G k b : ℝ) =
      (1 / (Fintype.card G : ℝ)) *
        ∑ r ∈ (Nat.gcd (Fintype.card G) k).divisors,
          (-1 : ℝ) ^ (k + k / r) *
            (((Fintype.card G / r).choose (k / r) : ℕ) : ℝ) *
            (coordSubsetSumPhi m r (e b) : ℝ) := by
  rw [subsetSumCount_eq_explicit_formula G k b]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [subsetSumPhi_eq_coordSubsetSumPhi G m hm e r b]

/-! ### Main-term isolation ($r = 1$) and bounds on error terms ($r \ge 2$) -/

/-- Exact isolation of the $r = 1$ main term $\binom{|G|}{k} / |G|$ from the $r \ge 2$ divisor
terms in the Li-Wan explicit formula, valid for all $k \in \mathbb{N}$. -/
theorem subsetSumCount_sub_main_term (G : Type*) [AddCommGroup G] [Fintype G]
    (k : ℕ) (b : G) :
    (subsetSumCount G k b : ℝ) - ((Fintype.card G).choose k : ℝ) / (Fintype.card G : ℝ) =
      (1 / (Fintype.card G : ℝ)) *
        ∑ r ∈ (Nat.gcd (Fintype.card G) k).divisors.erase 1,
          (-1 : ℝ) ^ (k + k / r) *
            (((Fintype.card G / r).choose (k / r) : ℕ) : ℝ) *
            (subsetSumPhi G r b : ℝ) := by
  rw [subsetSumCount_eq_explicit_formula G k b]
  have hn_pos : 0 < Fintype.card G := Fintype.card_pos
  have h1_mem : 1 ∈ (Nat.gcd (Fintype.card G) k).divisors := by
    rw [Nat.mem_divisors]
    exact ⟨one_dvd _, (Nat.gcd_pos_of_pos_left k hn_pos).ne'⟩
  rw [← Finset.add_sum_erase _ _ h1_mem]
  have h1_term :
      (-1 : ℝ) ^ (k + k / 1) *
          (((Fintype.card G / 1).choose (k / 1) : ℕ) : ℝ) *
          (subsetSumPhi G 1 b : ℝ) =
        ((Fintype.card G).choose k : ℝ) := by
    have hsign : (-1 : ℝ) ^ (k + k) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [Nat.div_one, Nat.div_one, subsetSumPhi_one, Int.cast_one, mul_one, hsign, one_mul]
  rw [h1_term]
  ring

/-- By the triangle inequality on unit-norm complex characters, $|\Phi(r, b)|$ is bounded by the
number of characters of exact order $r$. -/
lemma abs_subsetSumPhi_le_card_addChar_orderOf (G : Type*) [AddCommGroup G] [Fintype G]
    {r : ℕ} (hr : 0 < r) (b : G) :
    |(subsetSumPhi G r b : ℝ)| ≤
      ((Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = r)).card : ℝ) := by
  classical
  have hnorm : ‖(subsetSumPhi G r b : ℂ)‖ = |(subsetSumPhi G r b : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  rw [← hnorm, subsetSumPhi_eq_sum_addChar_of_orderOf G hr b]
  calc
    ‖∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = r), ψ (-b)‖
      ≤ ∑ ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = r), ‖ψ (-b)‖ :=
        norm_sum_le _ _
    _ = ∑ _ψ ∈ Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = r), (1 : ℝ) := by
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_
        exact ψ.norm_apply (-b)
    _ = ((Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = r)).card : ℝ) := by
        simp

/-- For every positive integer $r$, $|\Phi(r, b)| \le |G|$. -/
theorem abs_subsetSumPhi_le_card (G : Type*) [AddCommGroup G] [Fintype G]
    {r : ℕ} (hr : 0 < r) (b : G) :
    |subsetSumPhi G r b| ≤ (Fintype.card G : ℤ) := by
  classical
  have hreal := abs_subsetSumPhi_le_card_addChar_orderOf G hr b
  have hcard :
      (Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = r)).card ≤ Fintype.card G := by
    calc
      (Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = r)).card
        ≤ (Finset.univ : Finset (AddChar G ℂ)).card := Finset.card_filter_le _ _
      _ = Fintype.card (AddChar G ℂ) := Finset.card_univ
      _ = Fintype.card G := AddChar.card_eq
  have hle : |(subsetSumPhi G r b : ℝ)| ≤ (Fintype.card G : ℝ) :=
    hreal.trans (Nat.cast_le.mpr hcard)
  rw [← Int.cast_abs, ← Int.cast_natCast] at hle
  exact Int.cast_le.mp hle

/-- Summing $|\Phi(r, b)|$ over all divisors $r \mid \gcd(|G|, k)$ with $r \neq 1$ gives at most
$|G| - 1$, since non-trivial characters partition disjointly by order. -/
theorem sum_erase_one_abs_subsetSumPhi_le (G : Type*) [AddCommGroup G] [Fintype G]
    (k : ℕ) (b : G) :
    ∑ r ∈ (Nat.gcd (Fintype.card G) k).divisors.erase 1, |subsetSumPhi G r b| ≤
      (Fintype.card G : ℤ) - 1 := by
  classical
  let D := (Nat.gcd (Fintype.card G) k).divisors.erase 1
  have hreal :
      (∑ r ∈ D, |(subsetSumPhi G r b : ℝ)|) ≤ ((Fintype.card G : ℝ) - 1) := by
    calc
      (∑ r ∈ D, |(subsetSumPhi G r b : ℝ)|)
        ≤ ∑ r ∈ D, ((Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = r)).card : ℝ) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hr_pos : 0 < r := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hr)
          exact abs_subsetSumPhi_le_card_addChar_orderOf G hr_pos b
      _ = ((∑ r ∈ D, (Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = r)).card : ℕ) : ℝ) := by
          push_cast
          rfl
      _ ≤ ((Fintype.card G : ℝ) - 1) := by
          have hdisj :
              (D : Set ℕ).PairwiseDisjoint
                (fun r ↦ Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = r)) := by
            intro r₁ _ r₂ _ hne
            change Disjoint (Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = r₁))
              (Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = r₂))
            rw [Finset.disjoint_left]
            intro ψ h₁ h₂
            rw [Finset.mem_filter] at h₁ h₂
            exact hne (h₁.2.symm.trans h₂.2)
          rw [← Finset.card_biUnion hdisj]
          have hsub :
              D.biUnion (fun r ↦ Finset.univ.filter (fun ψ : AddChar G ℂ ↦ orderOf ψ = r)) ⊆
                (Finset.univ : Finset (AddChar G ℂ)).erase 1 := by
            intro ψ hψ
            rw [Finset.mem_biUnion] at hψ
            rcases hψ with ⟨r, hrD, hψr⟩
            rw [Finset.mem_filter] at hψr
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            intro hψ1
            rw [hψ1, orderOf_one] at hψr
            exact (Finset.ne_of_mem_erase hrD) hψr.2.symm
          have hcard_le := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, AddChar.card_eq]
            at hcard_le
          have hn_pos : 1 ≤ Fintype.card G := Fintype.card_pos
          have hcast : (((Fintype.card G - 1 : ℕ) : ℝ)) = (Fintype.card G : ℝ) - 1 := by
            rw [Nat.cast_sub hn_pos, Nat.cast_one]
          rw [← hcast]
          exact Nat.cast_le.mpr hcard_le
  have hcast_lhs :
      (((∑ r ∈ D, |subsetSumPhi G r b|) : ℤ) : ℝ) = ∑ r ∈ D, |(subsetSumPhi G r b : ℝ)| := by
    push_cast
    rfl
  have hcast_rhs : (((Fintype.card G : ℤ) - 1 : ℤ) : ℝ) = (Fintype.card G : ℝ) - 1 := by
    push_cast
    rfl
  rw [← hcast_lhs, ← hcast_rhs] at hreal
  exact Int.cast_le.mp hreal

/-- Each individual $r \ge 2$ divisor term in the Li-Wan explicit formula has absolute value at
most $\binom{|G|/r}{k/r}$ (and hence at most $k \binom{|G|/r}{k/r}$ when $1 \le k$). -/
theorem abs_single_error_term_le_choose (G : Type*) [AddCommGroup G] [Fintype G]
    (k : ℕ) (b : G) {r : ℕ} (hr : r ∈ (Nat.gcd (Fintype.card G) k).divisors.erase 1) :
    |(1 / (Fintype.card G : ℝ)) *
        ((-1 : ℝ) ^ (k + k / r) *
          (((Fintype.card G / r).choose (k / r) : ℕ) : ℝ) *
          (subsetSumPhi G r b : ℝ))| ≤
      (((Fintype.card G / r).choose (k / r) : ℕ) : ℝ) := by
  have hr_pos : 0 < r := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hr)
  have hn_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hphi : |(subsetSumPhi G r b : ℝ)| ≤ (Fintype.card G : ℝ) := by
    have h := abs_subsetSumPhi_le_card G hr_pos b
    have h' : ((|subsetSumPhi G r b| : ℤ) : ℝ) ≤ ((Fintype.card G : ℤ) : ℝ) :=
      Int.cast_le.mpr h
    rwa [Int.cast_abs, Int.cast_natCast] at h'
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hn_pos), abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    (1 / (Fintype.card G : ℝ)) *
        ((((Fintype.card G / r).choose (k / r) : ℕ) : ℝ) * |(subsetSumPhi G r b : ℝ)|)
      ≤ (1 / (Fintype.card G : ℝ)) *
          ((((Fintype.card G / r).choose (k / r) : ℕ) : ℝ) * (Fintype.card G : ℝ)) := by
        gcongr
    _ = (((Fintype.card G / r).choose (k / r) : ℕ) : ℝ) := by
        field_simp [hn_pos.ne']

/-- Weakened single-term upper bound matching the factor $k$ in the paper's prose for $1 \le k$. -/
theorem abs_single_error_term_le_mul_choose (G : Type*) [AddCommGroup G] [Fintype G]
    {k : ℕ} (hk : 1 ≤ k) (b : G) {r : ℕ}
    (hr : r ∈ (Nat.gcd (Fintype.card G) k).divisors.erase 1) :
    |(1 / (Fintype.card G : ℝ)) *
        ((-1 : ℝ) ^ (k + k / r) *
          (((Fintype.card G / r).choose (k / r) : ℕ) : ℝ) *
          (subsetSumPhi G r b : ℝ))| ≤
      (k : ℝ) * (((Fintype.card G / r).choose (k / r) : ℕ) : ℝ) := by
  calc
    |(1 / (Fintype.card G : ℝ)) *
        ((-1 : ℝ) ^ (k + k / r) *
          (((Fintype.card G / r).choose (k / r) : ℕ) : ℝ) *
          (subsetSumPhi G r b : ℝ))|
      ≤ 1 * (((Fintype.card G / r).choose (k / r) : ℕ) : ℝ) := by
        rw [one_mul]
        exact abs_single_error_term_le_choose G k b hr
    _ ≤ (k : ℝ) * (((Fintype.card G / r).choose (k / r) : ℕ) : ℝ) := by
        have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
        gcongr

end Papers.arxiv_2604_23787
