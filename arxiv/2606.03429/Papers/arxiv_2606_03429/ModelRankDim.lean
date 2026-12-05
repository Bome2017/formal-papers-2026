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

public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.FinCases
public import Papers.arxiv_2606_03429.SpinModels

/-!
# Rank and Embedding Dimension of $q$-State Spin Models

This module formalizes independent operator sets, the rank $\mathrm{rank}(\mathcal{M})$, and
the embedding dimension $\dim(\mathcal{M})$ of a $q$-state spin model from Section 3.4 of
Aaron De Clercq, Merijn Moody, and Clélia de Mulatier, *"Modeling Discrete Data with High-Order
Vector Potts Models"* (`arXiv:2606.03429v1`).

## Main declarations

* `IsIndependentOpSet`, `isIndependentOpSet_empty`, `isIndependentOpSet_iff_sum`,
  `card_le_card_of_isIndependentOpSet_le_span`, `stdBasisOpSet`, `card_le_n_of_isIndependentOpSet`:
  linear independence of finite sets of interaction vectors over $\mathbb{Z}/q\mathbb{Z}$ and the
  cardinality bound $|S| \le n$ for $q \ge 2$.
* `modelRank`, `modelDim`, `modelRank_le_card`, `modelRank_le_n`, `modelDim_le_n`,
  `modelRank_le_modelDim`, `modelDim_eq_card_of_isIndependent`: rank and embedding dimension of a
  spin model and the general inequality $\mathrm{rank}(\mathcal{M}) \le \dim(\mathcal{M}) \le n$.
* `modelRank_eq_modelDim_of_prime`, `modelRank_lt_modelDim_q_six`: equality
  $\mathrm{rank}(\mathcal{M}) = \dim(\mathcal{M})$ for prime $q$, and strict separation
  $\mathrm{rank}(\mathcal{M}) = 0 < 1 = \dim(\mathcal{M})$ for $\mathcal{M} = \{(2), (4)\}
  \subseteq (\mathbb{Z}/6\mathbb{Z})^1$.

## Source correspondence

* Section 3.4 (`def:M:rank`): `IsIndependentOpSet`, `modelRank`, `modelDim`,
  `modelRank_le_modelDim`, `modelRank_eq_modelDim_of_prime`, `modelRank_lt_modelDim_q_six`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2606_03429

/-- A finite set $S \subseteq (\mathbb{Z}/q\mathbb{Z})^n$ of interaction vectors is an independent
operator set if its elements are linearly independent over $\mathbb{Z}/q\mathbb{Z}$. -/
def IsIndependentOpSet {q n : ℕ} (S : Finset (InteractionVec q n)) : Prop :=
  LinearIndependent (ZMod q) (fun x : S ↦ (x : InteractionVec q n))

theorem IsIndependentOpSet_def {q n : ℕ} (S : Finset (InteractionVec q n)) :
    IsIndependentOpSet S ↔ LinearIndependent (ZMod q) (fun x : S ↦ (x : InteractionVec q n)) :=
  Iff.rfl

/-- Characterization of an independent set of operators via vanishing linear combinations:
$\sum_{\boldsymbol{\mu} \in S} r_{\boldsymbol{\mu}} \boldsymbol{\mu} = \boldsymbol{0}
\implies r_{\boldsymbol{\mu}} = 0$ for all $\boldsymbol{\mu} \in S$. -/
theorem isIndependentOpSet_iff_sum {q n : ℕ} (S : Finset (InteractionVec q n)) :
    IsIndependentOpSet S ↔
      ∀ r : InteractionVec q n → ZMod q, ∑ μ ∈ S, r μ • μ = 0 → ∀ μ ∈ S, r μ = 0 := by
  classical
  rw [IsIndependentOpSet_def, Fintype.linearIndependent_iff]
  constructor
  · intro h r hr μ hμ
    have hsum : (∑ x : S, r x.1 • (x : InteractionVec q n)) = 0 := by
      rw [Finset.sum_coe_sort S (fun x ↦ r x • x)]; exact hr
    exact h (fun x : S ↦ r x.1) hsum ⟨μ, hμ⟩
  · intro h g hg ⟨μ, hμ⟩
    let r : InteractionVec q n → ZMod q := fun x ↦ if hx : x ∈ S then g ⟨x, hx⟩ else 0
    have hsum : ∑ x ∈ S, r x • x = 0 := by
      rw [← Finset.sum_coe_sort S (fun x ↦ r x • x)]
      have hcongr : (∑ x : S, r (x : InteractionVec q n) • (x : InteractionVec q n)) =
          ∑ x : S, g x • (x : InteractionVec q n) :=
        Finset.sum_congr rfl fun ⟨x, hx⟩ _ ↦ by simp [r, hx]
      rw [hcongr]; exact hg
    simpa [r, hμ] using h r hsum μ hμ

/-- The empty operator set is always linearly independent over $\mathbb{Z}/q\mathbb{Z}$. -/
@[simp] theorem isIndependentOpSet_empty {q n : ℕ} :
    IsIndependentOpSet (∅ : Finset (InteractionVec q n)) := by
  rw [IsIndependentOpSet_def]; exact linearIndependent_empty_type

/-- If $S$ is an independent operator set and
$S \subseteq \mathrm{span}_{\mathbb{Z}/q\mathbb{Z}}(B)$ for $q \ge 2$, then $|S| \le |B|$. -/
theorem card_le_card_of_isIndependentOpSet_le_span {q n : ℕ} (hq : 2 ≤ q)
    {S B : Finset (InteractionVec q n)} (hS : IsIndependentOpSet S)
    (hsub : (S : Set (InteractionVec q n)) ⊆
      Submodule.span (ZMod q) (B : Set (InteractionVec q n))) :
    S.card ≤ B.card := by
  have : NeZero q := ⟨by omega⟩
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  have hrange : Set.range (fun x : S ↦ (x : InteractionVec q n)) ≤
      Submodule.span (ZMod q) (B : Set (InteractionVec q n)) := by
    simpa [Subtype.range_coe] using hsub
  simpa using linearIndependent_le_span_aux' (fun x : S ↦ (x : InteractionVec q n)) hS
    (B : Set (InteractionVec q n)) hrange

/-- The standard basis set $\{\boldsymbol{e}_1, \dots, \boldsymbol{e}_n\} \subseteq
(\mathbb{Z}/q\mathbb{Z})^n$. -/
def stdBasisOpSet (q n : ℕ) : Finset (InteractionVec q n) :=
  Finset.univ.image fun j : Fin n ↦ (Pi.single j 1 : InteractionVec q n)

theorem card_stdBasisOpSet_le_n {q n : ℕ} : (stdBasisOpSet q n).card ≤ n :=
  le_trans Finset.card_image_le (by simp)

theorem span_stdBasisOpSet_eq_top {q n : ℕ} :
    Submodule.span (ZMod q) (stdBasisOpSet q n : Set (InteractionVec q n)) = ⊤ := by
  rw [eq_top_iff]; intro μ _
  have hsum : μ = ∑ j : Fin n, μ j • (Pi.single j 1 : InteractionVec q n) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (μ j) (Submodule.subset_span ?_)
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))

theorem isIndependentOpSet_stdBasisOpSet {q n : ℕ} :
    IsIndependentOpSet (stdBasisOpSet q n) := by
  rw [IsIndependentOpSet_def, Fintype.linearIndependent_iff]; intro g hg x
  rcases Finset.mem_image.mp x.2 with ⟨j, _, hj⟩
  have hval : (∑ y : stdBasisOpSet q n, g y • (y : InteractionVec q n)) j = 0 := congrFun hg j
  rw [Finset.sum_apply, Finset.sum_eq_single x] at hval
  · rw [← hj] at hval; simpa using hval
  · intro y _ hyx
    rcases Finset.mem_image.mp y.2 with ⟨k, _, hk⟩
    have hkj : k ≠ j := fun hEq ↦ hyx (Subtype.ext (by rw [← hk, ← hj, hEq]))
    rw [← hk]; simp [Pi.single_eq_of_ne hkj.symm]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- For $q \ge 2$, every independent operator set $S \subseteq (\mathbb{Z}/q\mathbb{Z})^n$ has
cardinality at most $n$. -/
theorem card_le_n_of_isIndependentOpSet {q n : ℕ} (hq : 2 ≤ q)
    {S : Finset (InteractionVec q n)} (hS : IsIndependentOpSet S) : S.card ≤ n := by
  have : NeZero q := ⟨by omega⟩
  have hsub : (S : Set (InteractionVec q n)) ⊆
      Submodule.span (ZMod q) (stdBasisOpSet q n : Set (InteractionVec q n)) := by
    rw [span_stdBasisOpSet_eq_top]; exact Set.subset_univ _
  exact le_trans (card_le_card_of_isIndependentOpSet_le_span hq hS hsub) card_stdBasisOpSet_le_n

/-- The rank $\mathrm{rank}(\mathcal{M})$ of a $q$-state spin model $\mathcal{M} \subseteq
(\mathbb{Z}/q\mathbb{Z})^n$. -/
noncomputable def modelRank {q n : ℕ} (M : Finset (InteractionVec q n)) : ℕ :=
  sSup {k : ℕ | ∃ S ⊆ M, IsIndependentOpSet S ∧ S.card = k}

theorem modelRank_def {q n : ℕ} (M : Finset (InteractionVec q n)) :
    modelRank M = sSup {k : ℕ | ∃ S ⊆ M, IsIndependentOpSet S ∧ S.card = k} := by rfl

private theorem bddAbove_modelRankSet {q n : ℕ} (M : Finset (InteractionVec q n)) :
    BddAbove {k : ℕ | ∃ S ⊆ M, IsIndependentOpSet S ∧ S.card = k} :=
  ⟨M.card, by rintro k ⟨S, hSM, _, rfl⟩; exact Finset.card_le_card hSM⟩

private theorem nonempty_modelRankSet {q n : ℕ} (M : Finset (InteractionVec q n)) :
    {k : ℕ | ∃ S ⊆ M, IsIndependentOpSet S ∧ S.card = k}.Nonempty :=
  ⟨0, ∅, Finset.empty_subset M, isIndependentOpSet_empty, Finset.card_empty⟩

/-- The rank of any spin model $\mathcal{M}$ is at most $|\mathcal{M}|$. -/
theorem modelRank_le_card {q n : ℕ} (M : Finset (InteractionVec q n)) :
    modelRank M ≤ M.card :=
  csSup_le (nonempty_modelRankSet M) (by rintro k ⟨S, hSM, _, rfl⟩; exact Finset.card_le_card hSM)

/-- For $q \ge 2$, $\mathrm{rank}(\mathcal{M}) \le n$. -/
theorem modelRank_le_n {q n : ℕ} (hq : 2 ≤ q) (M : Finset (InteractionVec q n)) :
    modelRank M ≤ n :=
  csSup_le (nonempty_modelRankSet M)
    (by rintro k ⟨S, _, hS, rfl⟩; exact card_le_n_of_isIndependentOpSet hq hS)

/-- The rank of an independent model $\mathcal{M}$ equals $|\mathcal{M}|$. -/
theorem modelRank_eq_card_of_isIndependent {q n : ℕ} {M : Finset (InteractionVec q n)}
    (hM : IsIndependentOpSet M) : modelRank M = M.card :=
  le_antisymm (modelRank_le_card M)
    (le_csSup (bddAbove_modelRankSet M) ⟨M, Finset.Subset.refl M, hM, rfl⟩)

/-- The embedding dimension $\dim(\mathcal{M})$ of a $q$-state spin model $\mathcal{M} \subseteq
(\mathbb{Z}/q\mathbb{Z})^n$. -/
noncomputable def modelDim {q n : ℕ} (M : Finset (InteractionVec q n)) : ℕ :=
  sInf {k : ℕ | ∃ B : Finset (InteractionVec q n), IsIndependentOpSet B ∧
    (M : Set (InteractionVec q n)) ⊆ Submodule.span (ZMod q) (B : Set (InteractionVec q n)) ∧
    B.card = k}

theorem modelDim_def {q n : ℕ} (M : Finset (InteractionVec q n)) :
    modelDim M = sInf {k : ℕ | ∃ B : Finset (InteractionVec q n), IsIndependentOpSet B ∧
      (M : Set (InteractionVec q n)) ⊆ Submodule.span (ZMod q) (B : Set (InteractionVec q n)) ∧
      B.card = k} := by rfl

private theorem nonempty_modelDimSet {q n : ℕ} (M : Finset (InteractionVec q n)) :
    {k : ℕ | ∃ B : Finset (InteractionVec q n), IsIndependentOpSet B ∧
      (M : Set (InteractionVec q n)) ⊆ Submodule.span (ZMod q) (B : Set (InteractionVec q n)) ∧
      B.card = k}.Nonempty :=
  ⟨(stdBasisOpSet q n).card, stdBasisOpSet q n, isIndependentOpSet_stdBasisOpSet,
    by rw [span_stdBasisOpSet_eq_top]; exact Set.subset_univ _, rfl⟩

/-- $\dim(\mathcal{M}) \le n$ for any modulus $q$ and spin model $\mathcal{M}$. -/
theorem modelDim_le_n {q n : ℕ} (M : Finset (InteractionVec q n)) :
    modelDim M ≤ n :=
  le_trans (Nat.sInf_le ⟨stdBasisOpSet q n, isIndependentOpSet_stdBasisOpSet,
    by rw [span_stdBasisOpSet_eq_top]; exact Set.subset_univ _, rfl⟩) card_stdBasisOpSet_le_n

/-- For any $q \ge 2$ and any spin model $\mathcal{M} \subseteq (\mathbb{Z}/q\mathbb{Z})^n$,
$\mathrm{rank}(\mathcal{M}) \le \dim(\mathcal{M})$. -/
theorem modelRank_le_modelDim {q n : ℕ} (hq : 2 ≤ q) (M : Finset (InteractionVec q n)) :
    modelRank M ≤ modelDim M := by
  have : NeZero q := ⟨by omega⟩
  refine csSup_le (nonempty_modelRankSet M) ?_
  rintro k ⟨S, hSM, hS, rfl⟩
  refine le_csInf (nonempty_modelDimSet M) ?_
  rintro m ⟨B, _, hMB, rfl⟩
  exact card_le_card_of_isIndependentOpSet_le_span hq hS
    (Set.Subset.trans (Finset.coe_subset.mpr hSM) hMB)

/-- For any independent spin model $\mathcal{M}$ with $q \ge 2$,
$\dim(\mathcal{M}) = \mathrm{rank}(\mathcal{M}) = |\mathcal{M}|$. -/
theorem modelDim_eq_card_of_isIndependent {q n : ℕ} (hq : 2 ≤ q)
    {M : Finset (InteractionVec q n)} (hM : IsIndependentOpSet M) :
    modelDim M = M.card := by
  refine le_antisymm (Nat.sInf_le ⟨M, hM, Submodule.subset_span, rfl⟩) ?_
  rw [← modelRank_eq_card_of_isIndependent hM]; exact modelRank_le_modelDim hq M

/-- When $q$ is prime, $\mathbb{Z}/q\mathbb{Z}$ is a field and every spin model
$\mathcal{M} \subseteq (\mathbb{Z}/q\mathbb{Z})^n$ has
$\mathrm{rank}(\mathcal{M}) = \dim(\mathcal{M})$. -/
theorem modelRank_eq_modelDim_of_prime {q n : ℕ} [Fact (Nat.Prime q)]
    (M : Finset (InteractionVec q n)) :
    modelRank M = modelDim M := by
  classical
  have hq : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
  apply le_antisymm (modelRank_le_modelDim hq M)
  obtain ⟨b, hbM, hbspan, hbli⟩ :=
    exists_linearIndependent (ZMod q) (M : Set (InteractionVec q n))
  let B : Finset (InteractionVec q n) := b.toFinset
  have hBM : B ⊆ M := fun x hx ↦ Finset.mem_coe.mp (hbM (Set.mem_toFinset.mp hx))
  have hBind : IsIndependentOpSet B :=
    hbli.comp (fun x : B ↦ ⟨x.1, Set.mem_toFinset.mp x.2⟩)
      (fun _ _ h ↦ Subtype.ext (congrArg (fun z : b ↦ z.1) h))
  have hMspan : (M : Set (InteractionVec q n)) ⊆
      Submodule.span (ZMod q) (B : Set (InteractionVec q n)) := by
    have hEq : (B : Set (InteractionVec q n)) = b := Set.coe_toFinset b
    rw [hEq, hbspan]; exact Submodule.subset_span
  exact le_trans (Nat.sInf_le ⟨B, hBind, hMspan, rfl⟩)
    (le_csSup (bddAbove_modelRankSet M) ⟨B, hBM, hBind, rfl⟩)

/-- Strict separation between rank and embedding dimension for composite $q = 6$: the one-spin
model $\mathcal{M} = \{(2), (4)\} \subseteq (\mathbb{Z}/6\mathbb{Z})^1$ has
$\mathrm{rank}(\mathcal{M}) = 0$ and $\dim(\mathcal{M}) = 1$. -/
theorem modelRank_lt_modelDim_q_six :
    let M : Finset (InteractionVec 6 1) := {![2], ![4]}
    modelRank M = 0 ∧ modelDim M = 1 := by
  intro M
  have hnot_ind : ∀ μ ∈ M, ¬IsIndependentOpSet ({μ} : Finset (InteractionVec 6 1)) := by
    intro μ hμ hind
    rw [IsIndependentOpSet_def, Fintype.linearIndependent_iff] at hind
    let g : ({μ} : Finset (InteractionVec 6 1)) → ZMod 6 := fun _ ↦ 3
    have hg : (∑ x : ({μ} : Finset (InteractionVec 6 1)), g x • (x : InteractionVec 6 1)) = 0 := by
      rw [Finset.univ_unique, Unique.default_eq ⟨μ, Finset.mem_singleton_self μ⟩,
        Finset.sum_singleton]; dsimp [g]
      rcases Finset.mem_insert.mp hμ with rfl | h4
      · ext j; fin_cases j; decide
      · rcases Finset.mem_singleton.mp h4 with rfl; ext j; fin_cases j; decide
    have h30 : (3 : ZMod 6) = 0 := hind g hg ⟨μ, Finset.mem_singleton_self μ⟩
    revert h30; decide
  have hrank : modelRank M = 0 := by
    refine Nat.eq_zero_of_le_zero (csSup_le (nonempty_modelRankSet M) ?_)
    rintro k ⟨S, hSM, hS, rfl⟩
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · exact Nat.le_of_eq h0
    · exfalso
      rcases Finset.card_pos.mp hpos with ⟨μ, hμS⟩
      have hsub : ({μ} : Finset (InteractionVec 6 1)) ⊆ S := Finset.singleton_subset_iff.mpr hμS
      exact hnot_ind μ (hSM hμS) (hS.comp (fun x : ({μ} : Finset (InteractionVec 6 1)) ↦
        ⟨x.1, hsub x.2⟩) (fun _ _ h ↦ Subtype.ext (congrArg (fun z : S ↦ z.1) h)))
  have hdim : modelDim M = 1 := by
    refine le_antisymm (by have := modelDim_le_n M; omega) (le_csInf (nonempty_modelDimSet M) ?_)
    rintro k ⟨B, _, hMB, rfl⟩
    by_contra h0
    have hBempty : B = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hBempty
    have h2in : (![2] : InteractionVec 6 1) ∈
        Submodule.span (ZMod 6) ((∅ : Finset (InteractionVec 6 1)) : Set (InteractionVec 6 1)) :=
      hMB (by simp [M])
    rw [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at h2in
    have h20 : (![2] : InteractionVec 6 1) 0 = 0 := congrFun h2in 0
    revert h20; decide
  exact ⟨hrank, hdim⟩

end Papers.arxiv_2606_03429
