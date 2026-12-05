module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyi Liu, Lihua Feng, Tingzeng Wu,
   "Bollobás-type inequalities for subspaces via weight invariance", arXiv:2603.25007,
   https://arxiv.org/abs/2603.25007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.SkewBollobas.Tuples
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Multinomial

import PaperLib.Combinatorics.SetFamily.SkewBollobas.TupleBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Prod.Lex.Basic

/-!
# Tuza-Type Inequality for Skew Bollobás Systems of Subspaces

This module formalizes the subspace analogue of Tuza's inequality for skew Bollobás systems of
`d`-tuples of subspaces of a finite-dimensional real vector space `V` via the weight-invariance
method, together with the upstream multinomial and exponential cardinality bounds, the open
problem for weak Bollobás systems of subspaces, and a concrete non-vacuity witness, from
Zhiyi Liu, Lihua Feng, and Tingzeng Wu, *Bollobás-type inequalities for subspaces via weight
invariance* (`arXiv:2603.25007`), under standard Lean axioms:

1. **Multinomial and exponential bounds (`lemma_2_3_part1`, `lemma_2_3_part2`)**: for any skew
   Bollobás system `A : ι → Fin d → Submodule ℝ V` with uniform component dimensions `a ℓ`,
   `Fintype.card ι ≤ Nat.multinomial Finset.univ a`, and in general for `0 < d`,
   `Fintype.card ι ≤ d ^ Module.finrank ℝ V`.
2. **Weighted Tuza inequality for skew subspace tuples (`theorem_1_12`)**: for any skew Bollobás
   system `A : ι → Fin d → Submodule ℝ V` and positive weights `p : Fin d → ℝ` summing to `1`,
   `∑ i : ι, ∏ ℓ : Fin d, p ℓ ^ Module.finrank ℝ (A i ℓ) ≤ 1`, proved via the paper's
   weight-invariance replacement argument increasing the dimension potential up to full tuples
   and applying `lemma_2_3_part1` on each dimension-profile fiber.
3. **Weak Bollobás subspace problem (`WeakTuzaSubspacesProblem`)**: open problem asking whether
   the same weighted inequality holds for all weak Bollobás systems of subspaces, together with
   the partial resolution `weakTuzaSubspacesProblem_of_skew` under the skew hypothesis.
4. **Non-vacuity witness (`exists_skewBollobasTuple_subspaces_witness`)**: a concrete `d = 2`,
   `n = 2`, `m = 4` strictly skew Bollobás subspace-tuple system in `Fin 2 → ℝ` with weights
   `![1 / 3, 2 / 3]`.

## Main declarations

- `Papers.arxiv_2603_25007.lemma_2_3_part1`
- `Papers.arxiv_2603_25007.lemma_2_3_part2`
- `Papers.arxiv_2603_25007.theorem_1_12`
- `Papers.arxiv_2603_25007.WeakTuzaSubspacesProblem`
- `Papers.arxiv_2603_25007.weakTuzaSubspacesProblem_def`
- `Papers.arxiv_2603_25007.weakTuzaSubspacesProblem_iff`
- `Papers.arxiv_2603_25007.weakTuzaSubspacesProblem_of_skew`
- `Papers.arxiv_2603_25007.exists_skewBollobasTuple_subspaces_witness`

## Source correspondence

- `LiuZY0322.tex` (`arXiv:2603.25007`):
  - `Lemma \ref{Y262}` (i)–(ii) (`LiuZY0322.tex:516-525`): `lemma_2_3_part1`, `lemma_2_3_part2`.
  - `Theorem \ref{main2}` (`LiuZY0322.tex:282-288`, proof `LiuZY0322.tex:528-567`):
    `theorem_1_12`.
  - `Problem` (`LiuZY0322.tex:576-584`, Section 3 Concluding Remarks):
    `WeakTuzaSubspacesProblem`, `weakTuzaSubspacesProblem_def`, `weakTuzaSubspacesProblem_iff`,
    `weakTuzaSubspacesProblem_of_skew`.

## Formalization Notes

None (the standing `[d]` convention in `Lemma \ref{Y262}` (ii) corresponds to `0 < d`, which
is also forced automatically in `Theorem \ref{main2}` by `∑ ℓ, p ℓ = 1`).
-/

public section

namespace Papers.arxiv_2603_25007

open Finset

section SkewSubspaceBounds

/-- **Multinomial Bound for Skew Bollobás Subspace Tuples**: for any finite linearly ordered skew
Bollobás `d`-tuple system `A : ι → Fin d → Submodule ℝ V` in a finite-dimensional real vector
space `V` with uniform component dimensions `Module.finrank ℝ (A i ℓ) = a ℓ`,
`Fintype.card ι ≤ Nat.multinomial Finset.univ a`. -/
theorem lemma_2_3_part1 {V ι : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [LinearOrder ι] [Fintype ι] {d : ℕ} {A : ι → Fin d → Submodule ℝ V}
    (hA : Submodule.IsSkewBollobasTuple A) {a : Fin d → ℕ}
    (ha : ∀ i ℓ, Module.finrank ℝ (A i ℓ) = a ℓ) :
    Fintype.card ι ≤ Nat.multinomial Finset.univ a :=
  hA.card_le_multinomial ha

/-- **Exponential Bound for Skew Bollobás Subspace Tuples**: for `0 < d`, any finite linearly
ordered skew Bollobás `d`-tuple system `A : ι → Fin d → Submodule ℝ V` in a finite-dimensional
real vector space `V` satisfies `Fintype.card ι ≤ d ^ Module.finrank ℝ V`. -/
theorem lemma_2_3_part2 {V ι : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [LinearOrder ι] [Fintype ι] {d : ℕ} (hd : 0 < d) {A : ι → Fin d → Submodule ℝ V}
    (hA : Submodule.IsSkewBollobasTuple A) :
    Fintype.card ι ≤ d ^ Module.finrank ℝ V :=
  hA.card_le_pow_finrank hd

end SkewSubspaceBounds

section TuzaSubspaceTuples

/-! ### Weights, dimension potential, and upper bound -/

private noncomputable def tupleWeight {V : Type*} [AddCommGroup V] [Module ℝ V]
    {d : ℕ} (p : Fin d → ℝ) (B : Fin d → Submodule ℝ V) : ℝ :=
  ∏ ℓ : Fin d, p ℓ ^ Module.finrank ℝ (B ℓ)

private noncomputable def totalWeight {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] {d : ℕ} (p : Fin d → ℝ) (A : ι → Fin d → Submodule ℝ V) : ℝ :=
  ∑ i : ι, tupleWeight p (A i)

private noncomputable def totalPotential {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] (d : ℕ) (A : ι → Fin d → Submodule ℝ V) : ℕ :=
  ∑ i : ι, ∑ ℓ : Fin d, Module.finrank ℝ (A i ℓ)

private lemma sum_finrank_le_of_iSupIndep {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {d : ℕ} {B : Fin d → Submodule ℝ V} (hB : iSupIndep B) :
    ∑ ℓ : Fin d, Module.finrank ℝ (B ℓ) ≤ Module.finrank ℝ V := by
  rw [← (Submodule.iSupIndep_iff_finrank_iSup_eq_sum B).mp hB]
  exact Submodule.finrank_le _

private lemma totalPotential_le_of_skewBollobas {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [LinearOrder ι] [Fintype ι] {d : ℕ} (hd : 0 < d)
    {A : ι → Fin d → Submodule ℝ V} (hA : Submodule.IsSkewBollobasTuple A) :
    totalPotential d A ≤ Module.finrank ℝ V * d ^ Module.finrank ℝ V := by
  calc
    totalPotential d A = ∑ i : ι, ∑ ℓ : Fin d, Module.finrank ℝ (A i ℓ) := rfl
    _ ≤ ∑ _i : ι, Module.finrank ℝ V :=
        Finset.sum_le_sum fun i _ ↦ sum_finrank_le_of_iSupIndep (hA.iSupIndep i)
    _ = Fintype.card ι * Module.finrank ℝ V := by simp
    _ ≤ d ^ Module.finrank ℝ V * Module.finrank ℝ V :=
        Nat.mul_le_mul_right _ (lemma_2_3_part2 hd hA)
    _ = Module.finrank ℝ V * d ^ Module.finrank ℝ V := Nat.mul_comm _ _

/-! ### Line-insertion operation and weight invariance -/

private def insertLineIntoSlot {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (x : V) (B : Fin d → Submodule ℝ V) (r : Fin d) : Fin d → Submodule ℝ V :=
  fun ℓ ↦ if ℓ = r then B ℓ ⊔ (ℝ ∙ x) else B ℓ

private lemma le_insertLineIntoSlot {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (x : V) (B : Fin d → Submodule ℝ V) (r ℓ : Fin d) :
    B ℓ ≤ insertLineIntoSlot x B r ℓ := by
  simp only [insertLineIntoSlot]
  split_ifs
  · exact le_sup_left
  · exact le_rfl

private lemma mem_insertLineIntoSlot_self {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (x : V) (B : Fin d → Submodule ℝ V) (r : Fin d) :
    x ∈ insertLineIntoSlot x B r r := by
  simp only [insertLineIntoSlot, ite_true]
  exact Submodule.mem_sup_right (Submodule.subset_span rfl)

private lemma disjoint_span_singleton_of_notMem {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : Submodule ℝ V} {x : V} (hx : x ∉ S) :
    Disjoint S (ℝ ∙ x) := by
  rw [Submodule.disjoint_def]
  intro y hyS hyx
  rcases Submodule.mem_span_singleton.mp hyx with ⟨c, rfl⟩
  by_cases hc : c = 0
  · rw [hc, zero_smul]
  · exfalso
    apply hx
    have hsmul : c⁻¹ • (c • x) ∈ S := S.smul_mem c⁻¹ hyS
    simpa [inv_smul_smul₀ hc] using hsmul

private lemma finrank_insertLineIntoSlot_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {d : ℕ} {x : V} (hx0 : x ≠ 0) {B : Fin d → Submodule ℝ V}
    (hxB : ∀ ℓ : Fin d, x ∉ B ℓ) (r ℓ : Fin d) :
    Module.finrank ℝ (insertLineIntoSlot x B r ℓ) =
      if ℓ = r then Module.finrank ℝ (B ℓ) + 1 else Module.finrank ℝ (B ℓ) := by
  by_cases hℓ : ℓ = r
  · subst hℓ
    have h_eq : insertLineIntoSlot x B ℓ ℓ = B ℓ ⊔ (ℝ ∙ x) := by
      simp [insertLineIntoSlot]
    have hfin : Module.finrank ℝ (insertLineIntoSlot x B ℓ ℓ) =
        Module.finrank ℝ ↥(B ℓ ⊔ (ℝ ∙ x)) :=
      congrArg (fun S : Submodule ℝ V ↦ Module.finrank ℝ S) h_eq
    have hdisj : Disjoint (B ℓ) (ℝ ∙ x) := disjoint_span_singleton_of_notMem (hxB ℓ)
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (B ℓ) (ℝ ∙ x)
    have hinf : Module.finrank ℝ ↥(B ℓ ⊓ (ℝ ∙ x)) = 0 := by
      rw [disjoint_iff.mp hdisj, finrank_bot]
    have hline : Module.finrank ℝ ↥(ℝ ∙ x) = 1 := finrank_span_singleton hx0
    simp only [ite_true, hfin]
    omega
  · have h_eq : insertLineIntoSlot x B r ℓ = B ℓ := by
      simp [insertLineIntoSlot, hℓ]
    simp only [hℓ, ite_false]
    exact congrArg (fun S : Submodule ℝ V ↦ Module.finrank ℝ S) h_eq

private lemma iSup_insertLineIntoSlot {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (x : V) (B : Fin d → Submodule ℝ V) (r : Fin d) :
    (⨆ ℓ : Fin d, insertLineIntoSlot x B r ℓ) = (⨆ ℓ : Fin d, B ℓ) ⊔ (ℝ ∙ x) := by
  refine le_antisymm (iSup_le fun ℓ ↦ ?_) (sup_le (iSup_le fun ℓ ↦ ?_) ?_)
  · simp only [insertLineIntoSlot]
    split_ifs
    · exact sup_le_sup_right (le_iSup B ℓ) _
    · exact le_trans (le_iSup B ℓ) le_sup_left
  · exact le_trans (le_insertLineIntoSlot x B r ℓ) (le_iSup (insertLineIntoSlot x B r) ℓ)
  · refine le_trans ?_ (le_iSup (insertLineIntoSlot x B r) r)
    simp only [insertLineIntoSlot, ite_true]
    exact le_sup_right

private lemma insertLineIntoSlot_iSupIndep {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {d : ℕ} {x : V} {B : Fin d → Submodule ℝ V}
    (hB : iSupIndep B) (hx : x ∉ ⨆ ℓ : Fin d, B ℓ) (r : Fin d) :
    iSupIndep (insertLineIntoSlot x B r) := by
  have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ (⨆ ℓ, B ℓ).zero_mem)
  have hxB : ∀ ℓ : Fin d, x ∉ B ℓ := fun ℓ hmem ↦ hx (Submodule.mem_iSup_of_mem ℓ hmem)
  rw [Submodule.iSupIndep_iff_finrank_iSup_eq_sum, iSup_insertLineIntoSlot]
  have hdisj : Disjoint (⨆ ℓ : Fin d, B ℓ) (ℝ ∙ x) := disjoint_span_singleton_of_notMem hx
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (⨆ ℓ : Fin d, B ℓ) (ℝ ∙ x)
  have hinf : Module.finrank ℝ ↥((⨆ ℓ : Fin d, B ℓ) ⊓ (ℝ ∙ x)) = 0 := by
    rw [disjoint_iff.mp hdisj, finrank_bot]
  have hsup_dim :
      Module.finrank ℝ ↥((⨆ ℓ : Fin d, B ℓ) ⊔ (ℝ ∙ x)) =
        (∑ ℓ : Fin d, Module.finrank ℝ (B ℓ)) + 1 := by
    rw [← (Submodule.iSupIndep_iff_finrank_iSup_eq_sum B).mp hB,
      ← finrank_span_singleton (K := ℝ) hx0]
    omega
  have hsum_dim :
      ∑ ℓ : Fin d, Module.finrank ℝ (insertLineIntoSlot x B r ℓ) =
        (∑ ℓ : Fin d, Module.finrank ℝ (B ℓ)) + 1 := by
    calc
      ∑ ℓ : Fin d, Module.finrank ℝ (insertLineIntoSlot x B r ℓ)
        = ∑ ℓ : Fin d, (Module.finrank ℝ (B ℓ) + if ℓ = r then 1 else 0) := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [finrank_insertLineIntoSlot_eq hx0 hxB r ℓ]
          split_ifs <;> omega
      _ = (∑ ℓ : Fin d, Module.finrank ℝ (B ℓ)) + 1 := by
          simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
  exact hsup_dim.trans hsum_dim.symm

private lemma tupleWeight_insertLineIntoSlot {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {d : ℕ} (p : Fin d → ℝ) {x : V} (hx0 : x ≠ 0)
    {B : Fin d → Submodule ℝ V} (hxB : ∀ ℓ : Fin d, x ∉ B ℓ) (r : Fin d) :
    tupleWeight p (insertLineIntoSlot x B r) = p r * tupleWeight p B := by
  classical
  have hprod :
      tupleWeight p (insertLineIntoSlot x B r) =
        ∏ ℓ : Fin d,
          (if ℓ = r then p r * p ℓ ^ Module.finrank ℝ (B ℓ)
           else p ℓ ^ Module.finrank ℝ (B ℓ)) := by
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    rw [finrank_insertLineIntoSlot_eq hx0 hxB r ℓ]
    split_ifs with hℓ
    · subst hℓ
      rw [pow_succ']
    · rfl
  rw [hprod, tupleWeight,
    ← Finset.mul_prod_erase Finset.univ (fun ℓ ↦ p ℓ ^ Module.finrank ℝ (B ℓ))
      (Finset.mem_univ r)]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun ℓ ↦
      if ℓ = r then p r * p ℓ ^ Module.finrank ℝ (B ℓ) else p ℓ ^ Module.finrank ℝ (B ℓ))
    (Finset.mem_univ r)]
  simp only [ite_true, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hℓ).1

private lemma sum_finrank_insertLineIntoSlot {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {d : ℕ} {x : V} (hx0 : x ≠ 0) {B : Fin d → Submodule ℝ V}
    (hxB : ∀ ℓ : Fin d, x ∉ B ℓ) (r : Fin d) :
    ∑ ℓ : Fin d, Module.finrank ℝ (insertLineIntoSlot x B r ℓ) =
      (∑ ℓ : Fin d, Module.finrank ℝ (B ℓ)) + 1 := by
  have hterm :
      ∀ ℓ : Fin d,
        Module.finrank ℝ (insertLineIntoSlot x B r ℓ) =
          Module.finrank ℝ (B ℓ) + if ℓ = r then 1 else 0 := by
    intro ℓ
    rw [finrank_insertLineIntoSlot_eq hx0 hxB r ℓ]
    split_ifs <;> omega
  simp [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']

private structure SplitIdx {ι : Type*} (i₀ : ι) (d : ℕ) (hd : 0 < d) where
  val : ι ×ₗ Fin d
  prop : (ofLex val).1 = i₀ ∨ (ofLex val).2 = ⟨0, hd⟩

private lemma SplitIdx.ext {ι : Type*} {i₀ : ι} {d : ℕ} {hd : 0 < d}
    {a b : SplitIdx i₀ d hd} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl

private local instance instLinearOrderSplitIdx {ι : Type*} [LinearOrder ι]
    (i₀ : ι) (d : ℕ) (hd : 0 < d) : LinearOrder (SplitIdx i₀ d hd) :=
  LinearOrder.lift' SplitIdx.val fun _ _ ↦ SplitIdx.ext

private noncomputable def splitEquiv {ι : Type*} (i₀ : ι) (d : ℕ) (hd : 0 < d) :
    Fin d ⊕ { i : ι // i ≠ i₀ } ≃ SplitIdx i₀ d hd := by
  classical
  exact
    { toFun := fun s ↦ match s with
        | Sum.inl r => ⟨toLex (i₀, r), Or.inl rfl⟩
        | Sum.inr j => ⟨toLex (j.1, ⟨0, hd⟩), Or.inr rfl⟩
      invFun := fun q ↦
        if h : (ofLex q.val).1 = i₀ then Sum.inl (ofLex q.val).2
        else Sum.inr ⟨(ofLex q.val).1, h⟩
      left_inv := fun s ↦ by
        rcases s with r | ⟨j, hj⟩
        · simp
        · simp [hj]
      right_inv := fun q ↦ by
        rcases q with ⟨⟨i, r⟩, hq⟩
        dsimp
        split_ifs with h
        · subst h
          rfl
        · rcases hq with h1 | h2
          · exact False.elim (h h1)
          · apply SplitIdx.ext
            exact congrArg toLex (Prod.ext rfl h2.symm) }

private noncomputable local instance instFintypeSplitIdx {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (d : ℕ) (hd : 0 < d) : Fintype (SplitIdx i₀ d hd) :=
  Fintype.ofEquiv _ (splitEquiv i₀ d hd)

private def splitMap {V ι : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq ι]
    {d : ℕ} (hd : 0 < d) (A : ι → Fin d → Submodule ℝ V) (i₀ : ι) (x : V) :
    SplitIdx i₀ d hd → Fin d → Submodule ℝ V :=
  fun q ↦
    if (ofLex q.val).1 = i₀ then insertLineIntoSlot x (A i₀) (ofLex q.val).2
    else A (ofLex q.val).1

private lemma splitMap_isSkewBollobas {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [LinearOrder ι] {d : ℕ} (hd : 0 < d)
    {A : ι → Fin d → Submodule ℝ V} (hA : Submodule.IsSkewBollobasTuple A)
    {i₀ : ι} {x : V} (hx : x ∉ ⨆ ℓ : Fin d, A i₀ ℓ) :
    Submodule.IsSkewBollobasTuple (splitMap hd A i₀ x) := by
  classical
  have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ (⨆ ℓ, A i₀ ℓ).zero_mem)
  refine Submodule.isSkewBollobasTuple_iff.2 ⟨fun q ↦ ?_, fun q₁ q₂ hq ↦ ?_⟩
  · simp only [splitMap]
    split_ifs with h1
    · exact insertLineIntoSlot_iSupIndep (hA.iSupIndep i₀) hx (ofLex q.val).2
    · exact hA.iSupIndep (ofLex q.val).1
  · have hlt : q₁.val < q₂.val := hq
    rw [Prod.Lex.lt_iff] at hlt
    rcases hlt with hfst | ⟨hfst, hsnd⟩
    · obtain ⟨p, q, hpq, hnd⟩ := hA.exists_lt_not_disjoint hfst
      refine ⟨p, q, hpq, fun hdisj ↦ hnd ?_⟩
      refine Disjoint.mono ?_ ?_ hdisj
      · simp only [splitMap]
        split_ifs with h1
        · rw [h1]
          exact le_insertLineIntoSlot x (A i₀) _ p
        · exact le_rfl
      · simp only [splitMap]
        split_ifs with h2
        · rw [h2]
          exact le_insertLineIntoSlot x (A i₀) _ q
        · exact le_rfl
    · have hi₀₁ : (ofLex q₁.val).1 = i₀ := by
        by_contra hne
        rcases q₁.prop with h1 | h1
        · exact hne h1
        · rcases q₂.prop with h2 | h2
          · exact hne (hfst.trans h2)
          · rw [h1, h2] at hsnd
            exact lt_irrefl _ hsnd
      have hi₀₂ : (ofLex q₂.val).1 = i₀ := hfst.symm.trans hi₀₁
      refine ⟨(ofLex q₁.val).2, (ofLex q₂.val).2, hsnd, fun hdisj ↦ hx0 ?_⟩
      have hx₁ : x ∈ splitMap hd A i₀ x q₁ (ofLex q₁.val).2 := by
        simp only [splitMap, hi₀₁, ite_true]
        exact mem_insertLineIntoSlot_self x (A i₀) _
      have hx₂ : x ∈ splitMap hd A i₀ x q₂ (ofLex q₂.val).2 := by
        simp only [splitMap, hi₀₂, ite_true]
        exact mem_insertLineIntoSlot_self x (A i₀) _
      exact Submodule.disjoint_def.mp hdisj x hx₁ hx₂

private noncomputable def unitEquiv {ι : Type*} (i₀ : ι) :
    Unit ⊕ { i : ι // i ≠ i₀ } ≃ ι := by
  classical
  exact
    { toFun := fun s ↦ match s with
        | Sum.inl () => i₀
        | Sum.inr j => j.1
      invFun := fun i ↦ if h : i = i₀ then Sum.inl () else Sum.inr ⟨i, h⟩
      left_inv := fun s ↦ by
        rcases s with ⟨⟩ | ⟨j, hj⟩
        · simp
        · simp [hj]
      right_inv := fun i ↦ by
        dsimp
        split_ifs with h
        · exact h.symm
        · rfl }

private lemma totalWeight_splitMap {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι] {d : ℕ} (hd : 0 < d)
    (p : Fin d → ℝ) (hp_sum : ∑ ℓ, p ℓ = 1) (A : ι → Fin d → Submodule ℝ V)
    {i₀ : ι} {x : V} (hx : x ∉ ⨆ ℓ : Fin d, A i₀ ℓ) :
    totalWeight p (splitMap hd A i₀ x) = totalWeight p A := by
  classical
  have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ (⨆ ℓ, A i₀ ℓ).zero_mem)
  have hxB : ∀ ℓ : Fin d, x ∉ A i₀ ℓ := fun ℓ hmem ↦ hx (Submodule.mem_iSup_of_mem ℓ hmem)
  have h1 : totalWeight p (splitMap hd A i₀ x) =
      (∑ r : Fin d, tupleWeight p (insertLineIntoSlot x (A i₀) r)) +
        ∑ j : { i : ι // i ≠ i₀ }, tupleWeight p (A j.1) := by
    rw [totalWeight, ← Fintype.sum_equiv (splitEquiv i₀ d hd)
      (fun s ↦ tupleWeight p (splitMap hd A i₀ x (splitEquiv i₀ d hd s)))
      (fun q ↦ tupleWeight p (splitMap hd A i₀ x q)) (fun _ ↦ rfl)]
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [splitEquiv, splitMap]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [splitEquiv, splitMap, j.2]
  have h2 : totalWeight p A =
      tupleWeight p (A i₀) + ∑ j : { i : ι // i ≠ i₀ }, tupleWeight p (A j.1) := by
    rw [totalWeight, ← Fintype.sum_equiv (unitEquiv i₀)
      (fun s ↦ tupleWeight p (A (unitEquiv i₀ s)))
      (fun i ↦ tupleWeight p (A i)) (fun _ ↦ rfl)]
    rw [Fintype.sum_sum_type, Fintype.sum_unique]
    rfl
  rw [h1, h2]
  congr 1
  calc
    ∑ r : Fin d, tupleWeight p (insertLineIntoSlot x (A i₀) r)
      = ∑ r : Fin d, p r * tupleWeight p (A i₀) :=
        Finset.sum_congr rfl fun r _ ↦ tupleWeight_insertLineIntoSlot p hx0 hxB r
    _ = (∑ r : Fin d, p r) * tupleWeight p (A i₀) := (Finset.sum_mul _ _ _).symm
    _ = tupleWeight p (A i₀) := by rw [hp_sum, one_mul]

private lemma totalPotential_lt_splitMap {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι] {d : ℕ} (hd : 0 < d)
    (A : ι → Fin d → Submodule ℝ V) {i₀ : ι} {x : V} (hx : x ∉ ⨆ ℓ : Fin d, A i₀ ℓ) :
    totalPotential d A + d ≤ totalPotential d (splitMap hd A i₀ x) := by
  classical
  have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ (⨆ ℓ, A i₀ ℓ).zero_mem)
  have hxB : ∀ ℓ : Fin d, x ∉ A i₀ ℓ := fun ℓ hmem ↦ hx (Submodule.mem_iSup_of_mem ℓ hmem)
  have h_inl : ∀ r : Fin d,
      splitMap hd A i₀ x (splitEquiv i₀ d hd (Sum.inl r)) =
        insertLineIntoSlot x (A i₀) r := fun r ↦ by
    simp [splitEquiv, splitMap]
  have h_inr : ∀ j : { i : ι // i ≠ i₀ },
      splitMap hd A i₀ x (splitEquiv i₀ d hd (Sum.inr j)) = A j.1 := fun j ↦ by
    simp [splitEquiv, splitMap, j.2]
  have h1 : totalPotential d (splitMap hd A i₀ x) =
      (∑ _r : Fin d, ((∑ ℓ : Fin d, Module.finrank ℝ (A i₀ ℓ)) + 1)) +
        ∑ j : { i : ι // i ≠ i₀ }, ∑ ℓ : Fin d, Module.finrank ℝ (A j.1 ℓ) := by
    rw [totalPotential, ← Fintype.sum_equiv (splitEquiv i₀ d hd)
      (fun s ↦ ∑ ℓ : Fin d, Module.finrank ℝ (splitMap hd A i₀ x (splitEquiv i₀ d hd s) ℓ))
      (fun q ↦ ∑ ℓ : Fin d, Module.finrank ℝ (splitMap hd A i₀ x q ℓ)) (fun _ ↦ rfl)]
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [h_inl r, sum_finrank_insertLineIntoSlot hx0 hxB r]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [h_inr j]
  have h2 : totalPotential d A =
      (∑ ℓ : Fin d, Module.finrank ℝ (A i₀ ℓ)) +
        ∑ j : { i : ι // i ≠ i₀ }, ∑ ℓ : Fin d, Module.finrank ℝ (A j.1 ℓ) := by
    rw [totalPotential, ← Fintype.sum_equiv (unitEquiv i₀)
      (fun s ↦ ∑ ℓ : Fin d, Module.finrank ℝ (A (unitEquiv i₀ s) ℓ))
      (fun i ↦ ∑ ℓ : Fin d, Module.finrank ℝ (A i ℓ)) (fun _ ↦ rfl)]
    rw [Fintype.sum_sum_type, Fintype.sum_unique]
    rfl
  rw [h1, h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_add, mul_one]
  have hle : ∑ ℓ : Fin d, Module.finrank ℝ (A i₀ ℓ) ≤
      d * ∑ ℓ : Fin d, Module.finrank ℝ (A i₀ ℓ) :=
    Nat.le_mul_of_pos_left _ hd
  omega

/-! ### Terminal full-decomposition multinomial step and strong induction -/

private lemma totalWeight_le_one_of_full {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [LinearOrder ι] [Fintype ι] {d : ℕ}
    {A : ι → Fin d → Submodule ℝ V} (hA : Submodule.IsSkewBollobasTuple A)
    (hfull : ∀ i : ι, (⨆ ℓ : Fin d, A i ℓ) = ⊤)
    (p : Fin d → ℝ) (hp_nonneg : ∀ ℓ, 0 ≤ p ℓ) (hp_sum : ∑ ℓ, p ℓ = 1) :
    totalWeight p A ≤ 1 := by
  classical
  let n : ℕ := Module.finrank ℝ V
  have hsum_dim : ∀ i : ι, ∑ ℓ : Fin d, Module.finrank ℝ (A i ℓ) = n := by
    intro i
    rw [← (Submodule.iSupIndep_iff_finrank_iSup_eq_sum (A i)).mp (hA.iSupIndep i),
      hfull i, finrank_top]
  let anti : Finset (Fin d → ℕ) := Finset.piAntidiag Finset.univ n
  let fiber (a : Fin d → ℕ) : Finset ι :=
    Finset.univ.filter fun i : ι ↦ (fun ℓ ↦ Module.finrank ℝ (A i ℓ)) = a
  have hfiber_card : ∀ a ∈ anti, #(fiber a) ≤ Nat.multinomial Finset.univ a := by
    intro a _
    have hcomp : Submodule.IsSkewBollobasTuple (A ∘ (Subtype.val : ↥(fiber a) → ι)) :=
      hA.comp_strictMono (fun _ _ h ↦ h)
    have ha_eq : ∀ k : ↥(fiber a), ∀ ℓ : Fin d,
        Module.finrank ℝ ((A ∘ (Subtype.val : ↥(fiber a) → ι)) k ℓ) = a ℓ := fun k ℓ ↦ by
      exact congrFun (Finset.mem_filter.mp k.2).2 ℓ
    simpa [Fintype.card_coe] using lemma_2_3_part1 hcomp ha_eq
  have hmaps : ∀ i ∈ (Finset.univ : Finset ι),
      (fun ℓ ↦ Module.finrank ℝ (A i ℓ)) ∈ anti := fun i _ ↦
    Finset.mem_piAntidiag.mpr ⟨hsum_dim i, fun _ _ ↦ Finset.mem_univ _⟩
  calc
    totalWeight p A = ∑ i ∈ Finset.univ, tupleWeight p (A i) := rfl
    _ = ∑ a ∈ anti, ∑ i ∈ fiber a, tupleWeight p (A i) := by
      simpa [fiber] using
        (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := anti)
          (g := fun i ↦ fun ℓ ↦ Module.finrank ℝ (A i ℓ)) hmaps
          (fun i ↦ tupleWeight p (A i))).symm
    _ = ∑ a ∈ anti, (#(fiber a) : ℝ) * ∏ ℓ : Fin d, p ℓ ^ a ℓ := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hconst : ∀ i ∈ fiber a, tupleWeight p (A i) = ∏ ℓ : Fin d, p ℓ ^ a ℓ := by
        intro i hi
        have heq : (fun ℓ ↦ Module.finrank ℝ (A i ℓ)) = a := (Finset.mem_filter.mp hi).2
        simp only [tupleWeight]
        refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
        rw [congrFun heq ℓ]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ anti, (Nat.multinomial Finset.univ a : ℝ) * ∏ ℓ : Fin d, p ℓ ^ a ℓ := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have hprod_nonneg : 0 ≤ ∏ ℓ : Fin d, p ℓ ^ a ℓ :=
        Finset.prod_nonneg fun ℓ _ ↦ pow_nonneg (hp_nonneg ℓ) _
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hfiber_card a ha)) hprod_nonneg
    _ = (∑ ℓ : Fin d, p ℓ) ^ n := (Finset.sum_pow_eq_sum_piAntidiag Finset.univ p n).symm
    _ = 1 := by rw [hp_sum, one_pow]

private lemma tuzaSubspaces_aux {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {d : ℕ} (hd : 0 < d) (p : Fin d → ℝ)
    (hp_nonneg : ∀ ℓ, 0 ≤ p ℓ) (hp_sum : ∑ ℓ, p ℓ = 1) :
    ∀ k : ℕ, ∀ (ι : Type) [Fintype ι] [LinearOrder ι] (A : ι → Fin d → Submodule ℝ V),
      Submodule.IsSkewBollobasTuple A →
      Module.finrank ℝ V * d ^ Module.finrank ℝ V - totalPotential d A ≤ k →
      totalWeight p A ≤ 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro ι _ _ A hA hk
    classical
    by_cases hfull : ∀ i : ι, (⨆ ℓ : Fin d, A i ℓ) = ⊤
    · exact totalWeight_le_one_of_full hA hfull p hp_nonneg hp_sum
    · push Not at hfull
      obtain ⟨i₀, hi₀⟩ := hfull
      have hex : ∃ x : V, x ∉ ⨆ ℓ : Fin d, A i₀ ℓ := by
        by_contra hnot
        push Not at hnot
        exact hi₀ (Submodule.eq_top_iff'.mpr hnot)
      obtain ⟨x, hx⟩ := hex
      have hA' := splitMap_isSkewBollobas hd hA hx
      have hpot_le : totalPotential d (splitMap hd A i₀ x) ≤
          Module.finrank ℝ V * d ^ Module.finrank ℝ V :=
        totalPotential_le_of_skewBollobas hd hA'
      have hpot_inc : totalPotential d A + d ≤ totalPotential d (splitMap hd A i₀ x) :=
        totalPotential_lt_splitMap hd A hx
      have hgap_lt :
          Module.finrank ℝ V * d ^ Module.finrank ℝ V - totalPotential d (splitMap hd A i₀ x) <
            k := by
        have hgap_orig :
            totalPotential d A ≤ Module.finrank ℝ V * d ^ Module.finrank ℝ V :=
          totalPotential_le_of_skewBollobas hd hA
        omega
      have hw' := ih _ hgap_lt (SplitIdx i₀ d hd) (splitMap hd A i₀ x) hA' le_rfl
      rwa [totalWeight_splitMap hd p hp_sum A hx] at hw'

/-- **Tuza-Type Inequality for Skew Bollobás Subspace Tuples**: for any finite linearly ordered
skew Bollobás `d`-tuple system `A : ι → Fin d → Submodule ℝ V` in a finite-dimensional real vector
space `V` and any positive weights `p : Fin d → ℝ` summing to `1`,
`∑ i : ι, ∏ ℓ : Fin d, p ℓ ^ Module.finrank ℝ (A i ℓ) ≤ 1`. -/
theorem theorem_1_12 {V ι : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [LinearOrder ι] [Fintype ι] {d : ℕ} {A : ι → Fin d → Submodule ℝ V}
    (hA : Submodule.IsSkewBollobasTuple A) (p : Fin d → ℝ)
    (hp_pos : ∀ ℓ, 0 < p ℓ) (hp_sum : ∑ ℓ, p ℓ = 1) :
    ∑ i : ι, ∏ ℓ : Fin d, p ℓ ^ Module.finrank ℝ (A i ℓ) ≤ 1 := by
  classical
  have hd : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst hd_eq
    simp at hp_sum
  let e₀ := (Finset.univ : Finset ι).orderIsoOfFin Finset.card_univ
  let he : Fin (Fintype.card ι) ≃ ι :=
    { toFun := fun j ↦ (e₀ j).1
      invFun := fun i ↦ e₀.symm ⟨i, Finset.mem_univ i⟩
      left_inv := fun j ↦ by simp
      right_inv := fun i ↦ by simp }
  have he_mono : StrictMono he := fun _ _ hab ↦ e₀.strictMono hab
  let A' : Fin (Fintype.card ι) → Fin d → Submodule ℝ V := A ∘ he
  have hA' : Submodule.IsSkewBollobasTuple A' := hA.comp_strictMono he_mono
  have hsum :
      ∑ i : ι, ∏ ℓ : Fin d, p ℓ ^ Module.finrank ℝ (A i ℓ) = totalWeight p A' := by
    rw [totalWeight, ← Fintype.sum_equiv he (fun j ↦ tupleWeight p (A' j))
      (fun i ↦ ∏ ℓ : Fin d, p ℓ ^ Module.finrank ℝ (A i ℓ)) (fun _ ↦ rfl)]
  rw [hsum]
  exact tuzaSubspaces_aux hd p (fun ℓ ↦ (hp_pos ℓ).le) hp_sum _
    (Fin (Fintype.card ι)) A' hA' le_rfl

end TuzaSubspaceTuples

section OpenProblemAndWitness

/-- **Weak Tuza Subspaces Problem**: open problem asking whether Tuza's weighted inequality
`∑ i : ι, ∏ ℓ : Fin d, p ℓ ^ Module.finrank ℝ (A i ℓ) ≤ 1` extends from skew Bollobás
subspace-tuple systems to all weak Bollobás subspace-tuple systems `Submodule.IsWeakBollobasTuple`
in finite-dimensional real vector spaces. -/
def WeakTuzaSubspacesProblem.{u, v} : Prop :=
  ∀ (V : Type u) (ι : Type v) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [LinearOrder ι] [Fintype ι] (d : ℕ) (A : ι → Fin d → Submodule ℝ V),
    Submodule.IsWeakBollobasTuple A → ∀ p : Fin d → ℝ,
      (∀ ℓ, 0 < p ℓ) → (∑ ℓ, p ℓ = 1) →
        ∑ i : ι, ∏ ℓ : Fin d, p ℓ ^ Module.finrank ℝ (A i ℓ) ≤ 1

/-- Definitional unfolding of `WeakTuzaSubspacesProblem`. -/
lemma weakTuzaSubspacesProblem_def.{u, v} :
    WeakTuzaSubspacesProblem.{u, v} =
      (∀ (V : Type u) (ι : Type v) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        [LinearOrder ι] [Fintype ι] (d : ℕ) (A : ι → Fin d → Submodule ℝ V),
        Submodule.IsWeakBollobasTuple A → ∀ p : Fin d → ℝ,
          (∀ ℓ, 0 < p ℓ) → (∑ ℓ, p ℓ = 1) →
            ∑ i : ι, ∏ ℓ : Fin d, p ℓ ^ Module.finrank ℝ (A i ℓ) ≤ 1) :=
  propext Iff.rfl

/-- Characterization of `WeakTuzaSubspacesProblem`. -/
@[simp, grind =]
lemma weakTuzaSubspacesProblem_iff.{u, v} :
    WeakTuzaSubspacesProblem.{u, v} ↔
      ∀ (V : Type u) (ι : Type v) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        [LinearOrder ι] [Fintype ι] (d : ℕ) (A : ι → Fin d → Submodule ℝ V),
        Submodule.IsWeakBollobasTuple A → ∀ p : Fin d → ℝ,
          (∀ ℓ, 0 < p ℓ) → (∑ ℓ, p ℓ = 1) →
            ∑ i : ι, ∏ ℓ : Fin d, p ℓ ^ Module.finrank ℝ (A i ℓ) ≤ 1 :=
  Iff.rfl

/-- Under the stronger skew Bollobás hypothesis `Submodule.IsSkewBollobasTuple A`, the
conclusion of `WeakTuzaSubspacesProblem` holds by `theorem_1_12`. -/
theorem weakTuzaSubspacesProblem_of_skew :
    ∀ (V ι : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      [LinearOrder ι] [Fintype ι] (d : ℕ) (A : ι → Fin d → Submodule ℝ V),
      Submodule.IsSkewBollobasTuple A → ∀ p : Fin d → ℝ,
        (∀ ℓ, 0 < p ℓ) → (∑ ℓ, p ℓ = 1) →
          ∑ i : ι, ∏ ℓ : Fin d, p ℓ ^ Module.finrank ℝ (A i ℓ) ≤ 1 :=
  fun _ _ _ _ _ _ _ _ _ hA p hp_pos hp_sum ↦ theorem_1_12 hA p hp_pos hp_sum

/-- Concrete non-vacuity witness for `theorem_1_12` with `d = 2`, `n = 2`, and `m = 4`:
four strictly skew `2`-tuples of coordinate subspaces in `Fin 2 → ℝ` with weights
`![1 / 3, 2 / 3]` satisfy all hypotheses of the subspace Tuza inequality, exhibit strict
asymmetry (`∃ i < j, Disjoint (A j 0) (A i 1)`), and yield a strictly positive total weight
bounded above by `1`. -/
theorem exists_skewBollobasTuple_subspaces_witness :
    ∃ (A : Fin 4 → Fin 2 → Submodule ℝ (Fin 2 → ℝ)) (p : Fin 2 → ℝ),
      Submodule.IsSkewBollobasTuple A ∧
        (∃ i j : Fin 4, i < j ∧ Disjoint (A j 0) (A i 1)) ∧
        (∀ ℓ, 0 < p ℓ) ∧ (∑ ℓ, p ℓ = 1) ∧
        0 < ∑ i : Fin 4, ∏ ℓ : Fin 2, p ℓ ^ Module.finrank ℝ (A i ℓ) ∧
        ∑ i : Fin 4, ∏ ℓ : Fin 2, p ℓ ^ Module.finrank ℝ (A i ℓ) ≤ 1 := by
  obtain ⟨A, hA, hns, _⟩ := Submodule.exists_isSkewBollobasTuple_sharp_pow_finrank ℝ
  let p : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  have hp_pos : ∀ ℓ, 0 < p ℓ := fun ℓ ↦ by
    fin_cases ℓ <;> norm_num [p]
  have hp_sum : ∑ ℓ, p ℓ = 1 := by
    rw [Fin.sum_univ_two]
    norm_num [p]
  have hsum_pos : 0 < ∑ i : Fin 4, ∏ ℓ : Fin 2, p ℓ ^ Module.finrank ℝ (A i ℓ) :=
    Finset.sum_pos
      (fun i _ ↦ Finset.prod_pos fun ℓ _ ↦ pow_pos (hp_pos ℓ) _)
      Finset.univ_nonempty
  exact ⟨A, p, hA, hns, hp_pos, hp_sum, hsum_pos, theorem_1_12 hA p hp_pos hp_sum⟩

end OpenProblemAndWitness

end Papers.arxiv_2603_25007
