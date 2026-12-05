module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zixiang Xu,
"A solution to a strengthened conjecture of Bukh, van Hintum and Keevash on additive bases",
arXiv:2605.10771 (v1), https://arxiv.org/abs/2605.10771. Original paper copyright (c) 2026
Zixiang Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv_2605_10771/README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Basis.Basic

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Papers.arxiv_2605_10771.CosetColoring
import Papers.arxiv_2605_10771.DiagonalForest

/-!
# Sumset Covering Lower Bounds for Pairwise Basis Sums in $\mathbb{R}^n$ and $\mathbb{Q}^n$

For any basis $S$ of $\mathbb{R}^n$ and subsets $A, B \subseteq \mathbb{R}^n$ satisfying
$S + S \subseteq A + B$, if $|A| \le n - t$ with $0 \le t < n$, then
$|B| \ge n + \binom{t + 1}{2}$. In particular, $|A| + |B| \ge 2n$ without any upper-bound
restriction on $|A|$. Specializing via the inclusion $\mathbb{Q}^n \hookrightarrow \mathbb{R}^n$
resolves the rational vector-model conjecture of Bukh, van Hintum, and Keevash and its refined
extension.

## Main declarations

- **Indexed-basis lower bounds over $\mathbb{R}^n$**:
  - `Module.Basis.encard_ge_of_range_add_subset`,
    `Module.Basis.card_ge_of_range_add_subset`.
- **Subset-basis lower bounds and symmetric sum bound over $\mathbb{R}^n$**:
  - `Set.encard_ge_of_basis_add_subset`,
    `Finset.card_ge_of_basis_add_subset`.
  - `Set.two_mul_le_encard_add_encard_of_basis_add_subset`,
    `Finset.two_mul_le_card_add_card_of_basis_add_subset`.
- **Rational standard-basis vector model over $\mathbb{Q}^n$**:
  - `Set.encard_ge_of_rat_stdBasis_add_subset`,
    `Finset.card_ge_of_rat_stdBasis_add_subset`.
  - `Set.two_mul_le_encard_add_encard_of_rat_stdBasis_add_subset`,
    `Finset.two_mul_le_card_add_card_of_rat_stdBasis_add_subset`.

## Source correspondence

Coverage of `arXiv:2605.10771v1`, Sections 1–2 (`lines 125–176`, `195–227`, and `466–519`):
- Theorem 1.1 (`\label{thm:main}`, `lines 163–176`, assembled in `lines 210–227` and `466–519`):
  `Module.Basis.encard_ge_of_range_add_subset`, `Module.Basis.card_ge_of_range_add_subset`,
  `Set.encard_ge_of_basis_add_subset`, `Finset.card_ge_of_basis_add_subset`.
- Symmetric $|A| + |B| \ge 2n$ bound and Bukh–van Hintum–Keevash Conjecture 13
  (`lines 126–135` and `151–161`):
  `Set.two_mul_le_encard_add_encard_of_basis_add_subset`,
  `Finset.two_mul_le_card_add_card_of_basis_add_subset`,
  `Set.two_mul_le_encard_add_encard_of_rat_stdBasis_add_subset`,
  `Finset.two_mul_le_card_add_card_of_rat_stdBasis_add_subset`.
- Corollary 1.2 (`\label{cor:BHK}`, `lines 197–206`):
  `Set.encard_ge_of_rat_stdBasis_add_subset`, `Finset.card_ge_of_rat_stdBasis_add_subset`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2605_10771

section Helpers

private lemma card_ge_of_diag_off_repr {n t : ℕ} {A₀ B₀ : Finset (Fin n → ℝ)}
    (aDiag : Fin n → A₀) (bDiag : Fin n → B₀)
    (hDiag : ∀ i : Fin n,
      (aDiag i : Fin n → ℝ) + (bDiag i : Fin n → ℝ) = Pi.single i 1 + Pi.single i 1)
    (aOff : Fin n → Fin n → A₀) (bOff : Fin n → Fin n → B₀)
    (hOff : ∀ i j : Fin n, i < j →
      (aOff i j : Fin n → ℝ) + (bOff i j : Fin n → ℝ) = Pi.single i 1 + Pi.single j 1)
    (hn2 : 2 ≤ n) (ht : t < n) (hA₀_card : A₀.card ≤ n - t) :
    n + (t + 1).choose 2 ≤ B₀.card := by
  have hX_le : (SimpleGraph.diagonalLeftColors aDiag bDiag hDiag).encard ≤ ↑(n - t) :=
    (SimpleGraph.encard_diagonalLeftColors_le hDiag).trans (Nat.cast_le.mpr hA₀_card)
  have hC_ge : (↑(n + t.choose 2) : ℕ∞) ≤
      (SimpleGraph.diagonalAllColors aDiag bDiag hDiag).encard :=
    AddSubgroup.encard_ge_of_pairwiseSums_subset_sub (AddSubgroup.intModTwoSubgroup n)
      (AddSubgroup.f2EquivIntModTwo n) hn2 ht.le
      (SimpleGraph.diagonalLeftColors_subset_diagonalAllColors hDiag) hX_le
      (SimpleGraph.pairwiseSums_subset_diagonalLeftColors_sub_diagonalAllColors hDiag hOff)
  have hcomp_ge : n + t.choose 2 ≤
      Nat.card (SimpleGraph.diagonalGraph aDiag bDiag).ConnectedComponent :=
    Nat.cast_le.mp (hC_ge.trans (SimpleGraph.encard_diagonalAllColors_le hDiag))
  have hcomp_eq :
      Nat.card (SimpleGraph.diagonalGraph aDiag bDiag).ConnectedComponent + n =
        A₀.card + B₀.card :=
    SimpleGraph.card_connectedComponent_diagonalGraph_add hDiag
  have hpascal : (t + 1).choose 2 = t + t.choose 2 := by
    simpa [Nat.choose_one_right] using Nat.choose_succ_succ t 1
  omega

private lemma encard_ge_of_stdPairwiseSums_subset_add {n t : ℕ}
    {A B : Set (Fin n → ℝ)}
    (hsub : {v : Fin n → ℝ | ∃ i j : Fin n, i ≤ j ∧ v = Pi.single i 1 + Pi.single j 1} ⊆
      A + B)
    (ht : t < n) (hA : A.encard ≤ ↑(n - t)) :
    ↑(n + (t + 1).choose 2) ≤ B.encard := by
  classical
  have hex : ∃ (repA repB : Fin n → Fin n → (Fin n → ℝ)),
      (∀ i j, repA i j ∈ A) ∧ (∀ i j, repB i j ∈ B) ∧
      (∀ i j, repA i j + repB i j = Pi.single i 1 + Pi.single j 1) := by
    have hrep : ∀ i j : Fin n, ∃ a ∈ A, ∃ b ∈ B, a + b = Pi.single i 1 + Pi.single j 1 := by
      intro i j
      have hmem : Pi.single i (1 : ℝ) + Pi.single j 1 ∈ A + B := by
        rcases le_total i j with hij | hji
        · exact hsub ⟨i, j, hij, rfl⟩
        · exact hsub ⟨j, i, hji, add_comm _ _⟩
      rcases Set.mem_add.mp hmem with ⟨a, ha, b, hb, hab⟩
      exact ⟨a, ha, b, hb, hab⟩
    exact ⟨fun i j ↦ (hrep i j).choose, fun i j ↦ (hrep i j).choose_spec.2.choose,
      fun i j ↦ (hrep i j).choose_spec.1, fun i j ↦ (hrep i j).choose_spec.2.choose_spec.1,
      fun i j ↦ (hrep i j).choose_spec.2.choose_spec.2⟩
  obtain ⟨repA, repB, hrepA_mem, hrepB_mem, hrep_sum⟩ := hex
  have hfin : ∃ (A₀ B₀ : Finset (Fin n → ℝ)),
      (A₀ : Set (Fin n → ℝ)) ⊆ A ∧ (B₀ : Set (Fin n → ℝ)) ⊆ B ∧
      (∀ i j, repA i j ∈ A₀) ∧ (∀ i j, repB i j ∈ B₀) := by
    refine ⟨(Finset.univ : Finset (Fin n × Fin n)).image (fun p ↦ repA p.1 p.2),
      (Finset.univ : Finset (Fin n × Fin n)).image (fun p ↦ repB p.1 p.2), ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨p, -, rfl⟩
      exact hrepA_mem p.1 p.2
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨p, -, rfl⟩
      exact hrepB_mem p.1 p.2
    · exact fun i j ↦ Finset.mem_image_of_mem (fun p : Fin n × Fin n ↦ repA p.1 p.2)
        (Finset.mem_univ (i, j))
    · exact fun i j ↦ Finset.mem_image_of_mem (fun p : Fin n × Fin n ↦ repB p.1 p.2)
        (Finset.mem_univ (i, j))
  obtain ⟨A₀, B₀, hA₀_sub, hB₀_sub, hrepA₀, hrepB₀⟩ := hfin
  have hA₀_card : A₀.card ≤ n - t := by
    have henc : (↑A₀.card : ℕ∞) ≤ ↑(n - t) := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact (Set.encard_le_encard hA₀_sub).trans hA
    exact Nat.cast_le.mp henc
  suffices hB₀_card : n + (t + 1).choose 2 ≤ B₀.card by
    calc
      (↑(n + (t + 1).choose 2) : ℕ∞) ≤ ↑B₀.card := Nat.cast_le.mpr hB₀_card
      _ = (B₀ : Set (Fin n → ℝ)).encard := (Set.encard_coe_eq_coe_finsetCard B₀).symm
      _ ≤ B.encard := Set.encard_le_encard hB₀_sub
  by_cases hn1 : n = 1
  · subst hn1
    have ht0 : t = 0 := by omega
    subst ht0
    let i₀ : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    have hpos : 1 ≤ B₀.card := Finset.card_pos.mpr ⟨repB i₀ i₀, hrepB₀ i₀ i₀⟩
    simpa using hpos
  · exact card_ge_of_diag_off_repr
      (fun i ↦ ⟨repA i i, hrepA₀ i i⟩)
      (fun i ↦ ⟨repB i i, hrepB₀ i i⟩)
      (fun i ↦ hrep_sum i i)
      (fun i j ↦ ⟨repA i j, hrepA₀ i j⟩)
      (fun i j ↦ ⟨repB i j, hrepB₀ i j⟩)
      (fun i j _ ↦ hrep_sum i j)
      (by omega) ht hA₀_card

private lemma exists_fin_basis_range_eq {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS_indep : LinearIndependent ℝ ((↑) : S → Fin n → ℝ))
    (hS_span : Submodule.span ℝ S = ⊤) :
    ∃ b : Module.Basis (Fin n) ℝ (Fin n → ℝ), Set.range b = S := by
  let b₀ : Module.Basis S ℝ (Fin n → ℝ) :=
    Module.Basis.mk hS_indep (by rw [Subtype.range_coe, hS_span])
  let _ : Finite S := Module.Finite.finite_basis b₀
  let _ : Fintype S := Fintype.ofFinite S
  have hcard : Fintype.card S = n := by
    rw [← Module.finrank_eq_card_basis b₀, Module.finrank_fin_fun]
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := b₀.reindex (Fintype.equivFinOfCardEq hcard)
  refine ⟨b, ?_⟩
  rw [Module.Basis.range_reindex, Module.Basis.coe_mk, Subtype.range_coe]

private lemma two_mul_le_encard_add_of_refined {α : Type*} [AddCommMonoid α] {n : ℕ}
    {A B : Set α}
    (hnonempty : 0 < n → (A + B).Nonempty)
    (hAB : ∀ t < n, A.encard ≤ ↑(n - t) → ↑(n + (t + 1).choose 2) ≤ B.encard)
    (hBA : ∀ t < n, B.encard ≤ ↑(n - t) → ↑(n + (t + 1).choose 2) ≤ A.encard) :
    ↑(2 * n) ≤ A.encard + B.encard := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have aux : ∀ {U V : Set α}, (U + V).Nonempty →
      (∀ t < n, U.encard ≤ ↑(n - t) → ↑(n + (t + 1).choose 2) ≤ V.encard) →
      U.encard < ↑n → ↑(2 * n) ≤ U.encard + V.encard := by
    intro U V hUV hUV_bound hUlt
    have hUfin : U.Finite := Set.encard_lt_top_iff.mp (hUlt.trans_le le_top)
    have hU_enc : U.encard = ↑U.ncard := hUfin.cast_ncard_eq.symm
    have hUncard_lt : U.ncard < n := Nat.cast_lt.mp (hU_enc ▸ hUlt)
    have hUnonempty : U.Nonempty := by
      rcases hUV with ⟨_, hmem⟩
      rcases Set.mem_add.mp hmem with ⟨u, hu, _, _, _⟩
      exact ⟨u, hu⟩
    have hUncard_pos : 1 ≤ U.ncard := (Set.ncard_pos hUfin).mpr hUnonempty
    let t : ℕ := n - U.ncard
    have ht : t < n := by omega
    have hnt : n - t = U.ncard := by omega
    have hU_eq : U.encard = ↑(n - t) := by rw [hU_enc, hnt]
    have hV_ge : ↑(n + (t + 1).choose 2) ≤ V.encard := hUV_bound t ht hU_eq.le
    have hpascal : (t + 1).choose 2 = t + t.choose 2 := by
      simpa [Nat.choose_one_right] using Nat.choose_succ_succ t 1
    calc
      (↑(2 * n) : ℕ∞) ≤ ↑((n - t) + (n + (t + 1).choose 2)) := Nat.cast_le.mpr (by omega)
      _ = ↑(n - t) + ↑(n + (t + 1).choose 2) := Nat.cast_add _ _
      _ ≤ U.encard + V.encard := add_le_add hU_eq.symm.le hV_ge
  by_cases hA : A.encard < ↑n
  · exact aux (hnonempty hn) hAB hA
  · by_cases hB : B.encard < ↑n
    · rw [add_comm A.encard B.encard]
      exact aux (add_comm A B ▸ hnonempty hn) hBA hB
    · push Not at hA hB
      calc
        (↑(2 * n) : ℕ∞) = ↑n + ↑n := by rw [two_mul, Nat.cast_add]
        _ ≤ A.encard + B.encard := add_le_add hA hB

end Helpers

/-- For any indexed basis `b` of `Fin n → ℝ` and subsets `A, B ⊆ Fin n → ℝ` whose sumset `A + B`
contains all pairwise sums `Set.range b + Set.range b`, if `t < n` and `A.encard ≤ n - t`, then
`n + (t + 1).choose 2 ≤ B.encard`. -/
theorem Module.Basis.encard_ge_of_range_add_subset {n t : ℕ}
    (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) {A B : Set (Fin n → ℝ)}
    (hsub : Set.range b + Set.range b ⊆ A + B) (ht : t < n)
    (hA : A.encard ≤ ↑(n - t)) :
    ↑(n + (t + 1).choose 2) ≤ B.encard := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := b.equivFun
  have he_b : ∀ i : Fin n, e (b i) = Pi.single i 1 := by
    intro i
    ext j
    simp [e, Pi.single_apply, eq_comm]
  let A' : Set (Fin n → ℝ) := e '' A
  let B' : Set (Fin n → ℝ) := e '' B
  have hA' : A'.encard ≤ ↑(n - t) := by
    rwa [e.injective.encard_image]
  have hsub' : {v : Fin n → ℝ | ∃ i j : Fin n, i ≤ j ∧ v = Pi.single i 1 + Pi.single j 1} ⊆
      A' + B' := by
    rintro _ ⟨i, j, -, rfl⟩
    have hmem : b i + b j ∈ A + B := hsub (Set.add_mem_add ⟨i, rfl⟩ ⟨j, rfl⟩)
    rcases Set.mem_add.mp hmem with ⟨a, ha, c, hc, hac⟩
    rw [Set.mem_add]
    refine ⟨e a, ⟨a, ha, rfl⟩, e c, ⟨c, hc, rfl⟩, ?_⟩
    rw [← map_add, hac, map_add, he_b, he_b]
  calc
    ↑(n + (t + 1).choose 2) ≤ B'.encard := encard_ge_of_stdPairwiseSums_subset_add hsub' ht hA'
    _ = B.encard := e.injective.encard_image B

/-- Finite-set specialization of `Module.Basis.encard_ge_of_range_add_subset`: for any indexed
basis `b` of `Fin n → ℝ` and finite subsets `A, B` of `Fin n → ℝ` covering
`Set.range b + Set.range b` in `(A : Set (Fin n → ℝ)) + (B : Set (Fin n → ℝ))`, if `t < n` and
`A.card ≤ n - t`, then `n + (t + 1).choose 2 ≤ B.card`. -/
theorem Module.Basis.card_ge_of_range_add_subset {n t : ℕ}
    (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) {A B : Finset (Fin n → ℝ)}
    (hsub : Set.range b + Set.range b ⊆ (A : Set (Fin n → ℝ)) + (B : Set (Fin n → ℝ)))
    (ht : t < n) (hA : A.card ≤ n - t) :
    n + (t + 1).choose 2 ≤ B.card := by
  have hA_enc : (A : Set (Fin n → ℝ)).encard ≤ ↑(n - t) := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr hA
  have hB_enc : ↑(n + (t + 1).choose 2) ≤ (B : Set (Fin n → ℝ)).encard :=
    Module.Basis.encard_ge_of_range_add_subset b hsub ht hA_enc
  rw [Set.encard_coe_eq_coe_finsetCard] at hB_enc
  exact Nat.cast_le.mp hB_enc

/-- For any basis `S` of `Fin n → ℝ` (a linearly independent spanning subset) and subsets
`A, B ⊆ Fin n → ℝ` satisfying `S + S ⊆ A + B`, if `t < n` and `A.encard ≤ n - t`, then
`n + (t + 1).choose 2 ≤ B.encard`. -/
theorem Set.encard_ge_of_basis_add_subset {n t : ℕ}
    {S A B : Set (Fin n → ℝ)}
    (hS_indep : LinearIndependent ℝ ((↑) : S → Fin n → ℝ))
    (hS_span : Submodule.span ℝ S = ⊤)
    (hsub : S + S ⊆ A + B) (ht : t < n)
    (hA : A.encard ≤ ↑(n - t)) :
    ↑(n + (t + 1).choose 2) ≤ B.encard := by
  obtain ⟨b, rfl⟩ := exists_fin_basis_range_eq hS_indep hS_span
  exact Module.Basis.encard_ge_of_range_add_subset b hsub ht hA

/-- Finite-set specialization of `Set.encard_ge_of_basis_add_subset`: for any basis `S` of
`Fin n → ℝ` and finite subsets `A, B` of `Fin n → ℝ` with
`S + S ⊆ (A : Set (Fin n → ℝ)) + (B : Set (Fin n → ℝ))`, if `t < n` and `A.card ≤ n - t`, then
`n + (t + 1).choose 2 ≤ B.card`. -/
theorem Finset.card_ge_of_basis_add_subset {n t : ℕ}
    {S : Set (Fin n → ℝ)} {A B : Finset (Fin n → ℝ)}
    (hS_indep : LinearIndependent ℝ ((↑) : S → Fin n → ℝ))
    (hS_span : Submodule.span ℝ S = ⊤)
    (hsub : S + S ⊆ (A : Set (Fin n → ℝ)) + (B : Set (Fin n → ℝ)))
    (ht : t < n) (hA : A.card ≤ n - t) :
    n + (t + 1).choose 2 ≤ B.card := by
  obtain ⟨b, rfl⟩ := exists_fin_basis_range_eq hS_indep hS_span
  exact Module.Basis.card_ge_of_range_add_subset b hsub ht hA

/-- For any basis `S` of `Fin n → ℝ` and any subsets `A, B ⊆ Fin n → ℝ` satisfying
`S + S ⊆ A + B`, one has `2 * n ≤ A.encard + B.encard`. -/
theorem Set.two_mul_le_encard_add_encard_of_basis_add_subset {n : ℕ}
    {S A B : Set (Fin n → ℝ)}
    (hS_indep : LinearIndependent ℝ ((↑) : S → Fin n → ℝ))
    (hS_span : Submodule.span ℝ S = ⊤)
    (hsub : S + S ⊆ A + B) :
    ↑(2 * n) ≤ A.encard + B.encard := by
  refine two_mul_le_encard_add_of_refined
    (fun hn ↦ ?_)
    (fun t ht hA ↦ Set.encard_ge_of_basis_add_subset hS_indep hS_span hsub ht hA)
    (fun t ht hB ↦
      Set.encard_ge_of_basis_add_subset hS_indep hS_span (add_comm A B ▸ hsub) ht hB)
  obtain ⟨b, hrange⟩ := exists_fin_basis_range_eq hS_indep hS_span
  have hmemS : b ⟨0, hn⟩ ∈ S := hrange ▸ ⟨⟨0, hn⟩, rfl⟩
  exact ⟨b ⟨0, hn⟩ + b ⟨0, hn⟩, hsub (Set.add_mem_add hmemS hmemS)⟩

/-- Finite-set specialization of `Set.two_mul_le_encard_add_encard_of_basis_add_subset`: for any
basis `S` of `Fin n → ℝ` and finite subsets `A, B` of `Fin n → ℝ` satisfying
`S + S ⊆ (A : Set (Fin n → ℝ)) + (B : Set (Fin n → ℝ))`, one has `2 * n ≤ A.card + B.card`. -/
theorem Finset.two_mul_le_card_add_card_of_basis_add_subset {n : ℕ}
    {S : Set (Fin n → ℝ)} {A B : Finset (Fin n → ℝ)}
    (hS_indep : LinearIndependent ℝ ((↑) : S → Fin n → ℝ))
    (hS_span : Submodule.span ℝ S = ⊤)
    (hsub : S + S ⊆ (A : Set (Fin n → ℝ)) + (B : Set (Fin n → ℝ))) :
    2 * n ≤ A.card + B.card := by
  have henc : ↑(2 * n) ≤ (A : Set (Fin n → ℝ)).encard + (B : Set (Fin n → ℝ)).encard :=
    Set.two_mul_le_encard_add_encard_of_basis_add_subset hS_indep hS_span hsub
  rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, ← Nat.cast_add] at henc
  exact Nat.cast_le.mp henc

/-- Rational vector-model bound over `Fin n → ℚ`: if `A, B ⊆ Fin n → ℚ` satisfy
`{e_i + e_j : i ≤ j} ⊆ A + B`, `t < n`, and `A.encard ≤ n - t`, then
`n + (t + 1).choose 2 ≤ B.encard`. -/
theorem Set.encard_ge_of_rat_stdBasis_add_subset {n t : ℕ}
    {A B : Set (Fin n → ℚ)}
    (hsub : {v : Fin n → ℚ | ∃ i j : Fin n, i ≤ j ∧ v = Pi.single i 1 + Pi.single j 1} ⊆
      A + B)
    (ht : t < n) (hA : A.encard ≤ ↑(n - t)) :
    ↑(n + (t + 1).choose 2) ≤ B.encard := by
  let castVec : (Fin n → ℚ) → (Fin n → ℝ) := fun v i ↦ (v i : ℝ)
  have hcast_inj : Function.Injective castVec := by
    intro u v huv
    ext i
    exact Rat.cast_injective (congr_fun huv i)
  have hcast_add : ∀ u v : Fin n → ℚ, castVec (u + v) = castVec u + castVec v := by
    intro u v
    ext i
    simp [castVec]
  have hcast_single : ∀ i : Fin n, castVec (Pi.single i 1) = Pi.single i 1 := by
    intro i
    ext k
    by_cases hki : k = i <;> simp [castVec, hki]
  let A' : Set (Fin n → ℝ) := castVec '' A
  let B' : Set (Fin n → ℝ) := castVec '' B
  have hA' : A'.encard ≤ ↑(n - t) := by
    rwa [hcast_inj.encard_image]
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := Pi.basisFun ℝ (Fin n)
  have hsub' : Set.range b + Set.range b ⊆ A' + B' := by
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    have hmemQ : Pi.single i (1 : ℚ) + Pi.single j 1 ∈ A + B := by
      rcases le_total i j with hij | hji
      · exact hsub ⟨i, j, hij, rfl⟩
      · exact hsub ⟨j, i, hji, add_comm _ _⟩
    rcases Set.mem_add.mp hmemQ with ⟨a, ha, c, hc, hac⟩
    rw [Set.mem_add]
    refine ⟨castVec a, ⟨a, ha, rfl⟩, castVec c, ⟨c, hc, rfl⟩, ?_⟩
    dsimp only
    rw [← hcast_add, hac, hcast_add, hcast_single, hcast_single]
    simp [b, Pi.basisFun_apply]
  calc
    ↑(n + (t + 1).choose 2) ≤ B'.encard :=
      Module.Basis.encard_ge_of_range_add_subset b hsub' ht hA'
    _ = B.encard := hcast_inj.encard_image B

/-- Finite-set specialization of `Set.encard_ge_of_rat_stdBasis_add_subset`: for finite subsets
`A, B` of `Fin n → ℚ` covering `{e_i + e_j : i ≤ j}` in
`(A : Set (Fin n → ℚ)) + (B : Set (Fin n → ℚ))`, if `t < n` and `A.card ≤ n - t`, then
`n + (t + 1).choose 2 ≤ B.card`. -/
theorem Finset.card_ge_of_rat_stdBasis_add_subset {n t : ℕ}
    {A B : Finset (Fin n → ℚ)}
    (hsub : {v : Fin n → ℚ | ∃ i j : Fin n, i ≤ j ∧ v = Pi.single i 1 + Pi.single j 1} ⊆
      (A : Set (Fin n → ℚ)) + (B : Set (Fin n → ℚ)))
    (ht : t < n) (hA : A.card ≤ n - t) :
    n + (t + 1).choose 2 ≤ B.card := by
  have hA_enc : (A : Set (Fin n → ℚ)).encard ≤ ↑(n - t) := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr hA
  have hB_enc : ↑(n + (t + 1).choose 2) ≤ (B : Set (Fin n → ℚ)).encard :=
    Set.encard_ge_of_rat_stdBasis_add_subset hsub ht hA_enc
  rw [Set.encard_coe_eq_coe_finsetCard] at hB_enc
  exact Nat.cast_le.mp hB_enc

/-- Symmetric sum bound for the rational vector model over `Fin n → ℚ`: if `A, B ⊆ Fin n → ℚ`
satisfy `{e_i + e_j : i ≤ j} ⊆ A + B`, then `2 * n ≤ A.encard + B.encard`. -/
theorem Set.two_mul_le_encard_add_encard_of_rat_stdBasis_add_subset {n : ℕ}
    {A B : Set (Fin n → ℚ)}
    (hsub : {v : Fin n → ℚ | ∃ i j : Fin n, i ≤ j ∧ v = Pi.single i 1 + Pi.single j 1} ⊆
      A + B) :
    ↑(2 * n) ≤ A.encard + B.encard := by
  refine two_mul_le_encard_add_of_refined
    (fun hn ↦ ?_)
    (fun t ht hA ↦ Set.encard_ge_of_rat_stdBasis_add_subset hsub ht hA)
    (fun t ht hB ↦ Set.encard_ge_of_rat_stdBasis_add_subset (add_comm A B ▸ hsub) ht hB)
  let i₀ : Fin n := ⟨0, hn⟩
  exact ⟨Pi.single i₀ 1 + Pi.single i₀ 1, hsub ⟨i₀, i₀, le_rfl, rfl⟩⟩

/-- Finite-set specialization of `Set.two_mul_le_encard_add_encard_of_rat_stdBasis_add_subset`:
for finite subsets `A, B` of `Fin n → ℚ` covering `{e_i + e_j : i ≤ j}` in
`(A : Set (Fin n → ℚ)) + (B : Set (Fin n → ℚ))`, one has `2 * n ≤ A.card + B.card`. -/
theorem Finset.two_mul_le_card_add_card_of_rat_stdBasis_add_subset {n : ℕ}
    {A B : Finset (Fin n → ℚ)}
    (hsub : {v : Fin n → ℚ | ∃ i j : Fin n, i ≤ j ∧ v = Pi.single i 1 + Pi.single j 1} ⊆
      (A : Set (Fin n → ℚ)) + (B : Set (Fin n → ℚ))) :
    2 * n ≤ A.card + B.card := by
  have henc : ↑(2 * n) ≤ (A : Set (Fin n → ℚ)).encard + (B : Set (Fin n → ℚ)).encard :=
    Set.two_mul_le_encard_add_encard_of_rat_stdBasis_add_subset hsub
  rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, ← Nat.cast_add] at henc
  exact Nat.cast_le.mp henc

end Papers.arxiv_2605_10771
