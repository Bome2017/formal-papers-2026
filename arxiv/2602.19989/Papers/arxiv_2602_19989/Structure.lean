module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "New
   bounds for (weak) sequenceability in $\mathbb{Z}_k$", arXiv:2602.19989,
   https://arxiv.org/abs/2602.19989v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SubsetSequencing.Basic
public import PaperLib.Combinatorics.SubsetSequencing.Rectification

/-!
# Modular Rectification and Structural Decomposition in Cyclic Groups

This module formalizes the modular rectification lemmas and the structural decomposition theorem
for nonempty subsets `A ⊆ ZMod k \ {0}` in both the `(log p)^{1/2}` and
`max ((log p)^{1/2}) ((log p) / log |A|)` block-size regimes, where `p = k.minFac` is the least
prime divisor of `k`.

## Main declarations

- `rectification_sqrt_log`, `rectification_max`: specializations of the modular rectification
  lemmas to the `1 / (100 * #B)` window bound.
- `rectification_sqrt_log_eight`, `rectification_max_eight`: specializations of the modular
  rectification lemmas to the `1 / (8 * #B)` window bound used in the structural decomposition.
- `StructureDecomposition`, `structureDecomposition_def`, `structureDecomposition_iff`:
  predicate capturing a rectified partition `P ∪ N ∪ ⋃ j, D j` of a unit dilate `u • A` with
  dissociated blocks `D j` of size in `[R / 2, R]` divisible by `4`, `|δ.valMinAbs| < k / 4`,
  subset-sum avoidance for `δ = ∑ j, ∑ d ∈ D j, d`, and dissociation of `D 0 ∪ D (s - 1) ∪ {δ}`.
- `exists_structureDecomposition_sqrt_log`, `exists_structureDecomposition_max`: existence of a
  structural decomposition in both block-size regimes for `p₀ ≤ k.minFac` sufficiently large.
- `structureDecomposition_nonempty_witnesses`: concrete non-vacuity witnesses in
  `(ZMod p).erase 0` demonstrating both the `s = 0` regime (`p = 29`) and the `0 < s` regime
  (`p = 131071`, with both `P` and `N` nonempty).

## Source correspondence

From `new.tex`:

- Section 2.1 (Rectification Lemma): `rectification_sqrt_log`, `rectification_max`.
- Section 2.1 (Structure Theorem) and Section 3 (classical `max` scale `R(A, k)`):
  `StructureDecomposition`, `exists_structureDecomposition_sqrt_log`,
  `exists_structureDecomposition_max`.

## Formalization Notes

Includes the threshold `p₀ ≤ k.minFac` in `exists_structureDecomposition_sqrt_log` and
`exists_structureDecomposition_max` (for `k = 3` and `A = {1}`, `(0, 3 / 4)` and `(-3 / 4, 0)`
contain no nonzero integers; see `Papers.arxiv_2602_19989.Errata`).
-/

public section

namespace Papers.arxiv_2602_19989
open scoped Finset

/-! ### 1. Rectification Lemmas -/

/-- **Modular rectification in the `(log p)^{1/2}` regime**: there exists `c₁ > 0` such that for
every `k ≥ 2` and every nonempty `B : Finset (ZMod k)` with
`(B.addDim : ℝ) < c₁ * (Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ)`, there exists `u : (ZMod k)ˣ`
satisfying `(|((u : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / (100 * (#B : ℝ))` for all `b ∈ B`.
-/
theorem rectification_sqrt_log :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ {k : ℕ}, 2 ≤ k → ∀ B : Finset (ZMod k), B.Nonempty →
        (B.addDim : ℝ) < c₁ * (Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ) →
        ∃ u : (ZMod k)ˣ, ∀ b ∈ B,
          (|((u : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / (100 * (#B : ℝ)) :=
  ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_lt_sqrt_log (by norm_num)

/-- **Modular rectification in the `max ((log p)^{1/2}) ((log p) / log M)` regime**: there exists
`c₁ > 0` such that for every `k ≥ 2`, `M ≥ 2`, and nonempty `B : Finset (ZMod k)` with `#B ≤ M`
and `(B.addDim : ℝ) < c₁ * max ((Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ))
(Real.log (k.minFac : ℝ) / Real.log (M : ℝ))`, there exists `u : (ZMod k)ˣ` satisfying
`(|((u : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / (100 * (#B : ℝ))` for all `b ∈ B`. -/
theorem rectification_max :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ {k M : ℕ}, 2 ≤ k → 2 ≤ M → ∀ B : Finset (ZMod k), B.Nonempty → #B ≤ M →
        (B.addDim : ℝ) <
          c₁ * max ((Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ))
            (Real.log (k.minFac : ℝ) / Real.log (M : ℝ)) →
        ∃ u : (ZMod k)ˣ, ∀ b ∈ B,
          (|((u : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / (100 * (#B : ℝ)) :=
  ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_lt_max (by norm_num)

/-- **Eighth-interval rectification in the `(log p)^{1/2}` regime**: specialization of
`ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_lt_sqrt_log` to `C = 8`. -/
theorem rectification_sqrt_log_eight :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ {k : ℕ}, 2 ≤ k → ∀ B : Finset (ZMod k), B.Nonempty →
        (B.addDim : ℝ) < c₁ * (Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ) →
        ∃ u : (ZMod k)ˣ, ∀ b ∈ B,
          (|((u : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / (8 * (#B : ℝ)) :=
  ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_lt_sqrt_log (by norm_num)

/-- **Eighth-interval rectification in the `max` regime**: specialization of
`ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_lt_max` to `C = 8`. -/
theorem rectification_max_eight :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ {k M : ℕ}, 2 ≤ k → 2 ≤ M → ∀ B : Finset (ZMod k), B.Nonempty → #B ≤ M →
        (B.addDim : ℝ) <
          c₁ * max ((Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ))
            (Real.log (k.minFac : ℝ) / Real.log (M : ℝ)) →
        ∃ u : (ZMod k)ˣ, ∀ b ∈ B,
          (|((u : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / (8 * (#B : ℝ)) :=
  ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_lt_max (by norm_num)

/-! ### 2. Structural Decomposition Predicate and Combinatorial Helpers -/

/-- Structural decomposition predicate for a subset `A : Finset (ZMod k)` at block-size scale
`R : ℝ`, capturing a unit dilate `u • A` partitioned into small positive elements `P`, small
negative elements `N`, and `s` dissociated blocks `D j` of size in `[R / 2, R]` divisible by `4`
whose total sum `δ` satisfies `|δ.valMinAbs| < k / 4`, avoids `0`, `-P`, `-N`, `-∑ P`, and `-∑ N`,
and forms a dissociated set together with `D 0 ∪ D (s - 1)`. -/
def StructureDecomposition (k : ℕ) (A : Finset (ZMod k)) (R : ℝ)
    (u : (ZMod k)ˣ) (P N : Finset (ZMod k)) (s : ℕ) (D : Fin s → Finset (ZMod k)) : Prop :=
  Disjoint P N ∧ (∀ j : Fin s, Disjoint P (D j) ∧ Disjoint N (D j)) ∧
    Pairwise (fun i j : Fin s ↦ Disjoint (D i) (D j)) ∧
    P ∪ N ∪ Finset.univ.biUnion D = A.image (fun x ↦ (u : ZMod k) * x) ∧
    (∀ x ∈ P, 0 < x.valMinAbs ∧ (x.valMinAbs : ℝ) < (k : ℝ) / (4 * (#(P ∪ N) : ℝ))) ∧
    (∀ x ∈ N, -((k : ℝ) / (4 * (#(P ∪ N) : ℝ))) < (x.valMinAbs : ℝ) ∧ x.valMinAbs < 0) ∧
    |(∑ j : Fin s, ∑ d ∈ D j, d).valMinAbs| * 4 < (k : ℤ) ∧
    (0 < s → (P ∪ N).Nonempty ∧ (∀ j : Fin s, AddDissociated (D j : Set (ZMod k)) ∧
        4 ∣ #(D j) ∧ R / 2 ≤ (#(D j) : ℝ) ∧ (#(D j) : ℝ) ≤ R) ∧
      (∀ i j : Fin s, #(D i) = #(D j)) ∧
      (∑ j : Fin s, ∑ d ∈ D j, d) ≠ 0 ∧ -(∑ j : Fin s, ∑ d ∈ D j, d) ∉ P ∧
      -(∑ j : Fin s, ∑ d ∈ D j, d) ∉ N ∧
      (N.Nonempty → (∑ j : Fin s, ∑ d ∈ D j, d) ≠ -∑ x ∈ P, x) ∧
      (P.Nonempty → (∑ j : Fin s, ∑ d ∈ D j, d) ≠ -∑ x ∈ N, x) ∧
      (∀ h0 : 0 < s, AddDissociated ((D ⟨0, h0⟩ ∪ D ⟨s - 1, Nat.sub_lt h0 Nat.one_pos⟩ ∪
        {∑ j : Fin s, ∑ d ∈ D j, d} : Finset (ZMod k)) : Set (ZMod k))))

/-- Definitional unfolding of `StructureDecomposition`. -/
theorem structureDecomposition_def (k : ℕ) (A : Finset (ZMod k)) (R : ℝ)
    (u : (ZMod k)ˣ) (P N : Finset (ZMod k)) (s : ℕ) (D : Fin s → Finset (ZMod k)) :
    StructureDecomposition k A R u P N s D ↔
      Disjoint P N ∧ (∀ j : Fin s, Disjoint P (D j) ∧ Disjoint N (D j)) ∧
      Pairwise (fun i j : Fin s ↦ Disjoint (D i) (D j)) ∧
      P ∪ N ∪ Finset.univ.biUnion D = A.image (fun x ↦ (u : ZMod k) * x) ∧
      (∀ x ∈ P, 0 < x.valMinAbs ∧ (x.valMinAbs : ℝ) < (k : ℝ) / (4 * (#(P ∪ N) : ℝ))) ∧
      (∀ x ∈ N, -((k : ℝ) / (4 * (#(P ∪ N) : ℝ))) < (x.valMinAbs : ℝ) ∧ x.valMinAbs < 0) ∧
      |(∑ j : Fin s, ∑ d ∈ D j, d).valMinAbs| * 4 < (k : ℤ) ∧
      (0 < s → (P ∪ N).Nonempty ∧ (∀ j : Fin s, AddDissociated (D j : Set (ZMod k)) ∧
          4 ∣ #(D j) ∧ R / 2 ≤ (#(D j) : ℝ) ∧ (#(D j) : ℝ) ≤ R) ∧
        (∀ i j : Fin s, #(D i) = #(D j)) ∧
        (∑ j : Fin s, ∑ d ∈ D j, d) ≠ 0 ∧ -(∑ j : Fin s, ∑ d ∈ D j, d) ∉ P ∧
        -(∑ j : Fin s, ∑ d ∈ D j, d) ∉ N ∧
        (N.Nonempty → (∑ j : Fin s, ∑ d ∈ D j, d) ≠ -∑ x ∈ P, x) ∧
        (P.Nonempty → (∑ j : Fin s, ∑ d ∈ D j, d) ≠ -∑ x ∈ N, x) ∧
        (∀ h0 : 0 < s, AddDissociated ((D ⟨0, h0⟩ ∪ D ⟨s - 1, Nat.sub_lt h0 Nat.one_pos⟩ ∪
          {∑ j : Fin s, ∑ d ∈ D j, d} : Finset (ZMod k)) : Set (ZMod k)))) := Iff.rfl

@[simp, grind =]
theorem structureDecomposition_iff (k : ℕ) (A : Finset (ZMod k)) (R : ℝ)
    (u : (ZMod k)ˣ) (P N : Finset (ZMod k)) (s : ℕ) (D : Fin s → Finset (ZMod k)) :
    StructureDecomposition k A R u P N s D ↔
      Disjoint P N ∧ (∀ j : Fin s, Disjoint P (D j) ∧ Disjoint N (D j)) ∧
      Pairwise (fun i j : Fin s ↦ Disjoint (D i) (D j)) ∧
      P ∪ N ∪ Finset.univ.biUnion D = A.image (fun x ↦ (u : ZMod k) * x) ∧
      (∀ x ∈ P, 0 < x.valMinAbs ∧ (x.valMinAbs : ℝ) < (k : ℝ) / (4 * (#(P ∪ N) : ℝ))) ∧
      (∀ x ∈ N, -((k : ℝ) / (4 * (#(P ∪ N) : ℝ))) < (x.valMinAbs : ℝ) ∧ x.valMinAbs < 0) ∧
      |(∑ j : Fin s, ∑ d ∈ D j, d).valMinAbs| * 4 < (k : ℤ) ∧
      (0 < s → (P ∪ N).Nonempty ∧ (∀ j : Fin s, AddDissociated (D j : Set (ZMod k)) ∧
          4 ∣ #(D j) ∧ R / 2 ≤ (#(D j) : ℝ) ∧ (#(D j) : ℝ) ≤ R) ∧
        (∀ i j : Fin s, #(D i) = #(D j)) ∧
        (∑ j : Fin s, ∑ d ∈ D j, d) ≠ 0 ∧ -(∑ j : Fin s, ∑ d ∈ D j, d) ∉ P ∧
        -(∑ j : Fin s, ∑ d ∈ D j, d) ∉ N ∧
        (N.Nonempty → (∑ j : Fin s, ∑ d ∈ D j, d) ≠ -∑ x ∈ P, x) ∧
        (P.Nonempty → (∑ j : Fin s, ∑ d ∈ D j, d) ≠ -∑ x ∈ N, x) ∧
        (∀ h0 : 0 < s, AddDissociated ((D ⟨0, h0⟩ ∪ D ⟨s - 1, Nat.sub_lt h0 Nat.one_pos⟩ ∪
          {∑ j : Fin s, ∑ d ∈ D j, d} : Finset (ZMod k)) : Set (ZMod k)))) := Iff.rfl

private lemma addDim_union_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) : (S ∪ T).addDim ≤ S.addDim + #T := by
  obtain ⟨D, hDST, hD, hcard⟩ := Finset.exists_addDissociated_card_eq_addDim (S ∪ T)
  have h1 : #(D ∩ S) ≤ S.addDim := Finset.card_le_addDim_of_addDissociated
    Finset.inter_subset_right (hD.subset (Finset.coe_subset.mpr Finset.inter_subset_left))
  have h2 : #(D \ S) ≤ #T := Finset.card_le_card fun x hx ↦
    (Finset.mem_union.mp (hDST (Finset.mem_sdiff.mp hx).1)).resolve_left
      (Finset.mem_sdiff.mp hx).2
  have hsub : D ⊆ (D ∩ S) ∪ (D \ S) := fun x hx ↦
    if hxS : x ∈ S then Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxS⟩)
    else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
  have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega

private lemma addDim_insert_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (x : G) (S : Finset G) : (insert x S).addDim ≤ S.addDim + 1 := by
  rw [← Finset.singleton_union, Finset.union_comm]
  have h := addDim_union_le S {x}; have hsing : (#({x} : Finset G)) = 1 := Finset.card_singleton x
  omega

private lemma addEquiv_addDissociated_image {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq H] (e : G ≃+ H) {S : Finset G} (hS : AddDissociated (S : Set G)) :
    AddDissociated ((S.image e : Finset H) : Set H) := by
  rw [addDissociated_iff_forall_coeff]; intro μ hμ hsum y hy
  rw [Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)] at hsum
  have hsumG : ∑ x ∈ S, μ (e x) • x = 0 := e.injective
    ((show e (∑ x ∈ S, μ (e x) • x) = 0 by simpa [map_sum, map_zsmul] using hsum).trans
      (map_zero e).symm)
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  exact (addDissociated_iff_forall_coeff.mp hS) (fun x ↦ μ (e x))
    (fun x hx ↦ hμ (e x) (Finset.mem_image_of_mem e hx)) hsumG x hx

private lemma addDissociated_insert_of_notMem_addSpan {G : Type*} [AddCommGroup G]
    [DecidableEq G] [Fintype G] {S : Finset G} (hS : AddDissociated (S : Set G))
    {δ : G} (hδ : δ ∉ S.addSpan) :
    AddDissociated ((S ∪ {δ} : Finset G) : Set G) := by
  rw [Finset.union_singleton]; by_contra hnot
  obtain ⟨t, v, ht, hv, hdisj, hne, hsum⟩ := not_addDissociated_iff_exists_disjoint.mp hnot
  have hmem_span : ∀ {a b : Finset G}, δ ∈ a → Disjoint a b →
      (a : Set G) ⊆ (insert δ S : Finset G) → (b : Set G) ⊆ (insert δ S : Finset G) →
      ∑ x ∈ a, x = ∑ x ∈ b, x → δ ∈ S.addSpan := by
    intro a b hδa hab ha hb habsum
    have hbS : b ⊆ S := fun x hxb ↦ (Finset.mem_insert.mp
      (Finset.coe_subset.mp hb hxb)).resolve_left (fun h ↦ Finset.disjoint_left.mp hab hδa
        (h ▸ hxb))
    have haS : a.erase δ ⊆ S := fun x hxa ↦ (Finset.mem_insert.mp
      (Finset.coe_subset.mp ha (Finset.mem_erase.mp hxa).2)).resolve_left
        (Finset.mem_erase.mp hxa).1
    exact (eq_sub_of_add_eq ((Finset.add_sum_erase a (fun x ↦ x) hδa).trans habsum)) ▸
      Finset.sum_sub_sum_mem_addSpan hbS haS
  by_cases hδt : δ ∈ t
  · exact hδ (hmem_span hδt hdisj ht hv hsum)
  · by_cases hδv : δ ∈ v
    · exact hδ (hmem_span hδv hdisj.symm hv ht hsum.symm)
    · have hsubS : ∀ {a : Finset G}, δ ∉ a →
          (a : Set G) ⊆ (insert δ S : Finset G) → a ⊆ S := fun hδa ha x hxa ↦
        (Finset.mem_insert.mp (Finset.coe_subset.mp ha hxa)).resolve_left (fun h ↦ hδa (h ▸ hxa))
      exact absurd hS (not_addDissociated_iff_exists_disjoint.mpr ⟨t, v,
        Finset.coe_subset.mpr (hsubS hδt ht), Finset.coe_subset.mpr (hsubS hδv hv),
        hdisj, hne, hsum⟩)

private lemma rep_pair_eq_of_disjoint {G : Type*} [AddCommGroup G]
    {U A₁ B₁ A₂ B₂ : Finset G} (hU : AddDissociated (U : Set G))
    (hA₁ : A₁ ⊆ U) (hB₁ : B₁ ⊆ U) (hA₂ : A₂ ⊆ U) (hB₂ : B₂ ⊆ U)
    (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)
    {y : G} (hy₁ : ∑ x ∈ A₁, x - ∑ x ∈ B₁, x = y) (hy₂ : ∑ x ∈ A₂, x - ∑ x ∈ B₂, x = y)
    (hAB₁ : Disjoint A₁ B₂) (hAB₂ : Disjoint B₁ A₂) : A₁ = A₂ ∧ B₁ = B₂ := by
  classical
  have hsum_eq : ∑ x ∈ A₁, x + ∑ x ∈ B₂, x = ∑ x ∈ A₂, x + ∑ x ∈ B₁, x := by
    calc ∑ x ∈ A₁, x + ∑ x ∈ B₂, x
        = (∑ x ∈ A₂, x - ∑ x ∈ B₂, x + ∑ x ∈ B₁, x) + ∑ x ∈ B₂, x := by
          rw [eq_add_of_sub_eq (hy₁.trans hy₂.symm)]
      _ = ∑ x ∈ A₂, x + ∑ x ∈ B₁, x := by abel
  have hunion_eq : A₁ ∪ B₂ = A₂ ∪ B₁ := by
    refine hU (Finset.coe_subset.mpr (Finset.union_subset hA₁ hB₂))
      (Finset.coe_subset.mpr (Finset.union_subset hA₂ hB₁)) ?_
    dsimp only; rw [Finset.sum_union hAB₁, Finset.sum_union hAB₂.symm, hsum_eq]
  refine ⟨Finset.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩,
      Finset.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · exact (Finset.mem_union.mp (hunion_eq ▸ Finset.mem_union_left B₂ hx)).resolve_right
      (Finset.disjoint_left.mp hdisj₁ hx)
  · exact (Finset.mem_union.mp (hunion_eq.symm ▸ Finset.mem_union_left B₁ hx)).resolve_right
      (Finset.disjoint_left.mp hdisj₂ hx)
  · exact (Finset.mem_union.mp (hunion_eq ▸ Finset.mem_union_right A₂ hx)).resolve_left
      (Finset.disjoint_right.mp hdisj₁ hx)
  · exact (Finset.mem_union.mp (hunion_eq.symm ▸ Finset.mem_union_right A₁ hx)).resolve_left
      (Finset.disjoint_right.mp hdisj₂ hx)

private lemma exists_addDissociated_insert_sdiff_card_le {G : Type*} [AddCommGroup G]
    [DecidableEq G] {U : Finset G} (hU : AddDissociated (U : Set G))
    {y : G} (_hyU : y ∉ U) (hy0 : y ≠ 0) :
    ∃ H ⊆ U, AddDissociated ((insert y (U \ H) : Finset G) : Set G) ∧ 2 * #H ≤ #U + 1 := by
  let validPairs : Finset (Finset G × Finset G) := (U.powerset ×ˢ U.powerset).filter
    (fun p ↦ Disjoint p.1 p.2 ∧ ∑ x ∈ p.1, x - ∑ x ∈ p.2, x = y)
  let reps : Finset (Finset G) := validPairs.image (fun p ↦ p.1 ∪ p.2)
  have hreps_sub : ∀ S ∈ reps, S ⊆ U := fun S hS ↦ by
    rcases Finset.mem_image.mp hS with ⟨⟨A, B⟩, hp, rfl⟩
    have hpU := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact Finset.union_subset (Finset.mem_powerset.mp hpU.1) (Finset.mem_powerset.mp hpU.2)
  have hreps_ne : ∀ S ∈ reps, S.Nonempty := fun S hS ↦ by
    rcases Finset.mem_image.mp hS with ⟨⟨A, B⟩, hp, rfl⟩
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hemp
    have hsum := (Finset.mem_filter.mp hp).2.2
    rw [hemp.1, hemp.2] at hsum; simp at hsum; exact hy0 hsum.symm
  let hitSets : Finset (Finset G) :=
    U.powerset.filter (fun H ↦ H ⊆ U ∧ ∀ S ∈ reps, (S ∩ H).Nonempty)
  have hU_hit : U ∈ hitSets := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl U), Finset.Subset.refl U,
      fun S hS ↦ (Finset.inter_eq_left.mpr (hreps_sub S hS)).symm ▸ hreps_ne S hS⟩
  obtain ⟨H, hHmem, hHmin⟩ := Finset.exists_min_image hitSets Finset.card ⟨U, hU_hit⟩
  rcases Finset.mem_filter.mp hHmem with ⟨_, hHU, hHhit⟩
  refine ⟨H, hHU, ?_, ?_⟩
  · by_contra hnot
    obtain ⟨t, u, ht, hu, hdisj, hne, hsum⟩ := not_addDissociated_iff_exists_disjoint.mp hnot
    have hmem_reps : ∀ {a b : Finset G}, y ∈ a → Disjoint a b →
        (a : Set G) ⊆ (insert y (U \ H) : Finset G) →
        (b : Set G) ⊆ (insert y (U \ H) : Finset G) →
        ∑ x ∈ a, x = ∑ x ∈ b, x → b ∪ a.erase y ∈ reps ∧ b ∪ a.erase y ⊆ U \ H := by
      intro a b hya hab ha hb habsum
      have hbUH : b ⊆ U \ H := fun x hxb ↦ (Finset.mem_insert.mp
        (Finset.coe_subset.mp hb hxb)).resolve_left (fun h ↦ Finset.disjoint_left.mp hab hya
          (h ▸ hxb))
      have haUH : a.erase y ⊆ U \ H := fun x hxa ↦ (Finset.mem_insert.mp
        (Finset.coe_subset.mp ha (Finset.mem_erase.mp hxa).2)).resolve_left
          (Finset.mem_erase.mp hxa).1
      refine ⟨Finset.mem_image.mpr ⟨(b, a.erase y), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (hbUH.trans Finset.sdiff_subset),
          Finset.mem_powerset.mpr (haUH.trans Finset.sdiff_subset)⟩,
          Finset.disjoint_of_subset_right (Finset.erase_subset y a) hab.symm,
          (eq_sub_of_add_eq ((Finset.add_sum_erase a (fun x ↦ x) hya).trans habsum)).symm⟩,
        rfl⟩, Finset.union_subset hbUH haUH⟩
    by_cases hyt : y ∈ t
    · obtain ⟨hSrep, hSUH⟩ := hmem_reps hyt hdisj ht hu hsum; obtain ⟨z, hz⟩ := hHhit _ hSrep
      exact (Finset.mem_sdiff.mp (hSUH (Finset.mem_inter.mp hz).1)).2 (Finset.mem_inter.mp hz).2
    · by_cases hyu : y ∈ u
      · obtain ⟨hSrep, hSUH⟩ := hmem_reps hyu hdisj.symm hu ht hsum.symm
        obtain ⟨z, hz⟩ := hHhit _ hSrep
        exact (Finset.mem_sdiff.mp (hSUH (Finset.mem_inter.mp hz).1)).2
          (Finset.mem_inter.mp hz).2
      · have hsubUH : ∀ {a : Finset G}, y ∉ a →
            (a : Set G) ⊆ (insert y (U \ H) : Finset G) → a ⊆ U \ H := fun hya ha x hxa ↦
          (Finset.mem_insert.mp (Finset.coe_subset.mp ha hxa)).resolve_left (fun h ↦ hya (h ▸ hxa))
        exact absurd (hU.subset (Finset.coe_subset.mpr Finset.sdiff_subset))
          (not_addDissociated_iff_exists_disjoint.mpr ⟨t, u,
            Finset.coe_subset.mpr (hsubUH hyt ht), Finset.coe_subset.mpr (hsubUH hyu hu),
            hdisj, hne, hsum⟩)
  · rcases Nat.eq_zero_or_pos #H with hH0 | hHpos
    · omega
    · obtain ⟨h₀, hh₀H⟩ := Finset.card_pos.mp hHpos
      let H' : Finset G := insert h₀ (U \ H)
      have hH'_hit : H' ∈ hitSets := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset_iff.mpr ⟨hHU hh₀H, Finset.sdiff_subset⟩),
          Finset.insert_subset_iff.mpr ⟨hHU hh₀H, Finset.sdiff_subset⟩, fun S hS ↦ ?_⟩
        by_cases hSUH : (S ∩ (U \ H)).Nonempty
        · obtain ⟨z, hz⟩ := hSUH
          exact ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
            Finset.mem_insert_of_mem (Finset.mem_inter.mp hz).2⟩⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hSUH
          have hSH : S ⊆ H := fun z hzS ↦ by
            by_contra hzH; have hz_inter : z ∈ S ∩ (U \ H) :=
              Finset.mem_inter.mpr ⟨hzS, Finset.mem_sdiff.mpr ⟨hreps_sub S hS hzS, hzH⟩⟩
            rw [hSUH] at hz_inter; exact Finset.notMem_empty z hz_inter
          have hnot_all : ¬ ∀ S₁ ∈ reps, (S₁ ∩ H.erase h₀).Nonempty := fun hall ↦ by
            have hle := hHmin (H.erase h₀) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
              ((Finset.erase_subset h₀ H).trans hHU), (Finset.erase_subset h₀ H).trans hHU, hall⟩)
            rw [Finset.card_erase_of_mem hh₀H] at hle; omega
          push Not at hnot_all; obtain ⟨S₁, hS₁rep, hS₁empty⟩ := hnot_all
          have hS₁_sub_h₀ : S₁ ∩ H ⊆ {h₀} := fun z hz ↦ by
            rcases Finset.mem_inter.mp hz with ⟨hzS₁, hzH⟩
            rw [Finset.mem_singleton]; by_contra hzh₀
            have hz_inter : z ∈ S₁ ∩ H.erase h₀ :=
              Finset.mem_inter.mpr ⟨hzS₁, Finset.mem_erase.mpr ⟨hzh₀, hzH⟩⟩
            rw [hS₁empty] at hz_inter; exact Finset.notMem_empty z hz_inter
          obtain ⟨w₁, hw₁⟩ := hHhit S₁ hS₁rep
          have hh₀S₁ : h₀ ∈ S₁ :=
            (Finset.mem_singleton.mp (hS₁_sub_h₀ hw₁)) ▸ (Finset.mem_inter.mp hw₁).1
          rcases Finset.mem_image.mp hS with ⟨⟨A₀, B₀⟩, hp₀, rfl⟩
          have hp₀' := Finset.mem_filter.mp hp₀
          rcases Finset.mem_image.mp hS₁rep with ⟨⟨A₁, B₁⟩, hp₁, hS₁eq⟩
          have hp₁' := Finset.mem_filter.mp hp₁
          have hmem_h₀ : ∀ {X Y : Finset G}, X ⊆ A₀ ∪ B₀ → Y ⊆ A₁ ∪ B₁ →
              ¬ Disjoint X Y → h₀ ∈ A₀ ∪ B₀ := by
            intro X Y hX hY hnd; obtain ⟨w, hwX, hwY⟩ := Finset.not_disjoint_iff.mp hnd
            have hweq : w = h₀ := Finset.mem_singleton.mp
              (hS₁_sub_h₀ (Finset.mem_inter.mpr ⟨hS₁eq ▸ hY hwY, hSH (hX hwX)⟩))
            exact hweq ▸ hX hwX
          have hh₀S : h₀ ∈ A₀ ∪ B₀ := by
            by_cases hAB : Disjoint A₀ B₁ ∧ Disjoint B₀ A₁
            · obtain ⟨rfl, rfl⟩ := rep_pair_eq_of_disjoint hU
                (Finset.mem_powerset.mp (Finset.mem_product.mp hp₀'.1).1)
                (Finset.mem_powerset.mp (Finset.mem_product.mp hp₀'.1).2)
                (Finset.mem_powerset.mp (Finset.mem_product.mp hp₁'.1).1)
                (Finset.mem_powerset.mp (Finset.mem_product.mp hp₁'.1).2)
                hp₀'.2.1 hp₁'.2.1 hp₀'.2.2 hp₁'.2.2 hAB.1 hAB.2
              exact hS₁eq ▸ hh₀S₁
            · rcases not_and_or.mp hAB with hnot1 | hnot2
              · exact hmem_h₀ Finset.subset_union_left Finset.subset_union_right hnot1
              · exact hmem_h₀ Finset.subset_union_right Finset.subset_union_left hnot2
          exact ⟨h₀, Finset.mem_inter.mpr ⟨hh₀S, Finset.mem_insert_self h₀ _⟩⟩
      have hle : #H ≤ #H' := hHmin H' hH'_hit
      have hleU : #H ≤ #U := Finset.card_le_card hHU
      have hsdiff : #(U \ H) = #U - #H := Finset.card_sdiff_of_subset hHU
      have hcardH' : #H' ≤ #(U \ H) + 1 := Finset.card_insert_le h₀ (U \ H)
      omega

private lemma exists_disjoint_addDissociated_blocks {G : Type*} [AddCommGroup G]
    [DecidableEq G] (m : ℕ) (hm : 0 < m) (B : Finset G) :
    ∃ (q : ℕ) (D : Fin q → Finset G) (R : Finset G),
      Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧ (∀ i, Disjoint (D i) R) ∧
      Finset.univ.biUnion D ∪ R = B ∧
      (∀ i, AddDissociated (D i : Set G) ∧ #(D i) = m) ∧ R.addDim < m := by
  induction hcard : #B using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    by_cases hdim : B.addDim < m
    · exact ⟨0, Fin.elim0, B, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp,
        fun i ↦ Fin.elim0 i, hdim⟩
    · obtain ⟨U₀, hU₀B, hU₀diss, hU₀card⟩ := Finset.exists_addDissociated_card_eq_addDim B
      obtain ⟨C, hCU₀, hCcard⟩ := Finset.exists_subset_card_eq (hU₀card ▸ Nat.le_of_not_lt hdim)
      have hCB : C ⊆ B := hCU₀.trans hU₀B
      have hCdiss : AddDissociated (C : Set G) := hU₀diss.subset (Finset.coe_subset.mpr hCU₀)
      have hCB_card : #C ≤ #B := Finset.card_le_card hCB
      have hsdiff : #(B \ C) = #B - #C := Finset.card_sdiff_of_subset hCB
      obtain ⟨q, D, R, hpair, hdisjR, hunion, hblocks, hRdim⟩ :=
        ih #(B \ C) (by omega) (B \ C) rfl
      have hDsub : ∀ i : Fin q, D i ⊆ B \ C := fun i x hx ↦
        hunion ▸ Finset.mem_union_left R (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
      have hRsub : R ⊆ B \ C := fun x hx ↦ hunion ▸ Finset.mem_union_right _ hx
      refine ⟨q + 1, Fin.cons C D, R, ?_, ?_, ?_, ?_, hRdim⟩
      · intro i j hij
        induction i using Fin.cases with
        | zero => induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j' =>
            exact Finset.disjoint_right.mpr fun x hx ↦ (Finset.mem_sdiff.mp (hDsub j' hx)).2
        | succ i' => induction j using Fin.cases with
          | zero =>
            exact Finset.disjoint_left.mpr fun x hx ↦ (Finset.mem_sdiff.mp (hDsub i' hx)).2
          | succ j' => exact hpair (fun h ↦ hij (congrArg Fin.succ h))
      · intro i
        induction i using Fin.cases with
        | zero => exact Finset.disjoint_right.mpr fun x hx ↦ (Finset.mem_sdiff.mp (hRsub hx)).2
        | succ i' => exact hdisjR i'
      · ext x; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
        refine ⟨?_, fun hxB ↦ ?_⟩
        · rintro ((hxC | ⟨i, hxi⟩) | hxR)
          · exact hCB hxC
          · exact Finset.sdiff_subset (hDsub i hxi)
          · exact Finset.sdiff_subset (hRsub hxR)
        · by_cases hxC : x ∈ C
          · exact Or.inl (Or.inl hxC)
          · have hxBC := Finset.mem_sdiff.mpr ⟨hxB, hxC⟩
            rw [← hunion, Finset.mem_union, Finset.mem_biUnion] at hxBC
            rcases hxBC with ⟨i, _, hxi⟩ | hxR
            · exact Or.inl (Or.inr ⟨i, hxi⟩)
            · exact Or.inr hxR
      · intro i; induction i using Fin.cases with
        | zero => exact ⟨hCdiss, hCcard⟩
        | succ i' => exact hblocks i'

private lemma exists_partition_two {α : Type*} [DecidableEq α] (U : Finset α) {a b : ℕ}
    (h : #U = a + b) : ∃ A B : Finset α, Disjoint A B ∧ A ∪ B = U ∧ #A = a ∧ #B = b := by
  obtain ⟨A, hAU, hAcard⟩ := Finset.exists_subset_card_eq (by omega : a ≤ #U)
  refine ⟨A, U \ A, disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hAU, hAcard, ?_⟩
  rw [Finset.card_sdiff_of_subset hAU]; omega

private lemma exists_partition_three {α : Type*} [DecidableEq α] (U : Finset α) {a b c : ℕ}
    (h : #U = a + b + c) : ∃ A B C : Finset α,
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = U ∧ #A = a ∧ #B = b ∧ #C = c := by
  obtain ⟨A, R, hAR, hUeq, hAcard, hRcard⟩ :=
    exists_partition_two U (show #U = a + (b + c) by omega)
  obtain ⟨B, C, hBC, hReq, hBcard, hCcard⟩ := exists_partition_two R hRcard
  refine ⟨A, B, C, Finset.disjoint_of_subset_right (hReq ▸ Finset.subset_union_left) hAR,
    Finset.disjoint_of_subset_right (hReq ▸ Finset.subset_union_right) hAR, hBC,
    by rw [Finset.union_assoc, hReq, hUeq], hAcard, hBcard, hCcard⟩

private lemma pow_le_choose_mul (c m : ℕ) (hc : 1 ≤ c) : c ^ m ≤ Nat.choose (c * m) m := by
  have hprod : c ^ m * Nat.factorial m ≤ Nat.descFactorial (c * m) m := by
    rw [Nat.descFactorial_eq_prod_range (c * m) m, ← Nat.descFactorial_self m,
      Nat.descFactorial_eq_prod_range m m]
    rw [show c ^ m = ∏ _i ∈ Finset.range m, c by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    have hmul : c * (m - i) = c * m - c * i := Nat.mul_sub c m i
    have hci : i ≤ c * i := Nat.le_mul_of_pos_left i hc; omega
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm m.factorial _] at hprod
  exact Nat.le_of_mul_le_mul_right hprod (Nat.factorial_pos m)

private lemma bad_count_lt_pow : ∀ m : ℕ, 4 ≤ m → 9 ^ m + 3 ^ m + 49 * m + 4 < 22 ^ m
  | 0, hm => by omega | 1, hm => by omega | 2, hm => by omega | 3, hm => by omega
  | 4, _ => by norm_num
  | n + 5, _ => by
    have ih := bad_count_lt_pow (n + 4) (by omega)
    rw [pow_succ' 9, pow_succ' 3, pow_succ' 22]; omega

private lemma valMinAbs_neg_of_abs_mul_two_lt {k : ℕ} {x : ZMod k}
    (hx : |x.valMinAbs| * 2 < (k : ℤ)) : (-x).valMinAbs = -x.valMinAbs := by
  refine ZMod.valMinAbs_neg_of_ne_half fun h2 ↦ ?_
  have h1 : x.valMinAbs * 2 = (k : ℤ) := (ZMod.valMinAbs_mul_two_eq_iff x).mpr h2
  have h3 : |x.valMinAbs| * 2 = (k : ℤ) := by
    rw [show |x.valMinAbs| * 2 = |x.valMinAbs * 2| by simp [abs_mul], h1]
    exact abs_of_nonneg (Nat.cast_nonneg k)
  omega

private lemma abs_valMinAbs_sub_sum_lt {k : ℕ} [NeZero k] (σ : ZMod k)
    (PN : Finset (ZMod k)) {M : ℕ} (hM : #PN ≤ M) (hMpos : 0 < M)
    (hσ : (|σ.valMinAbs| : ℝ) < (k : ℝ) / (8 * (M : ℝ)))
    (hPN : ∀ x ∈ PN, (|x.valMinAbs| : ℝ) < (k : ℝ) / (8 * (M : ℝ))) :
    |(σ - ∑ x ∈ PN, x).valMinAbs| * 4 < (k : ℤ) := by
  obtain ⟨z, hz_def⟩ : ∃ z : ℤ, z = σ.valMinAbs - ∑ x ∈ PN, x.valMinAbs := ⟨_, rfl⟩
  have hcoe : σ - ∑ x ∈ PN, x = (z : ZMod k) := by
    rw [hz_def, Int.cast_sub, Int.cast_sum]; simp_rw [ZMod.coe_valMinAbs]
  have to_int_mul : ∀ a : ℤ,
      (|a| : ℝ) < (k : ℝ) / (8 * (M : ℝ)) → |a| * (8 * (M : ℤ)) < (k : ℤ) := fun a ha ↦ by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
    have h1 : (|a| : ℝ) * (8 * (M : ℝ)) < (k : ℝ) :=
      (lt_div_iff₀ (mul_pos (by norm_num) hM_pos)).mp ha
    have h2 : ((|a| * (8 * (M : ℤ)) : ℤ) : ℝ) < ((k : ℤ) : ℝ) := by
      rw [Int.cast_mul, Int.cast_mul, Int.cast_abs, show ((8 : ℤ) : ℝ) = 8 by norm_num,
        Int.cast_natCast, Int.cast_natCast]; exact h1
    exact Int.cast_lt.mp h2
  have hσ_int : |σ.valMinAbs| * (8 * (M : ℤ)) < (k : ℤ) := to_int_mul σ.valMinAbs hσ
  have hPN_int : ∀ x ∈ PN, |x.valMinAbs| * (8 * (M : ℤ)) ≤ (k : ℤ) :=
    fun x hx ↦ (to_int_mul x.valMinAbs (hPN x hx)).le
  have hsum_int : (∑ x ∈ PN, |x.valMinAbs|) * (8 * (M : ℤ)) ≤ (#PN : ℤ) * (k : ℤ) := by
    rw [Finset.sum_mul]; exact (Finset.sum_le_sum hPN_int).trans (by simp)
  have hsum_abs : |∑ x ∈ PN, x.valMinAbs| ≤ ∑ x ∈ PN, |x.valMinAbs| :=
    Finset.abs_sum_le_sum_abs (ZMod.valMinAbs : ZMod k → ℤ) PN
  have hz_abs : |z| ≤ |σ.valMinAbs| + ∑ x ∈ PN, |x.valMinAbs| := by
    rw [hz_def]; exact (abs_sub _ _).trans (add_le_add_right hsum_abs _)
  have hM_int : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hMpos
  have hPN_le : (#PN : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr hM
  have h1 : |z| * (8 * (M : ℤ)) ≤
      |σ.valMinAbs| * (8 * (M : ℤ)) + (∑ x ∈ PN, |x.valMinAbs|) * (8 * (M : ℤ)) := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right hz_abs (by omega)
  have h2 : |σ.valMinAbs| * (8 * (M : ℤ)) + (∑ x ∈ PN, |x.valMinAbs|) * (8 * (M : ℤ)) <
      (k : ℤ) + (#PN : ℤ) * (k : ℤ) := add_lt_add_of_lt_of_le hσ_int hsum_int
  have h3 : (k : ℤ) + (#PN : ℤ) * (k : ℤ) ≤ (k : ℤ) * (2 * (M : ℤ)) := by
    rw [show (k : ℤ) + (#PN : ℤ) * (k : ℤ) = (k : ℤ) * (1 + (#PN : ℤ)) by
      rw [mul_add, mul_one, mul_comm]]
    exact mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg k)
  have hlt8 : |z| * (8 * (M : ℤ)) < (k : ℤ) * (2 * (M : ℤ)) := h1.trans_lt (h2.trans_le h3)
  have hmul : (|z| * 4) * (2 * (M : ℤ)) = |z| * (8 * (M : ℤ)) := by
    rw [mul_assoc, show 4 * (2 * (M : ℤ)) = 8 * (M : ℤ) by omega]
  rw [← hmul] at hlt8
  have hz_mul4 : |z| * 4 < (k : ℤ) := lt_of_mul_lt_mul_right hlt8 (by omega)
  have hz_mul2 : |z * 2| < (k : ℤ) := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]; omega
  rwa [(ZMod.valMinAbs_spec (σ - ∑ x ∈ PN, x) z).mpr
    ⟨hcoe, ⟨(abs_lt.mp hz_mul2).1, (abs_lt.mp hz_mul2).2.le⟩⟩]

private lemma unit_mul_injective {k : ℕ} (u : (ZMod k)ˣ) :
    Function.Injective (fun x : ZMod k ↦ (u : ZMod k) * x) := fun _ _ hxy ↦ by
  simpa [← mul_assoc] using congrArg (fun z : ZMod k ↦ ((u⁻¹ : (ZMod k)ˣ) : ZMod k) * z) hxy

private lemma valMinAbs_neg_unit_lt {k : ℕ} [NeZero k] (u₀ : (ZMod k)ˣ) {M : ℕ} (hM : 1 ≤ M)
    {b : ZMod k} (hb : (|((u₀ : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / (8 * (M : ℝ))) :
    (((-u₀ : (ZMod k)ˣ) : ZMod k) * b).valMinAbs = -((u₀ : ZMod k) * b).valMinAbs := by
  have h2 : |((u₀ : ZMod k) * b).valMinAbs| * 2 < (k : ℤ) := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
    have hlt8 : (|((u₀ : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / 8 :=
      hb.trans_le (div_le_div_of_nonneg_left hk_pos.le (by norm_num) (by linarith))
    exact_mod_cast (by linarith : (|((u₀ : ZMod k) * b).valMinAbs| : ℝ) * 2 < (k : ℝ))
  rw [Units.val_neg, neg_mul]; exact valMinAbs_neg_of_abs_mul_two_lt h2

private lemma exists_unit_majority_pos {k : ℕ} [NeZero k] (U B_all : Finset (ZMod k))
    (hUB : U ⊆ B_all) (hBall_ne : B_all.Nonempty) (hU0 : ∀ x ∈ U, x ≠ 0)
    {m : ℕ} (hUcard : #U = 49 * m) (u₀ : (ZMod k)ˣ)
    (hu₀ : ∀ b ∈ B_all, (|((u₀ : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / (8 * (#B_all : ℝ))) :
    ∃ u : (ZMod k)ˣ,
      (∀ b ∈ B_all, (|((u : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / (8 * (#B_all : ℝ))) ∧
      24 * m ≤ #(U.filter (fun x ↦ 0 < ((u : ZMod k) * x).valMinAbs)) := by
  let U_pos₀ : Finset (ZMod k) := U.filter (fun x ↦ 0 < ((u₀ : ZMod k) * x).valMinAbs)
  let U_neg₀ : Finset (ZMod k) := U.filter (fun x ↦ ((u₀ : ZMod k) * x).valMinAbs < 0)
  have hU_split₀ : U_pos₀ ∪ U_neg₀ = U := by
    ext x; simp only [U_pos₀, U_neg₀, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
    have hux0 : (u₀ : ZMod k) * x ≠ 0 :=
      fun h ↦ hU0 x hx (unit_mul_injective u₀ (h.trans (mul_zero _).symm))
    rcases lt_trichotomy ((u₀ : ZMod k) * x).valMinAbs 0 with hlt | heq | hgt
    · exact Or.inr ⟨hx, hlt⟩
    · exact absurd heq ((ZMod.valMinAbs_eq_zero _).not.mpr hux0)
    · exact Or.inl ⟨hx, hgt⟩
  have hU_card_sum₀ : #U_pos₀ + #U_neg₀ = 49 * m := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ lt_asymm h1 h2), hU_split₀, hUcard]
  by_cases hge : 24 * m ≤ #U_pos₀
  · exact ⟨u₀, hu₀, hge⟩
  · refine ⟨-u₀, fun b hb ↦ ?_, ?_⟩
    · rw [valMinAbs_neg_unit_lt u₀ hBall_ne.card_pos (hu₀ b hb), Int.cast_neg, abs_neg]
      exact hu₀ b hb
    · have hUneg_ge : 24 * m ≤ #U_neg₀ := by omega
      refine hUneg_ge.trans (Finset.card_le_card fun x hx ↦ ?_)
      rcases Finset.mem_filter.mp hx with ⟨hxU, hxneg⟩
      refine Finset.mem_filter.mpr ⟨hxU, ?_⟩
      rw [valMinAbs_neg_unit_lt u₀ hBall_ne.card_pos (hu₀ x (hUB hxU))]; omega

private lemma exists_core_blocks {k : ℕ} (A U B_q : Finset (ZMod k))
    (hUA : U ⊆ A) (hBq_subA : B_q ⊆ A) (hA0 : (0 : ZMod k) ∉ A)
    (hUdiss : AddDissociated (U : Set (ZMod k))) (hBq_disjU : Disjoint B_q U)
    {m : ℕ} (hm_ge16 : 16 ≤ m) (hm_dvd : 4 ∣ m) (hUcard : #U = 49 * m)
    (u : (ZMod k)ˣ) (hUpos_ge : 24 * m ≤ #(U.filter (fun x ↦ 0 < ((u : ZMod k) * x).valMinAbs)))
    (σ_A : ZMod k) :
    ∃ D₁ D_s W_pos : Finset (ZMod k),
      Disjoint D₁ D_s ∧ Disjoint D₁ W_pos ∧ Disjoint D_s W_pos ∧
      D₁ ∪ D_s ∪ W_pos ⊆ B_q ∪ U ∧
      AddDissociated ((D₁ ∪ D_s ∪ W_pos : Finset (ZMod k)) : Set (ZMod k)) ∧
      #D₁ = m ∧ #D_s = m ∧ 22 * m ≤ #W_pos ∧
      (∀ w ∈ W_pos, 0 < ((u : ZMod k) * w).valMinAbs) ∧
      ((((B_q ∪ U) \ (D₁ ∪ D_s ∪ W_pos)).filter
        (fun x ↦ ((u : ZMod k) * x).valMinAbs < 0)).Nonempty →
        ∑ x ∈ ((B_q ∪ U) \ (D₁ ∪ D_s ∪ W_pos)).filter
          (fun x ↦ ((u : ZMod k) * x).valMinAbs < 0), (u : ZMod k) * x ≠
          (u : ZMod k) * σ_A) := by
  let φ : ZMod k → ZMod k := fun x ↦ (u : ZMod k) * x
  have hφ_inj : Function.Injective φ := unit_mul_injective u
  let U_pos : Finset (ZMod k) := U.filter (fun x ↦ 0 < (φ x).valMinAbs)
  let U_neg : Finset (ZMod k) := U.filter (fun x ↦ (φ x).valMinAbs < 0)
  change 24 * m ≤ #U_pos at hUpos_ge
  by_cases hUneg_ne : U_neg.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hUneg_ne; rcases Finset.mem_filter.mp hx₀ with ⟨hx₀U, hx₀neg⟩
    obtain ⟨D₁_init, D_s, W_pos, h1s, h1W, hsW, hunion_pos, hD₁c, hDsc, _⟩ :=
      exists_partition_three U_pos (show #U_pos = m + m + (#U_pos - 2 * m) by omega)
    have hx₀_not_pos : x₀ ∉ U_pos := fun h ↦ lt_asymm (Finset.mem_filter.mp h).2 hx₀neg
    have hunion_sub_U : D₁_init ∪ D_s ∪ W_pos ⊆ U := hunion_pos ▸ Finset.filter_subset _ _
    have hunion_sub : D₁_init ∪ D_s ∪ W_pos ⊆ B_q ∪ U :=
      hunion_sub_U.trans Finset.subset_union_right
    have hdiss₁ : AddDissociated ((D₁_init ∪ D_s ∪ W_pos : Finset (ZMod k)) : Set (ZMod k)) :=
      hUdiss.subset (Finset.coe_subset.mpr hunion_sub_U)
    have hWpos_prop : ∀ w ∈ W_pos, 0 < (φ w).valMinAbs := fun w hw ↦ by
      have hwU : w ∈ U_pos := hunion_pos ▸ Finset.mem_union_right _ hw
      exact (Finset.mem_filter.mp hwU).2
    let Rem₁ := (B_q ∪ U) \ (D₁_init ∪ D_s ∪ W_pos)
    let N₁ := Rem₁.filter (fun x ↦ (φ x).valMinAbs < 0)
    by_cases hN₁_ok : N₁.Nonempty → ∑ x ∈ N₁, φ x ≠ φ σ_A
    · exact ⟨D₁_init, D_s, W_pos, h1s, h1W, hsW, hunion_sub, hdiss₁, hD₁c, hDsc,
        by omega, hWpos_prop, hN₁_ok⟩
    · push Not at hN₁_ok; rcases hN₁_ok with ⟨_, hsum_eq⟩
      obtain ⟨w₀, hw₀D₁⟩ := Finset.card_pos.mp (by omega : 0 < #D₁_init)
      have hw₀_gt : 0 < (φ w₀).valMinAbs := by
        have hw₀U : w₀ ∈ U_pos :=
          hunion_pos ▸ Finset.mem_union_left W_pos (Finset.mem_union_left D_s hw₀D₁)
        exact (Finset.mem_filter.mp hw₀U).2
      have hx₀_not_union : x₀ ∉ D₁_init ∪ D_s ∪ W_pos := fun h ↦ hx₀_not_pos (hunion_pos ▸ h)
      let D₁' := insert x₀ (D₁_init.erase w₀)
      have hunion_sub_U' : D₁' ∪ D_s ∪ W_pos ⊆ U := by
        intro x hx; simp only [D₁', Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at hx
        rcases hx with ((⟨rfl | ⟨_, hx1⟩⟩ | hxs) | hxW)
        · exact hx₀U
        · exact hunion_sub_U (Finset.mem_union_left _ (Finset.mem_union_left _ hx1))
        · exact hunion_sub_U (Finset.mem_union_left _ (Finset.mem_union_right _ hxs))
        · exact hunion_sub_U (Finset.mem_union_right _ hxW)
      have hD₁c' : #D₁' = m := by
        rw [Finset.card_insert_of_notMem (fun h ↦ hx₀_not_union
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.erase_subset _ _ h)))),
          Finset.card_erase_of_mem hw₀D₁]; omega
      let Rem₂ := (B_q ∪ U) \ (D₁' ∪ D_s ∪ W_pos)
      let N₂ := Rem₂.filter (fun x ↦ (φ x).valMinAbs < 0)
      have hN₁_eq : N₁ = insert x₀ N₂ := by
        ext x; simp only [N₁, N₂, Rem₁, Rem₂, D₁', Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨hxBU, hxnot⟩, hxneg⟩
          by_cases hxx₀ : x = x₀
          · exact Or.inl hxx₀
          · exact Or.inr ⟨⟨hxBU, fun h ↦ hxnot (by tauto)⟩, hxneg⟩
        · rintro (rfl | ⟨⟨hxBU, hxnot'⟩, hxneg⟩)
          · refine ⟨⟨Or.inr hx₀U, fun h ↦ ?_⟩, hx₀neg⟩
            simp only [Finset.mem_union] at hx₀_not_union; exact hx₀_not_union h
          · refine ⟨⟨hxBU, fun h ↦ ?_⟩, hxneg⟩
            by_cases hxw₀ : x = w₀
            · subst hxw₀; exact lt_asymm hw₀_gt hxneg
            · exact hxnot' (by tauto)
      have hx₀_not_N₂ : x₀ ∉ N₂ := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self x₀ _)))
      have hφx₀_ne : φ x₀ ≠ 0 :=
        fun h ↦ (fun h0 : x₀ = 0 ↦ hA0 (h0 ▸ hUA hx₀U)) (hφ_inj (h.trans (mul_zero _).symm))
      refine ⟨D₁', D_s, W_pos,
        Finset.disjoint_insert_left.mpr ⟨fun h ↦ hx₀_not_union (Finset.mem_union_left _
          (Finset.mem_union_right _ h)),
          Finset.disjoint_of_subset_left (Finset.erase_subset w₀ D₁_init) h1s⟩,
        Finset.disjoint_insert_left.mpr ⟨fun h ↦ hx₀_not_union (Finset.mem_union_right _ h),
          Finset.disjoint_of_subset_left (Finset.erase_subset w₀ D₁_init) h1W⟩,
        hsW, hunion_sub_U'.trans Finset.subset_union_right,
        hUdiss.subset (Finset.coe_subset.mpr hunion_sub_U'), hD₁c', hDsc, by omega, hWpos_prop,
        fun _ ↦ ?_⟩
      change ∑ x ∈ N₂, φ x ≠ φ σ_A
      rw [← hsum_eq, hN₁_eq, Finset.sum_insert hx₀_not_N₂]
      exact fun h ↦ hφx₀_ne (add_eq_right.mp h.symm)
  · rw [Finset.not_nonempty_iff_eq_empty] at hUneg_ne
    have hU_all_pos : ∀ x ∈ U, 0 < (φ x).valMinAbs := by
      intro x hxU; by_contra hle
      have hφ0 : φ x ≠ 0 :=
        fun h ↦ (fun h0 : x = 0 ↦ hA0 (h0 ▸ hUA hxU)) (hφ_inj (h.trans (mul_zero _).symm))
      have hxmem : x ∈ U_neg := Finset.mem_filter.mpr ⟨hxU,
        lt_of_le_of_ne (not_lt.mp hle) ((ZMod.valMinAbs_eq_zero _).not.mpr hφ0)⟩
      rw [hUneg_ne] at hxmem; exact Finset.notMem_empty x hxmem
    obtain ⟨D₁_init, D_s_init, W_pos_init, h1s, h1W, hsW, hunion_init, hD₁c, hDsc, _⟩ :=
      exists_partition_three U (show #U = m + m + 47 * m by omega)
    let Rem_init := (B_q ∪ U) \ (D₁_init ∪ D_s_init ∪ W_pos_init)
    let N_init := Rem_init.filter (fun x ↦ (φ x).valMinAbs < 0)
    by_cases hN_ok : N_init.Nonempty → ∑ x ∈ N_init, φ x ≠ φ σ_A
    · exact ⟨D₁_init, D_s_init, W_pos_init, h1s, h1W, hsW,
        hunion_init ▸ Finset.subset_union_right, hunion_init ▸ hUdiss, hD₁c, hDsc, by omega,
        fun w hw ↦ hU_all_pos w (hunion_init ▸ Finset.mem_union_right _ hw), hN_ok⟩
    · push Not at hN_ok; rcases hN_ok with ⟨hN_ne, hsum_eq⟩
      obtain ⟨y₀, hy₀⟩ := hN_ne; rcases Finset.mem_filter.mp hy₀ with ⟨hy₀Rem, hy₀neg⟩
      have hy₀Bq : y₀ ∈ B_q := (Finset.mem_union.mp (Finset.mem_sdiff.mp hy₀Rem).1).resolve_right
        (fun h ↦ (Finset.mem_sdiff.mp hy₀Rem).2 (hunion_init ▸ h))
      have hy₀notU : y₀ ∉ U := Finset.disjoint_left.mp hBq_disjU hy₀Bq
      have hy₀0 : y₀ ≠ 0 := fun h ↦ hA0 (h ▸ hBq_subA hy₀Bq)
      obtain ⟨H, hHU, hdissH, hHcard⟩ :=
        exists_addDissociated_insert_sdiff_card_le hUdiss hy₀notU hy₀0
      rcases dvd_trans (by decide : 2 ∣ 4) hm_dvd with ⟨k_m, hk_m⟩
      have hUH_card : #(U \ H) ≥ 24 * m := by
        rw [Finset.card_sdiff_of_subset hHU, hUcard]; omega
      obtain ⟨D₁', D_s, W_pos, h1's, h1'W, hsW', hunion_UH, hD₁'c, hDsc', _⟩ :=
        exists_partition_three (U \ H)
          (show #(U \ H) = (m - 1) + m + (#(U \ H) - (m - 1) - m) by omega)
      let D₁ := insert y₀ D₁'
      have hy₀_not_UH : y₀ ∉ U \ H := fun h ↦ hy₀notU (Finset.sdiff_subset h)
      have hunion_eq_ins : D₁ ∪ D_s ∪ W_pos = insert y₀ (U \ H) := by
        rw [← hunion_UH, Finset.insert_union, Finset.insert_union]
      have hunion_sub' : D₁ ∪ D_s ∪ W_pos ⊆ B_q ∪ U := hunion_eq_ins ▸
        Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left U hy₀Bq,
          Finset.sdiff_subset.trans Finset.subset_union_right⟩
      have hD₁c' : #D₁ = m := by
        rw [Finset.card_insert_of_notMem (fun h ↦ hy₀_not_UH
          (hunion_UH ▸ Finset.mem_union_left _ (Finset.mem_union_left _ h))), hD₁'c]; omega
      let Rem₂ := (B_q ∪ U) \ (D₁ ∪ D_s ∪ W_pos)
      let N₂ := Rem₂.filter (fun x ↦ (φ x).valMinAbs < 0)
      have hN_init_eq : N_init = insert y₀ N₂ := by
        ext x; simp only [N_init, N₂, Rem_init, Rem₂, hunion_init, hunion_eq_ins, Finset.mem_filter,
          Finset.mem_sdiff, Finset.mem_insert]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨hxBU, hxnotU⟩, hxneg⟩
          by_cases hxy₀ : x = y₀
          · exact Or.inl hxy₀
          · exact Or.inr ⟨⟨hxBU, fun hx' ↦ hx'.elim hxy₀ (fun h ↦ hxnotU h.1)⟩, hxneg⟩
        · rintro (rfl | ⟨⟨hxBU, hxnot'⟩, hxneg⟩)
          · exact ⟨⟨Finset.mem_union_left U hy₀Bq, hy₀notU⟩, hy₀neg⟩
          · refine ⟨⟨hxBU, fun hxU ↦ ?_⟩, hxneg⟩
            by_cases hxH : x ∈ H
            · exact lt_asymm (hU_all_pos x hxU) hxneg
            · exact hxnot' (Or.inr ⟨hxU, hxH⟩)
      have hy₀_not_N₂ : y₀ ∉ N₂ := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2
        (hunion_eq_ins ▸ Finset.mem_insert_self y₀ _)
      have hφy₀_ne : φ y₀ ≠ 0 := fun h ↦ hy₀0 (hφ_inj (h.trans (mul_zero _).symm))
      refine ⟨D₁, D_s, W_pos,
        Finset.disjoint_insert_left.mpr ⟨fun h ↦ hy₀_not_UH
          (hunion_UH ▸ Finset.mem_union_left _ (Finset.mem_union_right _ h)), h1's⟩,
        Finset.disjoint_insert_left.mpr ⟨fun h ↦ hy₀_not_UH
          (hunion_UH ▸ Finset.mem_union_right _ h), h1'W⟩,
        hsW', hunion_sub', hunion_eq_ins ▸ hdissH, hD₁c', hDsc', by omega,
        fun w hw ↦ hU_all_pos w (Finset.sdiff_subset (hunion_UH ▸ Finset.mem_union_right _ hw)),
        fun _ ↦ ?_⟩
      change ∑ x ∈ N₂, φ x ≠ φ σ_A
      rw [← hsum_eq, hN_init_eq, Finset.sum_insert hy₀_not_N₂]
      exact fun h ↦ hφy₀_ne (add_eq_right.mp h.symm)

private lemma exists_good_D₃ {k : ℕ} [NeZero k] (D₁ D_s W_pos B_all N : Finset (ZMod k))
    (φ : ZMod k → ZMod k) (hφ_inj : Function.Injective φ)
    (hφ_sum : ∀ S : Finset (ZMod k), ∑ x ∈ S, φ x = φ (∑ x ∈ S, x))
    (hdiss_U : AddDissociated ((D₁ ∪ D_s ∪ W_pos : Finset (ZMod k)) : Set (ZMod k)))
    {m : ℕ} (hm_ge16 : 16 ≤ m) (hD₁c : #D₁ = m) (hDsc : #D_s = m)
    (hWpos_ge : 22 * m ≤ #W_pos) (hBall_card : #B_all ≤ 3 ^ m + 49 * m + 1)
    (δ_fixed : ZMod k) :
    ∃ D₃ ⊆ W_pos, #D₃ = m ∧
      δ_fixed + ∑ x ∈ D₃, φ x ≠ 0 ∧
      -(δ_fixed + ∑ x ∈ D₃, φ x) ∉ B_all.image φ ∧
      δ_fixed + ∑ x ∈ D₃, φ x ≠ -∑ x ∈ N, x ∧
      δ_fixed + ∑ x ∈ D₃, φ x ∉ (D₁.image φ ∪ D_s.image φ).addSpan := by
  let D1_img : Finset (ZMod k) := D₁.image φ
  let Ds_img : Finset (ZMod k) := D_s.image φ
  let δ_of : Finset (ZMod k) → ZMod k := fun D₃ ↦ δ_fixed + ∑ x ∈ D₃, φ x
  have hδ_inj : Set.InjOn δ_of (W_pos.powersetCard m : Set (Finset (ZMod k))) := by
    intro S₁ hS₁ S₂ hS₂ hδeq
    have hsum_G : φ (∑ x ∈ S₁, x) = φ (∑ x ∈ S₂, x) :=
      (hφ_sum S₁).symm.trans ((add_left_cancel hδeq).trans (hφ_sum S₂))
    exact (hdiss_U.subset (Finset.coe_subset.mpr Finset.subset_union_right))
      (Finset.coe_subset.mpr (Finset.mem_powersetCard.mp hS₁).1)
      (Finset.coe_subset.mpr (Finset.mem_powersetCard.mp hS₂).1) (hφ_inj hsum_G)
  let forbidden : Finset (ZMod k) := insert (0 : ZMod k) (insert (-∑ x ∈ N, x)
    ((B_all.image φ).image (fun y ↦ -y) ∪ (D1_img ∪ Ds_img).addSpan))
  have hforb_card : #forbidden ≤ 9 ^ m + 3 ^ m + 49 * m + 4 := by
    dsimp [forbidden]
    have h1 := Finset.card_insert_le (0 : ZMod k) (insert (-∑ x ∈ N, x)
      ((B_all.image φ).image (fun y ↦ -y) ∪ (D1_img ∪ Ds_img).addSpan))
    have h2 := Finset.card_insert_le (-∑ x ∈ N, x)
      ((B_all.image φ).image (fun y ↦ -y) ∪ (D1_img ∪ Ds_img).addSpan)
    have h3 := Finset.card_union_le
      ((B_all.image φ).image (fun y ↦ -y)) ((D1_img ∪ Ds_img).addSpan)
    have h4 : #((B_all.image φ).image (fun y ↦ -y)) ≤ #B_all :=
      Finset.card_image_le.trans Finset.card_image_le
    have h5 : #((D1_img ∪ Ds_img).addSpan) ≤ 9 ^ m := by
      have hunion : #(D1_img ∪ Ds_img) ≤ 2 * m := (Finset.card_union_le _ _).trans
        ((add_le_add Finset.card_image_le Finset.card_image_le).trans (by omega))
      have h9 : 3 ^ (2 * m) = 9 ^ m := by rw [pow_mul]; norm_num
      exact (Finset.card_addSpan_le_three_pow _).trans
        ((Nat.pow_le_pow_right (by norm_num) hunion).trans h9.le)
    omega
  have hbad_lt : #((W_pos.powersetCard m).filter (fun D₃ ↦ δ_of D₃ ∈ forbidden)) <
      #(W_pos.powersetCard m) := by
    have hle_forb :
        #((W_pos.powersetCard m).filter (fun D₃ ↦ δ_of D₃ ∈ forbidden)) ≤ #forbidden :=
      Finset.card_le_card_of_injOn δ_of (fun _ h ↦ (Finset.mem_filter.mp h).2)
        (fun _ h₁ _ h₂ h ↦ hδ_inj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 h)
    have hchoose_ge : 22 ^ m ≤ #(W_pos.powersetCard m) := by
      rw [Finset.card_powersetCard]
      exact (pow_le_choose_mul 22 m (by norm_num)).trans (Nat.choose_le_choose m hWpos_ge)
    have hlt_pow : #forbidden < 22 ^ m := hforb_card.trans_lt (bad_count_lt_pow m (by omega))
    omega
  obtain ⟨D₃, hD₃mem⟩ := (Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; omega :
    0 < #((W_pos.powersetCard m) \
      (W_pos.powersetCard m).filter (fun D₃ ↦ δ_of D₃ ∈ forbidden))))
  rcases Finset.mem_sdiff.mp hD₃mem with ⟨hD₃pc, hD₃not_bad⟩
  rcases Finset.mem_powersetCard.mp hD₃pc with ⟨hD₃W, hD₃c⟩
  have hδ_not_forb : δ_of D₃ ∉ forbidden := fun h ↦ hD₃not_bad (Finset.mem_filter.mpr ⟨hD₃pc, h⟩)
  refine ⟨D₃, hD₃W, hD₃c, fun h ↦ ?_, fun hmem ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : δ_of D₃ = 0 := h; exact hδ_not_forb (h' ▸ Finset.mem_insert_self 0 _)
  · exact hδ_not_forb (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨-δ_of D₃, hmem, neg_neg _⟩))))
  · have h' : δ_of D₃ = -∑ x ∈ N, x := h
    exact hδ_not_forb (Finset.mem_insert_of_mem (h' ▸ Finset.mem_insert_self _ _))
  · exact hδ_not_forb (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ h)))

private lemma valMinAbs_pos_bound {k : ℕ} (hk : 2 ≤ k) {y : ZMod k} (hypos : 0 < y.valMinAbs)
    {M PN_card : ℕ} (hPN_pos : 0 < PN_card) (hPN_le : PN_card ≤ M)
    (hy : (|y.valMinAbs| : ℝ) < (k : ℝ) / (8 * (M : ℝ))) :
    0 < y.valMinAbs ∧ (y.valMinAbs : ℝ) < (k : ℝ) / (4 * (PN_card : ℝ)) := by
  rw [show (|y.valMinAbs| : ℝ) = (y.valMinAbs : ℝ) by exact_mod_cast abs_of_pos hypos] at hy
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hPN_r : (0 : ℝ) < (PN_card : ℝ) := Nat.cast_pos.mpr hPN_pos
  have hcast : (PN_card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hPN_le
  exact ⟨hypos, hy.trans (div_lt_div_of_pos_left hk_pos (by positivity) (by linarith))⟩

private lemma valMinAbs_neg_bound {k : ℕ} (hk : 2 ≤ k) {y : ZMod k} (hyneg : y.valMinAbs < 0)
    {M PN_card : ℕ} (hPN_pos : 0 < PN_card) (hPN_le : PN_card ≤ M)
    (hy : (|y.valMinAbs| : ℝ) < (k : ℝ) / (8 * (M : ℝ))) :
    -((k : ℝ) / (4 * (PN_card : ℝ))) < (y.valMinAbs : ℝ) ∧ y.valMinAbs < 0 := by
  have habs_r : (|y.valMinAbs| : ℝ) = -(y.valMinAbs : ℝ) := by
    have h1 : |y.valMinAbs| = -y.valMinAbs := abs_of_neg hyneg; exact_mod_cast h1
  rw [habs_r] at hy
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hPN_r : (0 : ℝ) < (PN_card : ℝ) := Nat.cast_pos.mpr hPN_pos
  have hcast : (PN_card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hPN_le
  have hlt := div_lt_div_of_pos_left hk_pos (by positivity)
    (by linarith : 4 * (PN_card : ℝ) < 8 * (M : ℝ))
  exact ⟨by linarith, hyneg⟩

private lemma exists_structureDecomposition_large {k : ℕ} (hk : 2 ≤ k)
    (A : Finset (ZMod k)) (hA0 : (0 : ZMod k) ∉ A)
    {R : ℝ} (hm_le_R : ((4 * (Nat.floor R / 4) : ℕ) : ℝ) ≤ R)
    (hR_half_le_m : R / 2 ≤ ((4 * (Nat.floor R / 4) : ℕ) : ℝ))
    (hm_ge16 : 16 ≤ 4 * (Nat.floor R / 4))
    (h49m : 49 * (4 * (Nat.floor R / 4)) ≤ A.addDim)
    (hrect : ∀ B : Finset (ZMod k), B.Nonempty → B ⊆ insert (∑ a ∈ A, a) A →
      (B.addDim : ℝ) < 51 * R →
      ∃ u : (ZMod k)ˣ, ∀ b ∈ B,
        (|((u : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / (8 * (#B : ℝ))) :
    ∃ (u : (ZMod k)ˣ) (P N : Finset (ZMod k)) (s : ℕ) (D : Fin s → Finset (ZMod k)),
      StructureDecomposition k A R u P N s D ∧
      (∀ h0 : 0 < s, (∑ j : Fin s, ∑ d ∈ D j, d) ∉
        D ⟨0, h0⟩ ∪ D ⟨s - 1, Nat.sub_lt h0 Nat.one_pos⟩) := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = 4 * (Nat.floor R / 4) := ⟨_, rfl⟩
  rw [← hm_def] at hm_le_R hR_half_le_m hm_ge16 h49m
  have hm_dvd : 4 ∣ m := ⟨Nat.floor R / 4, hm_def⟩
  obtain ⟨U₀, hU₀A, hU₀diss, hU₀card⟩ := Finset.exists_addDissociated_card_eq_addDim A
  obtain ⟨U, hUU₀, hUcard⟩ := Finset.exists_subset_card_eq (hU₀card ▸ h49m)
  have hUA : U ⊆ A := hUU₀.trans hU₀A
  have hUdiss : AddDissociated (U : Set (ZMod k)) := hU₀diss.subset (Finset.coe_subset.mpr hUU₀)
  obtain ⟨q, D', B_q, hD'pair, hD'disjB, hAU_eq, hD'blocks, hBq_dim⟩ :=
    exists_disjoint_addDissociated_blocks m (by omega) (A \ U)
  have hBq_subA : B_q ⊆ A := fun x hx ↦
    Finset.sdiff_subset (hAU_eq ▸ Finset.mem_union_right _ hx)
  have hBq_disjU : Disjoint B_q U := Finset.disjoint_left.mpr fun x hxB hxU ↦
    (Finset.mem_sdiff.mp (hAU_eq ▸ Finset.mem_union_right _ hxB)).2 hxU
  let σ_A : ZMod k := ∑ a ∈ A, a
  let B_all : Finset (ZMod k) := insert σ_A (B_q ∪ U)
  have hBall_ne : B_all.Nonempty := Finset.insert_nonempty _ _
  have hBall_dim : (B_all.addDim : ℝ) < 51 * R := by
    have h1 : B_all.addDim ≤ (B_q ∪ U).addDim + 1 := addDim_insert_le σ_A (B_q ∪ U)
    have h2 : (B_q ∪ U).addDim ≤ B_q.addDim + #U := addDim_union_le B_q U
    have h3 : B_all.addDim ≤ 50 * m := by omega
    have h4 : (B_all.addDim : ℝ) ≤ 50 * (m : ℝ) := by exact_mod_cast h3
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    nlinarith
  have hBall_card : #B_all ≤ 3 ^ m + 49 * m + 1 := by
    have h1 : #B_all ≤ #(B_q ∪ U) + 1 := Finset.card_insert_le σ_A (B_q ∪ U)
    have h2 : #(B_q ∪ U) ≤ #B_q + #U := Finset.card_union_le B_q U
    have h3 : #B_q ≤ 3 ^ m :=
      (Finset.card_le_three_pow_addDim B_q).trans (Nat.pow_le_pow_right (by norm_num) hBq_dim.le)
    omega
  obtain ⟨u₀, hu₀⟩ := hrect B_all hBall_ne
    (Finset.insert_subset_insert σ_A (Finset.union_subset hBq_subA hUA)) hBall_dim
  obtain ⟨u, hu, hUpos_ge⟩ := exists_unit_majority_pos U B_all
    ((Finset.subset_insert _ _).trans' Finset.subset_union_right) hBall_ne
    (fun x hx h0 ↦ hA0 (h0 ▸ hUA hx)) hUcard u₀ hu₀
  obtain ⟨D₁, D_s, W_pos, h1s, h1W, hsW, hunion_sub, hdiss_U, hD₁c, hDsc, hWpos_ge,
    hWpos_prop, hN_avoid⟩ := exists_core_blocks A U B_q hUA hBq_subA hA0 hUdiss hBq_disjU
    hm_ge16 hm_dvd hUcard u hUpos_ge σ_A
  let φ : ZMod k → ZMod k := fun x ↦ (u : ZMod k) * x
  have hφ_inj : Function.Injective φ := unit_mul_injective u
  let Rem_fixed : Finset (ZMod k) := (B_q ∪ U) \ (D₁ ∪ D_s ∪ W_pos)
  let N₀ : Finset (ZMod k) := Rem_fixed.filter (fun x ↦ (φ x).valMinAbs < 0)
  let P₀_fixed : Finset (ZMod k) := Rem_fixed.filter (fun x ↦ 0 < (φ x).valMinAbs)
  let N : Finset (ZMod k) := N₀.image φ
  let e : ZMod k ≃+ ZMod k :=
    { toFun := φ, invFun := fun y ↦ ((u⁻¹ : (ZMod k)ˣ) : ZMod k) * y
      left_inv := fun x ↦ by simp [φ, ← mul_assoc]
      right_inv := fun y ↦ by simp [φ, ← mul_assoc], map_add' := fun x y ↦ mul_add _ x y }
  obtain ⟨δ_fixed, hδ_fixed⟩ :
      ∃ δ_fixed : ZMod k, δ_fixed = ∑ x ∈ D₁, φ x + ∑ x ∈ D_s, φ x + ∑ i : Fin q, ∑ x ∈ D' i, φ x :=
    ⟨_, rfl⟩
  obtain ⟨D₃, hD₃W, hD₃c, hδ0, hδ_not_Ball, hδ_not_sumN, hδ_not_span⟩ :=
    exists_good_D₃ D₁ D_s W_pos B_all N φ hφ_inj
      (fun S ↦ (Finset.mul_sum S (fun x ↦ x) (u : ZMod k)).symm)
      hdiss_U hm_ge16 hD₁c hDsc hWpos_ge hBall_card δ_fixed
  let s : ℕ := q + 3
  have hs_pos : 0 < s := by omega
  let D₀ : Fin s → Finset (ZMod k) := fun j ↦
    if h0 : j.1 = 0 then D₁ else if hq : j.1 ≤ q then D' ⟨j.1 - 1, by omega⟩
    else if hq1 : j.1 = q + 1 then D₃ else D_s
  have hD₀_zero : D₀ 0 = D₁ := by simp [D₀]
  have hD₀_last : D₀ ⟨s - 1, Nat.sub_lt hs_pos Nat.one_pos⟩ = D_s := by
    simp [D₀, show s - 1 ≠ 0 by omega, show ¬ (s - 1 ≤ q) by omega, show s - 1 ≠ q + 1 by omega]
  have hD₀_blocks : ∀ j : Fin s, AddDissociated (D₀ j : Set (ZMod k)) ∧ #(D₀ j) = m := by
    intro j; dsimp [D₀]; split_ifs
    · exact ⟨hdiss_U.subset (Finset.coe_subset.mpr
        (Finset.subset_union_left.trans Finset.subset_union_left)), hD₁c⟩
    · exact hD'blocks ⟨j.1 - 1, by omega⟩
    · exact ⟨hdiss_U.subset (Finset.coe_subset.mpr
        (hD₃W.trans Finset.subset_union_right)), hD₃c⟩
    · exact ⟨hdiss_U.subset (Finset.coe_subset.mpr
        (Finset.subset_union_right.trans Finset.subset_union_left)), hDsc⟩
  have hD₀_pair : Pairwise (fun i j : Fin s ↦ Disjoint (D₀ i) (D₀ j)) := by
    have hsub_BU : ∀ {X : Finset (ZMod k)}, X ⊆ B_q ∪ U → ∀ i' : Fin q, Disjoint X (D' i') := by
      intro X hX i'; refine Finset.disjoint_left.mpr fun x hxX hxD' ↦ ?_
      rcases Finset.mem_union.mp (hX hxX) with hxB | hxU
      · exact Finset.disjoint_right.mp (hD'disjB i') hxB hxD'
      · exact (Finset.mem_sdiff.mp (hAU_eq ▸ Finset.mem_union_left B_q
          (Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ i', hxD'⟩))).2 hxU
    have hD₁_BU := (Finset.subset_union_left.trans Finset.subset_union_left).trans hunion_sub
    have hDs_BU := (Finset.subset_union_right.trans Finset.subset_union_left).trans hunion_sub
    have hD₃_BU := (hD₃W.trans Finset.subset_union_right).trans hunion_sub
    have hlt_disj : ∀ a b : Fin s, a.1 < b.1 → Disjoint (D₀ a) (D₀ b) := by
      intro a b hab; dsimp [D₀]; split_ifs with ha0 haq haq1 hb0 hbq hbq1
      · omega
      · exact hsub_BU hD₁_BU _
      · exact Finset.disjoint_of_subset_right hD₃W h1W
      · exact h1s
      · omega
      · exact hD'pair (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      · exact (hsub_BU hD₃_BU _).symm
      · exact (hsub_BU hDs_BU _).symm
      all_goals try omega
      exact Finset.disjoint_of_subset_left hD₃W hsW.symm
    intro i j hij; rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact hlt_disj i j hlt
    · exact absurd (Fin.ext heq) hij
    · exact (hlt_disj j i hgt).symm
  have hD₀_biUnion : Finset.univ.biUnion D₀ = D₁ ∪ D_s ∪ D₃ ∪ Finset.univ.biUnion D' := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨j, hj⟩; dsimp [D₀] at hj; split_ifs at hj
      · exact Or.inl (Or.inl (Or.inl hj))
      · exact Or.inr ⟨⟨j.1 - 1, by omega⟩, hj⟩
      · exact Or.inl (Or.inr hj)
      · exact Or.inl (Or.inl (Or.inr hj))
    · rintro (((hx1 | hxs) | hx3) | ⟨i, hxi⟩)
      · refine ⟨⟨0, hs_pos⟩, ?_⟩; dsimp [D₀]; exact hx1
      · refine ⟨⟨s - 1, Nat.sub_lt hs_pos Nat.one_pos⟩, ?_⟩
        dsimp [D₀]; split_ifs <;> first | exact hxs | omega
      · refine ⟨⟨q + 1, by omega⟩, ?_⟩; dsimp [D₀]; split_ifs <;> first | exact hx3 | omega
      · refine ⟨⟨i.1 + 1, by omega⟩, ?_⟩; dsimp [D₀]; split_ifs <;> first | exact hxi | omega
  let P₀ : Finset (ZMod k) := (W_pos \ D₃) ∪ P₀_fixed
  have hBU_sub : B_q ∪ U ⊆ A := Finset.union_subset hBq_subA hUA
  have hP₀N₀_disj : Disjoint P₀ N₀ := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_left.mpr fun x hxW hxN ↦ (Finset.mem_sdiff.mp
      (Finset.mem_filter.mp hxN).1).2 (Finset.mem_union_right _ (Finset.sdiff_subset hxW)),
      Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ lt_asymm h1 h2⟩
  have hP₀N₀_union : P₀ ∪ N₀ = (W_pos \ D₃) ∪ Rem_fixed := by
    have hRem_split : P₀_fixed ∪ N₀ = Rem_fixed := by
      ext x; simp only [P₀_fixed, N₀, Rem_fixed, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
      have hφ0 : φ x ≠ 0 := fun h ↦ (fun h0 : x = 0 ↦ hA0 (h0 ▸ hBU_sub (Finset.mem_sdiff.mp hx).1))
        (hφ_inj (h.trans (mul_zero _).symm))
      rcases lt_trichotomy (φ x).valMinAbs 0 with hlt | heq | hgt
      · exact Or.inr ⟨hx, hlt⟩
      · exact absurd heq ((ZMod.valMinAbs_eq_zero _).not.mpr hφ0)
      · exact Or.inl ⟨hx, hgt⟩
    rw [Finset.union_assoc, hRem_split]
  have hP₀N₀_sub_Ball : P₀ ∪ N₀ ⊆ B_all := by
    rw [hP₀N₀_union]; intro x hx; refine Finset.mem_insert_of_mem ?_
    rcases Finset.mem_union.mp hx with hxW | hxRem
    · exact hunion_sub (Finset.mem_union_right _ (Finset.sdiff_subset hxW))
    · exact (Finset.mem_sdiff.mp hxRem).1
  have hA_part : P₀ ∪ N₀ ∪ Finset.univ.biUnion D₀ = A := by
    rw [hP₀N₀_union, hD₀_biUnion]
    have h1 : (W_pos \ D₃) ∪ (D₁ ∪ D_s ∪ D₃) = D₁ ∪ D_s ∪ W_pos := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; constructor
      · rintro (⟨hxW, _⟩ | (hx1s | hx3))
        · exact Or.inr hxW
        · exact Or.inl hx1s
        · exact Or.inr (hD₃W hx3)
      · rintro (hx1s | hxW)
        · exact Or.inr (Or.inl hx1s)
        · by_cases hx3 : x ∈ D₃
          · exact Or.inr (Or.inr hx3)
          · exact Or.inl ⟨hxW, hx3⟩
    have hBU_part : (W_pos \ D₃) ∪ Rem_fixed ∪ (D₁ ∪ D_s ∪ D₃) = B_q ∪ U := by
      rw [Finset.union_assoc (W_pos \ D₃), Finset.union_comm Rem_fixed,
        ← Finset.union_assoc (W_pos \ D₃), h1, Finset.union_sdiff_of_subset hunion_sub]
    rw [← Finset.union_assoc, hBU_part, Finset.union_comm (B_q ∪ U), ← Finset.union_assoc,
      hAU_eq, Finset.sdiff_union_self_eq_union, Finset.union_eq_left.mpr hUA]
  have hPN_biU_disj : Disjoint (P₀ ∪ N₀) (Finset.univ.biUnion D₀) := by
    rw [hP₀N₀_union, hD₀_biUnion]
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩,
      Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · refine Finset.disjoint_left.mpr fun x hxW hx1s3 ↦ ?_
      rcases Finset.mem_union.mp hx1s3 with hx1s | hx3
      · rcases Finset.mem_union.mp hx1s with hx1 | hxs
        · exact Finset.disjoint_right.mp h1W (Finset.sdiff_subset hxW) hx1
        · exact Finset.disjoint_right.mp hsW (Finset.sdiff_subset hxW) hxs
      · exact (Finset.mem_sdiff.mp hxW).2 hx3
    · refine Finset.disjoint_left.mpr fun x hxW hxD' ↦ ?_
      rcases Finset.mem_biUnion.mp hxD' with ⟨i, _, hxi⟩
      rcases Finset.mem_union.mp
        (hunion_sub (Finset.mem_union_right _ (Finset.sdiff_subset hxW))) with hxB | hxU
      · exact Finset.disjoint_right.mp (hD'disjB i) hxB hxi
      · exact (Finset.mem_sdiff.mp (hAU_eq ▸ Finset.mem_union_left B_q
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxi⟩))).2 hxU
    · refine Finset.disjoint_left.mpr fun x hxRem hx1s3 ↦ ?_
      have hxnot := (Finset.mem_sdiff.mp hxRem).2
      rcases Finset.mem_union.mp hx1s3 with hx1s | hx3
      · exact hxnot (Finset.mem_union_left _ hx1s)
      · exact hxnot (Finset.mem_union_right _ (hD₃W hx3))
    · refine Finset.disjoint_left.mpr fun x hxRem hxD' ↦ ?_
      rcases Finset.mem_biUnion.mp hxD' with ⟨i, _, hxi⟩
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hxRem).1 with hxB | hxU
      · exact Finset.disjoint_right.mp (hD'disjB i) hxB hxi
      · exact (Finset.mem_sdiff.mp (hAU_eq ▸ Finset.mem_union_left B_q
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxi⟩))).2 hxU
  let P : Finset (ZMod k) := P₀.image φ
  let D : Fin s → Finset (ZMod k) := fun j ↦ (D₀ j).image φ
  have hPN_disj : Disjoint P N := Finset.disjoint_left.mpr fun y hyP hyN ↦ by
    rcases Finset.mem_image.mp hyP with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hyN with ⟨x₂, hx₂, hx⟩
    exact Finset.disjoint_left.mp hP₀N₀_disj hx₁ (hφ_inj hx ▸ hx₂)
  have hPD_disj : ∀ j : Fin s, Disjoint P (D j) ∧ Disjoint N (D j) := by
    intro j
    have hdisj_biU := Finset.disjoint_of_subset_right
      (Finset.subset_biUnion_of_mem D₀ (Finset.mem_univ j)) hPN_biU_disj
    rw [Finset.disjoint_union_left] at hdisj_biU
    refine ⟨Finset.disjoint_left.mpr fun y hyP hyD ↦ ?_,
        Finset.disjoint_left.mpr fun y hyN hyD ↦ ?_⟩
    · rcases Finset.mem_image.mp hyP with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hyD with ⟨x₂, hx₂, hx⟩
      exact Finset.disjoint_left.mp hdisj_biU.1 hx₁ (hφ_inj hx ▸ hx₂)
    · rcases Finset.mem_image.mp hyN with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hyD with ⟨x₂, hx₂, hx⟩
      exact Finset.disjoint_left.mp hdisj_biU.2 hx₁ (hφ_inj hx ▸ hx₂)
  have hD_pair : Pairwise (fun i j : Fin s ↦ Disjoint (D i) (D j)) := by
    intro i j hij; refine Finset.disjoint_left.mpr fun y hyi hyj ↦ ?_
    rcases Finset.mem_image.mp hyi with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hyj with ⟨x₂, hx₂, hx⟩
    exact Finset.disjoint_left.mp (hD₀_pair hij) hx₁ (hφ_inj hx ▸ hx₂)
  have h_union_eq : P ∪ N ∪ Finset.univ.biUnion D = A.image φ := by
    have hbiU_img : Finset.univ.biUnion D = (Finset.univ.biUnion D₀).image φ := by
      ext y; simp only [D, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, x, hx, rfl⟩; exact ⟨x, ⟨j, hx⟩, rfl⟩
      · rintro ⟨x, ⟨j, hx⟩, rfl⟩; exact ⟨j, x, hx, rfl⟩
    rw [← Finset.image_union, hbiU_img, ← Finset.image_union, hA_part]
  have hPN_ne : (P ∪ N).Nonempty := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hD₃W]; omega :
      0 < #(W_pos \ D₃))
    exact ⟨φ w, Finset.mem_union_left N (Finset.mem_image_of_mem φ (Finset.mem_union_left _ hw))⟩
  have hPN_card_le : #(P ∪ N) ≤ #B_all := by
    rw [← Finset.image_union, Finset.card_image_of_injective _ hφ_inj]
    exact Finset.card_le_card hP₀N₀_sub_Ball
  have hδ_eq : ∑ j : Fin s, ∑ d ∈ D j, d = δ_fixed + ∑ x ∈ D₃, φ x := by
    have hsum_j : ∀ j : Fin s, ∑ d ∈ D j, d = ∑ x ∈ D₀ j, φ x :=
      fun j ↦ Finset.sum_image (fun _ _ _ _ h ↦ hφ_inj h)
    simp_rw [hsum_j]; rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ hD₀_pair hij), hD₀_biUnion]
    have h1s3_disj : Disjoint (D₁ ∪ D_s) D₃ :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_right hD₃W h1W,
        Finset.disjoint_of_subset_right hD₃W hsW⟩
    have h1s3D'_disj : Disjoint (D₁ ∪ D_s ∪ D₃) (Finset.univ.biUnion D') := by
      rw [Finset.disjoint_biUnion_right]; intro i _
      refine Finset.disjoint_left.mpr fun x hx hxD' ↦ ?_
      have hxBU : x ∈ B_q ∪ U := by
        rcases Finset.mem_union.mp hx with hx1s | hx3
        · rcases Finset.mem_union.mp hx1s with hx1 | hxs
          · exact hunion_sub (Finset.mem_union_left _ (Finset.mem_union_left _ hx1))
          · exact hunion_sub (Finset.mem_union_left _ (Finset.mem_union_right _ hxs))
        · exact hunion_sub (Finset.mem_union_right _ (hD₃W hx3))
      rcases Finset.mem_union.mp hxBU with hxB | hxU
      · exact Finset.disjoint_right.mp (hD'disjB i) hxB hxD'
      · exact (Finset.mem_sdiff.mp (hAU_eq ▸ Finset.mem_union_left B_q
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxD'⟩))).2 hxU
    rw [Finset.sum_union h1s3D'_disj, Finset.sum_union h1s3_disj, Finset.sum_union h1s,
      Finset.sum_biUnion (fun i _ j _ hij ↦ hD'pair hij), hδ_fixed]; ring
  have hsum_all : ∑ x ∈ P ∪ N, x + ∑ j : Fin s, ∑ d ∈ D j, d = φ σ_A := by
    have hbiU_disj : Disjoint (P ∪ N) (Finset.univ.biUnion D) := by
      refine Finset.disjoint_left.mpr fun y hyPN hybiU ↦ ?_
      rcases Finset.mem_biUnion.mp hybiU with ⟨j, _, hyD⟩
      rcases Finset.mem_union.mp hyPN with hyP | hyN
      · exact Finset.disjoint_left.mp (hPD_disj j).1 hyP hyD
      · exact Finset.disjoint_left.mp (hPD_disj j).2 hyN hyD
    rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ hD_pair hij), ← Finset.sum_union hbiU_disj,
      h_union_eq, Finset.sum_image (fun _ _ _ _ h ↦ hφ_inj h)]
    simp [φ, σ_A, Finset.mul_sum]
  refine ⟨u, P, N, s, D, ?_, fun _ hmem ↦ hδ_not_span ?_⟩
  · rw [structureDecomposition_iff]
    refine ⟨hPN_disj, hPD_disj, hD_pair, h_union_eq, ?_, ?_, ?_, fun _ ↦ ?_⟩
    · intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hxP, rfl⟩
      have hxpos : 0 < (φ x).valMinAbs := by
        rcases Finset.mem_union.mp hxP with hxW | hxF
        · exact hWpos_prop x (Finset.sdiff_subset hxW)
        · exact (Finset.mem_filter.mp hxF).2
      exact valMinAbs_pos_bound hk hxpos hPN_ne.card_pos hPN_card_le
        (hu x (hP₀N₀_sub_Ball (Finset.mem_union_left N₀ hxP)))
    · intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hxN, rfl⟩
      exact valMinAbs_neg_bound hk (Finset.mem_filter.mp hxN).2 hPN_ne.card_pos hPN_card_le
        (hu x (hP₀N₀_sub_Ball (Finset.mem_union_right P₀ hxN)))
    · rw [eq_sub_of_add_eq' hsum_all]
      refine abs_valMinAbs_sub_sum_lt (φ σ_A) (P ∪ N) hPN_card_le hBall_ne.card_pos
        (hu σ_A (Finset.mem_insert_self σ_A _)) fun y hy ↦ ?_
      rw [← Finset.image_union] at hy
      rcases Finset.mem_image.mp hy with ⟨x, hxPN, rfl⟩
      exact hu x (hP₀N₀_sub_Ball hxPN)
    · refine ⟨hPN_ne, fun j ↦ ?_, fun i j ↦ ?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ ?_⟩
      · obtain ⟨hdiss_j, hcard_j⟩ := hD₀_blocks j
        rw [Finset.card_image_of_injective _ hφ_inj, hcard_j]
        exact ⟨addEquiv_addDissociated_image e hdiss_j, hm_dvd, hR_half_le_m, hm_le_R⟩
      · rw [Finset.card_image_of_injective _ hφ_inj, (hD₀_blocks i).2,
          Finset.card_image_of_injective _ hφ_inj, (hD₀_blocks j).2]
      · exact hδ_eq ▸ hδ0
      · intro hmem; rw [hδ_eq] at hmem; exact hδ_not_Ball (Finset.image_subset_image
          (hP₀N₀_sub_Ball.trans' Finset.subset_union_left) hmem)
      · intro hmem; rw [hδ_eq] at hmem; exact hδ_not_Ball (Finset.image_subset_image
          (hP₀N₀_sub_Ball.trans' Finset.subset_union_right) hmem)
      · intro hN_ne; obtain ⟨y, hy⟩ := hN_ne; rcases Finset.mem_image.mp hy with ⟨x, hx, _⟩
        have hsum_ne := hN_avoid ⟨x, hx⟩; intro hδ_negP
        have hN_sum_eq : ∑ x ∈ N, x = ∑ x ∈ N₀, φ x :=
          Finset.sum_image (fun _ _ _ _ h ↦ hφ_inj h)
        have hsum' := hsum_all
        rw [Finset.sum_union hPN_disj, hδ_negP, add_comm (∑ x ∈ P, x) (∑ x ∈ N, x),
          add_assoc, add_neg_cancel, add_zero, hN_sum_eq] at hsum'
        exact hsum_ne hsum'
      · intro _; exact hδ_eq ▸ hδ_not_sumN
      · have hD_zero : D 0 = D₁.image φ := by dsimp [D]; rw [hD₀_zero]
        have hD_last : D ⟨s - 1, Nat.sub_lt hs_pos Nat.one_pos⟩ = D_s.image φ := by
          dsimp [D]; rw [hD₀_last]
        change AddDissociated ((D 0 ∪ D ⟨s - 1, Nat.sub_lt hs_pos Nat.one_pos⟩ ∪
          {∑ j : Fin s, ∑ d ∈ D j, d} : Finset (ZMod k)) : Set (ZMod k))
        rw [hD_zero, hD_last, hδ_eq]
        have hD₁s_diss : AddDissociated ((D₁.image φ ∪ D_s.image φ : Finset (ZMod k)) :
            Set (ZMod k)) := by
          rw [← Finset.image_union]; exact addEquiv_addDissociated_image e
            (hdiss_U.subset (Finset.coe_subset.mpr Finset.subset_union_left))
        exact addDissociated_insert_of_notMem_addSpan hD₁s_diss hδ_not_span
  · have hD_zero : D ⟨0, hs_pos⟩ = D₁.image φ := by dsimp [D]; rw [hD₀_zero]
    have hD_last : D ⟨s - 1, Nat.sub_lt hs_pos Nat.one_pos⟩ = D_s.image φ := by
      dsimp [D]; rw [hD₀_last]
    rw [hD_zero, hD_last] at hmem
    simpa [hδ_eq] using Finset.sum_sub_sum_mem_addSpan
      (Finset.singleton_subset_iff.mpr hmem) (Finset.empty_subset _)

private lemma exists_structureDecomposition_core {k : ℕ} (hk : 2 ≤ k)
    (A : Finset (ZMod k)) (hAne : A.Nonempty) (hA0 : (0 : ZMod k) ∉ A)
    {R : ℝ} (hR16 : 16 ≤ R)
    (hrect : ∀ B : Finset (ZMod k), B.Nonempty → B ⊆ insert (∑ a ∈ A, a) A →
      (B.addDim : ℝ) < 51 * R →
      ∃ u : (ZMod k)ˣ, ∀ b ∈ B,
        (|((u : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / (8 * (#B : ℝ))) :
    ∃ (u : (ZMod k)ˣ) (P N : Finset (ZMod k)) (s : ℕ) (D : Fin s → Finset (ZMod k)),
      StructureDecomposition k A R u P N s D ∧
      (∀ h0 : 0 < s, (∑ j : Fin s, ∑ d ∈ D j, d) ∉
        D ⟨0, h0⟩ ∪ D ⟨s - 1, Nat.sub_lt h0 Nat.one_pos⟩) := by
  have : NeZero k := ⟨by omega⟩
  let m : ℕ := 4 * (Nat.floor R / 4)
  have hm_ge16 : 16 ≤ m := by have hfl : 16 ≤ Nat.floor R := Nat.le_floor hR16; omega
  have hm_le_R : (m : ℝ) ≤ R :=
    (Nat.cast_le.mpr (Nat.mul_div_le (Nat.floor R) 4)).trans (Nat.floor_le (by linarith))
  have hR_half_le_m : R / 2 ≤ (m : ℝ) := by
    have hfl_lt : Nat.floor R < m + 4 := by omega
    have hR_lt : R < (m : ℝ) + 5 := by
      have h1 : R < (Nat.floor R : ℝ) + 1 := Nat.lt_floor_add_one R
      have h2 : (Nat.floor R : ℝ) < (m : ℝ) + 4 := by exact_mod_cast hfl_lt
      linarith
    have hm_real : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge16
    linarith
  by_cases hsmall : A.addDim < 49 * m
  · have hdim_lt : (A.addDim : ℝ) < 51 * R := by
      have h1 : (A.addDim : ℝ) < 49 * (m : ℝ) := by exact_mod_cast hsmall
      nlinarith
    obtain ⟨u, hu⟩ := hrect A hAne (Finset.subset_insert _ _) hdim_lt
    let φ : ZMod k → ZMod k := fun x ↦ (u : ZMod k) * x
    have hφ_inj : Function.Injective φ := unit_mul_injective u
    let P₀ : Finset (ZMod k) := A.filter (fun x ↦ 0 < (φ x).valMinAbs)
    let N₀ : Finset (ZMod k) := A.filter (fun x ↦ (φ x).valMinAbs < 0)
    have hPN₀_disj : Disjoint P₀ N₀ :=
      Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ lt_asymm h1 h2
    have hPN₀_union : P₀ ∪ N₀ = A := by
      ext x; simp only [P₀, N₀, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
      have hφ0 : φ x ≠ 0 :=
        fun h ↦ (fun h0 : x = 0 ↦ hA0 (h0 ▸ hx)) (hφ_inj (h.trans (mul_zero _).symm))
      rcases lt_trichotomy (φ x).valMinAbs 0 with hlt | heq | hgt
      · exact Or.inr ⟨hx, hlt⟩
      · exact absurd heq ((ZMod.valMinAbs_eq_zero _).not.mpr hφ0)
      · exact Or.inl ⟨hx, hgt⟩
    let P : Finset (ZMod k) := P₀.image φ
    let N : Finset (ZMod k) := N₀.image φ
    refine ⟨u, P, N, 0, Fin.elim0, ?_, fun h0 ↦ absurd h0 (Nat.lt_irrefl 0)⟩
    rw [structureDecomposition_iff]
    have hPN_disj : Disjoint P N := Finset.disjoint_left.mpr fun y hyP hyN ↦ by
      rcases Finset.mem_image.mp hyP with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hyN with ⟨x₂, hx₂, hx⟩
      exact Finset.disjoint_left.mp hPN₀_disj hx₁ (hφ_inj hx ▸ hx₂)
    have hPN_union : P ∪ N = A.image φ := by rw [← Finset.image_union, hPN₀_union]
    have hPN_card : #(P ∪ N) = #A := by
      rw [hPN_union, Finset.card_image_of_injective A hφ_inj]
    refine ⟨hPN_disj, fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i, ?_, ?_, ?_, ?_, fun h0 ↦ by omega⟩
    · simp only [Finset.univ_eq_empty, Finset.biUnion_empty, Finset.union_empty]; exact hPN_union
    · intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hxP, rfl⟩
      rcases Finset.mem_filter.mp hxP with ⟨hxA, hxpos⟩
      exact valMinAbs_pos_bound hk hxpos (hPN_card ▸ hAne.card_pos) hPN_card.le (hu x hxA)
    · intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hxN, rfl⟩
      rcases Finset.mem_filter.mp hxN with ⟨hxA, hxneg⟩
      exact valMinAbs_neg_bound hk hxneg (hPN_card ▸ hAne.card_pos) hPN_card.le (hu x hxA)
    · simp; omega
  · exact exists_structureDecomposition_large hk A hA0 hm_le_R hR_half_le_m hm_ge16
      (Nat.le_of_not_lt hsmall) hrect

private lemma exists_p0_sqrt_ge (c : ℝ) (hc : 0 < c) :
    ∃ p₀ : ℕ, 3 ≤ p₀ ∧ ∀ {p : ℕ}, p₀ ≤ p → 16 ≤ c * (Real.log (p : ℝ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (Real.exp ((16 / c) ^ 2))
  refine ⟨max 3 N₀, le_max_left 3 N₀, fun {p} hp ↦ ?_⟩
  have hlog_ge : (16 / c) ^ 2 ≤ Real.log (p : ℝ) := by
    rw [← Real.log_exp ((16 / c) ^ 2)]
    exact Real.log_le_log (Real.exp_pos _)
      (hN₀.trans (by exact_mod_cast le_trans (le_max_right 3 N₀) hp))
  have hsqrt_ge : 16 / c ≤ (Real.log (p : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le hlog_ge
  calc 16 = c * (16 / c) := by field_simp
    _ ≤ c * (Real.log (p : ℝ)) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hsqrt_ge hc.le

/-! ### 3. Main Structure Theorems -/

/-- **Structure Theorem in the `(log p)^{1/2}` regime**: there exist `c₁ > 0` and `p₀ ≥ 2` such
that for every `k ≥ 2` with `p₀ ≤ k.minFac` and every nonempty subset `A ⊆ ZMod k` not
containing `0`, setting `R := c₁ * (Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ)`, there exist
`u : (ZMod k)ˣ`, `P N : Finset (ZMod k)`, `s : ℕ`, and `D : Fin s → Finset (ZMod k)` satisfying
the structural decomposition properties. -/
theorem exists_structureDecomposition_sqrt_log :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ p₀ : ℕ, 2 ≤ p₀ ∧
      ∀ {k : ℕ}, 2 ≤ k → p₀ ≤ k.minFac →
        ∀ A : Finset (ZMod k), A.Nonempty → (0 : ZMod k) ∉ A →
          let R : ℝ := c₁ * (Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ)
          ∃ (u : (ZMod k)ˣ) (P N : Finset (ZMod k)) (s : ℕ) (D : Fin s → Finset (ZMod k)),
            Disjoint P N ∧ (∀ j : Fin s, Disjoint P (D j) ∧ Disjoint N (D j)) ∧
            Pairwise (fun i j : Fin s ↦ Disjoint (D i) (D j)) ∧
            P ∪ N ∪ Finset.univ.biUnion D = A.image (fun x ↦ (u : ZMod k) * x) ∧
            (∀ x ∈ P, 0 < x.valMinAbs ∧ (x.valMinAbs : ℝ) < (k : ℝ) / (4 * (#(P ∪ N) : ℝ))) ∧
            (∀ x ∈ N, -((k : ℝ) / (4 * (#(P ∪ N) : ℝ))) < (x.valMinAbs : ℝ) ∧
              x.valMinAbs < 0) ∧
            |(∑ j : Fin s, ∑ d ∈ D j, d).valMinAbs| * 4 < (k : ℤ) ∧
            (0 < s → (P ∪ N).Nonempty ∧
              (∀ j : Fin s, AddDissociated (D j : Set (ZMod k)) ∧ 4 ∣ #(D j) ∧
                R / 2 ≤ (#(D j) : ℝ) ∧ (#(D j) : ℝ) ≤ R) ∧
              (∀ i j : Fin s, #(D i) = #(D j)) ∧
              (∑ j : Fin s, ∑ d ∈ D j, d) ≠ 0 ∧ -(∑ j : Fin s, ∑ d ∈ D j, d) ∉ P ∧
              -(∑ j : Fin s, ∑ d ∈ D j, d) ∉ N ∧
              (N.Nonempty → (∑ j : Fin s, ∑ d ∈ D j, d) ≠ -∑ x ∈ P, x) ∧
              (P.Nonempty → (∑ j : Fin s, ∑ d ∈ D j, d) ≠ -∑ x ∈ N, x) ∧
              (∀ h0 : 0 < s, AddDissociated ((D ⟨0, h0⟩ ∪ D ⟨s - 1, Nat.sub_lt h0 Nat.one_pos⟩ ∪
                {∑ j : Fin s, ∑ d ∈ D j, d} : Finset (ZMod k)) : Set (ZMod k)))) ∧
            (∀ h0 : 0 < s, (∑ j : Fin s, ∑ d ∈ D j, d) ∉
              D ⟨0, h0⟩ ∪ D ⟨s - 1, Nat.sub_lt h0 Nat.one_pos⟩) := by
  obtain ⟨c_rect, _, h_rect⟩ := rectification_sqrt_log_eight
  let c₁ : ℝ := c_rect / 51; have hc₁_pos : 0 < c₁ := by positivity
  obtain ⟨p₀, hp₀3, hp₀_spec⟩ := exists_p0_sqrt_ge c₁ hc₁_pos
  refine ⟨c₁, hc₁_pos, p₀, by omega, fun {k} hk hp₀ A hAne hA0 ↦ ?_⟩
  obtain ⟨u, P, N, s, D, hSD, hnot⟩ :=
    exists_structureDecomposition_core hk A hAne hA0 (hp₀_spec hp₀) fun B hB _ hdim ↦ by
      have h51 : 51 * (c₁ * (Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ)) =
          c_rect * (Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ) := by dsimp [c₁]; ring
      exact h_rect hk B hB (h51 ▸ hdim)
  have h := (structureDecomposition_iff k A _ u P N s D).mp hSD
  exact ⟨u, P, N, s, D, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, hnot⟩

/-- **Structure Theorem in the `max ((log p)^{1/2}) ((log p) / log |A|)` regime**: there exist
`c₁ > 0` and `p₀ ≥ 2` such that for every `k ≥ 2` with `p₀ ≤ k.minFac` and every nonempty subset
`A ⊆ ZMod k` not containing `0`, setting
`R := c₁ * max ((Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ))
  (Real.log (k.minFac : ℝ) / Real.log (#A : ℝ))`,
there exist `u : (ZMod k)ˣ`, `P N : Finset (ZMod k)`, `s : ℕ`, and `D : Fin s → Finset (ZMod k)`
satisfying the structural decomposition properties. -/
theorem exists_structureDecomposition_max :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ p₀ : ℕ, 2 ≤ p₀ ∧
      ∀ {k : ℕ}, 2 ≤ k → p₀ ≤ k.minFac →
        ∀ A : Finset (ZMod k), A.Nonempty → (0 : ZMod k) ∉ A →
          let R : ℝ := c₁ * max ((Real.log (k.minFac : ℝ)) ^ (1 / 2 : ℝ))
            (Real.log (k.minFac : ℝ) / Real.log (#A : ℝ))
          ∃ (u : (ZMod k)ˣ) (P N : Finset (ZMod k)) (s : ℕ) (D : Fin s → Finset (ZMod k)),
            Disjoint P N ∧ (∀ j : Fin s, Disjoint P (D j) ∧ Disjoint N (D j)) ∧
            Pairwise (fun i j : Fin s ↦ Disjoint (D i) (D j)) ∧
            P ∪ N ∪ Finset.univ.biUnion D = A.image (fun x ↦ (u : ZMod k) * x) ∧
            (∀ x ∈ P, 0 < x.valMinAbs ∧ (x.valMinAbs : ℝ) < (k : ℝ) / (4 * (#(P ∪ N) : ℝ))) ∧
            (∀ x ∈ N, -((k : ℝ) / (4 * (#(P ∪ N) : ℝ))) < (x.valMinAbs : ℝ) ∧
              x.valMinAbs < 0) ∧
            |(∑ j : Fin s, ∑ d ∈ D j, d).valMinAbs| * 4 < (k : ℤ) ∧
            (0 < s → (P ∪ N).Nonempty ∧
              (∀ j : Fin s, AddDissociated (D j : Set (ZMod k)) ∧ 4 ∣ #(D j) ∧
                R / 2 ≤ (#(D j) : ℝ) ∧ (#(D j) : ℝ) ≤ R) ∧
              (∀ i j : Fin s, #(D i) = #(D j)) ∧
              (∑ j : Fin s, ∑ d ∈ D j, d) ≠ 0 ∧ -(∑ j : Fin s, ∑ d ∈ D j, d) ∉ P ∧
              -(∑ j : Fin s, ∑ d ∈ D j, d) ∉ N ∧
              (N.Nonempty → (∑ j : Fin s, ∑ d ∈ D j, d) ≠ -∑ x ∈ P, x) ∧
              (P.Nonempty → (∑ j : Fin s, ∑ d ∈ D j, d) ≠ -∑ x ∈ N, x) ∧
              (∀ h0 : 0 < s, AddDissociated ((D ⟨0, h0⟩ ∪ D ⟨s - 1, Nat.sub_lt h0 Nat.one_pos⟩ ∪
                {∑ j : Fin s, ∑ d ∈ D j, d} : Finset (ZMod k)) : Set (ZMod k)))) ∧
            (∀ h0 : 0 < s, (∑ j : Fin s, ∑ d ∈ D j, d) ∉
              D ⟨0, h0⟩ ∪ D ⟨s - 1, Nat.sub_lt h0 Nat.one_pos⟩) := by
  obtain ⟨c_rect, hc_rect, h_rect⟩ := rectification_max_eight
  let c₁ : ℝ := c_rect / 102; have hc₁_pos : 0 < c₁ := by positivity
  obtain ⟨p₀, hp₀3, hp₀_spec⟩ := exists_p0_sqrt_ge c₁ hc₁_pos
  refine ⟨c₁, hc₁_pos, p₀, by omega, fun {k} hk hp₀ A hAne hA0 ↦ ?_⟩
  let L : ℝ := Real.log (k.minFac : ℝ)
  have hp_ge3 : 3 ≤ k.minFac := le_trans hp₀3 hp₀
  have hL_nonneg : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k.minFac))
  have hsqrt_nonneg : 0 ≤ L ^ (1 / 2 : ℝ) := Real.rpow_nonneg hL_nonneg _
  have hR16 : 16 ≤ c₁ * max (L ^ (1 / 2 : ℝ)) (L / Real.log (#A : ℝ)) :=
    (hp₀_spec hp₀).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hc₁_pos.le)
  have hrect_A : ∀ B : Finset (ZMod k), B.Nonempty → B ⊆ insert (∑ a ∈ A, a) A →
      (B.addDim : ℝ) < 51 * (c₁ * max (L ^ (1 / 2 : ℝ)) (L / Real.log (#A : ℝ))) →
      ∃ u : (ZMod k)ˣ, ∀ b ∈ B,
        (|((u : ZMod k) * b).valMinAbs| : ℝ) < (k : ℝ) / (8 * (#B : ℝ)) := by
    intro B hB hBsub hdim
    have hB_le : #B ≤ #A + 1 := (Finset.card_le_card hBsub).trans (Finset.card_insert_le _ _)
    rcases Nat.eq_or_lt_of_le hAne.card_pos with hA1 | hA2
    · have hdiv0 : L / Real.log (#A : ℝ) = 0 := by simp [← hA1]
      rw [max_eq_left (hdiv0 ▸ hsqrt_nonneg)] at hdim
      have h51 : 51 * (c₁ * L ^ (1 / 2 : ℝ)) = (c_rect / 2) * L ^ (1 / 2 : ℝ) := by
        dsimp [c₁]; ring
      have hle : (c_rect / 2) * L ^ (1 / 2 : ℝ) ≤
          c_rect * max (L ^ (1 / 2 : ℝ)) (L / Real.log ((2 : ℕ) : ℝ)) :=
        (mul_le_mul_of_nonneg_right (by linarith) hsqrt_nonneg).trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hc_rect.le)
      exact h_rect hk (le_refl 2) B hB (by omega) (hdim.trans_le (h51 ▸ hle))
    · let M : ℕ := #A * #A
      have hM2 : 2 ≤ M := by dsimp [M]; nlinarith
      have hBM : #B ≤ M := hB_le.trans (by dsimp [M]; nlinarith)
      have hlogM : Real.log (M : ℝ) = 2 * Real.log (#A : ℝ) := by
        have hcast : (M : ℝ) = (#A : ℝ) * (#A : ℝ) := by push_cast [M]; rfl
        have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hAne.card_pos
        rw [hcast, Real.log_mul hA_pos.ne' hA_pos.ne', two_mul]
      have hmax_le : max (L ^ (1 / 2 : ℝ)) (L / Real.log (#A : ℝ)) ≤
          2 * max (L ^ (1 / 2 : ℝ)) (L / Real.log (M : ℝ)) := by
        rw [hlogM]
        have h1 : L ^ (1 / 2 : ℝ) ≤ 2 * max (L ^ (1 / 2 : ℝ)) (L / (2 * Real.log (#A : ℝ))) :=
          le_trans (le_max_left _ _)
            (le_mul_of_one_le_left (le_max_of_le_left hsqrt_nonneg) (by norm_num))
        have hA_log_pos : (0 : ℝ) < Real.log (#A : ℝ) := Real.log_pos (by exact_mod_cast hA2)
        have h2 : L / Real.log (#A : ℝ) ≤
            2 * max (L ^ (1 / 2 : ℝ)) (L / (2 * Real.log (#A : ℝ))) := by
          rw [show L / Real.log (#A : ℝ) = 2 * (L / (2 * Real.log (#A : ℝ))) by field_simp]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
        exact max_le h1 h2
      have h51 : 51 * (c₁ * max (L ^ (1 / 2 : ℝ)) (L / Real.log (#A : ℝ))) =
          (c_rect / 2) * max (L ^ (1 / 2 : ℝ)) (L / Real.log (#A : ℝ)) := by dsimp [c₁]; ring
      have hle : (c_rect / 2) * max (L ^ (1 / 2 : ℝ)) (L / Real.log (#A : ℝ)) ≤
          c_rect * max (L ^ (1 / 2 : ℝ)) (L / Real.log (M : ℝ)) := by
        calc (c_rect / 2) * max (L ^ (1 / 2 : ℝ)) (L / Real.log (#A : ℝ))
            ≤ (c_rect / 2) * (2 * max (L ^ (1 / 2 : ℝ)) (L / Real.log (M : ℝ))) :=
              mul_le_mul_of_nonneg_left hmax_le (by positivity)
          _ = c_rect * max (L ^ (1 / 2 : ℝ)) (L / Real.log (M : ℝ)) := by ring
      exact h_rect hk hM2 B hB hBM (hdim.trans_le (h51 ▸ hle))
  obtain ⟨u, P, N, s, D, hSD, hnot⟩ :=
    exists_structureDecomposition_core hk A hAne hA0 hR16 hrect_A
  have h := (structureDecomposition_iff k A _ u P N s D).mp hSD
  exact ⟨u, P, N, s, D, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, hnot⟩

/-! ### 4. Concrete Non-Vacuity Witnesses -/

private lemma addDissociated_zmod_witness_pos :
    AddDissociated (({1, 2, 4, 8, 256, 512, 1024, 2048, 4095} :
      Finset (ZMod 131071)) : Set (ZMod 131071)) := by
  rw [addDissociated_iff_forall_coeff]; intro μ hμ hsum
  let S : Finset (ZMod 131071) := {1, 2, 4, 8, 256, 512, 1024, 2048, 4095}
  have hS_val : ∑ x ∈ S, |x.valMinAbs| = 7950 := by decide
  have hlt : ∑ x ∈ S, |(μ x • x).valMinAbs| < (131071 : ℤ) := by
    have hle : ∀ x ∈ S, |(μ x • x).valMinAbs| ≤ |x.valMinAbs| := fun x hx ↦ by
      rcases hμ x hx with h | h | h
      · rw [h, neg_one_zsmul]; exact (ZMod.abs_valMinAbs_eq_abs_valMinAbs.mpr (Or.inr rfl)).le
      all_goals simp [h]
    exact (Finset.sum_le_sum hle).trans_lt (by omega)
  have hz_sum : ∑ x ∈ S, (μ x • x).valMinAbs = 0 :=
    (ZMod.sum_eq_zero_iff_sum_valMinAbs_eq_zero S (fun x ↦ μ x • x) hlt).mp hsum
  have hterm : ∀ x ∈ S, (μ x • x).valMinAbs = μ x * x.valMinAbs := fun x hx ↦ by
    have h2 : |x.valMinAbs| * 2 < (131071 : ℤ) := by
      have hle := Finset.single_le_sum (fun y _ ↦ abs_nonneg y.valMinAbs) hx; omega
    rcases hμ x hx with h | h | h
    · rw [h, neg_one_zsmul, valMinAbs_neg_of_abs_mul_two_lt h2]; ring
    all_goals simp [h]
  rw [Finset.sum_congr rfl hterm] at hz_sum
  have hv : (1 : ZMod 131071).valMinAbs = 1 ∧ (2 : ZMod 131071).valMinAbs = 2 ∧
      (4 : ZMod 131071).valMinAbs = 4 ∧ (8 : ZMod 131071).valMinAbs = 8 ∧
      (256 : ZMod 131071).valMinAbs = 256 ∧ (512 : ZMod 131071).valMinAbs = 512 ∧
      (1024 : ZMod 131071).valMinAbs = 1024 ∧ (2048 : ZMod 131071).valMinAbs = 2048 ∧
      (4095 : ZMod 131071).valMinAbs = 4095 := by decide
  have hlin : μ 1 + 2 * μ 2 + 4 * μ 4 + 8 * μ 8 + 256 * μ 256 + 512 * μ 512 +
      1024 * μ 1024 + 2048 * μ 2048 + 4095 * μ 4095 = 0 := by
    have hS : S = insert 1 (insert 2 (insert 4 (insert 8 (insert 256
        (insert 512 (insert 1024 (insert 2048 {4095}))))))) := rfl
    rw [hS, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2] at hz_sum; linarith
  have hb : ∀ x ∈ S, -1 ≤ μ x ∧ μ x ≤ 1 := fun x hx ↦ by
    rcases hμ x hx with h | h | h <;> rw [h] <;> norm_num
  have := hb 1 (by decide); have := hb 2 (by decide); have := hb 4 (by decide)
  have := hb 8 (by decide); have := hb 256 (by decide); have := hb 512 (by decide)
  have := hb 1024 (by decide); have := hb 2048 (by decide); have := hb 4095 (by decide)
  have hc0 : μ 4095 = 0 := by rcases hμ 4095 (by decide) with h | h | h <;> omega
  have h0 : μ 1 = 0 ∧ μ 2 = 0 ∧ μ 4 = 0 ∧ μ 8 = 0 ∧ μ 256 = 0 ∧ μ 512 = 0 ∧
      μ 1024 = 0 ∧ μ 2048 = 0 ∧ μ 4095 = 0 := by omega
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h0]

/-- **Non-vacuity sanity check**: both the `s = 0` regime (in `ZMod 29 \ {0}`) and the `0 < s`
regime (with `s = 3`, `P.Nonempty`, and `N.Nonempty` in `ZMod 131071 \ {0}`) are inhabited by
concrete non-degenerate subsets. -/
theorem structureDecomposition_nonempty_witnesses :
    (∃ (A : Finset (ZMod 29)) (_ : A ⊆ Finset.univ.erase 0) (_ : A.Nonempty)
        (u : (ZMod 29)ˣ) (P N : Finset (ZMod 29)) (D : Fin 0 → Finset (ZMod 29)),
        P.Nonempty ∧ N.Nonempty ∧ StructureDecomposition 29 A 20 u P N 0 D) ∧
    (∃ (A : Finset (ZMod 131071)) (_ : A ⊆ Finset.univ.erase 0) (_ : A.Nonempty)
        (u : (ZMod 131071)ˣ) (P N : Finset (ZMod 131071)) (D : Fin 3 → Finset (ZMod 131071)),
        P.Nonempty ∧ N.Nonempty ∧ StructureDecomposition 131071 A 6 u P N 3 D) := by
  refine ⟨?_, ?_⟩
  · let A : Finset (ZMod 29) := {1, 2, -1}; let P : Finset (ZMod 29) := {1, 2}
    let N : Finset (ZMod 29) := {-1}; have hPN_card : #(P ∪ N) = 3 := by decide
    refine ⟨A, by decide, by decide, 1, P, N, Fin.elim0, ⟨1, by decide⟩, ⟨-1, by decide⟩, ?_⟩
    rw [structureDecomposition_iff]
    have hv : (1 : ZMod 29).valMinAbs = 1 ∧ (2 : ZMod 29).valMinAbs = 2 ∧
        (-1 : ZMod 29).valMinAbs = -1 := by decide
    refine ⟨by decide, fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i, by decide, ?_, ?_, ?_,
      fun h0 ↦ absurd h0 (Nat.lt_irrefl 0)⟩
    · intro x hx; rw [hPN_card]; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨by decide, by rw [hv.1]; norm_num⟩
      · rw [Finset.mem_singleton.mp hx]; exact ⟨by decide, by rw [hv.2.1]; norm_num⟩
    · intro x hx; rw [hPN_card, Finset.mem_singleton.mp hx]
      exact ⟨by rw [hv.2.2]; norm_num, by decide⟩
    · decide
  · let D₀ : Fin 3 → Finset (ZMod 131071) := ![{1, 2, 4, 8}, {16, 32, 64, 128},
      {256, 512, 1024, 2048}]
    let P : Finset (ZMod 131071) := {4096, 8192}; let N : Finset (ZMod 131071) := {-4096}
    let A : Finset (ZMod 131071) :=
      {1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, -4096}
    refine ⟨A, Finset.subset_erase.mpr ⟨Finset.subset_univ A, by decide⟩, ⟨1, by decide⟩,
      1, P, N, D₀, ⟨4096, by decide⟩, ⟨-4096, by decide⟩, ?_⟩
    rw [structureDecomposition_iff]
    have hδ : ∑ j : Fin 3, ∑ d ∈ D₀ j, d = 4095 := by rw [Fin.sum_univ_three]; decide
    have hPN_card : #(P ∪ N) = 3 := by decide
    have hv : (4096 : ZMod 131071).valMinAbs = 4096 ∧ (8192 : ZMod 131071).valMinAbs = 8192 ∧
        (-4096 : ZMod 131071).valMinAbs = -4096 := by decide
    have hbiU : Finset.univ.biUnion D₀ = {1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048} := by
      rw [Fin.univ_succ]; simp only [Nat.reduceAdd, Fin.isValue, Finset.cons_eq_insert,
        Finset.biUnion_insert]; decide
    refine ⟨by decide, fun j ↦ by fin_cases j <;> decide,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide,
      by rw [hbiU]; decide, ?_, ?_, by rw [hδ]; decide, fun _ ↦ ?_⟩
    · intro x hx; rw [hPN_card]; dsimp [P] at hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨by decide, by rw [hv.1]; norm_num⟩
      · rw [Finset.mem_singleton.mp hx]; exact ⟨by decide, by rw [hv.2.1]; norm_num⟩
    · intro x hx; dsimp [N] at hx; rw [hPN_card, Finset.mem_singleton.mp hx]
      exact ⟨by rw [hv.2.2]; norm_num, by decide⟩
    · refine ⟨⟨4096, by decide⟩, fun j ↦ ?_, fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl,
        by rw [hδ]; decide, by rw [hδ]; decide, by rw [hδ]; decide,
        fun _ ↦ by rw [hδ]; decide, fun _ ↦ by rw [hδ]; decide, fun _ ↦ ?_⟩
      · fin_cases j
        · exact ⟨addDissociated_zmod_witness_pos.subset (Finset.coe_subset.mpr (by decide)),
            by decide, by norm_num; decide, by norm_num; decide⟩
        · have himg : D₀ ⟨1, by decide⟩ = ({1, 2, 4, 8} : Finset (ZMod 131071)).image
              (fun x : ZMod 131071 ↦ 16 * x) := by decide
          let e16 : ZMod 131071 ≃+ ZMod 131071 :=
            { toFun := (16 * ·), invFun := ((8192 : ZMod 131071) * ·),
              left_inv := fun x ↦ by
                dsimp; rw [← mul_assoc, (by decide : (8192 : ZMod 131071) * 16 = 1), one_mul],
              right_inv := fun y ↦ by
                dsimp; rw [← mul_assoc, (by decide : (16 : ZMod 131071) * 8192 = 1), one_mul],
              map_add' := mul_add 16 }
          change D₀ ⟨1, by decide⟩ = ({1, 2, 4, 8} : Finset (ZMod 131071)).image e16 at himg
          refine ⟨?_, by decide, by norm_num; decide, by norm_num; decide⟩
          rw [himg]; exact addEquiv_addDissociated_image e16
            (addDissociated_zmod_witness_pos.subset (Finset.coe_subset.mpr (by decide)))
        · exact ⟨addDissociated_zmod_witness_pos.subset (Finset.coe_subset.mpr (by decide)),
            by decide, by norm_num; decide, by norm_num; decide⟩
      · have heq : (D₀ ⟨0, by decide⟩ ∪ D₀ ⟨3 - 1, by decide⟩ ∪ {4095} : Finset (ZMod 131071)) =
            {1, 2, 4, 8, 256, 512, 1024, 2048, 4095} := by decide
        rw [hδ, heq]; exact addDissociated_zmod_witness_pos
end Papers.arxiv_2602_19989
