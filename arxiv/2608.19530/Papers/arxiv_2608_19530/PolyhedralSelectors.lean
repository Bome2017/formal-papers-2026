module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Kanghui He, Bart De
   Schutter, "On the Value Function of Infinite-Horizon Optimal Control of Piecewise Affine
   Systems", arXiv:2608.19530, https://arxiv.org/abs/2608.19530. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19530.SufficientConditions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polyhedral Set Boolean Closure and Piecewise Affine Selectors

Establishes Boolean closure of polyhedral sets under mixed-polyhedral intersection and set
difference, gluing of piecewise affine (PWA) functions across finite disjoint polyhedral
partitions, and existence of PWA selectors over mixed polyhedra (`[Borrelli et al., Predictive
Control for Linear and Hybrid Systems 2017, Section 9.2]`, `[Borrelli et al., Automatica 2005,
Theorem 3]`).

## Main results

* `Papers.«arxiv-2608.19530».isPolyhedralSet_inter_mixed`: nonempty intersection of a polyhedral
  set with a mixed polyhedron is a polyhedral set.
* `Papers.«arxiv-2608.19530».isPolyhedralSet_sdiff_mixed`: nonempty set difference of a polyhedral
  set and a mixed polyhedron is a polyhedral set.
* `Papers.«arxiv-2608.19530».exists_pwa_selector_of_isMixedPolyhedron`: every feasible mixed
  polyhedron $P \subseteq \mathbb{R}^{n+m}$ over a polyhedral set $S \subseteq \mathbb{R}^n$
  admits a PWA selector $\kappa : \mathbb{R}^n \to \mathbb{R}^m$ on $S$.
* `Papers.«arxiv-2608.19530».exists_pwa_selector_of_fin_mixedPolyhedra`: PWA selector theorem
  for a finite family of mixed polyhedra covering a polyhedral set $S$.

## Source correspondence

* `root.tex`:
  - Section 4.1 (line 326): existence of a PWA optimizer $\kappa^\star(\cdot)$ for parametric
    linear optimization (`[Borrelli et al. 2017, Section 9.2]`).
  - Section 4.2 (line 439): existence of a time-invariant PWA optimal policy $\mu^\star_\infty$
    over polyhedral subsets of $\mathcal{X}_C$ (`[Borrelli et al. 2005, Theorem 3]`,
    `[He et al. 2024, Theorem 1]`).
-/

@[expose] public section

open Set Matrix

namespace Papers.arxiv_2608_19530

/-! ### Boolean Closure of Polyhedral Sets and PWA Gluing -/

theorem isMixedPolyhedron_dotProduct_le_one {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    IsMixedPolyhedron {x : Fin n → ℝ | a ⬝ᵥ x ≤ b} := by
  let A : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ ↦ a
  have heq : {x : Fin n → ℝ | a ⬝ᵥ x ≤ b} =
      {x : Fin n → ℝ | (∀ i : Fin 1, (A *ᵥ x) i ≤ (fun _ : Fin 1 ↦ b) i) ∧
        (∀ j : Fin 0, (0 *ᵥ x) j < (0 : Fin 0 → ℝ) j)} := by
    ext x; simp [A, mulVec]
  rw [heq]
  exact isMixedPolyhedron_of_finite A (fun _ ↦ b) (0 : Matrix (Fin 0) (Fin n) ℝ) 0

theorem isMixedPolyhedron_dotProduct_lt_one {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    IsMixedPolyhedron {x : Fin n → ℝ | a ⬝ᵥ x < b} := by
  let A' : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ ↦ a
  have heq : {x : Fin n → ℝ | a ⬝ᵥ x < b} =
      {x : Fin n → ℝ | (∀ i : Fin 0, (0 *ᵥ x) i ≤ (0 : Fin 0 → ℝ) i) ∧
        (∀ j : Fin 1, (A' *ᵥ x) j < (fun _ : Fin 1 ↦ b) j)} := by
    ext x; simp [A', mulVec]
  rw [heq]
  exact isMixedPolyhedron_of_finite (0 : Matrix (Fin 0) (Fin n) ℝ) 0 A' (fun _ ↦ b)

theorem isPolyhedralSet_of_finset_mixed {n : ℕ} {ι : Type*} (s : Finset ι)
    (C : ι → Set (Fin n → ℝ)) (hC : ∀ i ∈ s, IsMixedPolyhedron (C i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (C i) (C j))
    (hne : (⋃ i ∈ s, C i).Nonempty) :
    IsPolyhedralSet (⋃ i ∈ s, C i) := by
  classical
  let sNe : Finset ι := s.filter fun i ↦ (C i).Nonempty
  have hsNe_ne : sNe.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i, his, hxi⟩ := mem_iUnion₂.mp hx
    exact ⟨i, Finset.mem_filter.mpr ⟨his, ⟨x, hxi⟩⟩⟩
  have hcard : 0 < sNe.card := Finset.card_pos.mpr hsNe_ne
  let e : Fin sNe.card ≃ {i // i ∈ sNe} := (Finset.equivFin sNe).symm
  refine ⟨sNe.card, fun k ↦ C (e k).1, hcard, fun k ↦ ?_, fun k ↦ ?_,
    fun k₁ k₂ hne_k ↦ ?_, ?_⟩
  · exact hC (e k).1 (Finset.mem_filter.mp (e k).2).1
  · exact (Finset.mem_filter.mp (e k).2).2
  · have hk : (e k₁).1 ≠ (e k₂).1 := fun h ↦ hne_k (e.injective (Subtype.ext h))
    exact hdisj (e k₁).1 (Finset.mem_filter.mp (e k₁).2).1
      (e k₂).1 (Finset.mem_filter.mp (e k₂).2).1 hk
  · ext x
    simp only [mem_iUnion, sNe]
    constructor
    · rintro ⟨i, his, hxi⟩
      refine ⟨e.symm ⟨i, Finset.mem_filter.mpr ⟨his, ⟨x, hxi⟩⟩⟩, ?_⟩
      simpa using hxi
    · rintro ⟨k, hxk⟩
      exact ⟨(e k).1, (Finset.mem_filter.mp (e k).2).1, hxk⟩

/-- Disjoint decomposition of the complement of a mixed polyhedron into finitely many mixed
polyhedra. -/
theorem exists_mixedPolyhedron_compl_decomp {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : IsMixedPolyhedron A) :
    ∃ (K : ℕ) (B : Fin K → Set (Fin n → ℝ)),
      (∀ k, IsMixedPolyhedron (B k)) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (B k₁) (B k₂)) ∧
      Aᶜ = ⋃ k, B k := by
  obtain ⟨m₁, m₂, D, d, D', d', hAeq⟩ := isMixedPolyhedron_iff.mp hA
  let half (idx : Fin (m₁ + m₂)) : Set (Fin n → ℝ) :=
    Fin.addCases (m := m₁) (n := m₂)
      (fun i ↦ {x | (D *ᵥ x) i ≤ d i})
      (fun j ↦ {x | (D' *ᵥ x) j < d' j}) idx
  let complHalf (idx : Fin (m₁ + m₂)) : Set (Fin n → ℝ) :=
    Fin.addCases (m := m₁) (n := m₂)
      (fun i ↦ {x | d i < (D *ᵥ x) i})
      (fun j ↦ {x | d' j ≤ (D' *ᵥ x) j}) idx
  have hhalf_poly : ∀ idx, IsMixedPolyhedron (half idx) := by
    intro idx
    refine Fin.addCases (m := m₁) (n := m₂) (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [half, Fin.addCases_left]
      have heq : {x : Fin n → ℝ | (D *ᵥ x) i ≤ d i} = {x | (D i) ⬝ᵥ x ≤ d i} := by
        ext x; simp [mulVec]
      rw [heq]; exact isMixedPolyhedron_dotProduct_le_one (D i) (d i)
    · simp only [half, Fin.addCases_right]
      have heq : {x : Fin n → ℝ | (D' *ᵥ x) j < d' j} = {x | (D' j) ⬝ᵥ x < d' j} := by
        ext x; simp [mulVec]
      rw [heq]; exact isMixedPolyhedron_dotProduct_lt_one (D' j) (d' j)
  have hcompl_poly : ∀ idx, IsMixedPolyhedron (complHalf idx) := by
    intro idx
    refine Fin.addCases (m := m₁) (n := m₂) (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [complHalf, Fin.addCases_left]
      have heq : {x : Fin n → ℝ | d i < (D *ᵥ x) i} = {x | (-D i) ⬝ᵥ x < -d i} := by
        ext x
        simp only [mem_ofPred_eq, mulVec, dotProduct, Pi.neg_apply, neg_mul,
          Finset.sum_neg_distrib]
        exact ⟨fun h ↦ neg_lt_neg h, fun h ↦ neg_lt_neg_iff.mp h⟩
      rw [heq]; exact isMixedPolyhedron_dotProduct_lt_one (-D i) (-d i)
    · simp only [complHalf, Fin.addCases_right]
      have heq : {x : Fin n → ℝ | d' j ≤ (D' *ᵥ x) j} = {x | (-D' j) ⬝ᵥ x ≤ -d' j} := by
        ext x
        simp only [mem_ofPred_eq, mulVec, dotProduct, Pi.neg_apply, neg_mul,
          Finset.sum_neg_distrib]
        exact ⟨fun h ↦ neg_le_neg h, fun h ↦ neg_le_neg_iff.mp h⟩
      rw [heq]; exact isMixedPolyhedron_dotProduct_le_one (-D' j) (-d' j)
  have hcompl_eq : ∀ idx, complHalf idx = (half idx)ᶜ := by
    intro idx
    refine Fin.addCases (m := m₁) (n := m₂) (fun i ↦ ?_) (fun j ↦ ?_) idx
    · ext x; simp [complHalf, half, not_le]
    · ext x; simp [complHalf, half, not_lt]
  let B (k : Fin (m₁ + m₂)) : Set (Fin n → ℝ) :=
    (⋂ r : Fin k.1, half ⟨r.1, lt_trans r.2 k.2⟩) ∩ complHalf k
  refine ⟨m₁ + m₂, B, fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_, ?_⟩
  · have hinter : IsMixedPolyhedron (⋂ r : Fin k.1, half ⟨r.1, lt_trans r.2 k.2⟩) := by
      have hfin : (⋂ r : Fin k.1, half ⟨r.1, lt_trans r.2 k.2⟩) =
          ⋂ r ∈ (Finset.univ : Finset (Fin k.1)), half ⟨r.1, lt_trans r.2 k.2⟩ := by ext x; simp
      rw [hfin]
      have haux : ∀ s : Finset (Fin k.1),
          IsMixedPolyhedron (⋂ r ∈ s, half ⟨r.1, lt_trans r.2 k.2⟩) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using isMixedPolyhedron_univ n
        | @insert a s' _ ih =>
          rw [Finset.set_biInter_insert]
          exact isMixedPolyhedron_inter (hhalf_poly _) ih
      exact haux Finset.univ
    exact isMixedPolyhedron_inter hinter (hcompl_poly k)
  · rw [disjoint_left]
    intro x h1 h2
    have hneq : k₁.1 ≠ k₂.1 := fun h ↦ hne (Fin.ext h)
    rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
    · have hx_in : x ∈ half k₁ := mem_iInter.mp h2.1 ⟨k₁.1, hlt⟩
      have hx_out : x ∈ (half k₁)ᶜ := hcompl_eq k₁ ▸ h1.2
      exact hx_out hx_in
    · exact hneq heq
    · have hx_in : x ∈ half k₂ := mem_iInter.mp h1.1 ⟨k₂.1, hgt⟩
      have hx_out : x ∈ (half k₂)ᶜ := hcompl_eq k₂ ▸ h2.2
      exact hx_out hx_in
  · ext x
    simp only [mem_compl_iff, hAeq, mem_ofPred_eq, mem_iUnion]
    have hA_iff : ((∀ i, (D *ᵥ x) i ≤ d i) ∧ (∀ j, (D' *ᵥ x) j < d' j)) ↔
        ∀ idx : Fin (m₁ + m₂), x ∈ half idx := by
      constructor
      · rintro ⟨h1, h2⟩ idx
        refine Fin.addCases (m := m₁) (n := m₂) (fun i ↦ ?_) (fun j ↦ ?_) idx
        · simpa [half] using h1 i
        · simpa [half] using h2 j
      · intro hall
        exact ⟨fun i ↦ by simpa [half] using hall (Fin.castAdd m₂ i),
          fun j ↦ by simpa [half] using hall (Fin.natAdd m₁ j)⟩
    rw [hA_iff]
    constructor
    · intro hnot
      classical
      have hex : ∃ idx : Fin (m₁ + m₂), x ∉ half idx := not_forall.mp hnot
      have hex_nat : ∃ m : ℕ, ∃ hm : m < m₁ + m₂, x ∉ half ⟨m, hm⟩ :=
        ⟨(Classical.choose hex).1, (Classical.choose hex).2, Classical.choose_spec hex⟩
      let k := Nat.find hex_nat
      obtain ⟨hk_lt, hk_out⟩ := Nat.find_spec hex_nat
      refine ⟨⟨k, hk_lt⟩, mem_iInter.mpr fun r ↦ ?_, (hcompl_eq ⟨k, hk_lt⟩).symm ▸ hk_out⟩
      by_contra hr_out
      have hle := Nat.find_min' hex_nat ⟨lt_trans r.2 hk_lt, hr_out⟩
      exact absurd hle (not_le.mpr r.2)
    · rintro ⟨k, _, hk_out⟩ hall
      rw [hcompl_eq] at hk_out
      exact hk_out (hall k)

/-- Nonempty intersection of a polyhedral set with a mixed polyhedron is a polyhedral set. -/
theorem isPolyhedralSet_inter_mixed {n : ℕ} {S A : Set (Fin n → ℝ)}
    (hS : IsPolyhedralSet S) (hA : IsMixedPolyhedron A) (hne : (S ∩ A).Nonempty) :
    IsPolyhedralSet (S ∩ A) := by
  obtain ⟨N, P, _, hpart⟩ := isPolyhedralSet_iff.mp hS
  have heq : S ∩ A = ⋃ i ∈ (Finset.univ : Finset (Fin N)), (P i ∩ A) := by
    ext x
    simp only [mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨hxS, hxA⟩
      rw [hpart.2.2.2] at hxS
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hxS
      exact ⟨i, Finset.mem_univ i, hxi, hxA⟩
    · rintro ⟨i, _, hxi, hxA⟩
      refine ⟨?_, hxA⟩
      rw [hpart.2.2.2]; exact mem_iUnion.mpr ⟨i, hxi⟩
  rw [heq]
  refine isPolyhedralSet_of_finset_mixed Finset.univ (fun i ↦ P i ∩ A)
    (fun i _ ↦ isMixedPolyhedron_inter (hpart.1 i) hA)
    (fun i _ j _ hij ↦ (hpart.2.2.1 i j hij).mono inter_subset_left inter_subset_left)
    (heq ▸ hne)

/-- Nonempty set difference of a polyhedral set and a mixed polyhedron is a polyhedral set. -/
theorem isPolyhedralSet_sdiff_mixed {n : ℕ} {S A : Set (Fin n → ℝ)}
    (hS : IsPolyhedralSet S) (hA : IsMixedPolyhedron A) (hne : (S \ A).Nonempty) :
    IsPolyhedralSet (S \ A) := by
  obtain ⟨N, P, _, hpartP⟩ := isPolyhedralSet_iff.mp hS
  obtain ⟨K, B, hB_poly, hB_disj, hB_compl⟩ := exists_mixedPolyhedron_compl_decomp hA
  have heq : S \ A = ⋃ p ∈ (Finset.univ : Finset (Fin N × Fin K)), (P p.1 ∩ B p.2) := by
    ext x
    simp only [sdiff_eq, mem_inter_iff, hB_compl, mem_iUnion, Prod.exists]
    constructor
    · rintro ⟨hxS, k, hxk⟩
      rw [hpartP.2.2.2] at hxS
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hxS
      exact ⟨i, k, Finset.mem_univ (i, k), hxi, hxk⟩
    · rintro ⟨i, k, _, hxi, hxk⟩
      refine ⟨?_, ⟨k, hxk⟩⟩
      rw [hpartP.2.2.2]; exact mem_iUnion.mpr ⟨i, hxi⟩
  rw [heq]
  refine isPolyhedralSet_of_finset_mixed (Finset.univ : Finset (Fin N × Fin K))
    (fun p ↦ P p.1 ∩ B p.2)
    (fun p _ ↦ isMixedPolyhedron_inter (hpartP.1 p.1) (hB_poly p.2)) ?_ (heq ▸ hne)
  rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hpq
  by_cases h1 : i₁ = i₂
  · have h2 : j₁ ≠ j₂ := fun h ↦ hpq (Prod.ext h1 h)
    exact (hB_disj j₁ j₂ h2).mono inter_subset_right inter_subset_right
  · exact (hpartP.2.2.1 i₁ i₂ h1).mono inter_subset_left inter_subset_left

/-- Composition of a PWA function on `T` with an affine map `x ↦ E *ᵥ x + d` mapping `S` into
`T` is PWA on `S`. -/
private theorem isPiecewiseAffineOn_comp_affine {n₁ n₂ n₃ : ℕ}
    {f : (Fin n₂ → ℝ) → (Fin n₃ → ℝ)} {T : Set (Fin n₂ → ℝ)}
    (hf : IsPiecewiseAffineOn f T) (E : Matrix (Fin n₂) (Fin n₁) ℝ) (d : Fin n₂ → ℝ)
    {S : Set (Fin n₁ → ℝ)} (hS : IsPolyhedralSet S) (hmap : ∀ x ∈ S, E *ᵥ x + d ∈ T) :
    IsPiecewiseAffineOn (fun x ↦ f (E *ᵥ x + d)) S := by
  classical
  obtain ⟨Nf, Pf, Ef, df, hpartF, haffF⟩ := isPiecewiseAffineOn_iff.mp hf
  obtain ⟨Ns, Ps, hNs, hpartS⟩ := isPolyhedralSet_iff.mp hS
  let preCell (p : Fin Ns × Fin Nf) : Set (Fin n₁ → ℝ) :=
    Ps p.1 ∩ {x | E *ᵥ x + d ∈ Pf p.2}
  let neCells : Finset (Fin Ns × Fin Nf) :=
    Finset.univ.filter fun p ↦ (preCell p).Nonempty
  have hne_pos : 0 < neCells.card := by
    obtain ⟨x₀, hx₀⟩ := hpartS.2.1 ⟨0, hNs⟩
    have hx₀S : x₀ ∈ S := by rw [hpartS.2.2.2]; exact mem_iUnion.mpr ⟨⟨0, hNs⟩, hx₀⟩
    have hx₀T := hmap x₀ hx₀S
    rw [hpartF.2.2.2.2] at hx₀T
    obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hx₀T
    let idx0 : Fin Ns × Fin Nf := (⟨0, hNs⟩, j₀)
    exact Finset.card_pos.mpr ⟨idx0, Finset.mem_filter.mpr ⟨Finset.mem_univ idx0, ⟨x₀, hx₀, hj₀⟩⟩⟩
  let e : Fin neCells.card ≃ {p // p ∈ neCells} := (Finset.equivFin neCells).symm
  refine ⟨neCells.card, fun idx ↦ preCell (e idx).1,
    fun idx ↦ Ef (e idx).1.2 * E,
    fun idx ↦ Ef (e idx).1.2 *ᵥ d + df (e idx).1.2,
    ⟨hne_pos, fun idx ↦ isMixedPolyhedron_inter (hpartS.1 _)
      (isMixedPolyhedron_preimage_affine (hpartF.2.1 _) E d),
      fun idx ↦ (Finset.mem_filter.mp (e idx).2).2,
      fun idx₁ idx₂ hne ↦ ?_, ?_⟩,
    fun idx x hx ↦ ?_⟩
  · have hp : (e idx₁).1 ≠ (e idx₂).1 := fun h ↦ hne (e.injective (Subtype.ext h))
    by_cases h1 : (e idx₁).1.1 = (e idx₂).1.1
    · have h2 : (e idx₁).1.2 ≠ (e idx₂).1.2 := fun h ↦ hp (Prod.ext h1 h)
      exact ((hpartF.2.2.2.1 _ _ h2).preimage (fun x ↦ E *ᵥ x + d)).mono
        (fun x hx ↦ hx.2) (fun x hx ↦ hx.2)
    · exact (hpartS.2.2.1 _ _ h1).mono inter_subset_left inter_subset_left
  · ext x
    simp only [mem_iUnion, preCell, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hxS
      have hx1 := hxS; rw [hpartS.2.2.2] at hx1; obtain ⟨i, hxi⟩ := mem_iUnion.mp hx1
      have hx2 := hmap x hxS; rw [hpartF.2.2.2.2] at hx2; obtain ⟨j, hxj⟩ := mem_iUnion.mp hx2
      refine ⟨e.symm ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxi, hxj⟩⟩⟩, ?_⟩
      simpa using And.intro hxi hxj
    · rintro ⟨idx, hx1, _⟩
      rw [hpartS.2.2.2]; exact mem_iUnion.mpr ⟨(e idx).1.1, hx1⟩
  · dsimp only
    rw [haffF (e idx).1.2 (E *ᵥ x + d) hx.2, mulVec_add, ← mulVec_mulVec, add_assoc]

/-- Gluing PWA functions defined on a finite pairwise-disjoint family of polyhedral sets. -/
theorem isPiecewiseAffineOn_glue_finset {n m : ℕ} {ι : Type*} (s : Finset ι)
    (S : ι → Set (Fin n → ℝ)) (f : ι → (Fin n → ℝ) → (Fin m → ℝ))
    (_hS : ∀ i ∈ s, IsPolyhedralSet (S i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j))
    (hf : ∀ i ∈ s, IsPiecewiseAffineOn (f i) (S i))
    (hne : (⋃ i ∈ s, S i).Nonempty) :
    ∃ g : (Fin n → ℝ) → (Fin m → ℝ),
      IsPiecewiseAffineOn g (⋃ i ∈ s, S i) ∧
      ∀ i ∈ s, ∀ x ∈ S i, g x = f i x := by
  classical
  let g (x : Fin n → ℝ) : Fin m → ℝ :=
    if h : ∃ i ∈ s, x ∈ S i then f (Classical.choose h) x else 0
  have hg_eq : ∀ i ∈ s, ∀ x ∈ S i, g x = f i x := by
    intro i his x hxi
    have hex : ∃ j ∈ s, x ∈ S j := ⟨i, his, hxi⟩
    dsimp [g]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨hjs, hxj⟩ := Classical.choose_spec hex
    have hij : Classical.choose hex = i := by
      by_contra hne_ij
      exact disjoint_left.mp (hdisj _ hjs _ his hne_ij) hxj hxi
    rw [hij]
  refine ⟨g, ?_, hg_eq⟩
  have hcell : ∀ i ∈ s, ∃ (N : ℕ) (P : Fin N → Set (Fin n → ℝ))
      (E : Fin N → Matrix (Fin m) (Fin n) ℝ) (d : Fin N → (Fin m → ℝ)),
      IsPolyhedralPartition P (S i) ∧ ∀ c, ∀ x ∈ P c, f i x = E c *ᵥ x + d c :=
    fun i his ↦ isPiecewiseAffineOn_iff.mp (hf i his)
  let NOf (p : {i // i ∈ s}) : ℕ := Classical.choose (hcell p.1 p.2)
  let POf (p : {i // i ∈ s}) : Fin (NOf p) → Set (Fin n → ℝ) :=
    Classical.choose (Classical.choose_spec (hcell p.1 p.2))
  let EOf (p : {i // i ∈ s}) : Fin (NOf p) → Matrix (Fin m) (Fin n) ℝ :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hcell p.1 p.2)))
  let dOf (p : {i // i ∈ s}) : Fin (NOf p) → (Fin m → ℝ) :=
    Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcell p.1 p.2))))
  have hpartOf (p : {i // i ∈ s}) : IsPolyhedralPartition (POf p) (S p.1) :=
    (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcell p.1 p.2))))).1
  have haffOf (p : {i // i ∈ s}) : ∀ c, ∀ x ∈ POf p c, f p.1 x = EOf p c *ᵥ x + dOf p c :=
    (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcell p.1 p.2))))).2
  let allIdx := Finset.univ (α := Σ p : {i // i ∈ s}, Fin (NOf p))
  have hall_ne : allIdx.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨i₀, hi₀s, hxi₀⟩ := mem_iUnion₂.mp hx₀
    let p₀ : {i // i ∈ s} := ⟨i₀, hi₀s⟩
    have hxi₀' : x₀ ∈ ⋃ c, POf p₀ c := by rwa [← (hpartOf p₀).2.2.2.2]
    obtain ⟨c₀, hxc₀⟩ := mem_iUnion.mp hxi₀'
    exact ⟨⟨p₀, c₀⟩, Finset.mem_univ _⟩
  have hcard_pos : 0 < allIdx.card := Finset.card_pos.mpr hall_ne
  let e : Fin allIdx.card ≃ {p // p ∈ allIdx} := (Finset.equivFin allIdx).symm
  refine ⟨allIdx.card, fun k ↦ POf (e k).1.1 (e k).1.2, fun k ↦ EOf (e k).1.1 (e k).1.2,
    fun k ↦ dOf (e k).1.1 (e k).1.2,
    ⟨hcard_pos, fun k ↦ (hpartOf (e k).1.1).2.1 (e k).1.2,
      fun k ↦ (hpartOf (e k).1.1).2.2.1 (e k).1.2,
      fun k₁ k₂ hne_k ↦ ?_, ?_⟩,
    fun k x hxk ↦ ?_⟩
  · have hk : (e k₁).1 ≠ (e k₂).1 := fun h ↦ hne_k (e.injective (Subtype.ext h))
    by_cases hp : (e k₁).1.1 = (e k₂).1.1
    · rcases h1 : (e k₁).1 with ⟨p₁, c₁⟩
      rcases h2 : (e k₂).1 with ⟨p₂, c₂⟩
      rw [h1, h2] at hp hk
      dsimp at hp
      subst hp
      have hc : c₁ ≠ c₂ := fun h ↦ hk (by subst h; rfl)
      have hdisj_c := (hpartOf p₁).2.2.2.1 c₁ c₂ hc
      dsimp only
      rw [h1, h2]
      exact hdisj_c
    · have hne_i : (e k₁).1.1.1 ≠ (e k₂).1.1.1 := fun h ↦ hp (Subtype.ext h)
      have hsub1 : POf (e k₁).1.1 (e k₁).1.2 ⊆ S (e k₁).1.1.1 := by
        rw [(hpartOf (e k₁).1.1).2.2.2.2]; exact subset_iUnion _ (e k₁).1.2
      have hsub2 : POf (e k₂).1.1 (e k₂).1.2 ⊆ S (e k₂).1.1.1 := by
        rw [(hpartOf (e k₂).1.1).2.2.2.2]; exact subset_iUnion _ (e k₂).1.2
      exact (hdisj _ (e k₁).1.1.2 _ (e k₂).1.1.2 hne_i).mono hsub1 hsub2
  · ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, his, hxi⟩
      let p : {i // i ∈ s} := ⟨i, his⟩
      rw [(hpartOf p).2.2.2.2] at hxi
      obtain ⟨c, hxc⟩ := mem_iUnion.mp hxi
      refine ⟨e.symm ⟨⟨p, c⟩, Finset.mem_univ _⟩, ?_⟩
      rw [Equiv.apply_symm_apply]
      exact hxc
    · rintro ⟨k, hxk⟩
      refine ⟨(e k).1.1.1, (e k).1.1.2, ?_⟩
      rw [(hpartOf (e k).1.1).2.2.2.2]; exact mem_iUnion.mpr ⟨(e k).1.2, hxk⟩
  · have hxi : x ∈ S (e k).1.1.1 := by
      rw [(hpartOf (e k).1.1).2.2.2.2]; exact mem_iUnion.mpr ⟨(e k).1.2, hxk⟩
    rw [hg_eq (e k).1.1.1 (e k).1.1.2 x hxi]
    exact haffOf (e k).1.1 (e k).1.2 x hxk

/-! ### PWA Selectors over Mixed Polyhedra -/

private theorem isPiecewiseAffineOn_finsetSup {n : ℕ} {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) {S : Set (Fin n → ℝ)}
    (f : ι → (Fin n → ℝ) → ℝ)
    (hf : ∀ i ∈ s, IsPiecewiseAffineOn (fun x ↦ ![f i x]) S) :
    IsPiecewiseAffineOn (fun x ↦ ![s.sup' hs (fun i ↦ f i x)]) S := by
  classical
  let e : Fin s.card ≃ {i // i ∈ s} := (Finset.equivFin s).symm
  have hcard : 0 < s.card := Finset.card_pos.mpr hs
  have hneg : IsPiecewiseAffineOn
      (fun x ↦ ![Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hcard))
        fun idx : Fin s.card ↦ -(f (e idx).1 x)]) S := by
    refine isPiecewiseAffineOn_finsetInf (f := fun idx x ↦ ![-(f (e idx).1 x)]) hcard fun idx ↦ ?_
    exact (isPiecewiseAffineOn_neg_scalar (hf (e idx).1 (e idx).2)).congr fun x _ ↦ by
      ext r; fin_cases r; simp
  refine (isPiecewiseAffineOn_neg_scalar hneg).congr fun x _ ↦ ?_
  ext r; fin_cases r
  simp only [Matrix.cons_val_fin_one]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i his
    have hle := Finset.inf'_le (fun idx : Fin s.card ↦ -(f (e idx).1 x))
      (Finset.mem_univ (e.symm ⟨i, his⟩))
    simp only [Equiv.apply_symm_apply] at hle
    linarith
  · rw [neg_le]
    refine Finset.le_inf' _ _ fun idx _ ↦ ?_
    have hle := Finset.le_sup' (fun i ↦ f i x) (e idx).2
    linarith

private theorem isPiecewiseAffineOn_min2 {n : ℕ} {S : Set (Fin n → ℝ)}
    {f g : (Fin n → ℝ) → ℝ}
    (hf : IsPiecewiseAffineOn (fun x ↦ ![f x]) S)
    (hg : IsPiecewiseAffineOn (fun x ↦ ![g x]) S) :
    IsPiecewiseAffineOn (fun x ↦ ![min (f x) (g x)]) S := by
  let pair : Fin 2 → (Fin n → ℝ) → (Fin 1 → ℝ) :=
    ![fun x ↦ ![f x], fun x ↦ ![g x]]
  have hpair : ∀ i : Fin 2, IsPiecewiseAffineOn (pair i) S := by
    intro i; fin_cases i <;> assumption
  refine (isPiecewiseAffineOn_finsetInf (by omega : 0 < 2) hpair).congr fun x _ ↦ ?_
  ext r; fin_cases r
  simp only [Matrix.cons_val_fin_one]
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  · refine le_min ?_ ?_
    · exact Finset.inf'_le (fun i : Fin 2 ↦ pair i x 0) (Finset.mem_univ 0)
    · exact Finset.inf'_le (fun i : Fin 2 ↦ pair i x 0) (Finset.mem_univ 1)

private theorem isPiecewiseAffineOn_max2 {n : ℕ} {S : Set (Fin n → ℝ)}
    {f g : (Fin n → ℝ) → ℝ}
    (hf : IsPiecewiseAffineOn (fun x ↦ ![f x]) S)
    (hg : IsPiecewiseAffineOn (fun x ↦ ![g x]) S) :
    IsPiecewiseAffineOn (fun x ↦ ![max (f x) (g x)]) S := by
  refine (isPiecewiseAffineOn_neg_scalar
    (isPiecewiseAffineOn_min2 (isPiecewiseAffineOn_neg_scalar hf)
      (isPiecewiseAffineOn_neg_scalar hg))).congr fun x _ ↦ ?_
  ext r; fin_cases r
  simp only [Matrix.cons_val_fin_one]
  simp [min_neg_neg]

private theorem isPiecewiseAffineOn_scale_add_const {n : ℕ} {S : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : IsPiecewiseAffineOn (fun x ↦ ![f x]) S) (c d : ℝ) :
    IsPiecewiseAffineOn (fun x ↦ ![c * f x + d]) S := by
  obtain ⟨N, P, E, b, hpart, haff⟩ := isPiecewiseAffineOn_iff.mp hf
  refine ⟨N, P, fun i ↦ c • E i, fun i ↦ ![c * b i 0 + d], hpart, fun i x hx ↦ ?_⟩
  ext r; fin_cases r
  have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
  rw [h0]
  have hfx := congr_fun (haff i x hx) 0
  simp only [Matrix.cons_val_fin_one, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hfx ⊢
  rw [hfx]
  ring

private theorem isPiecewiseAffineOn_finsetInf_scalar {n : ℕ} {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) {S : Set (Fin n → ℝ)}
    (f : ι → (Fin n → ℝ) → ℝ)
    (hf : ∀ i ∈ s, IsPiecewiseAffineOn (fun x ↦ ![f i x]) S) :
    IsPiecewiseAffineOn (fun x ↦ ![s.inf' hs (fun i ↦ f i x)]) S := by
  refine (isPiecewiseAffineOn_neg_scalar
    (isPiecewiseAffineOn_finsetSup s hs (fun i x ↦ -f i x) fun i hi ↦
      isPiecewiseAffineOn_neg_scalar (hf i hi))).congr fun x _ ↦ ?_
  ext r; fin_cases r
  simp only [Matrix.cons_val_fin_one]
  apply le_antisymm
  · rw [le_neg, Finset.sup'_le_iff]
    intro i hi
    have hle := Finset.inf'_le (f := fun i' ↦ f i' x) hi
    linarith
  · refine Finset.le_inf' hs (fun i ↦ f i x) fun i hi ↦ ?_
    have hle := Finset.le_sup' (f := fun j ↦ -f j x) hi
    exact neg_le.mp hle

/-- 1-variable scalar PWA selector over a mixed polyhedron in `Fin (n + 1) → ℝ`. -/
private theorem exists_scalar_pwa_selector {n k₁ k₂ : ℕ}
    (D : Matrix (Fin k₁) (Fin (n + 1)) ℝ) (d : Fin k₁ → ℝ)
    (D' : Matrix (Fin k₂) (Fin (n + 1)) ℝ) (d' : Fin k₂ → ℝ)
    {S : Set (Fin n → ℝ)} (hS : IsPolyhedralSet S)
    (hex : ∀ x ∈ S, ∃ t : ℝ,
      (∀ i, (D *ᵥ Fin.snoc x t) i ≤ d i) ∧ (∀ j, (D' *ᵥ Fin.snoc x t) j < d' j)) :
    ∃ f : (Fin n → ℝ) → ℝ,
      IsPiecewiseAffineOn (fun x ↦ ![f x]) S ∧
      ∀ x ∈ S,
        (∀ i, (D *ᵥ Fin.snoc x (f x)) i ≤ d i) ∧ (∀ j, (D' *ᵥ Fin.snoc x (f x)) j < d' j) := by
  let posLe : Finset (Fin k₁) := Finset.univ.filter fun i ↦ 0 < D i (Fin.last n)
  let negLe : Finset (Fin k₁) := Finset.univ.filter fun i ↦ D i (Fin.last n) < 0
  let posLt : Finset (Fin k₂) := Finset.univ.filter fun j ↦ 0 < D' j (Fin.last n)
  let negLt : Finset (Fin k₂) := Finset.univ.filter fun j ↦ D' j (Fin.last n) < 0
  let ubLe (i : Fin k₁) (x : Fin n → ℝ) : ℝ :=
    (d i - ∑ a : Fin n, D i a.castSucc * x a) / D i (Fin.last n)
  let ubLt (j : Fin k₂) (x : Fin n → ℝ) : ℝ :=
    (d' j - ∑ a : Fin n, D' j a.castSucc * x a) / D' j (Fin.last n)
  let lbLe (i : Fin k₁) (x : Fin n → ℝ) : ℝ :=
    (d i - ∑ a : Fin n, D i a.castSucc * x a) / D i (Fin.last n)
  let lbLt (j : Fin k₂) (x : Fin n → ℝ) : ℝ :=
    (d' j - ∑ a : Fin n, D' j a.castSucc * x a) / D' j (Fin.last n)
  have haff_quot : ∀ (row : Fin n → ℝ) (rhs denom : ℝ),
      IsPiecewiseAffineOn (fun x ↦ ![(rhs - ∑ a : Fin n, row a * x a) / denom]) S := by
    intro row rhs denom
    let E : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ a ↦ -row a / denom
    let b : Fin 1 → ℝ := ![rhs / denom]
    refine (isPiecewiseAffineOn_affine E b hS).congr fun x _ ↦ ?_
    ext r; fin_cases r
    simp only [E, b, mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, Matrix.cons_val_fin_one]
    have hsum : (∑ i : Fin n, (-row i / denom) * x i) =
        -(∑ a : Fin n, row a * x a) / denom := by
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hsum]
    ring
  let U (x : Fin n → ℝ) : ℝ :=
    if h₁ : posLe.Nonempty then
      if h₂ : posLt.Nonempty then
        min (posLe.inf' h₁ fun i ↦ ubLe i x) (posLt.inf' h₂ fun j ↦ ubLt j x)
      else posLe.inf' h₁ fun i ↦ ubLe i x
    else
      if h₂ : posLt.Nonempty then posLt.inf' h₂ fun j ↦ ubLt j x else 0
  let L (x : Fin n → ℝ) : ℝ :=
    if h₁ : negLe.Nonempty then
      if h₂ : negLt.Nonempty then
        max (negLe.sup' h₁ fun i ↦ lbLe i x) (negLt.sup' h₂ fun j ↦ lbLt j x)
      else negLe.sup' h₁ fun i ↦ lbLe i x
    else
      if h₂ : negLt.Nonempty then negLt.sup' h₂ fun j ↦ lbLt j x else 0
  have hzero_pwa : IsPiecewiseAffineOn (fun _ : Fin n → ℝ ↦ ![0]) S :=
    (isPiecewiseAffineOn_affine 0 0 hS).congr fun _ _ ↦ by ext r; fin_cases r; simp
  have hU_pwa : IsPiecewiseAffineOn (fun x ↦ ![U x]) S := by
    dsimp [U]
    split_ifs with h₁ h₂ h₃
    · exact isPiecewiseAffineOn_min2
        (isPiecewiseAffineOn_finsetInf_scalar posLe h₁ ubLe fun i _ ↦ haff_quot _ _ _)
        (isPiecewiseAffineOn_finsetInf_scalar posLt h₂ ubLt fun j _ ↦ haff_quot _ _ _)
    · exact isPiecewiseAffineOn_finsetInf_scalar posLe h₁ ubLe fun i _ ↦ haff_quot _ _ _
    · exact isPiecewiseAffineOn_finsetInf_scalar posLt h₃ ubLt fun j _ ↦ haff_quot _ _ _
    · exact hzero_pwa
  have hL_pwa : IsPiecewiseAffineOn (fun x ↦ ![L x]) S := by
    dsimp [L]
    split_ifs with h₁ h₂ h₃
    · exact isPiecewiseAffineOn_max2
        (isPiecewiseAffineOn_finsetSup negLe h₁ lbLe fun i _ ↦ haff_quot _ _ _)
        (isPiecewiseAffineOn_finsetSup negLt h₂ lbLt fun j _ ↦ haff_quot _ _ _)
    · exact isPiecewiseAffineOn_finsetSup negLe h₁ lbLe fun i _ ↦ haff_quot _ _ _
    · exact isPiecewiseAffineOn_finsetSup negLt h₃ lbLt fun j _ ↦ haff_quot _ _ _
    · exact hzero_pwa
  let hasUB : Prop := posLe.Nonempty ∨ posLt.Nonempty
  let hasLB : Prop := negLe.Nonempty ∨ negLt.Nonempty
  let f (x : Fin n → ℝ) : ℝ :=
    if hasUB ∧ hasLB then
      (1 / 2 : ℝ) * (L x + U x) + 0
    else if hasUB then
      1 * U x + (-1)
    else if hasLB then
      1 * L x + 1
    else
      0
  have hf_pwa : IsPiecewiseAffineOn (fun x ↦ ![f x]) S := by
    dsimp [f]
    split_ifs
    · exact isPiecewiseAffineOn_scale_add_const (isPiecewiseAffineOn_add_scalar hL_pwa hU_pwa) _ _
    · exact isPiecewiseAffineOn_scale_add_const hU_pwa _ _
    · exact isPiecewiseAffineOn_scale_add_const hL_pwa _ _
    · exact hzero_pwa
  refine ⟨f, hf_pwa, fun x hx ↦ ?_⟩
  obtain ⟨t, htLe, htLt⟩ := hex x hx
  have hD_apply : ∀ (i : Fin k₁) (s : ℝ),
      (D *ᵥ Fin.snoc x s) i = (∑ a : Fin n, D i a.castSucc * x a) + D i (Fin.last n) * s := by
    intro i s; simp only [mulVec, dotProduct]; rw [Fin.sum_univ_castSucc]; simp
  have hD'_apply : ∀ (j : Fin k₂) (s : ℝ),
      (D' *ᵥ Fin.snoc x s) j = (∑ a : Fin n, D' j a.castSucc * x a) + D' j (Fin.last n) * s := by
    intro j s; simp only [mulVec, dotProduct]; rw [Fin.sum_univ_castSucc]; simp
  have ht_le_U : hasUB → t ≤ U x := by
    intro hpos
    dsimp [U]
    split_ifs with h₁ h₂ h₃
    · refine le_min (Finset.le_inf' _ _ fun i hi ↦ ?_) (Finset.le_inf' _ _ fun j hj ↦ ?_)
      · have hpos_i : 0 < D i (Fin.last n) := (Finset.mem_filter.mp hi).2
        rw [le_div_iff₀ hpos_i]
        have h := htLe i; rw [hD_apply] at h; linarith
      · have hpos_j : 0 < D' j (Fin.last n) := (Finset.mem_filter.mp hj).2
        rw [le_div_iff₀ hpos_j]
        have h := htLt j; rw [hD'_apply] at h; linarith
    · refine Finset.le_inf' _ _ fun i hi ↦ ?_
      have hpos_i : 0 < D i (Fin.last n) := (Finset.mem_filter.mp hi).2
      rw [le_div_iff₀ hpos_i]
      have h := htLe i; rw [hD_apply] at h; linarith
    · refine Finset.le_inf' _ _ fun j hj ↦ ?_
      have hpos_j : 0 < D' j (Fin.last n) := (Finset.mem_filter.mp hj).2
      rw [le_div_iff₀ hpos_j]
      have h := htLt j; rw [hD'_apply] at h; linarith
    · exfalso; rcases hpos with h | h <;> [exact h₁ h; exact h₃ h]
  have hL_le_t : hasLB → L x ≤ t := by
    intro hneg
    dsimp [L]
    split_ifs with h₁ h₂ h₃
    · refine max_le (Finset.sup'_le _ _ fun i hi ↦ ?_) (Finset.sup'_le _ _ fun j hj ↦ ?_)
      · have hneg_i : D i (Fin.last n) < 0 := (Finset.mem_filter.mp hi).2
        rw [div_le_iff_of_neg hneg_i]
        have h := htLe i; rw [hD_apply] at h; linarith
      · have hneg_j : D' j (Fin.last n) < 0 := (Finset.mem_filter.mp hj).2
        rw [div_le_iff_of_neg hneg_j]
        have h := htLt j; rw [hD'_apply] at h; linarith
    · refine Finset.sup'_le _ _ fun i hi ↦ ?_
      have hneg_i : D i (Fin.last n) < 0 := (Finset.mem_filter.mp hi).2
      rw [div_le_iff_of_neg hneg_i]
      have h := htLe i; rw [hD_apply] at h; linarith
    · refine Finset.sup'_le _ _ fun j hj ↦ ?_
      have hneg_j : D' j (Fin.last n) < 0 := (Finset.mem_filter.mp hj).2
      rw [div_le_iff_of_neg hneg_j]
      have h := htLt j; rw [hD'_apply] at h; linarith
    · exfalso; rcases hneg with h | h <;> [exact h₁ h; exact h₃ h]
  have hf_le_U : hasUB → f x ≤ U x := by
    intro hpos
    by_cases hneg : hasLB
    · simp only [f, hpos, hneg, and_self, ↓reduceIte]
      have h1 := ht_le_U hpos; have h2 := hL_le_t hneg; linarith
    · simp only [f, hpos, hneg, and_false, ↓reduceIte]
      linarith
  have hf_ge_L : hasLB → L x ≤ f x := by
    intro hneg
    by_cases hpos : hasUB
    · simp only [f, hpos, hneg, and_self, ↓reduceIte]
      have h1 := ht_le_U hpos; have h2 := hL_le_t hneg; linarith
    · simp only [f, hpos, hneg, false_and, ↓reduceIte]
      linarith
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [hD_apply]
    rcases lt_trichotomy (D i (Fin.last n)) 0 with hneg | hzero | hpos
    · have hi : i ∈ negLe := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneg⟩
      have hneg_ne : hasLB := Or.inl ⟨i, hi⟩
      have hL_ge : lbLe i x ≤ L x := by
        dsimp [L]
        split_ifs with h₁ h₂ h₃
        · exact le_trans (Finset.le_sup' (fun i' ↦ lbLe i' x) hi) (le_max_left _ _)
        · exact Finset.le_sup' (fun i' ↦ lbLe i' x) hi
        · exfalso; exact h₁ ⟨i, hi⟩
        · exfalso; exact h₁ ⟨i, hi⟩
      have hdiv : lbLe i x ≤ f x := le_trans hL_ge (hf_ge_L hneg_ne)
      have hmul := (div_le_iff_of_neg hneg).mp hdiv
      linarith
    · rw [hzero, zero_mul, add_zero]
      have h := htLe i; rw [hD_apply, hzero, zero_mul, add_zero] at h; exact h
    · have hi : i ∈ posLe := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
      have hpos_ne : hasUB := Or.inl ⟨i, hi⟩
      have hU_le : U x ≤ ubLe i x := by
        dsimp [U]
        split_ifs with h₁ h₂ h₃
        · exact le_trans (min_le_left _ _) (Finset.inf'_le (fun i' ↦ ubLe i' x) hi)
        · exact Finset.inf'_le (fun i' ↦ ubLe i' x) hi
        · exfalso; exact h₁ ⟨i, hi⟩
        · exfalso; exact h₁ ⟨i, hi⟩
      have hdiv : f x ≤ (d i - ∑ a : Fin n, D i a.castSucc * x a) / D i (Fin.last n) :=
        le_trans (hf_le_U hpos_ne) hU_le
      have hmul := (le_div_iff₀ hpos).mp hdiv
      linarith
  · rw [hD'_apply]
    rcases lt_trichotomy (D' j (Fin.last n)) 0 with hneg | hzero | hpos
    · have hj : j ∈ negLt := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneg⟩
      have hneg_ne : hasLB := Or.inr ⟨j, hj⟩
      have hL_ge : lbLt j x ≤ L x := by
        dsimp [L]
        split_ifs with h₁ h₂ h₃
        · exact le_trans (Finset.le_sup' (fun j' ↦ lbLt j' x) hj) (le_max_right _ _)
        · exfalso; exact h₂ ⟨j, hj⟩
        · exact Finset.le_sup' (fun j' ↦ lbLt j' x) hj
        · exfalso; exact h₃ ⟨j, hj⟩
      have hlt_t : lbLt j x < t := by
        rw [div_lt_iff_of_neg hneg]
        have h := htLt j; rw [hD'_apply] at h; linarith
      have hlt_f : lbLt j x < f x := by
        by_cases hpos : hasUB
        · simp only [f, hpos, hneg_ne, and_self, ↓reduceIte]
          have ht_U := ht_le_U hpos
          linarith
        · simp only [f, hpos, hneg_ne, false_and, ↓reduceIte]
          linarith
      have hmul := (div_lt_iff_of_neg hneg).mp hlt_f
      linarith
    · rw [hzero, zero_mul, add_zero]
      have h := htLt j; rw [hD'_apply, hzero, zero_mul, add_zero] at h; exact h
    · have hj : j ∈ posLt := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩
      have hpos_ne : hasUB := Or.inr ⟨j, hj⟩
      have hU_le : U x ≤ ubLt j x := by
        dsimp [U]
        split_ifs with h₁ h₂ h₃
        · exact le_trans (min_le_right _ _) (Finset.inf'_le (fun j' ↦ ubLt j' x) hj)
        · exfalso; exact h₂ ⟨j, hj⟩
        · exact Finset.inf'_le (fun j' ↦ ubLt j' x) hj
        · exfalso; exact h₃ ⟨j, hj⟩
      have ht_lt : t < ubLt j x := by
        rw [lt_div_iff₀ hpos]
        have h := htLt j; rw [hD'_apply] at h; linarith
      have hf_lt : f x < ubLt j x := by
        by_cases hneg : hasLB
        · simp only [f, hpos_ne, hneg, and_self, ↓reduceIte]
          have hL_t := hL_le_t hneg
          linarith
        · simp only [f, hpos_ne, hneg, and_false, ↓reduceIte]
          linarith
      have hmul := (lt_div_iff₀ hpos).mp hf_lt
      linarith

/-- Every feasible mixed polyhedron $P \subseteq \mathbb{R}^{n+m}$ over a polyhedral set
$S \subseteq \mathbb{R}^n$ admits a PWA selector $\kappa : \mathbb{R}^n \to \mathbb{R}^m$ on $S$
(`[Borrelli et al., Predictive Control for Linear and Hybrid Systems 2017, Section 9.2]`). -/
theorem exists_pwa_selector_of_isMixedPolyhedron {n m : ℕ}
    {P : Set (Fin (n + m) → ℝ)} (hP : IsMixedPolyhedron P)
    {S : Set (Fin n → ℝ)} (hS : IsPolyhedralSet S)
    (hex : ∀ x ∈ S, ∃ u : Fin m → ℝ, stackStateInput x u ∈ P) :
    ∃ κ : (Fin n → ℝ) → (Fin m → ℝ),
      IsPiecewiseAffineOn κ S ∧ ∀ x ∈ S, stackStateInput x (κ x) ∈ P := by
  induction m generalizing n with
  | zero =>
    refine ⟨fun _ ↦ Fin.elim0, ?_, fun x hx ↦ ?_⟩
    · refine (isPiecewiseAffineOn_affine (0 : Matrix (Fin 0) (Fin n) ℝ) 0 hS).congr fun x _ ↦ ?_
      ext i; exact Fin.elim0 i
    · obtain ⟨u, hu⟩ := hex x hx
      have hu0 : u = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      rwa [hu0] at hu
  | succ m ih =>
    let permMat : Matrix (Fin (n + (m + 1))) (Fin ((n + 1) + m)) ℝ :=
      Matrix.of fun row col ↦
        Fin.addCases (m := n) (n := m + 1)
          (fun a ↦ if col = Fin.castAdd m a.castSucc then 1 else 0)
          (Fin.cases
            (if col = Fin.castAdd m (Fin.last n) then 1 else 0)
            (fun b ↦ if col = Fin.natAdd (n + 1) b then 1 else 0))
          row
    have hperm_apply : ∀ (x : Fin n → ℝ) (u₀ : ℝ) (uRest : Fin m → ℝ),
        permMat *ᵥ stackStateInput (Fin.snoc x u₀) uRest =
          stackStateInput x (Fin.cons u₀ uRest) := by
      intro x u₀ uRest
      ext row
      simp only [mulVec, dotProduct, permMat, Matrix.of_apply]
      refine Fin.addCases (m := n) (n := m + 1) (fun a ↦ ?_) (fun b ↦ ?_) row
      · simp only [Fin.addCases_left, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, stackStateInput_castAdd, Fin.snoc_castSucc]
      · refine Fin.cases ?_ (fun b' ↦ ?_) b
        · simp only [Fin.addCases_right, Fin.cases_zero, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, stackStateInput_castAdd,
            Fin.snoc_last, stackStateInput_natAdd, Fin.cons_zero]
        · simp only [Fin.addCases_right, Fin.cases_succ, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, stackStateInput_natAdd, Fin.cons_succ]
    let P' : Set (Fin ((n + 1) + m) → ℝ) := {z | permMat *ᵥ z + 0 ∈ P}
    have hP' : IsMixedPolyhedron P' := isMixedPolyhedron_preimage_affine hP permMat 0
    let P₁ : Set (Fin (n + 1) → ℝ) :=
      {xu₀ | ∃ uRest : Fin m → ℝ, stackStateInput xu₀ uRest ∈ P'}
    have hP₁ : IsMixedPolyhedron P₁ := isMixedPolyhedron_proj_fst hP'
    obtain ⟨k₁, k₂, D, d, D', d', hP₁_eq⟩ := isMixedPolyhedron_iff.mp hP₁
    have hex₁ : ∀ x ∈ S, ∃ t : ℝ,
        (∀ i, (D *ᵥ Fin.snoc x t) i ≤ d i) ∧ (∀ j, (D' *ᵥ Fin.snoc x t) j < d' j) := by
      intro x hx
      obtain ⟨u, hu⟩ := hex x hx
      refine ⟨u 0, ?_⟩
      have hmem : Fin.snoc x (u 0) ∈ P₁ := by
        refine ⟨Fin.tail u, ?_⟩
        simp only [P', mem_ofPred_eq, add_zero, hperm_apply, Fin.cons_self_tail]
        exact hu
      rw [hP₁_eq] at hmem
      exact hmem
    obtain ⟨u₀Sel, hu₀_pwa, hu₀_mem⟩ := exists_scalar_pwa_selector D d D' d' hS hex₁
    obtain ⟨K, C, E, b, hpartS, haff⟩ := isPiecewiseAffineOn_iff.mp hu₀_pwa
    have hcell_rec : ∀ k : Fin K, ∃ κRest : (Fin n → ℝ) → (Fin m → ℝ),
        IsPiecewiseAffineOn κRest (C k) ∧
        ∀ x ∈ C k, stackStateInput x (Fin.cons (u₀Sel x) (κRest x)) ∈ P := by
      intro k
      let a_k : Fin n → ℝ := fun col ↦ E k 0 col
      let b_k : ℝ := b k 0
      have hu₀_eq_k : ∀ x ∈ C k, u₀Sel x = a_k ⬝ᵥ x + b_k := by
        intro x hx
        have h0 := congr_fun (haff k x hx) 0
        simpa [a_k, b_k, mulVec] using h0
      let initMat : Matrix (Fin n) (Fin (n + 1)) ℝ :=
        Matrix.of fun r col ↦ if col = r.castSucc then 1 else 0
      have hinit_apply : ∀ xu₀ : Fin (n + 1) → ℝ, initMat *ᵥ xu₀ = Fin.init xu₀ := by
        intro xu₀; ext r
        simp [initMat, mulVec, dotProduct, Finset.sum_ite_eq', Fin.init]
      let diffRow : Matrix (Fin 1) (Fin (n + 1)) ℝ :=
        Matrix.of fun _ col ↦ Fin.lastCases (-1) a_k col
      have hdiff_apply : ∀ xu₀ : Fin (n + 1) → ℝ,
          (diffRow *ᵥ xu₀) 0 = a_k ⬝ᵥ Fin.init xu₀ - xu₀ (Fin.last n) := by
        intro xu₀
        simp only [mulVec, dotProduct, diffRow, Matrix.of_apply]
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Fin.init]
        ring
      let S_k : Set (Fin (n + 1) → ℝ) :=
        {xu₀ | initMat *ᵥ xu₀ + 0 ∈ C k} ∩
          {xu₀ | (∀ r : Fin 1, (diffRow *ᵥ xu₀) r ≤ (-b_k : ℝ)) ∧
            (∀ j : Fin 0, (0 *ᵥ xu₀) j < (0 : Fin 0 → ℝ) j)} ∩
          {xu₀ | (∀ r : Fin 1, ((-diffRow) *ᵥ xu₀) r ≤ b_k) ∧
            (∀ j : Fin 0, (0 *ᵥ xu₀) j < (0 : Fin 0 → ℝ) j)}
      have hSk_mixed : IsMixedPolyhedron S_k :=
        isMixedPolyhedron_inter
          (isMixedPolyhedron_inter
            (isMixedPolyhedron_preimage_affine (hpartS.2.1 k) initMat 0)
            (isMixedPolyhedron_of_finite diffRow (fun _ ↦ -b_k)
              (0 : Matrix (Fin 0) (Fin (n + 1)) ℝ) 0))
          (isMixedPolyhedron_of_finite (-diffRow) (fun _ ↦ b_k)
            (0 : Matrix (Fin 0) (Fin (n + 1)) ℝ) 0)
      have hSk_mem_iff : ∀ xu₀ : Fin (n + 1) → ℝ,
          xu₀ ∈ S_k ↔ Fin.init xu₀ ∈ C k ∧ xu₀ (Fin.last n) = u₀Sel (Fin.init xu₀) := by
        intro xu₀
        simp only [S_k, mem_inter_iff, mem_ofPred_eq, hinit_apply, add_zero]
        constructor
        · rintro ⟨⟨hxC, hle1, _⟩, hle2, _⟩
          have h1 := hle1 0; have h2 := hle2 0
          simp only [Matrix.neg_mulVec, Pi.neg_apply, hdiff_apply] at h1 h2
          refine ⟨hxC, ?_⟩
          rw [hu₀_eq_k (Fin.init xu₀) hxC]
          linarith
        · rintro ⟨hxC, hlast⟩
          refine ⟨⟨hxC, fun r ↦ ?_, fun j ↦ Fin.elim0 j⟩, fun r ↦ ?_, fun j ↦ Fin.elim0 j⟩
          · fin_cases r
            have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
            rw [h0, hdiff_apply, hlast, hu₀_eq_k (Fin.init xu₀) hxC]
            linarith
          · fin_cases r
            have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
            rw [h0]
            simp only [Matrix.neg_mulVec, Pi.neg_apply]
            rw [hdiff_apply, hlast, hu₀_eq_k (Fin.init xu₀) hxC]
            linarith
      let liftMat : Matrix (Fin (n + 1)) (Fin n) ℝ :=
        Matrix.of fun row col ↦
          Fin.lastCases (a_k col) (fun r ↦ if col = r then 1 else 0) row
      let liftOff : Fin (n + 1) → ℝ := Fin.snoc 0 b_k
      have hlift_apply : ∀ x : Fin n → ℝ, liftMat *ᵥ x + liftOff = Fin.snoc x (a_k ⬝ᵥ x + b_k) := by
        intro x; ext row
        refine Fin.lastCases ?_ (fun r ↦ ?_) row
        · simp [liftMat, liftOff, mulVec, dotProduct]
        · simp [liftMat, liftOff, mulVec, dotProduct, Finset.sum_ite_eq']
      have hlift_mem : ∀ x ∈ C k, liftMat *ᵥ x + liftOff ∈ S_k := by
        intro x hx
        rw [hlift_apply, hSk_mem_iff]
        refine ⟨by simpa using hx, ?_⟩
        simp [hu₀_eq_k x hx]
      have hSk_ne : S_k.Nonempty := by
        obtain ⟨x₀, hx₀⟩ := hpartS.2.2.1 k
        exact ⟨liftMat *ᵥ x₀ + liftOff, hlift_mem x₀ hx₀⟩
      have hSk_poly : IsPolyhedralSet S_k := isPolyhedralSet_of_isMixedPolyhedron hSk_mixed hSk_ne
      have hex_Sk : ∀ xu₀ ∈ S_k, ∃ uRest : Fin m → ℝ, stackStateInput xu₀ uRest ∈ P' := by
        intro xu₀ hxu₀
        obtain ⟨hxC, hlast⟩ := (hSk_mem_iff xu₀).mp hxu₀
        have hxS : Fin.init xu₀ ∈ S := by
          rw [hpartS.2.2.2.2]; exact mem_iUnion.mpr ⟨k, hxC⟩
        have hsnoc : Fin.snoc (Fin.init xu₀) (u₀Sel (Fin.init xu₀)) = xu₀ := by
          rw [← hlast]; exact Fin.snoc_init_self xu₀
        have hmem := hu₀_mem (Fin.init xu₀) hxS
        rw [hsnoc] at hmem
        change xu₀ ∈ P₁
        rw [hP₁_eq]
        exact hmem
      obtain ⟨κRest0, hκRest0_pwa, hκRest0_mem⟩ := ih hP' hSk_poly hex_Sk
      refine ⟨fun x ↦ κRest0 (liftMat *ᵥ x + liftOff),
        isPiecewiseAffineOn_comp_affine hκRest0_pwa liftMat liftOff
          (isPolyhedralSet_of_isMixedPolyhedron (hpartS.2.1 k) (hpartS.2.2.1 k)) hlift_mem,
        fun x hx ↦ ?_⟩
      dsimp only
      have hmemP' := hκRest0_mem (liftMat *ᵥ x + liftOff) (hlift_mem x hx)
      rw [hlift_apply x, ← hu₀_eq_k x hx] at hmemP'
      simp only [P', mem_ofPred_eq, add_zero, hperm_apply] at hmemP'
      rw [hlift_apply x, ← hu₀_eq_k x hx]
      exact hmemP'
    choose κRest hκRest_pwa hκRest_mem using hcell_rec
    have hunion_eq : (⋃ k ∈ (Finset.univ : Finset (Fin K)), C k) = S := by
      rw [hpartS.2.2.2.2]; ext x; simp
    have hunion_ne : (⋃ k ∈ (Finset.univ : Finset (Fin K)), C k).Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hpartS.2.2.1 ⟨0, hpartS.1⟩
      rw [hunion_eq, hpartS.2.2.2.2]
      exact ⟨x₀, mem_iUnion.mpr ⟨⟨0, hpartS.1⟩, hx₀⟩⟩
    obtain ⟨κRestGlued, hκRestGlued_pwa, hκRestGlued_eq⟩ :=
      isPiecewiseAffineOn_glue_finset Finset.univ C κRest
        (fun k _ ↦ isPolyhedralSet_of_isMixedPolyhedron (hpartS.2.1 k) (hpartS.2.2.1 k))
        (fun k₁ _ k₂ _ hne ↦ hpartS.2.2.2.1 k₁ k₂ hne)
        (fun k _ ↦ hκRest_pwa k)
        hunion_ne
    rw [hunion_eq] at hκRestGlued_pwa
    let κ (x : Fin n → ℝ) : Fin (m + 1) → ℝ := Fin.cons (u₀Sel x) (κRestGlued x)
    refine ⟨κ, ?_, fun x hx ↦ ?_⟩
    · classical
      obtain ⟨N₁, P₁, E₁, b₁, hpart1, haff1⟩ := isPiecewiseAffineOn_iff.mp hu₀_pwa
      obtain ⟨N₂, P₂, E₂, b₂, hpart2, haff2⟩ := isPiecewiseAffineOn_iff.mp hκRestGlued_pwa
      let interCell (p : Fin N₁ × Fin N₂) : Set (Fin n → ℝ) := P₁ p.1 ∩ P₂ p.2
      let neCells : Finset (Fin N₁ × Fin N₂) :=
        Finset.univ.filter fun p ↦ (interCell p).Nonempty
      have hne_pos : 0 < neCells.card := by
        obtain ⟨x₀, hx₀⟩ := hpart1.2.2.1 ⟨0, hpart1.1⟩
        have hx₀S : x₀ ∈ S := by rw [hpart1.2.2.2.2]; exact mem_iUnion.mpr ⟨⟨0, hpart1.1⟩, hx₀⟩
        rw [hpart2.2.2.2.2] at hx₀S
        obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hx₀S
        let idx0 : Fin N₁ × Fin N₂ := (⟨0, hpart1.1⟩, j₀)
        exact Finset.card_pos.mpr
          ⟨idx0, Finset.mem_filter.mpr ⟨Finset.mem_univ idx0, ⟨x₀, hx₀, hj₀⟩⟩⟩
      let eP : Fin neCells.card ≃ {p // p ∈ neCells} := (Finset.equivFin neCells).symm
      refine ⟨neCells.card, fun idx ↦ interCell (eP idx).1,
        fun idx ↦ Matrix.of fun r col ↦
          Fin.cases (E₁ (eP idx).1.1 0 col) (fun b' ↦ E₂ (eP idx).1.2 b' col) r,
        fun idx ↦ Fin.cons (b₁ (eP idx).1.1 0) (b₂ (eP idx).1.2),
        ⟨hne_pos, fun idx ↦ isMixedPolyhedron_inter (hpart1.2.1 _) (hpart2.2.1 _),
          fun idx ↦ (Finset.mem_filter.mp (eP idx).2).2,
          fun idx₁ idx₂ hne ↦ ?_, ?_⟩,
        fun idx x hx ↦ ?_⟩
      · have hp : (eP idx₁).1 ≠ (eP idx₂).1 := fun h ↦ hne (eP.injective (Subtype.ext h))
        by_cases h1 : (eP idx₁).1.1 = (eP idx₂).1.1
        · have h2 : (eP idx₁).1.2 ≠ (eP idx₂).1.2 := fun h ↦ hp (Prod.ext h1 h)
          exact (hpart2.2.2.2.1 _ _ h2).mono inter_subset_right inter_subset_right
        · exact (hpart1.2.2.2.1 _ _ h1).mono inter_subset_left inter_subset_left
      · ext x
        simp only [mem_iUnion, interCell, mem_inter_iff]
        constructor
        · intro hxS
          have hx1 := hxS; rw [hpart1.2.2.2.2] at hx1; obtain ⟨i, hxi⟩ := mem_iUnion.mp hx1
          have hx2 := hxS; rw [hpart2.2.2.2.2] at hx2; obtain ⟨j, hxj⟩ := mem_iUnion.mp hx2
          refine ⟨eP.symm ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxi, hxj⟩⟩⟩, ?_⟩
          simpa using And.intro hxi hxj
        · rintro ⟨idx, hx1, _⟩
          rw [hpart1.2.2.2.2]; exact mem_iUnion.mpr ⟨(eP idx).1.1, hx1⟩
      · ext r
        refine Fin.cases ?_ (fun b' ↦ ?_) r
        · have h0 := congr_fun (haff1 (eP idx).1.1 x hx.1) 0
          simp only [Matrix.cons_val_fin_one, mulVec, dotProduct, Pi.add_apply] at h0
          simp only [κ, Fin.cons_zero, h0, mulVec, dotProduct, Matrix.of_apply, Fin.cases_zero,
            Pi.add_apply]
        · have hb' := congr_fun (haff2 (eP idx).1.2 x hx.2) b'
          simp only [κ, Fin.cons_succ, hb', mulVec, dotProduct, Matrix.of_apply, Fin.cases_succ,
            Pi.add_apply]
    · have hxS := hx
      rw [hpartS.2.2.2.2] at hxS
      obtain ⟨k, hxk⟩ := mem_iUnion.mp hxS
      dsimp [κ]
      rw [hκRestGlued_eq k (Finset.mem_univ k) x hxk]
      exact hκRest_mem k x hxk

/-- PWA selector theorem for a finite family of mixed polyhedra covering a polyhedral set $S$. -/
theorem exists_pwa_selector_of_fin_mixedPolyhedra {n m K : ℕ}
    {Q : Fin K → Set (Fin (n + m) → ℝ)} (hQ : ∀ k, IsMixedPolyhedron (Q k))
    {S : Set (Fin n → ℝ)} (hS : IsPolyhedralSet S)
    (hex : ∀ x ∈ S, ∃ (k : Fin K) (u : Fin m → ℝ), stackStateInput x u ∈ Q k) :
    ∃ κ : (Fin n → ℝ) → (Fin m → ℝ),
      IsPiecewiseAffineOn κ S ∧ ∀ x ∈ S, ∃ k : Fin K, stackStateInput x (κ x) ∈ Q k := by
  classical
  let Dom (k : Fin K) : Set (Fin n → ℝ) := {x | ∃ u : Fin m → ℝ, stackStateInput x u ∈ Q k}
  have hDom_mixed : ∀ k, IsMixedPolyhedron (Dom k) := fun k ↦ isMixedPolyhedron_proj_fst (hQ k)
  let Cell (k : Fin K) : Set (Fin n → ℝ) :=
    (S ∩ Dom k) \ ⋃ r : Fin k.1, Dom ⟨r.1, lt_trans r.2 k.2⟩
  let activeK : Finset (Fin K) := Finset.univ.filter fun k ↦ (Cell k).Nonempty
  have hCell_poly : ∀ k ∈ activeK, IsPolyhedralSet (Cell k) := by
    intro k hk
    have hCell_ne : (Cell k).Nonempty := (Finset.mem_filter.mp hk).2
    have hfold : ∀ s : Finset (Fin k.1),
        IsPolyhedralSet ((S ∩ Dom k) \ ⋃ r ∈ s, Dom ⟨r.1, lt_trans r.2 k.2⟩) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have hne_inter : (S ∩ Dom k).Nonempty := hCell_ne.mono sdiff_subset
        simpa using isPolyhedralSet_inter_mixed hS (hDom_mixed k) hne_inter
      | @insert a s' _ ih =>
        have heq : (S ∩ Dom k) \ ⋃ r ∈ insert a s', Dom ⟨r.1, lt_trans r.2 k.2⟩ =
            ((S ∩ Dom k) \ ⋃ r ∈ s', Dom ⟨r.1, lt_trans r.2 k.2⟩) \
              Dom ⟨a.1, lt_trans a.2 k.2⟩ := by
          ext x; simp [not_or]; tauto
        have hne_sub : (((S ∩ Dom k) \ ⋃ r ∈ s', Dom ⟨r.1, lt_trans r.2 k.2⟩) \
            Dom ⟨a.1, lt_trans a.2 k.2⟩).Nonempty := by
          rw [← heq]
          refine hCell_ne.mono fun x hx ↦ ?_
          simp only [Cell, mem_sdiff, mem_inter_iff, mem_iUnion, not_exists] at hx ⊢
          exact ⟨hx.1, fun r _ hxr ↦ hx.2 r hxr⟩
        rw [heq]
        exact isPolyhedralSet_sdiff_mixed ih (hDom_mixed _) hne_sub
    have huniv : Cell k =
        (S ∩ Dom k) \ ⋃ r ∈ (Finset.univ : Finset (Fin k.1)), Dom ⟨r.1, lt_trans r.2 k.2⟩ := by
      ext x; simp [Cell]
    rw [huniv]; exact hfold Finset.univ
  have hCell_disj : ∀ k₁ ∈ activeK, ∀ k₂ ∈ activeK, k₁ ≠ k₂ → Disjoint (Cell k₁) (Cell k₂) := by
    intro k₁ _ k₂ _ hne
    rw [disjoint_left]
    intro x hx1 hx2
    have hneq : k₁.1 ≠ k₂.1 := fun h ↦ hne (Fin.ext h)
    rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
    · exact hx2.2 (mem_iUnion.mpr ⟨⟨k₁.1, hlt⟩, hx1.1.2⟩)
    · exact hneq heq
    · exact hx1.2 (mem_iUnion.mpr ⟨⟨k₂.1, hgt⟩, hx2.1.2⟩)
  have hCell_cover : (⋃ k ∈ activeK, Cell k) = S := by
    ext x
    simp only [mem_iUnion, activeK, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, _, hxC⟩; exact hxC.1.1
    · intro hxS
      obtain ⟨k₀, u₀, hu₀⟩ := hex x hxS
      have hex_nat : ∃ m : ℕ, ∃ hm : m < K, x ∈ Dom ⟨m, hm⟩ := ⟨k₀.1, k₀.2, u₀, hu₀⟩
      let kMin := Nat.find hex_nat
      obtain ⟨hkMin_lt, hkMin_dom⟩ := Nat.find_spec hex_nat
      have hx_cell : x ∈ Cell ⟨kMin, hkMin_lt⟩ := by
        refine ⟨⟨hxS, hkMin_dom⟩, ?_⟩
        simp only [mem_iUnion, not_exists]
        intro r hr
        have hle := Nat.find_min' hex_nat ⟨lt_trans r.2 hkMin_lt, hr⟩
        exact absurd hle (not_le.mpr r.2)
      exact ⟨⟨kMin, hkMin_lt⟩, ⟨x, hx_cell⟩, hx_cell⟩
  have hunion_ne : (⋃ k ∈ activeK, Cell k).Nonempty := by
    obtain ⟨N, P, hN, hpart⟩ := isPolyhedralSet_iff.mp hS
    obtain ⟨x₀, hx₀⟩ := hpart.2.1 ⟨0, hN⟩
    rw [hCell_cover, hpart.2.2.2]
    exact ⟨x₀, mem_iUnion.mpr ⟨⟨0, hN⟩, hx₀⟩⟩
  have hsel_k : ∀ k : {k // k ∈ activeK}, ∃ κ_k : (Fin n → ℝ) → (Fin m → ℝ),
      IsPiecewiseAffineOn κ_k (Cell k.1) ∧ ∀ x ∈ Cell k.1, stackStateInput x (κ_k x) ∈ Q k.1 := by
    intro k
    exact exists_pwa_selector_of_isMixedPolyhedron (hQ k.1) (hCell_poly k.1 k.2)
      fun x hx ↦ hx.1.2
  choose κ_k hκ_pwa hκ_mem using hsel_k
  let κFn (k : Fin K) : (Fin n → ℝ) → (Fin m → ℝ) :=
    if hk : k ∈ activeK then κ_k ⟨k, hk⟩ else fun _ ↦ 0
  obtain ⟨κ, hκ_glued_pwa, hκ_glued_eq⟩ :=
    isPiecewiseAffineOn_glue_finset activeK Cell κFn hCell_poly hCell_disj
      (fun k hk ↦ by simp only [κFn, hk, ↓reduceDIte]; exact hκ_pwa ⟨k, hk⟩)
      hunion_ne
  rw [hCell_cover] at hκ_glued_pwa
  refine ⟨κ, hκ_glued_pwa, fun x hx ↦ ?_⟩
  rw [← hCell_cover] at hx
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
  rw [hκ_glued_eq k hk x hxk]
  simp only [κFn, hk, ↓reduceDIte]
  exact ⟨k, hκ_mem ⟨k, hk⟩ x hxk⟩

end Papers.arxiv_2608_19530
