module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, "List and total colorings
   of multiset permutation graphs", arXiv:2602.09965, https://arxiv.org/abs/2602.09965. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2602_09965.StarTransposition
import Mathlib.GroupTheory.IndexNormal
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Cayley Witness for $ST_2^2$ and Universal Non-Cayley Proof for $ST_2^3$

Formalizes the Section 2 (line 115) vertex-transitivity vs. Cayley dichotomy for 2-set star
transposition graphs $ST_k^2$ of Italo J. Dejter, *"List and total colorings of multiset
permutation graphs"* (`arXiv:2602.09965`, `te021026.tex`), under standard Lean axioms.

## Main declarations

- **Cayley isomorphism for $ST_2^2$**: `zmodSixToMultisetTwoTwo`,
  `starTranspositionTwoTwoIsoMulCayleyZModSix`, `exists_iso_mulCayley_starTransposition_two_two`.
- **Universal non-Cayley theorem for $ST_2^3$ and Section 2 dichotomy**:
  `not_exists_iso_mulCayley_starTransposition_two_three`,
  `vertexTransitive_and_cayley_dichotomy_starTransposition`.

## Source correspondence

Corresponds to `te021026.tex` (`arXiv:2602.09965`):
- Section 2 (`\label{s2}`, line 115): `zmodSixToMultisetTwoTwo`,
  `starTranspositionTwoTwoIsoMulCayleyZModSix`, `exists_iso_mulCayley_starTransposition_two_two`,
  `not_exists_iso_mulCayley_starTransposition_two_three`,
  `vertexTransitive_and_cayley_dichotomy_starTransposition`.

-/

public section

namespace Papers.arxiv_2602_09965

open SimpleGraph
open scoped Pointwise

/-! ### 1. Cayley Witness for $ST_2^2$ and Universal Non-Cayley Proof for $ST_2^3$ -/

section CayleyAndNonCayley

/-- Vertex bijection `Multiplicative (ZMod 6) ≃ MultisetPerm 2 2` along the 6-cycle
`(0011, 1001, 0101, 1100, 0110, 1010)`. -/
@[expose] def zmodSixToMultisetTwoTwo (x : Multiplicative (ZMod 6)) : MultisetPerm 2 2 :=
  match Multiplicative.toAdd x with
  | 0 => MultisetPerm.canonicalWord 2 2 (by omega)
  | 1 => (MultisetPerm.canonicalWord 2 2 (by omega)).swapZero (by omega) (by omega) ⟨2, by omega⟩
  | 2 => ((MultisetPerm.canonicalWord 2 2 (by omega)).swapZero
      (by omega) (by omega) ⟨2, by omega⟩).swapZero (by omega) (by omega) ⟨1, by omega⟩
  | 3 => (((MultisetPerm.canonicalWord 2 2 (by omega)).swapZero
      (by omega) (by omega) ⟨2, by omega⟩).swapZero (by omega) (by omega) ⟨1, by omega⟩).swapZero
      (by omega) (by omega) ⟨3, by omega⟩
  | 4 => ((MultisetPerm.canonicalWord 2 2 (by omega)).swapZero
      (by omega) (by omega) ⟨3, by omega⟩).swapZero (by omega) (by omega) ⟨1, by omega⟩
  | 5 => (MultisetPerm.canonicalWord 2 2 (by omega)).swapZero (by omega) (by omega) ⟨3, by omega⟩

/-- Line 115 erratum witness: `ST_2^2` is isomorphic to the Cayley graph of
`Multiplicative (ZMod 6)` with generators `{ofAdd 1, ofAdd 5}`. -/
noncomputable def starTranspositionTwoTwoIsoMulCayleyZModSix :
    starTranspositionGraph 2 2 ≃g
      SimpleGraph.mulCayley
        ({Multiplicative.ofAdd (1 : ZMod 6), Multiplicative.ofAdd (5 : ZMod 6)} :
          Set (Multiplicative (ZMod 6))) :=
  RelIso.symm
    { toEquiv := Equiv.ofBijective zmodSixToMultisetTwoTwo (by
        refine ⟨fun a b hab ↦ ?_, fun v ↦ ?_⟩
        · change Multiplicative.toAdd a = Multiplicative.toAdd b
          revert a b hab
          decide
        · revert v
          decide)
      map_rel_iff' := by
        intro a b
        simp only [SimpleGraph.mulCayley_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
        revert a b
        decide }

/-- Corollary: `ST_2^2` is isomorphic to a Cayley graph (`SimpleGraph.mulCayley`). -/
theorem exists_iso_mulCayley_starTransposition_two_two :
    ∃ (G : Type) (_ : Group G) (S : Set G),
      Nonempty (SimpleGraph.mulCayley S ≃g starTranspositionGraph 2 2) :=
  ⟨Multiplicative (ZMod 6), inferInstance,
    {Multiplicative.ofAdd (1 : ZMod 6), Multiplicative.ofAdd (5 : ZMod 6)},
    ⟨starTranspositionTwoTwoIsoMulCayleyZModSix.symm⟩⟩

private lemma card_multisetPerm_two_three : Fintype.card (MultisetPerm 2 3) = 20 := by
  rw [MultisetPerm.card_multisetPerm]; norm_num [Nat.factorial]

private lemma edist_starTransposition_two_three_eq_five :
    ∃ u v : MultisetPerm 2 3, (starTranspositionGraph 2 3).edist u v = 5 := by
  let u₀ := MultisetPerm.canonicalWord 2 3 (by omega)
  let u₁ := u₀.swapZero (by omega) (by omega) ⟨3, by omega⟩
  let u₂ := u₁.swapZero (by omega) (by omega) ⟨1, by omega⟩
  let u₃ := u₂.swapZero (by omega) (by omega) ⟨4, by omega⟩
  let u₄ := u₃.swapZero (by omega) (by omega) ⟨2, by omega⟩
  let u₅ := u₄.swapZero (by omega) (by omega) ⟨5, by omega⟩
  refine ⟨u₀, u₅, le_antisymm ?_ ?_⟩
  · have h1 : (starTranspositionGraph 2 3).Adj u₀ u₁ := by decide
    have h2 : (starTranspositionGraph 2 3).Adj u₁ u₂ := by decide
    have h3 : (starTranspositionGraph 2 3).Adj u₂ u₃ := by decide
    have h4 : (starTranspositionGraph 2 3).Adj u₃ u₄ := by decide
    have h5 : (starTranspositionGraph 2 3).Adj u₄ u₅ := by decide
    let p : (starTranspositionGraph 2 3).Walk u₀ u₅ :=
      .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 .nil))))
    exact (SimpleGraph.edist_le p).trans (by simp [p])
  · by_contra hlt
    have hlt' : (starTranspositionGraph 2 3).edist u₀ u₅ < (5 : ℕ∞) := not_le.mp hlt
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_lt hlt')
    have hdist_lt : p.length < 5 := by
      rw [← hp] at hlt'
      exact Nat.cast_lt.mp hlt'
    have hsupp : ∀ j : Fin 6, j ≠ ⟨0, by omega⟩ →
        ∃ a ∈ p.support, a j ≠ u₀ j := by
      intro j _
      by_contra hall; push Not at hall
      have heq_end : u₅ j = u₀ j := hall u₅ (Walk.end_mem_support p)
      revert heq_end; fin_cases j <;> decide
    have hstep_cnt : ∀ {a b : MultisetPerm 2 3} (q : (starTranspositionGraph 2 3).Walk a b),
        (Finset.univ.filter fun j : Fin 6 ↦ j ≠ ⟨0, by omega⟩ ∧ ∃ x ∈ q.support, x j ≠ a j).card ≤
          q.length := by
      intro a b q
      induction q with
      | nil => simp
      | @cons x y z hadj q' ih =>
        have hadj' := hadj
        rw [starTranspositionGraph_adj_iff (by omega) (by omega)] at hadj'
        obtain ⟨i, _, _, hy⟩ := hadj'
        rw [Walk.length_cons]
        have hsub : (Finset.univ.filter fun j : Fin 6 ↦
            j ≠ ⟨0, by omega⟩ ∧ ∃ w ∈ (Walk.cons hadj q').support, w j ≠ x j) ⊆
            insert i (Finset.univ.filter fun j : Fin 6 ↦ j ≠ ⟨0, by omega⟩ ∧
              ∃ w ∈ q'.support, w j ≠ y j) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Walk.support_cons,
            List.mem_cons, Finset.mem_insert] at hj ⊢
          obtain ⟨hj0, w, rfl | hw, hwx⟩ := hj
          · exact absurd rfl hwx
          · by_cases hji : j = i
            · exact Or.inl hji
            · right; refine ⟨hj0, w, hw, ?_⟩
              have hjz : j ≠ MultisetPerm.zeroFin two_pos (by decide : 0 < 3) :=
                Fin.ne_of_val_ne (by
                  rw [MultisetPerm.val_zeroFin two_pos (by decide : 0 < 3)]
                  exact Fin.val_ne_of_ne hj0)
              have hxy : y j = x j := by
                rw [hy]
                exact MultisetPerm.swapZero_apply_of_ne two_pos (by decide : 0 < 3) x hjz hji
              rw [hxy]; exact hwx
        have hle_ins := Finset.card_insert_le i (Finset.univ.filter fun j : Fin 6 ↦
          j ≠ ⟨0, by omega⟩ ∧ ∃ w ∈ q'.support, w j ≠ y j)
        exact (Finset.card_le_card hsub).trans (hle_ins.trans (Nat.add_le_add_right ih 1))
    have hall_sub : (Finset.univ.erase (⟨0, by omega⟩ : Fin 6)) ⊆
        Finset.univ.filter fun j : Fin 6 ↦ j ≠ ⟨0, by omega⟩ ∧ ∃ x ∈ p.support, x j ≠ u₀ j := by
      intro j hj
      have hj0 := (Finset.mem_erase.mp hj).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0, hsupp j hj0⟩
    have hle := Finset.card_le_card hall_sub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin 6] at hle
    have := hstep_cnt p; omega

private lemma mulCayley_no_short_relation {G : Type*} [Group G] {S : Set G}
    (hgirth : (6 : ℕ∞) ≤ (SimpleGraph.mulCayley S).egirth)
    {g₁ g₂ g₃ g₄ : G}
    (h1 : g₁ ∈ S ∪ S⁻¹) (h2 : g₂ ∈ S ∪ S⁻¹) (h3 : g₃ ∈ S ∪ S⁻¹) (h4 : g₄ ∈ S ∪ S⁻¹)
    (hne1 : g₁ ≠ 1) (hne2 : g₂ ≠ 1) (hne3 : g₃ ≠ 1) (hne4 : g₄ ≠ 1)
    (h12 : g₁ * g₂ ≠ 1) (h23 : g₂ * g₃ ≠ 1) (_h34 : g₃ * g₄ ≠ 1) (_h41 : g₄ * g₁ ≠ 1)
    (hprod : g₁ * g₂ * g₃ * g₄ = 1) : False := by
  have hadj : ∀ x g : G, g ∈ S ∪ S⁻¹ → g ≠ 1 → (SimpleGraph.mulCayley S).Adj x (x * g) := by
    intro x g hg hne
    rw [SimpleGraph.mulCayley_adj]
    refine ⟨fun h ↦ hne (mul_left_cancel ((mul_one x).trans h).symm), ?_⟩
    rcases hg with hg | hg
    · exact Or.inl (by rwa [inv_mul_cancel_left])
    · refine Or.inr ?_
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact Set.mem_inv.mp hg
  have e₁ := hadj 1 g₁ h1 hne1; rw [one_mul] at e₁
  have e₂ := hadj g₁ g₂ h2 hne2
  have e₃ := hadj (g₁ * g₂) g₃ h3 hne3
  have e₄ := hadj (g₁ * g₂ * g₃) g₄ h4 hne4; rw [hprod] at e₄
  have hv₁₃ : g₁ ≠ g₁ * g₂ * g₃ := fun h ↦ h23 (mul_left_cancel (by
    rw [mul_assoc] at h
    exact ((mul_one g₁).trans h).symm))
  let w : (SimpleGraph.mulCayley S).Walk (1 : G) 1 :=
    .cons e₁ (.cons e₂ (.cons e₃ (.cons e₄ .nil)))
  have hw_cyc : w.IsCycle := by
    refine Walk.IsCycle.mk (Walk.IsCircuit.mk (Walk.IsTrail.mk ?_) (by simp [w])) ?_
    · simp only [w, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨fun h ↦ by
          rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
          · exact e₂.ne h
          · exact h12 h.symm,
        fun h ↦ by
          rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
          · exact hv₁₃ h
          · exact e₄.ne h.symm,
        fun h ↦ by
          rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
          · exact e₁.ne h.symm
          · exact hv₁₃ h⟩,
        ⟨fun h ↦ by
          rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
          · exact e₃.ne h
          · exact hv₁₃ h,
        fun h ↦ by
          rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨_, h⟩
          · exact hv₁₃ h
          · exact e₃.ne h⟩,
        fun h ↦ by
          rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
          · exact e₄.ne h
          · exact h12 h⟩
    · simp only [w, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
        and_true]
      exact ⟨⟨e₂.ne, hv₁₃, e₁.ne.symm⟩, ⟨e₃.ne, h12⟩, e₄.ne⟩
  have hlen : w.length = 4 := rfl
  have h6 : (6 : ℕ∞) ≤ (w.length : ℕ∞) := SimpleGraph.le_egirth.mp hgirth 1 w hw_cyc
  rw [hlen] at h6
  exact absurd (Nat.cast_le.mp h6) (by decide)

private lemma no_sr_four_cycle {S : Set (DihedralGroup 10)}
    (hgirth : (6 : ℕ∞) ≤ (SimpleGraph.mulCayley S).egirth)
    {S' : Finset (DihedralGroup 10)}
    (hS'_mem : ∀ g, g ∈ S' ↔ g ∈ (S ∪ S⁻¹) \ ({1} : Set (DihedralGroup 10)))
    {x₁ x₂ x₃ x₄ : ZMod 10}
    (hx₁ : DihedralGroup.sr x₁ ∈ S') (hx₂ : DihedralGroup.sr x₂ ∈ S')
    (hx₃ : DihedralGroup.sr x₃ ∈ S') (hx₄ : DihedralGroup.sr x₄ ∈ S')
    (h12 : x₁ ≠ x₂) (h23 : x₂ ≠ x₃) (h34 : x₃ ≠ x₄) (h41 : x₄ ≠ x₁)
    (hsum : x₂ - x₁ + (x₄ - x₃) = 0) : False :=
  mulCayley_no_short_relation hgirth
    (g₁ := DihedralGroup.sr x₁) (g₂ := DihedralGroup.sr x₂)
    (g₃ := DihedralGroup.sr x₃) (g₄ := DihedralGroup.sr x₄)
    ((hS'_mem _).mp hx₁).1 ((hS'_mem _).mp hx₂).1
    ((hS'_mem _).mp hx₃).1 ((hS'_mem _).mp hx₄).1
    (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
    (fun h ↦ h12 (sub_eq_zero.mp (by
      rw [DihedralGroup.sr_mul_sr, ← DihedralGroup.r_zero] at h
      exact DihedralGroup.r.inj h)).symm)
    (fun h ↦ h23 (sub_eq_zero.mp (by
      rw [DihedralGroup.sr_mul_sr, ← DihedralGroup.r_zero] at h
      exact DihedralGroup.r.inj h)).symm)
    (fun h ↦ h34 (sub_eq_zero.mp (by
      rw [DihedralGroup.sr_mul_sr, ← DihedralGroup.r_zero] at h
      exact DihedralGroup.r.inj h)).symm)
    (fun h ↦ h41 (sub_eq_zero.mp (by
      rw [DihedralGroup.sr_mul_sr, ← DihedralGroup.r_zero] at h
      exact DihedralGroup.r.inj h)).symm)
    (by
      rw [DihedralGroup.sr_mul_sr, mul_assoc, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_r,
        hsum, DihedralGroup.r_zero])

private lemma dihedralTen_zmod_cover (j k : ZMod 10)
    (hj0 : j ≠ 0) (hk0 : k ≠ 0) (hjk : j ≠ k) (hjnk : j ≠ -k)
    (h2j : 2 * j ≠ 0) (h2k : 2 * k ≠ 0) (h2kj : 2 * (k - j) ≠ 0)
    (hk2j : k ≠ 2 * j) (hj2k : j ≠ 2 * k) :
    let K : Finset (ZMod 10) := {0, j, -j, k, -k, k - j, j - k}
    ∀ x : ZMod 10, x ∈ K ∨ x - j ∈ K ∨ x - k ∈ K := by
  revert j k; decide

private lemma not_iso_mulCayley_dihedralTen (S : Set (DihedralGroup 10)) :
    IsEmpty (SimpleGraph.mulCayley S ≃g starTranspositionGraph 2 3) := by
  classical
  refine ⟨fun e ↦ ?_⟩
  let S' : Finset (DihedralGroup 10) :=
    Finset.univ.filter fun g ↦ g ∈ (S ∪ S⁻¹) \ ({1} : Set (DihedralGroup 10))
  have hS'_mem : ∀ g, g ∈ S' ↔ g ∈ (S ∪ S⁻¹) \ ({1} : Set (DihedralGroup 10)) :=
    fun g ↦ by simp [S']
  have hadj_iff : ∀ u v : DihedralGroup 10,
      (SimpleGraph.mulCayley S).Adj u v ↔ u⁻¹ * v ∈ S' := fun u v ↦ by
    rw [SimpleGraph.mulCayley_adj, hS'_mem]
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inv, Set.mem_singleton_iff,
      inv_mul_eq_one, ne_eq]
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨?_, fun h' ↦ hne h'⟩
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by rwa [mul_inv_rev, inv_inv])
    · rintro ⟨h, hne⟩
      refine ⟨fun h' ↦ hne h', ?_⟩
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by rwa [mul_inv_rev, inv_inv] at h)
  have hS'_card : S'.card = 3 := by
    have hdeg3 : (SimpleGraph.mulCayley S).degree 1 = 3 := by
      have hreg := isRegularOfDegree_starTranspositionGraph (k := 2) (ℓ := 3) (by omega) (by omega)
      rw [← e.degree_eq 1, hreg.degree_eq (e 1)]
    have hnb : (SimpleGraph.mulCayley S).neighborFinset 1 = S' := by
      ext g; rw [SimpleGraph.mem_neighborFinset, hadj_iff, inv_one, one_mul]
    rw [← hnb, SimpleGraph.card_neighborFinset_eq_degree, hdeg3]
  have hS'_inv : ∀ g ∈ S', g⁻¹ ∈ S' := fun g hg ↦ by
    rw [hS'_mem] at hg ⊢
    rcases hg with ⟨h1 | h1, h2⟩
    · exact ⟨Or.inr (by simpa using h1), inv_ne_one.mpr h2⟩
    · exact ⟨Or.inl (by simpa using h1), inv_ne_one.mpr h2⟩
  have hgirth : (6 : ℕ∞) ≤ (SimpleGraph.mulCayley S).egirth := by
    rw [e.egirth_eq]; exact six_le_egirth_starTranspositionGraph 2 3
  have hr5_notin : DihedralGroup.r (5 : ZMod 10) ∉ S' := by
    intro hr5
    obtain ⟨g, hg, hg_ne⟩ := Finset.exists_mem_ne (by omega : 1 < S'.card) (DihedralGroup.r 5)
    have hg1 : g ≠ 1 := ((hS'_mem g).mp hg).2
    have hcomm : DihedralGroup.r (5 : ZMod 10) * g = g * DihedralGroup.r 5 := by
      rcases g with a | a
      · rw [DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_comm]
      · rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
        congr 1
        rw [sub_eq_add_neg, show -(5 : ZMod 10) = 5 by decide, add_comm]
    refine mulCayley_no_short_relation hgirth (g₁ := DihedralGroup.r 5) (g₂ := g)
      (g₃ := DihedralGroup.r 5) (g₄ := g⁻¹) ((hS'_mem _).mp hr5).1 ((hS'_mem _).mp hg).1
      ((hS'_mem _).mp hr5).1 ((hS'_mem _).mp (hS'_inv g hg)).1 (by decide) hg1 (by decide)
      (inv_ne_one.mpr hg1)
      (fun h ↦ hg_ne ((eq_inv_of_mul_eq_one_right h).trans (by decide)))
      (fun h ↦ hg_ne ((eq_inv_of_mul_eq_one_left h).trans (by decide)))
      (fun h ↦ hg_ne (inv_injective ((eq_inv_of_mul_eq_one_right h).trans (by decide))))
      (fun h ↦ hg_ne (inv_injective ((eq_inv_of_mul_eq_one_left h).trans (by decide)))) ?_
    rw [hcomm, mul_assoc, mul_assoc, ← mul_assoc (DihedralGroup.r 5), DihedralGroup.r_mul_r,
      show (5 : ZMod 10) + 5 = 0 by decide, DihedralGroup.r_zero, one_mul, mul_inv_cancel]
  have hno_rot : ∀ i : ZMod 10, DihedralGroup.r i ∉ S' := by
    let R := S'.filter fun g ↦ match g with | .r _ => True | .sr _ => False
    let A_rot := Finset.univ.filter fun i : ZMod 10 ↦ DihedralGroup.r i ∈ S'
    have hR_eq : R = A_rot.image DihedralGroup.r := by
      ext g
      simp only [R, A_rot, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      rcases g with i | i
      · exact ⟨fun hg ↦ ⟨i, hg.1, rfl⟩, fun ⟨j, hj, h⟩ ↦ ⟨h ▸ hj, trivial⟩⟩
      · exact ⟨fun hg ↦ False.elim hg.2, fun ⟨_, _, h⟩ ↦ by cases h⟩
    have hR_le : R.card ≤ 3 :=
      (Finset.card_le_card (Finset.filter_subset _ S')).trans (le_of_eq hS'_card)
    have hArot_even : Even A_rot.card := by
      let L := A_rot.filter fun i : ZMod 10 ↦ i.val < 5
      let U := A_rot.filter fun i : ZMod 10 ↦ 5 < i.val
      have hr_inv : ∀ i : ZMod 10, (DihedralGroup.r i)⁻¹ = DihedralGroup.r (-i) := fun i ↦
        inv_eq_iff_mul_eq_one.mpr
          (by rw [DihedralGroup.r_mul_r, add_neg_cancel, DihedralGroup.r_zero])
      have hneg_mem : ∀ i ∈ A_rot, -i ∈ A_rot := fun i hi ↦ by
        simp only [A_rot, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [← hr_inv i]; exact hS'_inv _ hi
      have hne0 : (0 : ZMod 10) ∉ A_rot := fun h ↦ by
        simp only [A_rot, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact ((hS'_mem _).mp h).2 DihedralGroup.r_zero
      have hne5 : (5 : ZMod 10) ∉ A_rot := fun h ↦ by
        simp only [A_rot, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact hr5_notin h
      have hlt5_iff : ∀ i : ZMod 10, i ≠ 0 → i ≠ 5 → (5 < i.val ↔ (-i).val < 5) := by decide
      have hgt5_iff : ∀ j : ZMod 10, j ≠ 0 → j ≠ 5 → (j.val < 5 ↔ 5 < (-j).val) := by decide
      have hval5_eq : ∀ i : ZMod 10, i.val = 5 → i = 5 := by decide
      have hU_eq : U = L.image (-·) := by
        ext i
        simp only [U, L, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨hi, hi5⟩
          have hi0 : i ≠ 0 := fun h0 ↦ hne0 (h0 ▸ hi)
          have hine5 : i ≠ 5 := fun h5 ↦ hne5 (h5 ▸ hi)
          exact ⟨-i, ⟨hneg_mem i hi, (hlt5_iff i hi0 hine5).mp hi5⟩, neg_neg i⟩
        · rintro ⟨j, ⟨hj, hj5⟩, rfl⟩
          have hj0 : j ≠ 0 := fun h0 ↦ hne0 (h0 ▸ hj)
          have hjne5 : j ≠ 5 := fun h5 ↦ hne5 (h5 ▸ hj)
          exact ⟨hneg_mem j hj, (hgt5_iff j hj0 hjne5).mp hj5⟩
      have hdisj : Disjoint L U := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hunion : L ∪ U = A_rot := by
        ext i; simp only [Finset.mem_union, L, U, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hi
          have hi5 : i.val ≠ 5 := fun h5 ↦ hne5 (hval5_eq i h5 ▸ hi)
          rcases Nat.lt_trichotomy i.val 5 with hlt | heq | hgt
          · exact Or.inl ⟨hi, hlt⟩
          · exact absurd heq hi5
          · exact Or.inr ⟨hi, hgt⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hU_eq,
        Finset.card_image_of_injective _ neg_injective]
      exact ⟨L.card, by ring⟩
    have hR_even : Even R.card := by
      rw [hR_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ DihedralGroup.r.inj h)]
      exact hArot_even
    rcases hR_even with ⟨m, hm⟩
    have hR_lt : R.card < S'.card := by rw [hS'_card, hm]; omega
    have hsr_ne : (S' \ R).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.filter_subset _ S')]
      exact Nat.sub_pos_of_lt hR_lt
    obtain ⟨t, ht⟩ := hsr_ne
    rw [Finset.mem_sdiff] at ht
    rcases t with a | a
    · exact False.elim (ht.2 (Finset.mem_filter.mpr ⟨ht.1, trivial⟩))
    · intro i hri
      have hri1 : DihedralGroup.r i ≠ 1 := ((hS'_mem _).mp hri).2
      refine mulCayley_no_short_relation hgirth (g₁ := DihedralGroup.sr a)
        (g₂ := DihedralGroup.r i) (g₃ := DihedralGroup.sr a) (g₄ := DihedralGroup.r i)
        ((hS'_mem _).mp ht.1).1 ((hS'_mem _).mp hri).1 ((hS'_mem _).mp ht.1).1
        ((hS'_mem _).mp hri).1 (fun h ↦ by cases h) hri1 (fun h ↦ by cases h) hri1
        (fun h ↦ by rw [DihedralGroup.sr_mul_r, ← DihedralGroup.r_zero] at h; cases h)
        (fun h ↦ by rw [DihedralGroup.r_mul_sr, ← DihedralGroup.r_zero] at h; cases h)
        (fun h ↦ by rw [DihedralGroup.sr_mul_r, ← DihedralGroup.r_zero] at h; cases h)
        (fun h ↦ by rw [DihedralGroup.r_mul_sr, ← DihedralGroup.r_zero] at h; cases h)
        (by
          rw [DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_r,
            sub_add_cancel_left, neg_add_cancel, DihedralGroup.r_zero])
  let A : Finset (ZMod 10) := Finset.univ.filter fun a ↦ DihedralGroup.sr a ∈ S'
  have hA_eq : S' = A.image DihedralGroup.sr := by
    ext g; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, A]
    exact ⟨fun hg ↦ match g with | .r i => absurd hg (hno_rot i) | .sr i => ⟨i, hg, rfl⟩,
      fun ⟨_, ha, h⟩ ↦ h ▸ ha⟩
  have hA_card : A.card = 3 := by
    rw [hA_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ DihedralGroup.sr.inj h)] at hS'_card
    exact hS'_card
  obtain ⟨a₁, a₂, a₃, h12, h13, h23, hA3⟩ := Finset.card_eq_three.mp hA_card
  have ha₁ : DihedralGroup.sr a₁ ∈ S' := by rw [hA_eq, hA3]; simp
  have ha₂ : DihedralGroup.sr a₂ ∈ S' := by rw [hA_eq, hA3]; simp
  have ha₃ : DihedralGroup.sr a₃ ∈ S' := by rw [hA_eq, hA3]; simp
  let j : ZMod 10 := a₂ - a₁
  let k : ZMod 10 := a₃ - a₁
  have hj0 : j ≠ 0 := sub_ne_zero.mpr h12.symm
  have hk0 : k ≠ 0 := sub_ne_zero.mpr h13.symm
  have hjk : j ≠ k := fun h ↦ h23 (sub_left_inj.mp h)
  have hjnk : j ≠ -k := fun h ↦
    no_sr_four_cycle hgirth hS'_mem ha₂ ha₁ ha₃ ha₁ h12.symm h13 h13.symm h12
      (by
        rw [show a₁ - a₂ + (a₁ - a₃) = -(j + k) by dsimp [j, k]; ring,
          show j + k = 0 from eq_neg_iff_add_eq_zero.mp h, neg_zero])
  have h2j : 2 * j ≠ 0 := fun h ↦
    no_sr_four_cycle hgirth hS'_mem ha₁ ha₂ ha₁ ha₂ h12 h12.symm h12 h12.symm
      (by rw [← two_mul]; exact h)
  have h2k : 2 * k ≠ 0 := fun h ↦
    no_sr_four_cycle hgirth hS'_mem ha₁ ha₃ ha₁ ha₃ h13 h13.symm h13 h13.symm
      (by rw [← two_mul]; exact h)
  have h2kj : 2 * (k - j) ≠ 0 := fun h ↦
    no_sr_four_cycle hgirth hS'_mem ha₂ ha₃ ha₂ ha₃ h23 h23.symm h23 h23.symm
      (by
        rw [show a₃ - a₂ = k - j by dsimp [j, k]; ring, ← two_mul]
        exact h)
  have hk2j : k ≠ 2 * j := fun h ↦
    no_sr_four_cycle hgirth hS'_mem ha₁ ha₂ ha₃ ha₂ h12 h23 h23.symm h12.symm
      (by rw [show (a₂ - a₁) + (a₂ - a₃) = 2 * j - k by dsimp [j, k]; ring, h, sub_self])
  have hj2k : j ≠ 2 * k := fun h ↦
    no_sr_four_cycle hgirth hS'_mem ha₁ ha₃ ha₂ ha₃ h13 h23.symm h23 h13.symm
      (by rw [show (a₃ - a₁) + (a₃ - a₂) = 2 * k - j by dsimp [j, k]; ring, h, sub_self])
  let K : Finset (ZMod 10) := {0, j, -j, k, -k, k - j, j - k}
  have hK_neg : ∀ d ∈ K, -d ∈ K := by
    intro d hd; simp only [K, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; ring
    · right; right; left; rfl
    · right; left; ring
    · right; right; right; right; left; rfl
    · right; right; right; left; ring
    · right; right; right; right; right; right; ring
    · right; right; right; right; right; left; ring
  have hdist_le1 : ∀ a, DihedralGroup.sr a ∈ S' →
      (SimpleGraph.mulCayley S).edist 1 (DihedralGroup.sr a) ≤ 1 := fun a ha ↦ by
    have hadj1 : (SimpleGraph.mulCayley S).Adj 1 (DihedralGroup.sr a) := by
      rw [hadj_iff, inv_one, one_mul]; exact ha
    exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj1).le
  have hedist_mul : ∀ x y : DihedralGroup 10,
      (SimpleGraph.mulCayley S).edist 1 (x * y) ≤
        (SimpleGraph.mulCayley S).edist 1 x + (SimpleGraph.mulCayley S).edist 1 y := fun x y ↦ by
    let φ : SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley S :=
      { toEquiv := Equiv.mulLeft x, map_rel_iff' := SimpleGraph.mulCayley_adj_mul_iff_right }
    have hmul : (SimpleGraph.mulCayley S).edist (x * 1) (x * y) =
        (SimpleGraph.mulCayley S).edist 1 y := φ.edist_eq 1 y
    rw [mul_one] at hmul
    exact SimpleGraph.edist_triangle.trans (by rw [hmul])
  have hdist_le2 : ∀ a b, DihedralGroup.sr a ∈ S' → DihedralGroup.sr b ∈ S' →
      (SimpleGraph.mulCayley S).edist 1 (DihedralGroup.r (b - a)) ≤ 2 := fun a b ha hb ↦ by
    rw [← DihedralGroup.sr_mul_sr]
    exact (hedist_mul _ _).trans
      ((add_le_add (hdist_le1 a ha) (hdist_le1 b hb)).trans (by norm_num))
  have hK_le2 : ∀ d ∈ K, (SimpleGraph.mulCayley S).edist 1 (DihedralGroup.r d) ≤ 2 := by
    intro d hd; simp only [K, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · exact hdist_le2 a₁ a₂ ha₁ ha₂
    · simpa [j] using hdist_le2 a₂ a₁ ha₂ ha₁
    · exact hdist_le2 a₁ a₃ ha₁ ha₃
    · simpa [k] using hdist_le2 a₃ a₁ ha₃ ha₁
    · rw [show k - j = a₃ - a₂ by dsimp [j, k]; ring]; exact hdist_le2 a₂ a₃ ha₂ ha₃
    · rw [show j - k = a₂ - a₃ by dsimp [j, k]; ring]; exact hdist_le2 a₃ a₂ ha₃ ha₂
  have hrot_le4 : ∀ x : ZMod 10, (SimpleGraph.mulCayley S).edist 1 (DihedralGroup.r x) ≤ 4 := by
    intro x
    rcases dihedralTen_zmod_cover j k hj0 hk0 hjk hjnk h2j h2k h2kj hk2j hj2k x with
        hx | hxj | hxk
    · exact (hK_le2 x hx).trans (by norm_num)
    · rw [show DihedralGroup.r x = DihedralGroup.r (x - j) * DihedralGroup.r j by
        rw [DihedralGroup.r_mul_r]; congr 1; ring]
      exact (hedist_mul _ _).trans
        ((add_le_add (hK_le2 (x - j) hxj) (hK_le2 j (by simp [K]))).trans (by norm_num))
    · rw [show DihedralGroup.r x = DihedralGroup.r (x - k) * DihedralGroup.r k by
        rw [DihedralGroup.r_mul_r]; congr 1; ring]
      exact (hedist_mul _ _).trans
        ((add_le_add (hK_le2 (x - k) hxk) (hK_le2 k (by simp [K]))).trans (by norm_num))
  have hall_le4 : ∀ g : DihedralGroup 10, (SimpleGraph.mulCayley S).edist 1 g ≤ 4 := by
    rintro (x | x)
    · exact hrot_le4 x
    · rcases dihedralTen_zmod_cover j k hj0 hk0 hjk hjnk h2j h2k h2kj hk2j hj2k (x - a₁) with
          hx | hxj | hxk
      · rw [show DihedralGroup.sr x = DihedralGroup.r (-(x - a₁)) * DihedralGroup.sr a₁ by
          rw [DihedralGroup.r_mul_sr]; congr 1; ring]
        exact (hedist_mul _ _).trans
          ((add_le_add (hK_le2 _ (hK_neg _ hx)) (hdist_le1 a₁ ha₁)).trans (by norm_num))
      · rw [show DihedralGroup.sr x = DihedralGroup.r (-(x - a₁ - j)) * DihedralGroup.sr a₂ by
          rw [DihedralGroup.r_mul_sr]; congr 1; dsimp [j]; ring]
        exact (hedist_mul _ _).trans
          ((add_le_add (hK_le2 _ (hK_neg _ hxj)) (hdist_le1 a₂ ha₂)).trans (by norm_num))
      · rw [show DihedralGroup.sr x = DihedralGroup.r (-(x - a₁ - k)) * DihedralGroup.sr a₃ by
          rw [DihedralGroup.r_mul_sr]; congr 1; dsimp [k]; ring]
        exact (hedist_mul _ _).trans
          ((add_le_add (hK_le2 _ (hK_neg _ hxk)) (hdist_le1 a₃ ha₃)).trans (by norm_num))
  obtain ⟨u, v, huv⟩ := edist_starTransposition_two_three_eq_five
  have hmul_eq : (SimpleGraph.mulCayley S).edist (e.symm u) (e.symm v) =
      (SimpleGraph.mulCayley S).edist 1 ((e.symm u)⁻¹ * e.symm v) := by
    let φ : SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley S :=
      { toEquiv := Equiv.mulLeft (e.symm u)
        map_rel_iff' := SimpleGraph.mulCayley_adj_mul_iff_right }
    have hmul : (SimpleGraph.mulCayley S).edist ((e.symm u) * 1)
        ((e.symm u) * ((e.symm u)⁻¹ * e.symm v)) =
        (SimpleGraph.mulCayley S).edist 1 ((e.symm u)⁻¹ * e.symm v) := φ.edist_eq 1 _
    rwa [mul_one, mul_inv_cancel_left] at hmul
  have hle := hall_le4 ((e.symm u)⁻¹ * e.symm v)
  rw [← hmul_eq, e.symm.edist_eq, huv] at hle
  exact absurd (ENat.natCast_le_natCast.mp hle) (by decide)

private noncomputable def dihedralClosureMulEquiv {G : Type*} [Group G] {u v : G} {n : ℕ}
    (hu2 : u * u = 1) (hv2 : v * v = 1) (hu1 : u ≠ 1) (hv1 : v ≠ 1)
    (hord : orderOf (u * v) = n) :
    DihedralGroup n ≃* Subgroup.closure ({u, v} : Set G) :=
  TauCeti.dihedralGroupMulEquiv
    (s := ⟨u, Subgroup.subset_closure (by simp)⟩)
    (t := ⟨v, Subgroup.subset_closure (by simp)⟩)
    (Subtype.ext hu2) (Subtype.ext hv2)
    (fun h ↦ hu1 (congrArg Subtype.val h)) (fun h ↦ hv1 (congrArg Subtype.val h))
    (by rw [← orderOf_injective (Subgroup.subtype _) Subtype.val_injective]; exact hord)
    (by
      rw [eq_top_iff]; rintro ⟨x, hx⟩ -
      induction hx using Subgroup.closure_induction with
      | mem y hy =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl <;> exact Subgroup.subset_closure (by simp)
      | one => exact Subgroup.one_mem _
      | mul _ _ _ _ ih1 ih2 => exact Subgroup.mul_mem _ ih1 ih2
      | inv _ _ ih => exact Subgroup.inv_mem _ ih)

private def mulCayleyEquivComap {H G : Type*} [Group H] [Group G] (φ : H ≃* G) (S : Set G) :
    SimpleGraph.mulCayley (φ.symm '' S) ≃g SimpleGraph.mulCayley S where
  toEquiv := φ.toEquiv
  map_rel_iff' {u v} := by
    change (SimpleGraph.mulCayley S).Adj (φ u) (φ v) ↔
      (SimpleGraph.mulCayley (φ.symm '' S)).Adj u v
    rw [SimpleGraph.mulCayley_adj, SimpleGraph.mulCayley_adj]
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨fun h' ↦ hne (congrArg φ h'), ?_⟩
      rcases h with h | h
      · exact Or.inl ⟨(φ u)⁻¹ * φ v, h, by rw [← map_inv, ← map_mul, φ.symm_apply_apply]⟩
      · exact Or.inr ⟨(φ v)⁻¹ * φ u, h, by rw [← map_inv, ← map_mul, φ.symm_apply_apply]⟩
    · rintro ⟨hne, h⟩
      refine ⟨fun h' ↦ hne (φ.injective h'), ?_⟩
      rcases h with ⟨x, hxS, hx⟩ | ⟨x, hxS, hx⟩
      · left
        have hx' : x = (φ u)⁻¹ * φ v := by
          have hφ := congrArg φ hx
          rwa [φ.apply_symm_apply, map_mul, map_inv] at hφ
        exact hx' ▸ hxS
      · right
        have hx' : x = (φ v)⁻¹ * φ u := by
          have hφ := congrArg φ hx
          rwa [φ.apply_symm_apply, map_mul, map_inv] at hφ
        exact hx' ▸ hxS

private lemma dvd_twenty_cases {n : ℕ} (hdvd : n ∣ 20) :
    n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 5 ∨ n = 10 ∨ n = 20 := by
  have hle : n ≤ 20 := Nat.le_of_dvd (by omega) hdvd
  have hfin : ∀ m : Fin 21, m.val ∣ 20 →
      m.val = 1 ∨ m.val = 2 ∨ m.val = 4 ∨ m.val = 5 ∨ m.val = 10 ∨ m.val = 20 := by decide
  exact hfin ⟨n, by omega⟩ hdvd

/-- **Universal non-Cayley theorem for the Desargues graph $ST_2^3$** (`te021026.tex`, line 115
and Remark `\label{Sch}`): for ANY group `G : Type*` and ANY generating subset `S : Set G`,
`ST_2^3` is not isomorphic to `SimpleGraph.mulCayley S`. -/
theorem not_exists_iso_mulCayley_starTransposition_two_three (G : Type*) [Group G] (S : Set G) :
    IsEmpty (SimpleGraph.mulCayley S ≃g starTranspositionGraph 2 3) := by
  classical
  refine ⟨fun e ↦ ?_⟩
  let _ : Fintype G := Fintype.ofEquiv (MultisetPerm 2 3) e.toEquiv.symm
  have hcardG : Fintype.card G = 20 := by
    rw [Fintype.card_congr e.toEquiv, card_multisetPerm_two_three]
  let S' : Finset G := Finset.univ.filter fun g ↦ g ∈ (S ∪ S⁻¹) \ ({1} : Set G)
  have hS'_mem : ∀ g, g ∈ S' ↔ g ∈ (S ∪ S⁻¹) \ ({1} : Set G) := fun g ↦ by simp [S']
  have hadj_iff : ∀ u v : G, (SimpleGraph.mulCayley S).Adj u v ↔ u⁻¹ * v ∈ S' := fun u v ↦ by
    rw [SimpleGraph.mulCayley_adj, hS'_mem]
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inv, Set.mem_singleton_iff,
      inv_mul_eq_one, ne_eq]
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨?_, fun h' ↦ hne h'⟩
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by rwa [mul_inv_rev, inv_inv])
    · rintro ⟨h, hne⟩
      refine ⟨fun h' ↦ hne h', ?_⟩
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by rwa [mul_inv_rev, inv_inv] at h)
  have hS'_card : S'.card = 3 := by
    have hdeg3 : (SimpleGraph.mulCayley S).degree 1 = 3 := by
      have hreg := isRegularOfDegree_starTranspositionGraph (k := 2) (ℓ := 3) (by omega) (by omega)
      rw [← e.degree_eq 1, hreg.degree_eq (e 1)]
    have hnb : (SimpleGraph.mulCayley S).neighborFinset 1 = S' := by
      ext g; rw [SimpleGraph.mem_neighborFinset, hadj_iff, inv_one, one_mul]
    rw [← hnb, SimpleGraph.card_neighborFinset_eq_degree, hdeg3]
  have hS'_inv : ∀ g ∈ S', g⁻¹ ∈ S' := fun g hg ↦ by
    rw [hS'_mem] at hg ⊢
    rcases hg with ⟨h1 | h1, h2⟩
    · exact ⟨Or.inr (by simpa using h1), inv_ne_one.mpr h2⟩
    · exact ⟨Or.inl (by simpa using h1), inv_ne_one.mpr h2⟩
  have hconn : (SimpleGraph.mulCayley S).Connected :=
    e.connected_iff.mpr (connected_starTranspositionGraph (k := 2) (ℓ := 3) (by omega) (by omega))
  have hgen : Subgroup.closure (S' : Set G) = ⊤ := by
    rw [eq_top_iff]; intro g _
    obtain ⟨p⟩ := hconn.preconnected 1 g
    have hwalk : ∀ {a b : G} (q : (SimpleGraph.mulCayley S).Walk a b),
        a⁻¹ * b ∈ Subgroup.closure (S' : Set G) := by
      intro a b q
      induction q with
      | nil => simp
      | @cons x y z hadj q' ih =>
        rw [show x⁻¹ * z = (x⁻¹ * y) * (y⁻¹ * z) by group]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure ((hadj_iff x y).mp hadj)) ih
    have hg1 := hwalk p
    rwa [inv_one, one_mul] at hg1
  have hgirth : (6 : ℕ∞) ≤ (SimpleGraph.mulCayley S).egirth := by
    rw [e.egirth_eq]; exact six_le_egirth_starTranspositionGraph 2 3
  by_cases hex_noninv : ∃ b ∈ S', b⁻¹ ≠ b
  · obtain ⟨b, hbS, hbb⟩ := hex_noninv
    have hbinvS : b⁻¹ ∈ S' := hS'_inv b hbS
    have hpair_sub : ({b, b⁻¹} : Finset G) ⊆ S' := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset hpair_sub, hS'_card, Finset.card_pair hbb.symm])
    have ht_mem : t ∈ S' \ {b, b⁻¹} := ht ▸ Finset.mem_singleton_self t
    have htS : t ∈ S' := (Finset.mem_sdiff.mp ht_mem).1
    have htb : t ≠ b := fun h ↦ (Finset.mem_sdiff.mp ht_mem).2 (by simp [h])
    have htbinv : t ≠ b⁻¹ := fun h ↦ (Finset.mem_sdiff.mp ht_mem).2 (by simp [h])
    have ht1 : t ≠ 1 := ((hS'_mem t).mp htS).2
    have hb1 : b ≠ 1 := ((hS'_mem b).mp hbS).2
    have ht_inv : t⁻¹ = t := by
      have hm : t⁻¹ ∈ S' \ {b, b⁻¹} := by
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hS'_inv t htS, fun h ↦ htbinv (inv_injective (h.trans (inv_inv b).symm)),
          fun h ↦ htb (inv_injective h)⟩
      rw [ht, Finset.mem_singleton] at hm; exact hm
    have hob_dvd : orderOf b ∣ 20 := hcardG ▸ orderOf_dvd_card
    have hob_pos : 0 < orderOf b := orderOf_pos b
    have hob_ne1 : orderOf b ≠ 1 := fun h ↦ hb1 (orderOf_eq_one_iff.mp h)
    have hob_ne2 : orderOf b ≠ 2 := fun h ↦ hbb (inv_eq_of_mul_eq_one_right
      (by rw [← sq, ← h]; exact pow_orderOf_eq_one b))
    have hob_ne4 : orderOf b ≠ 4 := fun h ↦ mulCayley_no_short_relation hgirth
      (g₁ := b) (g₂ := b) (g₃ := b) (g₄ := b)
      ((hS'_mem b).mp hbS).1 ((hS'_mem b).mp hbS).1 ((hS'_mem b).mp hbS).1 ((hS'_mem b).mp hbS).1
      hb1 hb1 hb1 hb1
      (by rw [← sq]; exact pow_ne_one_of_lt_orderOf (by omega) (by omega))
      (by rw [← sq]; exact pow_ne_one_of_lt_orderOf (by omega) (by omega))
      (by rw [← sq]; exact pow_ne_one_of_lt_orderOf (by omega) (by omega))
      (by rw [← sq]; exact pow_ne_one_of_lt_orderOf (by omega) (by omega))
      (by rw [show b * b * b * b = b ^ 4 by simp [pow_succ, mul_assoc], ← h]
          exact pow_orderOf_eq_one b)
    have hob_ne5 : orderOf b ≠ 5 := fun h ↦ by
      have hadj_b : ∀ x : G, (SimpleGraph.mulCayley S).Adj x (x * b) := fun x ↦
        (hadj_iff x (x * b)).mpr (by rwa [inv_mul_cancel_left])
      have hb5 : 1 * b * b * b * b * b = 1 := by
        rw [show 1 * b * b * b * b * b = b ^ 5 by simp [pow_succ, mul_assoc], ← h]
        exact pow_orderOf_eq_one b
      have hadj_last : (SimpleGraph.mulCayley S).Adj (1 * b * b * b * b) 1 := by
        conv_rhs => rw [← hb5]
        exact hadj_b (1 * b * b * b * b)
      let p : (SimpleGraph.mulCayley S).Walk (1 : G) 1 :=
        .cons (hadj_b 1) (.cons (hadj_b (1 * b)) (.cons (hadj_b (1 * b * b))
          (.cons (hadj_b (1 * b * b * b)) (.cons hadj_last .nil))))
      have h_all_ne : ∀ m n : ℕ, m < 5 → n < 5 → m ≠ n → b ^ m ≠ b ^ n := by
        intro m n hm hn hmn hpow
        rcases lt_trichotomy m n with hlt | rfl | hgt
        · have hdiff : b ^ (n - m) = 1 := mul_left_cancel (a := b ^ m) (by
            rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), mul_one, hpow])
          exact pow_ne_one_of_lt_orderOf (by omega) (by omega) hdiff
        · exact hmn rfl
        · have hdiff : b ^ (m - n) = 1 := mul_left_cancel (a := b ^ n) (by
            rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), mul_one, hpow.symm])
          exact pow_ne_one_of_lt_orderOf (by omega) (by omega) hdiff
      have hp1 : (1 : G) * b = b ^ 1 := by simp
      have hp2 : (1 : G) * b * b = b ^ 2 := by simp [pow_succ]
      have hp3 : (1 : G) * b * b * b = b ^ 3 := by simp [pow_succ]
      have hp4 : (1 : G) * b * b * b * b = b ^ 4 := by simp [pow_succ]
      have h12 : (1 : G) * b ≠ 1 * b * b := by
        rw [hp2, hp1]; exact h_all_ne 1 2 (by omega) (by omega) (by omega)
      have h13 : (1 : G) * b ≠ 1 * b * b * b := by
        rw [hp3, hp1]; exact h_all_ne 1 3 (by omega) (by omega) (by omega)
      have h14 : (1 : G) * b ≠ 1 * b * b * b * b := by
        rw [hp4, hp1]; exact h_all_ne 1 4 (by omega) (by omega) (by omega)
      have h23 : (1 : G) * b * b ≠ 1 * b * b * b := by
        rw [hp3, hp2]; exact h_all_ne 2 3 (by omega) (by omega) (by omega)
      have h24 : (1 : G) * b * b ≠ 1 * b * b * b * b := by
        rw [hp4, hp2]; exact h_all_ne 2 4 (by omega) (by omega) (by omega)
      have h34 : (1 : G) * b * b * b ≠ 1 * b * b * b * b := by
        rw [hp4, hp3]; exact h_all_ne 3 4 (by omega) (by omega) (by omega)
      have h40 : (1 : G) * b * b * b * b ≠ 1 := by
        rw [hp4]; exact pow_ne_one_of_lt_orderOf (by omega) (by omega)
      have h10 : (1 : G) * b ≠ 1 := by rw [one_mul]; exact hb1
      have h20 : (1 : G) * b * b ≠ 1 := by
        rw [hp2]; exact pow_ne_one_of_lt_orderOf (by omega) (by omega)
      have h30 : (1 : G) * b * b * b ≠ 1 := by
        rw [hp3]; exact pow_ne_one_of_lt_orderOf (by omega) (by omega)
      have hp_cyc : p.IsCycle := by
        refine Walk.IsCycle.mk (Walk.IsCircuit.mk (Walk.IsTrail.mk ?_) (by simp [p])) ?_
        · simp only [p, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
          refine ⟨⟨fun h ↦ by
              rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
              · exact h12 h
              · exact h20 h.symm,
            fun h ↦ by
              rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
              · exact h13 h
              · exact h30 h.symm,
            fun h ↦ by
              rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
              · exact h14 h
              · exact h40 h.symm,
            fun h ↦ by
              rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
              · exact h10 h
              · exact h14 h⟩,
            ⟨fun h ↦ by
              rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
              · exact h23 h
              · exact h13 h,
            fun h ↦ by
              rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
              · exact h24 h
              · exact h14 h,
            fun h ↦ by
              rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
              · exact h20 h
              · exact h10 h⟩,
            ⟨fun h ↦ by
              rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
              · exact h34 h
              · exact h24 h,
            fun h ↦ by
              rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
              · exact h30 h
              · exact h20 h⟩,
            fun h ↦ by
              rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
              · exact h40 h
              · exact h30 h⟩
        · simp only [p, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
            List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
            and_true]
          exact ⟨⟨h12, h13, h14, h10⟩, ⟨h23, h24, h20⟩, ⟨h34, h30⟩, h40⟩
      have hlen : p.length = 5 := rfl
      have heg_le : (SimpleGraph.mulCayley S).egirth ≤ (p.length : ℕ∞) :=
        iInf_le_of_le (1 : G) (iInf_le_of_le p (iInf_le _ hp_cyc))
      rw [hlen] at heg_le
      exact absurd (Nat.cast_le.mp (hgirth.trans heg_le)) (by decide)
    have hconj : t * b * t = b ∨ t * b * t = b⁻¹ := by
      have hmem20 : orderOf b = 10 ∨ orderOf b = 20 := by
        rcases dvd_twenty_cases hob_dvd with h | h | h | h | h | h
        · exact absurd h hob_ne1
        · exact absurd h hob_ne2
        · exact absurd h hob_ne4
        · exact absurd h hob_ne5
        · exact Or.inl h
        · exact Or.inr h
      rcases hmem20 with h | h
      · let B := Subgroup.zpowers b
        have hBcard : Nat.card B = 10 := by rw [Nat.card_zpowers, h]
        have hBidx : B.index = 2 := by
          have := Subgroup.card_mul_index B
          rw [hBcard, Nat.card_eq_fintype_card, hcardG] at this; omega
        have hmem : t * b * t⁻¹ ∈ B :=
          (Subgroup.normal_of_index_eq_two hBidx).conj_mem b (Subgroup.mem_zpowers b) t
        rw [ht_inv, Subgroup.mem_zpowers_iff] at hmem
        obtain ⟨m, hm⟩ := hmem
        let r : ZMod 10 := (m : ZMod 10)
        have hpow_r : b ^ m = b ^ (ZMod.val r) := by
          rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, h]
          exact (ZMod.intCast_eq_intCast_iff m (ZMod.val r) 10).mp (by simp [r])
        rw [hpow_r] at hm
        have hord_r : orderOf (b ^ ZMod.val r) = 10 := by
          have hconj_ord : orderOf (t * b * t⁻¹) = orderOf b :=
            orderOf_injective (MulAut.conj t).toMonoidHom (MulAut.conj t).injective b
          rw [hm, show t * b * t = t * b * t⁻¹ by rw [ht_inv], hconj_ord, h]
        rw [orderOf_pow, h] at hord_r
        have hcop : Nat.Coprime 10 (ZMod.val r) := by
          have hdvd := Nat.gcd_dvd_left 10 (ZMod.val r)
          have hdiv := Nat.div_mul_cancel hdvd
          rw [hord_r] at hdiv
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 10) (hdiv.trans (mul_one 10).symm)
        have hsq_b : b ^ (ZMod.val r * ZMod.val r) = b := by
          have ht2 : t * t = 1 := by
            calc t * t = t⁻¹ * t := by rw [ht_inv]
              _ = 1 := inv_mul_cancel t
          have hconj_pow : (t * b * t⁻¹) ^ ZMod.val r = t * b ^ ZMod.val r * t⁻¹ := conj_pow
          calc
            b ^ (ZMod.val r * ZMod.val r) = (b ^ ZMod.val r) ^ ZMod.val r := pow_mul b _ _
            _ = (t * b * t) ^ ZMod.val r := by rw [hm]
            _ = t * (b ^ ZMod.val r) * t := by
              rw [show t * b * t = t * b * t⁻¹ by rw [ht_inv], hconj_pow, ht_inv]
            _ = (t * t) * b * (t * t) := by rw [hm]; group
            _ = b := by rw [ht2, one_mul, mul_one]
        have hr_sq : r * r = 1 := by
          have hpos : 1 ≤ ZMod.val r * ZMod.val r := by
            rcases eq_or_ne (ZMod.val r) 0 with h0 | hne0
            · simp [h0] at hcop
            · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hne0 hne0)
          have h1 : b ^ (ZMod.val r * ZMod.val r - 1) = 1 := mul_left_cancel (a := b) (by
            rw [← pow_succ', Nat.sub_add_cancel hpos, mul_one, hsq_b])
          have hdvd10 : 10 ∣ ZMod.val r * ZMod.val r - 1 := by
            conv_lhs => rw [← h]
            exact orderOf_dvd_of_pow_eq_one h1
          exact (ZMod.natCast_eq_natCast_iff (ZMod.val r * ZMod.val r) 1 10).mpr
            ((Nat.modEq_iff_dvd' hpos).mpr hdvd10).symm
        have h_zmod10 : ∀ x : ZMod 10, x * x = 1 → x = 1 ∨ x = -1 := by decide
        rcases h_zmod10 r hr_sq with hr1 | hrm1
        · left; have hv : ZMod.val r = 1 := by rw [hr1]; rfl
          rw [hv, pow_one] at hm; exact hm.symm
        · right; have hv : ZMod.val r = 9 := by rw [hrm1]; rfl
          rw [hv] at hm
          have hb9 : b ^ 9 = b⁻¹ := mul_left_cancel (a := b) (by
            rw [mul_inv_cancel, ← pow_succ', show 9 + 1 = 10 by omega, ← h, pow_orderOf_eq_one])
          exact hm.symm.trans hb9
      · left
        have hBtop : Subgroup.zpowers b = ⊤ := Subgroup.eq_top_of_card_eq _ (by
          rw [Nat.card_zpowers, h, Nat.card_eq_fintype_card, hcardG])
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hBtop ▸ trivial : t ∈ Subgroup.zpowers b)
        have hcomm : b ^ m * b = b * b ^ m := by
          calc b ^ m * b = b ^ m * b ^ (1 : ℤ) := by rw [zpow_one]
            _ = b ^ (m + 1) := (zpow_add b m 1).symm
            _ = b ^ (1 + m) := by rw [add_comm]
            _ = b ^ (1 : ℤ) * b ^ m := zpow_add b 1 m
            _ = b * b ^ m := by rw [zpow_one]
        calc
          b ^ m * b * b ^ m = b * (b ^ m * b ^ m) := by rw [hcomm, mul_assoc]
          _ = b := by
            have hid : b ^ m * b ^ m = 1 := by
              calc b ^ m * b ^ m = (b ^ m)⁻¹ * b ^ m := by rw [ht_inv]
                _ = 1 := inv_mul_cancel _
            rw [hid, mul_one]
    rcases hconj with hcomm | hanti
    · exact mulCayley_no_short_relation hgirth (g₁ := t) (g₂ := b) (g₃ := t) (g₄ := b⁻¹)
        ((hS'_mem t).mp htS).1 ((hS'_mem b).mp hbS).1
        ((hS'_mem t).mp htS).1 ((hS'_mem b⁻¹).mp hbinvS).1
        ht1 hb1 ht1 (inv_ne_one.mpr hb1)
        (fun h1 ↦ htbinv (eq_inv_of_mul_eq_one_left h1))
        (fun h1 ↦ htbinv (eq_inv_of_mul_eq_one_right h1))
        (fun h1 ↦ htb (by
          calc t = (t * b⁻¹) * b := by rw [inv_mul_cancel_right]
               _ = b := by rw [h1, one_mul]))
        (fun h1 ↦ htb (by
          calc t = b * (b⁻¹ * t) := by rw [mul_inv_cancel_left]
               _ = b := by rw [h1, mul_one]))
        (by rw [hcomm, mul_inv_cancel])
    · exact mulCayley_no_short_relation hgirth (g₁ := t) (g₂ := b) (g₃ := t) (g₄ := b)
        ((hS'_mem t).mp htS).1 ((hS'_mem b).mp hbS).1
        ((hS'_mem t).mp htS).1 ((hS'_mem b).mp hbS).1
        ht1 hb1 ht1 hb1
        (fun h1 ↦ htbinv (eq_inv_of_mul_eq_one_left h1))
        (fun h1 ↦ htbinv (eq_inv_of_mul_eq_one_right h1))
        (fun h1 ↦ htbinv (eq_inv_of_mul_eq_one_left h1))
        (fun h1 ↦ htbinv (eq_inv_of_mul_eq_one_right h1))
        (by rw [hanti, inv_mul_cancel])
  · push Not at hex_noninv
    obtain ⟨t₁, t₂, t₃, h12, h13, h23, hS'3⟩ := Finset.card_eq_three.mp hS'_card
    have ht₁S : t₁ ∈ S' := by rw [hS'3]; simp
    have ht₂S : t₂ ∈ S' := by rw [hS'3]; simp
    have ht₃S : t₃ ∈ S' := by rw [hS'3]; simp
    have hinv_of : ∀ u ∈ S', u * u = 1 := fun u hu ↦ mul_eq_one_iff_inv_eq.mpr (hex_noninv u hu)
    have ht₁_inv := hinv_of t₁ ht₁S
    have ht₂_inv := hinv_of t₂ ht₂S
    have ht₃_inv := hinv_of t₃ ht₃S
    have ht₁1 : t₁ ≠ 1 := ((hS'_mem t₁).mp ht₁S).2
    have ht₂1 : t₂ ≠ 1 := ((hS'_mem t₂).mp ht₂S).2
    have ht₃1 : t₃ ≠ 1 := ((hS'_mem t₃).mp ht₃S).2
    have hprod_ord : ∀ u v : G, u ∈ S' → v ∈ S' → u ≠ v →
        orderOf (u * v) = 5 ∨ orderOf (u * v) = 10 := by
      intro u v huS hvS huv
      have hu_inv := hinv_of u huS; have hv_inv := hinv_of v hvS
      have hu1 : u ≠ 1 := ((hS'_mem u).mp huS).2; have hv1 : v ≠ 1 := ((hS'_mem v).mp hvS).2
      have hdvd : orderOf (u * v) ∣ 20 := hcardG ▸ orderOf_dvd_card
      have hne1 : orderOf (u * v) ≠ 1 := fun h ↦ huv (by
        have huv1 : u * v = 1 := orderOf_eq_one_iff.mp h
        calc u = (u * v) * v := by rw [mul_assoc, hv_inv, mul_one]
             _ = v := by rw [huv1, one_mul])
      have hne2 : orderOf (u * v) ≠ 2 := fun h ↦ mulCayley_no_short_relation hgirth
        (g₁ := u) (g₂ := v) (g₃ := u) (g₄ := v)
        ((hS'_mem u).mp huS).1 ((hS'_mem v).mp hvS).1 ((hS'_mem u).mp huS).1 ((hS'_mem v).mp hvS).1
        hu1 hv1 hu1 hv1
        (fun h1 ↦ huv (by calc u = (u * v) * v := by rw [mul_assoc, hv_inv, mul_one]
                              _ = v := by rw [h1, one_mul]))
        (fun h1 ↦ huv (Eq.symm (by
          calc v = (v * u) * u := by rw [mul_assoc, hu_inv, mul_one]
               _ = u := by rw [h1, one_mul])))
        (fun h1 ↦ huv (by calc u = (u * v) * v := by rw [mul_assoc, hv_inv, mul_one]
                              _ = v := by rw [h1, one_mul]))
        (fun h1 ↦ huv (Eq.symm (by
          calc v = (v * u) * u := by rw [mul_assoc, hu_inv, mul_one]
               _ = u := by rw [h1, one_mul])))
        (by rw [show u * v * u * v = (u * v) ^ 2 by rw [sq, mul_assoc], ← h]
            exact pow_orderOf_eq_one (u * v))
      have hne4 : orderOf (u * v) ≠ 4 := fun h ↦ by
        have hdih_card : Nat.card (Subgroup.closure ({u, v} : Set G)) = 8 := by
          rw [← Nat.card_congr (dihedralClosureMulEquiv hu_inv hv_inv hu1 hv1 h).toEquiv,
            DihedralGroup.nat_card]
        have hdvd20 : 8 ∣ 20 := by
          rw [← hdih_card, ← hcardG, ← Nat.card_eq_fintype_card]
          exact Subgroup.card_subgroup_dvd_card _
        omega
      have hne20 : orderOf (u * v) ≠ 20 := fun h ↦ hne2 (by
        have htop : Subgroup.zpowers (u * v) = ⊤ := Subgroup.eq_top_of_card_eq _ (by
          rw [Nat.card_zpowers, h, Nat.card_eq_fintype_card, hcardG])
        obtain ⟨a, ha⟩ :=
          Subgroup.mem_zpowers_iff.mp (htop ▸ trivial : u ∈ Subgroup.zpowers (u * v))
        obtain ⟨b', hb'⟩ :=
          Subgroup.mem_zpowers_iff.mp (htop ▸ trivial : v ∈ Subgroup.zpowers (u * v))
        have huv_comm : u * v = v * u := by
          calc u * v = (u * v) ^ a * (u * v) ^ b' := by rw [ha, hb']
               _ = (u * v) ^ (a + b') := (zpow_add _ a b').symm
               _ = (u * v) ^ (b' + a) := by rw [add_comm]
               _ = (u * v) ^ b' * (u * v) ^ a := zpow_add _ b' a
               _ = v * u := by rw [ha, hb']
        have hsq1 : (u * v) ^ 2 = 1 := by
          calc (u * v) ^ 2 = u * (v * u) * v := by rw [sq]; group
            _ = (u * u) * (v * v) := by rw [← huv_comm]; group
            _ = 1 := by rw [hu_inv, hv_inv, mul_one]
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact orderOf_eq_prime hsq1 (fun h1 ↦ hne1 (h ▸ orderOf_eq_one_iff.mpr h1)))
      rcases dvd_twenty_cases hdvd with h | h | h | h | h | h
      · exact absurd h hne1
      · exact absurd h hne2
      · exact absurd h hne4
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hne20
    have hcontra_of_ord10 : ∀ u v : G, u ∈ S' → v ∈ S' → u ≠ v → orderOf (u * v) = 10 → False := by
      intro u v huS hvS _ h10
      let H := Subgroup.closure ({u, v} : Set G)
      have hφ_sub := dihedralClosureMulEquiv (hinv_of u huS) (hinv_of v hvS)
        ((hS'_mem u).mp huS).2 ((hS'_mem v).mp hvS).2 h10
      have hHtop : H = ⊤ := Subgroup.eq_top_of_card_eq H (by
        rw [← Nat.card_congr hφ_sub.toEquiv, DihedralGroup.nat_card,
          Nat.card_eq_fintype_card, hcardG])
      let φ : DihedralGroup 10 ≃* G :=
        hφ_sub.trans ((MulEquiv.subgroupCongr hHtop).trans Subgroup.topEquiv)
      exact (not_iso_mulCayley_dihedralTen (φ.symm '' S)).false ((mulCayleyEquivComap φ S).trans e)
    rcases hprod_ord t₁ t₂ ht₁S ht₂S h12 with h12_5 | h12_10
    · rcases hprod_ord t₁ t₃ ht₁S ht₃S h13 with h13_5 | h13_10
      · let H := Subgroup.closure ({t₁, t₂} : Set G)
        have hφ5 := dihedralClosureMulEquiv ht₁_inv ht₂_inv ht₁1 ht₂1 h12_5
        have hHcard : Nat.card H = 10 := by
          rw [← Nat.card_congr hφ5.toEquiv, DihedralGroup.nat_card]
        have hHidx : H.index = 2 := by
          have := Subgroup.card_mul_index H
          rw [hHcard, Nat.card_eq_fintype_card, hcardG] at this; omega
        have ht₃_notin : t₃ ∉ H := fun ht₃H ↦ by
          have htopH : (⊤ : Subgroup G) ≤ H := by
            rw [← hgen, Subgroup.closure_le]
            intro x hx
            rw [hS'3, Finset.mem_coe, Finset.mem_insert, Finset.mem_insert,
              Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact Subgroup.subset_closure (by simp)
            · exact Subgroup.subset_closure (by simp)
            · exact ht₃H
          have := Subgroup.card_le_of_le htopH
          rw [Subgroup.card_top, Nat.card_eq_fintype_card, hHcard] at this; omega
        have ht₁t₃_notin : t₁ * t₃ ∉ H := fun h ↦ ht₃_notin (by
          have hmul := H.mul_mem (Subgroup.subset_closure (by simp) : t₁ ∈ H) h
          rwa [← mul_assoc, ht₁_inv, one_mul] at hmul)
        have hsq_mem : ∀ x : G, x * x ∈ H := fun x ↦ by
          by_cases hxH : x ∈ H
          · exact H.mul_mem hxH hxH
          · have hq1x : (QuotientGroup.mk (s := H) 1) ≠ QuotientGroup.mk (s := H) x := fun h ↦
              hxH (by simpa [QuotientGroup.eq] using h)
            have huniv : ({QuotientGroup.mk (s := H) 1, QuotientGroup.mk (s := H) x} :
                Finset (G ⧸ H)) = Finset.univ :=
              Finset.eq_univ_of_card _ (by
                rw [Finset.card_pair hq1x, ← Nat.card_eq_fintype_card]
                exact hHidx.symm)
            have hmem2 : QuotientGroup.mk (s := H) (x * x) ∈
                ({QuotientGroup.mk (s := H) 1, QuotientGroup.mk (s := H) x} :
                  Finset (G ⧸ H)) := by
              rw [huniv]; exact Finset.mem_univ _
            rw [Finset.mem_insert, Finset.mem_singleton, QuotientGroup.eq,
              QuotientGroup.eq] at hmem2
            rcases hmem2 with h1 | h2
            · simpa using H.inv_mem h1
            · exfalso; apply hxH
              have hinv_x : x⁻¹ ∈ H := by
                have heq : (x * x)⁻¹ * x = x⁻¹ := by group
                rwa [heq] at h2
              simpa using H.inv_mem hinv_x
        have h5_in_H : (t₁ * t₃) ^ 5 ∈ H := by
          rw [show (t₁ * t₃) ^ 5 = 1 from h13_5 ▸ pow_orderOf_eq_one (t₁ * t₃)]; exact H.one_mem
        have h6 : (t₁ * t₃) ^ 6 ∈ H := by
          rw [show (t₁ * t₃) ^ 6 = ((t₁ * t₃) ^ 3) * ((t₁ * t₃) ^ 3) by group]
          exact hsq_mem _
        have hmul := H.mul_mem (H.inv_mem h5_in_H) h6
        rw [show ((t₁ * t₃) ^ 5)⁻¹ * (t₁ * t₃) ^ 6 = t₁ * t₃ by group] at hmul
        exact ht₁t₃_notin hmul
      · exact hcontra_of_ord10 t₁ t₃ ht₁S ht₃S h13 h13_10
    · exact hcontra_of_ord10 t₁ t₂ ht₁S ht₂S h12 h12_10

/-- Section 2 (line 115) summary: every `starTranspositionGraph k ℓ` (`0 < k`, `0 < ℓ`) is
vertex-transitive, `ST_2^2` is isomorphic to a Cayley graph (`Multiplicative (ZMod 6)`), and
`ST_2^3` is not isomorphic to `SimpleGraph.mulCayley S` for any group `G : Type*` and `S : Set G`.
-/
theorem vertexTransitive_and_cayley_dichotomy_starTransposition :
    (∀ {k ℓ : ℕ}, 0 < k → 0 < ℓ → (starTranspositionGraph k ℓ).IsVertexTransitive) ∧
      (∃ (G : Type) (_ : Group G) (S : Set G),
        Nonempty (SimpleGraph.mulCayley S ≃g starTranspositionGraph 2 2)) ∧
      (∀ (G : Type*) [Group G] (S : Set G),
        IsEmpty (SimpleGraph.mulCayley S ≃g starTranspositionGraph 2 3)) :=
  ⟨fun hk hℓ ↦ isVertexTransitive_starTranspositionGraph hk hℓ,
    exists_iso_mulCayley_starTransposition_two_two,
    fun G _ S ↦ not_exists_iso_mulCayley_starTransposition_two_three G S⟩

end CayleyAndNonCayley

end Papers.arxiv_2602_09965
