module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Rutschmann, "Small and Large
   Quasi-Kernels in General Digraphs", arXiv:2610.29659, https://arxiv.org/abs/2610.29659.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Papers.arxiv_2610_29659.Preliminaries

/-!
# Reduction from the Small to the Large Quasi-Kernel Conjecture

This module formalizes the reduction from bounds on the Large Quasi-Kernel Conjecture to bounds on
the Small Quasi-Kernel Conjecture via blue-vertex quasi-kernel bounds, Chvátal–Lovász (CL) step
sequences, maximal matchings, and unbalanced digraph blowups under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_29659.blue_reduction`: transforms a general closed out-neighborhood lower
  bound `f` for quasi-kernels into a blue-vertex lower bound
  `(1 - √(1 - β)) * f ⌈(1 - √(1 - β)) * n⌉₊` whenever `|B| ≥ β * n` with `β > 0`.
- `Papers.arxiv_2610_29659.big_matching`, `Papers.arxiv_2610_29659.big_matching_real`: every
  finite loopless digraph `D` with a matching `M` in `D.toSimpleGraphInclusive` admits a
  quasi-kernel `Q` of size at most `Nat.card V - M.edgeSet.ncard`.
- `Papers.arxiv_2610_29659.small_reduction`: transforms a half-density blue-vertex quasi-kernel
  lower bound `g` into an upper bound `Nat.card V - (1 / 3) * g (2 * Nat.card V)` on quasi-kernel
  size in source-free finite loopless digraphs.
- `Papers.arxiv_2610_29659.not_small_reduction_ge_literal`: concrete counterexample on the
  directed 3-cycle `Digraph.cycleFinThree` refuting the literal `≥` inequality printed in the
  source statement of the second reduction lemma.
- `Papers.arxiv_2610_29659.main_reduction`: combines `blue_reduction` at `β = 1 / 2` with
  `small_reduction` to deduce the sublinear reduction from large to small quasi-kernels.

## Source correspondence

- `arxiv.tex` (Section 1, lines 190–195; Section 4, lines 535–642):
  - `\label{lemm:blue_reduction}` (lines 547–553, 573–588): `blue_reduction`.
  - `\label{lemm:big_matching}` (lines 593–603): `big_matching`, `big_matching_real`.
  - `\label{lemm:small_reduction}` (lines 554–559, 605–641): `small_reduction`.
  - `\label{theo:main_reduction}` (lines 190–195, 538, 560–571): `main_reduction`.

## Formalization Notes

- In `arXiv:2610.29659v1` (`arxiv.tex`, lines 558, 561, and 569),
  the conclusion of `\label{lemm:small_reduction}` and its citation in lines 561 and 569 are
  printed with a reversed inequality sign `$|Q| \ge n - \frac{1}{3} g(2n)$`. Both the proof on
  line 634 (`$|Q| \le |V(M)| + (n - |N^+_{D'}[Q'] \cap B|) \le 2|M| + n - g(2n) \le
  n - \frac{1}{3} g(2n)$`) and `\label{theo:main_reduction}` (lines 194 and 538) establish the
  upper bound `$|Q| \le n - \frac{1}{3} g(2n)$`. Here `small_reduction` formalizes the upper bound,
  and `not_small_reduction_ge_literal` exhibits a concrete non-decreasing function `g` (obtained
  from `large_root_n` via `blue_reduction` at `β = 1 / 2`) for which the literal `≥` inequality
  fails on the source-free loopless directed 3-cycle `Digraph.cycleFinThree`.
-/

@[expose] public section

namespace Papers.arxiv_2610_29659

/-! ### 1. Finite Equivalence Transport Helpers -/

section TransportHelpers

private noncomputable def equivFinNatCard (W : Type*) [Finite W] : W ≃ Fin (Nat.card W) :=
  let _ : Fintype W := Fintype.ofFinite W
  Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm

private def mapDigraphEquiv {W W' : Type*} (D : Digraph W) (e : W ≃ W') : Digraph W' where
  Adj a b := D.Adj (e.symm a) (e.symm b)

private def isoMapDigraphEquiv {W W' : Type*} (D : Digraph W) (e : W ≃ W') :
    D.Iso (mapDigraphEquiv D e) where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_rel_iff' := by
    intro a b
    change D.Adj (e.symm (e a)) (e.symm (e b)) ↔ D.Adj a b
    rw [e.symm_apply_apply, e.symm_apply_apply]

private lemma lift_fin_large_bound {f : ℕ → ℝ}
    (hf : ∀ (m : ℕ) (E : Digraph (Fin m)), E.IsLoopless →
      ∃ Q : Set (Fin m), E.IsStepKernel 2 Q ∧ f m ≤ ((E.closedOutImage Q).ncard : ℝ))
    {W : Type*} [Finite W] {E : Digraph W} (hE : E.IsLoopless) :
    ∃ Q : Set W, E.IsStepKernel 2 Q ∧ f (Nat.card W) ≤ ((E.closedOutImage Q).ncard : ℝ) := by
  let e := equivFinNatCard W
  let φ := isoMapDigraphEquiv E e
  obtain ⟨Q', hQ', hle⟩ := hf (Nat.card W) (mapDigraphEquiv E e) (φ.isLoopless_iff.mp hE)
  refine ⟨φ.symm '' Q', (Digraph.Iso.isStepKernel_image_iff φ.symm).mpr hQ', ?_⟩
  have himg := (Digraph.Iso.image_closedOutImage φ.symm Q').symm
  rw [himg, Set.ncard_image_of_injective _ φ.symm.injective]
  exact hle

private lemma lift_fin_blue_bound {g : ℕ → ℝ}
    (hg : ∀ (m : ℕ) (E : Digraph (Fin m)) (B : Set (Fin m)),
      E.IsLoopless → (m : ℝ) / 2 ≤ (B.ncard : ℝ) →
      ∃ Q : Set (Fin m), E.IsStepKernel 2 Q ∧
        g m ≤ (((E.closedOutImage Q ∩ B).ncard : ℕ) : ℝ))
    {W : Type*} [Finite W] {E : Digraph W} {B : Set W} (hE : E.IsLoopless)
    (hB : (Nat.card W : ℝ) / 2 ≤ (B.ncard : ℝ)) :
    ∃ Q : Set W, E.IsStepKernel 2 Q ∧
      g (Nat.card W) ≤ (((E.closedOutImage Q ∩ B).ncard : ℕ) : ℝ) := by
  let e := equivFinNatCard W
  let φ := isoMapDigraphEquiv E e
  have hB' : (Nat.card W : ℝ) / 2 ≤ ((φ '' B).ncard : ℝ) := by
    rwa [Set.ncard_image_of_injective _ φ.injective]
  obtain ⟨Q', hQ', hle⟩ :=
    hg (Nat.card W) (mapDigraphEquiv E e) (φ '' B) (φ.isLoopless_iff.mp hE) hB'
  refine ⟨φ.symm '' Q', (Digraph.Iso.isStepKernel_image_iff φ.symm).mpr hQ', ?_⟩
  have himg := (Digraph.Iso.image_closedOutImage φ.symm Q').symm
  have hB_symm : φ.symm '' (φ '' B) = B := by
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
      have heq : y = x := by simpa [φ] using hxy
      exact heq ▸ hy
    · intro hx
      exact ⟨φ x, ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩
  have hinter : E.closedOutImage (φ.symm '' Q') ∩ B =
      φ.symm '' ((mapDigraphEquiv E e).closedOutImage Q' ∩ (φ '' B)) := by
    rw [himg, Set.image_inter φ.symm.injective, hB_symm]
  rw [hinter, Set.ncard_image_of_injective _ φ.symm.injective]
  exact hle

end TransportHelpers

/-! ### 2. Blue-Vertex Quasi-Kernel Reduction -/

section BlueReduction

private lemma blue_cl_prune {V : Type*} [Finite V] (D : Digraph V) (B : Set V) (s : ℝ) :
    ∀ (m : ℕ) (U : Set V), U.ncard = m → IsCLSubset D U →
      ∃ W : Set V, W ⊆ U ∧ IsCLSubset D W ∧
        s * ((U \ W).ncard : ℝ) ≤ (((U \ W) \ B).ncard : ℝ) ∧
        ∀ S : Set W, (D.induce W).IsStableSet S →
          (1 - s) * (((D.induce W).closedOutImage S).ncard : ℝ) ≤
            (((((↑) '' ((D.induce W).closedOutImage S)) ∩ B).ncard : ℕ) : ℝ) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro U hm hU_cl
    by_cases hbad : ∃ S : Set U, (D.induce U).IsStableSet S ∧
        (((((↑) '' ((D.induce U).closedOutImage S)) ∩ B).ncard : ℕ) : ℝ) <
          (1 - s) * (((D.induce U).closedOutImage S).ncard : ℝ)
    · obtain ⟨S, hS_st, hS_lt⟩ := hbad
      let NS : Set V := (↑) '' ((D.induce U).closedOutImage S)
      have hNS_sub : NS ⊆ U := by
        rintro _ ⟨x, -, rfl⟩
        exact x.2
      have hNS_ncard : NS.ncard = ((D.induce U).closedOutImage S).ncard :=
        Set.ncard_image_of_injective _ Subtype.val_injective
      have hNS_pos : 0 < NS.ncard := by
        by_contra hzero
        have h0 : ((D.induce U).closedOutImage S).ncard = 0 := by omega
        rw [h0, Nat.cast_zero, mul_zero] at hS_lt
        exact not_lt_of_ge (Nat.cast_nonneg _) hS_lt
      have hNS_nonB : s * (NS.ncard : ℝ) ≤ ((NS \ B).ncard : ℝ) := by
        have hpart : (NS ∩ B).ncard + (NS \ B).ncard = NS.ncard :=
          Set.ncard_inter_add_ncard_sdiff_eq_ncard NS B (Set.toFinite NS)
        have hpart_real : ((NS ∩ B).ncard : ℝ) + ((NS \ B).ncard : ℝ) = (NS.ncard : ℝ) := by
          exact_mod_cast hpart
        rw [← hNS_ncard] at hS_lt
        linarith
      let U' : Set V := (↑) '' clStepSet (D.induce U) S
      have hU'_cl : IsCLSubset D U' := hU_cl.trans_induce (IsCLSubset.clStepSet hS_st)
      have hU'_eq : U' = U \ NS := by
        ext v
        simp only [U', NS, Set.mem_image, mem_clStepSet_iff, Set.mem_sdiff]
        constructor
        · rintro ⟨x, hxNot, rfl⟩
          exact ⟨x.2, fun ⟨y, hy, hyv⟩ ↦ hxNot ((Subtype.ext hyv) ▸ hy)⟩
        · rintro ⟨hvU, hvNot⟩
          exact ⟨⟨v, hvU⟩, fun hvMem ↦ hvNot ⟨⟨v, hvU⟩, hvMem, rfl⟩, rfl⟩
      have hU'_sub : U' ⊆ U := hU'_eq ▸ Set.sdiff_subset
      have hU'_lt : U'.ncard < m := by
        obtain ⟨z, hzNS⟩ := (Set.ncard_pos (Set.toFinite NS)).mp hNS_pos
        rw [← hm]
        refine Set.ncard_lt_ncard ⟨hU'_sub, fun hsub ↦ ?_⟩ (Set.toFinite U)
        have hzU' : z ∈ U' := hsub (hNS_sub hzNS)
        rw [hU'_eq] at hzU'
        exact hzU'.2 hzNS
      obtain ⟨W, hWU', hW_cl, hW_nonB, hW_good⟩ := ih U'.ncard hU'_lt U' rfl hU'_cl
      have hWU : W ⊆ U := hWU'.trans hU'_sub
      have hdisj : Disjoint NS (U' \ W) := by
        rw [hU'_eq]
        exact Set.disjoint_left.mpr fun _ hxNS hxDiff ↦ hxDiff.1.2 hxNS
      have hdiff_eq : U \ W = NS ∪ (U' \ W) := by
        rw [hU'_eq]
        ext x
        simp only [Set.mem_sdiff, Set.mem_union]
        constructor
        · rintro ⟨hxU, hxNotW⟩
          by_cases hxNS : x ∈ NS
          · exact .inl hxNS
          · exact .inr ⟨⟨hxU, hxNS⟩, hxNotW⟩
        · rintro (hxNS | ⟨⟨hxU, _⟩, hxNotW⟩)
          · exact ⟨hNS_sub hxNS, fun hxW ↦ (hU'_eq ▸ hWU' hxW).2 hxNS⟩
          · exact ⟨hxU, hxNotW⟩
      have hdiff_ncard : (U \ W).ncard = NS.ncard + (U' \ W).ncard := by
        rw [hdiff_eq]
        exact Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
      have hdiffB_eq : (U \ W) \ B = (NS \ B) ∪ ((U' \ W) \ B) := by
        rw [hdiff_eq, Set.union_sdiff_distrib]
      have hdisjB : Disjoint (NS \ B) ((U' \ W) \ B) :=
        hdisj.mono Set.sdiff_subset Set.sdiff_subset
      have hdiffB_ncard : ((U \ W) \ B).ncard = (NS \ B).ncard + ((U' \ W) \ B).ncard := by
        rw [hdiffB_eq]
        exact Set.ncard_union_eq hdisjB (Set.toFinite _) (Set.toFinite _)
      refine ⟨W, hWU, hW_cl, ?_, hW_good⟩
      have h1 : ((U \ W).ncard : ℝ) = (NS.ncard : ℝ) + ((U' \ W).ncard : ℝ) := by
        exact_mod_cast hdiff_ncard
      have h2 : (((U \ W) \ B).ncard : ℝ) =
          ((NS \ B).ncard : ℝ) + (((U' \ W) \ B).ncard : ℝ) := by
        exact_mod_cast hdiffB_ncard
      rw [h1, h2, mul_add]
      linarith
    · push Not at hbad
      refine ⟨U, le_rfl, hU_cl, ?_, hbad⟩
      simp

/-- If a non-decreasing function `f : ℕ → ℝ` lower-bounds the closed out-neighborhood size of some
quasi-kernel in every finite loopless digraph, then for every `β > 0` and every blue subset `B` of
density at least `β` in a finite loopless digraph `D`, there exists a quasi-kernel `Q` of `D` whose
closed out-neighborhood contains at least `(1 - √(1 - β)) * f ⌈(1 - √(1 - β)) * Nat.card V⌉₊`
vertices of `B`. -/
theorem blue_reduction {f : ℕ → ℝ} (hf_mono : Monotone f)
    (hf : ∀ (m : ℕ) (E : Digraph (Fin m)), E.IsLoopless →
      ∃ Q : Set (Fin m), E.IsStepKernel 2 Q ∧ f m ≤ ((E.closedOutImage Q).ncard : ℝ))
    {V : Type*} [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {β : ℝ} (hβ : 0 < β) {B : Set V} (hB : β * (Nat.card V : ℝ) ≤ (B.ncard : ℝ)) :
    ∃ Q : Set V, D.IsStepKernel 2 Q ∧
      (1 - Real.sqrt (1 - β)) * f ⌈(1 - Real.sqrt (1 - β)) * (Nat.card V : ℝ)⌉₊ ≤
        (((D.closedOutImage Q ∩ B).ncard : ℕ) : ℝ) := by
  have hsqrt_le_one : Real.sqrt (1 - β) ≤ 1 := by
    calc
      Real.sqrt (1 - β) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hc_nonneg : 0 ≤ 1 - Real.sqrt (1 - β) := by linarith
  by_cases hne : Nonempty V
  · let n : ℕ := Nat.card V
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hB_le_n : B.ncard ≤ n := by
      simpa only [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ B) Set.finite_univ
    have hB_le_real : (B.ncard : ℝ) ≤ 1 * (n : ℝ) := by
      rw [one_mul]
      exact_mod_cast hB_le_n
    have hβ_le_one : β ≤ 1 := le_of_mul_le_mul_right (hB.trans hB_le_real) hn_pos
    rcases eq_or_lt_of_le hβ_le_one with rfl | hβ_lt
    · have hn_le_B : n ≤ B.ncard := by
        have h1 : (n : ℝ) ≤ (B.ncard : ℝ) := by simpa only [one_mul] using hB
        exact_mod_cast h1
      have hB_univ : B = Set.univ := by
        refine Set.eq_of_subset_of_ncard_le (Set.subset_univ B) ?_ Set.finite_univ
        rwa [Set.ncard_univ]
      obtain ⟨Q, hQ, hQ_bound⟩ := lift_fin_large_bound hf hD
      refine ⟨Q, hQ, ?_⟩
      rw [sub_self, Real.sqrt_zero, sub_zero, one_mul, one_mul, Nat.ceil_natCast, hB_univ,
        Set.inter_univ]
      exact hQ_bound
    · let s : ℝ := Real.sqrt (1 - β)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
      have hs_sq : s * s = 1 - β := Real.mul_self_sqrt (by linarith)
      obtain ⟨W, -, hW_cl, hW_nonB, hW_good⟩ :=
        blue_cl_prune D B s (Set.univ : Set V).ncard Set.univ rfl IsCLSubset.refl
      have hcompl_le : ((Set.univ \ W) \ B).ncard ≤ Bᶜ.ncard := by
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        exact fun x hx ↦ hx.2
      have hBc_part : B.ncard + Bᶜ.ncard = n := Set.ncard_add_ncard_compl B
      have hBc_real : (Bᶜ.ncard : ℝ) ≤ (1 - β) * (n : ℝ) := by
        have h1 : (B.ncard : ℝ) + (Bᶜ.ncard : ℝ) = (n : ℝ) := by exact_mod_cast hBc_part
        linarith
      have hdel_mul : s * ((Set.univ \ W).ncard : ℝ) ≤ s * (s * (n : ℝ)) := by
        have h1 : (((Set.univ \ W) \ B).ncard : ℝ) ≤ (Bᶜ.ncard : ℝ) := by
          exact_mod_cast hcompl_le
        calc
          s * ((Set.univ \ W).ncard : ℝ) ≤ (((Set.univ \ W) \ B).ncard : ℝ) := hW_nonB
          _ ≤ (Bᶜ.ncard : ℝ) := h1
          _ ≤ (1 - β) * (n : ℝ) := hBc_real
          _ = s * (s * (n : ℝ)) := by rw [← mul_assoc, hs_sq]
      have hdel_le : ((Set.univ \ W).ncard : ℝ) ≤ s * (n : ℝ) :=
        le_of_mul_le_mul_left hdel_mul hs_pos
      have hW_part : W.ncard + (Set.univ \ W).ncard = n := by
        rw [← Set.compl_eq_univ_sdiff]
        exact Set.ncard_add_ncard_compl W
      have hW_ge_real : (1 - s) * (n : ℝ) ≤ (W.ncard : ℝ) := by
        have h1 : (W.ncard : ℝ) + ((Set.univ \ W).ncard : ℝ) = (n : ℝ) := by
          exact_mod_cast hW_part
        linarith
      have hceil_le : ⌈(1 - s) * (n : ℝ)⌉₊ ≤ W.ncard := Nat.ceil_le.mpr hW_ge_real
      obtain ⟨Q_W, hQ_W, hQ_W_bound⟩ := lift_fin_large_bound hf (hD.induce W)
      rw [Nat.card_coe_set_eq W] at hQ_W_bound
      have hf_le : f ⌈(1 - s) * (n : ℝ)⌉₊ ≤ (((D.induce W).closedOutImage Q_W).ncard : ℝ) :=
        (hf_mono hceil_le).trans hQ_W_bound
      have hblue_W :
          (1 - s) * f ⌈(1 - s) * (n : ℝ)⌉₊ ≤
            (((((↑) '' ((D.induce W).closedOutImage Q_W)) ∩ B).ncard : ℕ) : ℝ) :=
        (mul_le_mul_of_nonneg_left hf_le hc_nonneg).trans (hW_good Q_W hQ_W.isStableSet)
      obtain ⟨Q, hQ, -, hcov_sub⟩ := hW_cl.exists_isStepKernel_superset hD hQ_W
      have hinter_le :
          ((((↑) '' ((D.induce W).closedOutImage Q_W)) ∩ B).ncard : ℝ) ≤
            ((D.closedOutImage Q ∩ B).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left B hcov_sub) (Set.toFinite _)
      exact ⟨Q, hQ, hblue_W.trans hinter_le⟩
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have hcard0 : Nat.card V = 0 := Nat.card_eq_zero.mpr (.inl ‹IsEmpty V›)
    obtain ⟨Q₀, -, hf0⟩ := hf 0 ⊥ Digraph.isLoopless_bot
    have hQ₀_empty : ((⊥ : Digraph (Fin 0)).closedOutImage Q₀) = ∅ :=
      Set.eq_empty_of_isEmpty _
    rw [hQ₀_empty, Set.ncard_empty, Nat.cast_zero] at hf0
    refine ⟨∅, ⟨Digraph.isStableSet_empty D, fun v ↦ isEmptyElim v⟩, ?_⟩
    rw [hcard0, Nat.cast_zero, mul_zero, Nat.ceil_zero, D.closedOutImage_empty, Set.empty_inter,
      Set.ncard_empty, Nat.cast_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hc_nonneg hf0

end BlueReduction

/-! ### 3. Quasi-Kernel Bound from Matchings -/

section MatchingBound

private lemma big_matching_aux :
    ∀ (k : ℕ) {V : Type*} [Finite V] {D : Digraph V},
      D.IsLoopless → ∀ (M : D.toSimpleGraphInclusive.Subgraph),
        M.IsMatching → M.edgeSet.ncard = k →
        ∃ Q : Set V, D.IsStepKernel 2 Q ∧ Q.ncard + M.edgeSet.ncard ≤ Nat.card V := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro V _ D hD M hM hk
    by_cases hne : M.edgeSet.Nonempty
    · obtain ⟨e₀, he₀⟩ := hne
      have hex_arc : ∃ u v : V, u ≠ v ∧ D.Adj u v ∧ M.Adj u v := by
        induction e₀ using Sym2.ind with
        | _ x y =>
          have hxyM : M.Adj x y := SimpleGraph.Subgraph.mem_edgeSet.mp he₀
          have hxyG : (SimpleGraph.fromRel D.Adj).Adj x y := M.adj_sub hxyM
          rw [SimpleGraph.fromRel_adj] at hxyG
          rcases hxyG.2 with hxyD | hyxD
          · exact ⟨x, y, hxyG.1, hxyD, hxyM⟩
          · exact ⟨y, x, hxyG.1.symm, hyxD, hxyM.symm⟩
      obtain ⟨u, v, hne_uv, huvD, huvM⟩ := hex_arc
      let U : Set V := clStepSet D {u}
      let N : Set V := D.closedOutNeighborhood u
      have hmemU : ∀ w : V, w ∈ U ↔ w ∉ N := by
        intro w
        rw [mem_clStepSet_iff, D.closedOutImage_singleton]
      have huN : u ∈ N := D.self_mem_closedOutNeighborhood u
      have hvN : v ∈ N := D.mem_closedOutNeighborhood_of_adj huvD
      let M_U : (D.induce U).toSimpleGraphInclusive.Subgraph :=
        { verts := {a : U | a.1 ∈ M.verts ∧ ∀ z : V, M.Adj a.1 z → z ∈ U}
          Adj := fun a b ↦ M.Adj a.1 b.1
          adj_sub := fun {a b} hab ↦ by
            have hG : (SimpleGraph.fromRel D.Adj).Adj a.1 b.1 := M.adj_sub hab
            rw [SimpleGraph.fromRel_adj] at hG
            change (SimpleGraph.fromRel (D.induce U).Adj).Adj a b
            rw [SimpleGraph.fromRel_adj]
            exact ⟨fun heq ↦ hG.1 (congrArg Subtype.val heq),
              hG.2.imp (fun h ↦ Digraph.induce_adj.mpr h) (fun h ↦ Digraph.induce_adj.mpr h)⟩
          edge_vert := fun {a b} hab ↦
            ⟨M.edge_vert hab, fun z haz ↦ (hM.eq_of_adj_left hab haz) ▸ b.2⟩
          symm := ⟨fun _ _ hab ↦ hab.symm⟩ }
      have hM_U : M_U.IsMatching := by
        rintro a ⟨haM, haU⟩
        obtain ⟨w, haw, huniq⟩ := hM haM
        refine ⟨⟨w, haU w haw⟩, haw, fun b hab ↦ Subtype.ext (huniq b.1 hab)⟩
      let K : Set (Sym2 V) := {e ∈ M.edgeSet | ∃ w ∈ e, w ∈ N}
      have hK_sub_M : K ⊆ M.edgeSet := fun _ he ↦ he.1
      have huv_mem_K : s(u, v) ∈ K :=
        ⟨SimpleGraph.Subgraph.mem_edgeSet.mpr huvM, u, Sym2.mem_mk_left u v, huN⟩
      have hK_pos : 1 ≤ K.ncard := (Set.ncard_pos (Set.toFinite K)).mpr ⟨s(u, v), huv_mem_K⟩
      have himg_eq : Sym2.map Subtype.val '' M_U.edgeSet = M.edgeSet \ K := by
        ext e
        constructor
        · rintro ⟨e', he', rfl⟩
          induction e' using Sym2.ind with
          | _ a b =>
            have hab : M.Adj a.1 b.1 := SimpleGraph.Subgraph.mem_edgeSet.mp he'
            refine ⟨SimpleGraph.Subgraph.mem_edgeSet.mpr hab, ?_⟩
            rintro ⟨_, ⟨w, hw, hwN⟩⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl
            · exact (hmemU a.1).mp a.2 hwN
            · exact (hmemU b.1).mp b.2 hwN
        · rintro ⟨heM, heNotK⟩
          induction e using Sym2.ind with
          | _ a b =>
            have hab : M.Adj a b := SimpleGraph.Subgraph.mem_edgeSet.mp heM
            have haU : a ∈ U := (hmemU a).mpr fun haN ↦
              heNotK ⟨heM, a, Sym2.mem_mk_left a b, haN⟩
            have hbU : b ∈ U := (hmemU b).mpr fun hbN ↦
              heNotK ⟨heM, b, Sym2.mem_mk_right a b, hbN⟩
            refine ⟨s(⟨a, haU⟩, ⟨b, hbU⟩), ?_, rfl⟩
            exact SimpleGraph.Subgraph.mem_edgeSet.mpr hab
      have hM_split : M_U.edgeSet.ncard + K.ncard = M.edgeSet.ncard := by
        have h1 : M_U.edgeSet.ncard = (M.edgeSet \ K).ncard := by
          rw [← himg_eq, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
        rw [h1]
        exact Set.ncard_sdiff_add_ncard_of_subset hK_sub_M (Set.toFinite M.edgeSet)
      let S_N : Set M.verts := {x : M.verts | x.1 ∈ N ∧ x.1 ≠ v}
      have hSN_le : S_N.ncard + 1 ≤ N.ncard := by
        have hsub : ((↑) '' S_N : Set V) ⊆ N \ {v} := by
          rintro _ ⟨x, ⟨hxN, hxv⟩, rfl⟩
          exact ⟨hxN, hxv⟩
        have h1 : S_N.ncard ≤ (N \ {v}).ncard := by
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
        have h2 : (N \ {v}).ncard + 1 = N.ncard :=
          Set.ncard_sdiff_singleton_add_one hvN (Set.toFinite N)
        omega
      have hK_sub_img : K ⊆ (fun x : M.verts ↦ (hM.toEdge x).1) '' S_N := by
        rintro e ⟨heM, w, hw_e, hwN⟩
        by_cases he_uv : e = s(u, v)
        · subst he_uv
          refine ⟨⟨u, M.edge_vert huvM⟩, ⟨huN, hne_uv⟩, ?_⟩
          exact congrArg Subtype.val (hM.toEdge_eq_of_adj huvM)
        · induction e using Sym2.ind with
          | _ a b =>
            have hab : M.Adj a b := SimpleGraph.Subgraph.mem_edgeSet.mp heM
            rcases Sym2.mem_iff.mp hw_e with rfl | rfl
            · have hav : w ≠ v := by
                rintro rfl
                have hbu : u = b := hM.eq_of_adj_left huvM.symm hab
                exact he_uv (hbu ▸ Sym2.eq_swap)
              refine ⟨⟨w, M.edge_vert hab⟩, ⟨hwN, hav⟩, ?_⟩
              exact congrArg Subtype.val (hM.toEdge_eq_of_adj hab)
            · have hbv : w ≠ v := by
                rintro rfl
                have hau : u = a := hM.eq_of_adj_left huvM.symm hab.symm
                exact he_uv (hau ▸ rfl)
              refine ⟨⟨w, M.edge_vert hab.symm⟩, ⟨hwN, hbv⟩, ?_⟩
              exact (congrArg Subtype.val (hM.toEdge_eq_of_adj hab.symm)).trans Sym2.eq_swap
      have hK_le_SN : K.ncard ≤ S_N.ncard :=
        (Set.ncard_le_ncard hK_sub_img (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
      have hlt : M_U.edgeSet.ncard < k := by omega
      obtain ⟨Q', hQ', hQ'_le⟩ := ih M_U.edgeSet.ncard hlt (hD.induce U) M_U hM_U rfl
      rw [Nat.card_coe_set_eq U] at hQ'_le
      let Q : Set V := clUnstepSet D {u} Q'
      have hQ : D.IsStepKernel 2 Q :=
        isStepKernel_two_clUnstepSet (hD.isStableSet_singleton u) hQ'
      have hQ_ncard : Q.ncard ≤ Q'.ncard + 1 := by
        simpa only [Set.ncard_singleton] using ncard_clUnstepSet_le D {u} Q'
      have hUN_part : U.ncard + N.ncard = Nat.card V := by
        simpa only [D.closedOutImage_singleton] using ncard_clStepSet D {u}
      exact ⟨Q, hQ, by omega⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      obtain ⟨Q, hQ⟩ := hD.exists_isStepKernel_two
      have hQ_le : Q.ncard ≤ Nat.card V := by
        simpa only [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ Q) Set.finite_univ
      refine ⟨Q, hQ, ?_⟩
      rw [hne, Set.ncard_empty, add_zero]
      exact hQ_le

/-- Every finite loopless digraph `D` with a matching `M` in `D.toSimpleGraphInclusive` admits a
quasi-kernel `Q` satisfying `Q.ncard + M.edgeSet.ncard ≤ Nat.card V`. -/
theorem big_matching {V : Type*} [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    (M : D.toSimpleGraphInclusive.Subgraph) (hM : M.IsMatching) :
    ∃ Q : Set V, D.IsStepKernel 2 Q ∧ Q.ncard + M.edgeSet.ncard ≤ Nat.card V :=
  big_matching_aux M.edgeSet.ncard hD M hM rfl

/-- Real-valued form of `big_matching`: every finite loopless digraph `D` with a matching `M` in
`D.toSimpleGraphInclusive` admits a quasi-kernel `Q` of size at most
`Nat.card V - M.edgeSet.ncard`. -/
theorem big_matching_real {V : Type*} [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    (M : D.toSimpleGraphInclusive.Subgraph) (hM : M.IsMatching) :
    ∃ Q : Set V, D.IsStepKernel 2 Q ∧
      (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) - (M.edgeSet.ncard : ℝ) := by
  obtain ⟨Q, hQ, hle⟩ := big_matching hD M hM
  have hreal : (Q.ncard : ℝ) + (M.edgeSet.ncard : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast hle
  exact ⟨Q, hQ, by linarith⟩

end MatchingBound

/-! ### 4. Small Quasi-Kernel Reduction via Maximal Matchings and Unbalanced Blowups -/

section SmallReduction

private lemma ncard_verts_eq_two_mul_edgeSet {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype M.verts := Fintype.ofFinite M.verts
  let _ : Fintype M.edgeSet := Fintype.ofFinite M.edgeSet
  have hfib : ∀ e : M.edgeSet,
      (Finset.univ.filter fun x : M.verts ↦ hM.toEdge x = e).card = 2 := by
    rintro ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | _ a b =>
      have hab : M.Adj a b := SimpleGraph.Subgraph.mem_edgeSet.mp he₀
      have hne : (⟨a, hab.fst_mem⟩ : M.verts) ≠ ⟨b, hab.snd_mem⟩ :=
        fun h ↦ (M.adj_sub hab).ne (congrArg Subtype.val h)
      have hpre := hM.toEdge_preimage_singleton hab
      have hset : (Finset.univ.filter fun x : M.verts ↦ hM.toEdge x = ⟨s(a, b), he₀⟩) =
          {⟨a, hab.fst_mem⟩, ⟨b, hab.snd_mem⟩} := by
        ext x
        have hx : x ∈ hM.toEdge ⁻¹' ({⟨s(a, b), hab⟩} : Set M.edgeSet) ↔
            x ∈ ({⟨a, hab.fst_mem⟩, ⟨b, hab.snd_mem⟩} : Set M.verts) := by
          rw [hpre]
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
          using hx
      rw [hset]
      exact Finset.card_pair hne
  have hsum : Fintype.card M.verts = 2 * Fintype.card M.edgeSet := by
    calc
      Fintype.card M.verts = (Finset.univ : Finset M.verts).card := rfl
      _ = ∑ e ∈ (Finset.univ : Finset M.edgeSet),
            (Finset.univ.filter fun x : M.verts ↦ hM.toEdge x = e).card :=
        Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
      _ = ∑ _e ∈ (Finset.univ : Finset M.edgeSet), 2 :=
        Finset.sum_congr rfl fun e _ ↦ hfib e
      _ = 2 * Fintype.card M.edgeSet := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_univ]
  rw [← Nat.card_coe_set_eq M.verts, ← Nat.card_coe_set_eq M.edgeSet,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hsum]

private lemma exists_maximal_matching_complement_stable {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) :
    ∃ M : D.toSimpleGraphInclusive.Subgraph, M.IsMatching ∧ D.IsStableSet M.vertsᶜ := by
  let G := D.toSimpleGraphInclusive
  have : Finite G.Subgraph :=
    Finite.of_injective (fun H : G.Subgraph ↦ (H.verts, H.Adj)) fun _ _ h ↦
      SimpleGraph.Subgraph.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  have hbot : (⊥ : G.Subgraph).IsMatching := fun _ hv ↦ hv.elim
  obtain ⟨M, -, hM_max⟩ := Finite.exists_le_maximal hbot
  refine ⟨M, hM_max.prop, fun u hu v hv huv ↦ ?_⟩
  have hne : u ≠ v := hD.ne_of_adj huv
  have hadjG : G.Adj u v := by
    change (SimpleGraph.fromRel D.Adj).Adj u v
    rw [SimpleGraph.fromRel_adj]
    exact ⟨hne, .inl huv⟩
  let M' : G.Subgraph :=
    { verts := M.verts ∪ {u, v}
      Adj := fun a b ↦ M.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
      adj_sub := by
        rintro a b (hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact M.adj_sub hab
        · exact hadjG
        · exact hadjG.symm
      edge_vert := by
        rintro a b (hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact .inl (M.edge_vert hab)
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
      symm := ⟨by
        rintro a b (hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact .inl hab.symm
        · exact .inr (.inr ⟨rfl, rfl⟩)
        · exact .inr (.inl ⟨rfl, rfl⟩)⟩ }
  have hM'_match : M'.IsMatching := by
    rintro x (hxM | rfl | rfl)
    · obtain ⟨w, hxw, huniq⟩ := hM_max.prop hxM
      refine ⟨w, .inl hxw, ?_⟩
      rintro y (hxy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact huniq y hxy
      · exact (hu hxM).elim
      · exact (hv hxM).elim
    · refine ⟨v, .inr (.inl ⟨rfl, rfl⟩), ?_⟩
      rintro y (huy | ⟨_, rfl⟩ | ⟨hvu, _⟩)
      · exact (hu (M.edge_vert huy)).elim
      · rfl
      · exact (hne hvu).elim
    · refine ⟨u, .inr (.inr ⟨rfl, rfl⟩), ?_⟩
      rintro y (hvy | ⟨hvu, _⟩ | ⟨_, rfl⟩)
      · exact (hv (M.edge_vert hvy)).elim
      · exact (hne hvu.symm).elim
      · rfl
  have hle_sup : M ≤ M' := ⟨Set.subset_union_left, fun _ _ hab ↦ .inl hab⟩
  have hle : M' ≤ M := hM_max.2 hM'_match hle_sup
  exact hu (hle.1 (.inr (.inl rfl)))

/-- If `g : ℕ → ℝ` lower-bounds `|(E.closedOutImage Q ∩ B)|` for some quasi-kernel `Q` across all
loopless digraphs `E` on `Fin m` and blue subsets `B` of size at least `m / 2`, then every
source-free finite loopless digraph `D` admits a quasi-kernel `Q` of size at most
`Nat.card V - (1 / 3) * g (2 * Nat.card V)`. -/
theorem small_reduction {g : ℕ → ℝ}
    (hg : ∀ (m : ℕ) (E : Digraph (Fin m)) (B : Set (Fin m)),
      E.IsLoopless → (m : ℝ) / 2 ≤ (B.ncard : ℝ) →
      ∃ Q : Set (Fin m), E.IsStepKernel 2 Q ∧
        g m ≤ (((E.closedOutImage Q ∩ B).ncard : ℕ) : ℝ))
    {V : Type*} [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    (hsrc : ∀ v : V, ¬ D.IsSource v) :
    ∃ Q : Set V, D.IsStepKernel 2 Q ∧
      (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) - (1 / 3 : ℝ) * g (2 * Nat.card V) := by
  obtain ⟨M, hM, hX_stable⟩ := exists_maximal_matching_complement_stable hD
  by_cases hbig : (1 / 3 : ℝ) * g (2 * Nat.card V) ≤ (M.edgeSet.ncard : ℝ)
  · obtain ⟨Q, hQ, hQ_le⟩ := big_matching_real hD M hM
    exact ⟨Q, hQ, by linarith⟩
  · push Not at hbig
    let n : ℕ := Nat.card V
    have hex_in : ∀ u : V, ∃ v : V, D.Adj v u := fun u ↦ by
      have hu := hsrc u
      rw [Digraph.isSource_iff] at hu
      push Not at hu
      exact hu
    let parent : V → V := fun u ↦ (hex_in u).choose
    have hparent : ∀ u : V, D.Adj (parent u) u := fun u ↦ (hex_in u).choose_spec
    have hparent_mem_M : ∀ u : V, u ∉ M.verts → parent u ∈ M.verts := fun u hu ↦ by
      by_contra hp
      exact hX_stable hp hu (hparent u)
    let π : V ⊕ V → V := fun x ↦ match x with | .inl w => w | .inr u => parent u
    let D' : Digraph (V ⊕ V) := ⟨fun x y ↦ D.Adj (π x) (π y)⟩
    have hD' : D'.IsLoopless := fun x hx ↦ hD (π x) hx
    have hcard_D' : Nat.card (V ⊕ V) = 2 * n := by
      rw [Nat.card_sum, two_mul]
    let B : Set (V ⊕ V) := Set.range Sum.inr
    have hB_ncard : B.ncard = n := by
      have heq : B = Sum.inr '' (Set.univ : Set V) := Set.image_univ.symm
      rw [heq, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ]
    have hB_half : (Nat.card (V ⊕ V) : ℝ) / 2 ≤ (B.ncard : ℝ) := by
      rw [hcard_D', hB_ncard, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    obtain ⟨Q'₀, hQ'₀, hg_le₀⟩ := lift_fin_blue_bound hg hD' hB_half
    rw [hcard_D'] at hg_le₀
    let Q_D : Set V := π '' Q'₀
    let Q' : Set (V ⊕ V) := π ⁻¹' Q_D
    have hQ'₀_sub : Q'₀ ⊆ Q' := fun x hx ↦ ⟨x, hx, rfl⟩
    have hg_le : g (2 * n) ≤ (((D'.closedOutImage Q' ∩ B).ncard : ℕ) : ℝ) := by
      refine hg_le₀.trans ?_
      exact_mod_cast Set.ncard_le_ncard
        (Set.inter_subset_inter_left B (D'.closedOutImage_mono_right hQ'₀_sub)) (Set.toFinite _)
    have hQD_ker : D.IsStepKernel 2 Q_D := by
      refine ⟨?_, Digraph.stepCovers_two_iff.mpr fun w _ ↦ ?_⟩
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
        exact hQ'₀.isStableSet hx hy hxy
      · rcases (Digraph.stepCovers_two_iff.mp hQ'₀.stepCovers) (.inl w) (Set.mem_univ _) with
          hw | ⟨x, hx, hxw⟩ | ⟨x, hx, z, hxz, hzw⟩
        · exact .inl ⟨.inl w, hw, rfl⟩
        · exact .inr (.inl ⟨π x, ⟨x, hx, rfl⟩, hxw⟩)
        · exact .inr (.inr ⟨π x, ⟨x, hx, rfl⟩, π z, hxz, hzw⟩)
    have hcov_iff : ∀ x : V ⊕ V, x ∈ D'.closedOutImage Q' ↔ π x ∈ D.closedOutImage Q_D := by
      intro x
      simp only [Digraph.mem_closedOutImage_iff]
      constructor
      · rintro (hx | ⟨y, hy, hyx⟩)
        · exact .inl hx
        · exact .inr ⟨π y, hy, hyx⟩
      · rintro (hx | ⟨q, ⟨y, hy, rfl⟩, hyx⟩)
        · exact .inl hx
        · exact .inr ⟨y, hQ'₀_sub hy, hyx⟩
    have hex_one : ∀ u : V, u ∈ D.closedOutImage Q_D → ∃ q ∈ Q_D, u = q ∨ D.Adj q u := by
      intro u hu
      rcases hu with huQ | ⟨q, hq, hqu⟩
      · exact ⟨u, huQ, .inl rfl⟩
      · exact ⟨q, hq, .inr hqu⟩
    have hex_two : ∀ u : V, ∃ q ∈ Q_D,
        u = q ∨ D.Adj q u ∨ ∃ z : V, D.Adj q z ∧ D.Adj z u := by
      intro u
      rcases (Digraph.stepCovers_two_iff.mp hQD_ker.stepCovers) u (Set.mem_univ u) with
        huQ | ⟨q, hq, hqu⟩ | ⟨q, hq, z, hqz, hzu⟩
      · exact ⟨u, huQ, .inl rfl⟩
      · exact ⟨q, hq, .inr (.inl hqu)⟩
      · exact ⟨q, hq, .inr (.inr ⟨z, hqz, hzu⟩)⟩
    classical
    let pick : V → V := fun u ↦
      if hu : u ∈ D.closedOutImage Q_D then (hex_one u hu).choose else (hex_two u).choose
    have hpick_mem : ∀ u : V, pick u ∈ Q_D := fun u ↦ by
      dsimp only [pick]
      split_ifs with hu
      · exact (hex_one u hu).choose_spec.1
      · exact (hex_two u).choose_spec.1
    have hpick_one : ∀ {u : V}, u ∈ D.closedOutImage Q_D → u = pick u ∨ D.Adj (pick u) u := by
      intro u hu
      dsimp only [pick]
      rw [dite_eq_left hu]
      exact (hex_one u hu).choose_spec.2
    have hpick_two : ∀ u : V,
        u = pick u ∨ D.Adj (pick u) u ∨ ∃ z : V, D.Adj (pick u) z ∧ D.Adj z u := fun u ↦ by
      by_cases hu : u ∈ D.closedOutImage Q_D
      · rcases hpick_one hu with heq | hadj
        · exact .inl heq
        · exact .inr (.inl hadj)
      · dsimp only [pick]
        rw [dite_eq_right hu]
        exact (hex_two u).choose_spec.2
    let U_uncov : Set V := {u : V | Sum.inr u ∉ D'.closedOutImage Q'}
    let dom : Set V := M.verts ∪ U_uncov
    let Q : Set V := pick '' dom
    have hQ_sub : Q ⊆ Q_D := by
      rintro _ ⟨u, -, rfl⟩
      exact hpick_mem u
    have hQ_ker : D.IsStepKernel 2 Q := by
      refine ⟨hQD_ker.isStableSet.subset hQ_sub, Digraph.stepCovers_two_iff.mpr fun w _ ↦ ?_⟩
      by_cases hw : w ∈ dom
      · rcases hpick_two w with heq | hadj | ⟨z, hqz, hzw⟩
        · exact .inl (heq ▸ ⟨w, hw, rfl⟩)
        · exact .inr (.inl ⟨pick w, ⟨w, hw, rfl⟩, hadj⟩)
        · exact .inr (.inr ⟨pick w, ⟨w, hw, rfl⟩, z, hqz, hzw⟩)
      · have hw_notM : w ∉ M.verts := fun h ↦ hw (.inl h)
        have hw_cov : Sum.inr w ∈ D'.closedOutImage Q' := by
          by_contra hnot
          exact hw (.inr hnot)
        have hvM : parent w ∈ M.verts := hparent_mem_M w hw_notM
        have hv_cov : parent w ∈ D.closedOutImage Q_D := (hcov_iff (.inr w)).mp hw_cov
        have hpick_v_mem : pick (parent w) ∈ Q := ⟨parent w, .inl hvM, rfl⟩
        rcases hpick_one hv_cov with heq | hadj
        · exact .inr (.inl ⟨pick (parent w), hpick_v_mem, heq ▸ hparent w⟩)
        · exact .inr (.inr ⟨pick (parent w), hpick_v_mem, parent w, hadj, hparent w⟩)
    have hU_uncov_ncard : U_uncov.ncard = (B \ D'.closedOutImage Q').ncard := by
      have himg : Sum.inr '' U_uncov = B \ D'.closedOutImage Q' := by
        ext x
        simp only [Set.mem_image, U_uncov, Set.mem_ofPred_eq, B, Set.mem_range, Set.mem_sdiff]
        constructor
        · rintro ⟨u, huNot, rfl⟩
          exact ⟨⟨u, rfl⟩, huNot⟩
        · rintro ⟨⟨u, rfl⟩, huNot⟩
          exact ⟨u, huNot, rfl⟩
      rw [← Set.ncard_image_of_injective _ Sum.inr_injective, himg]
    have hB_split :
        (D'.closedOutImage Q' ∩ B).ncard + (B \ D'.closedOutImage Q').ncard = n := by
      rw [Set.inter_comm, ← hB_ncard]
      exact Set.ncard_inter_add_ncard_sdiff_eq_ncard B (D'.closedOutImage Q') (Set.toFinite B)
    have hQ_ncard_nat : Q.ncard ≤ 2 * M.edgeSet.ncard + (B \ D'.closedOutImage Q').ncard := by
      calc
        Q.ncard ≤ dom.ncard := Set.ncard_image_le (Set.toFinite dom)
        _ ≤ M.verts.ncard + U_uncov.ncard := Set.ncard_union_le M.verts U_uncov
        _ = 2 * M.edgeSet.ncard + (B \ D'.closedOutImage Q').ncard := by
          rw [ncard_verts_eq_two_mul_edgeSet hM, hU_uncov_ncard]
    refine ⟨Q, hQ_ker, ?_⟩
    have hQ_real :
        (Q.ncard : ℝ) ≤ 2 * (M.edgeSet.ncard : ℝ) + ((B \ D'.closedOutImage Q').ncard : ℝ) := by
      exact_mod_cast hQ_ncard_nat
    have hB_real :
        ((D'.closedOutImage Q' ∩ B).ncard : ℝ) + ((B \ D'.closedOutImage Q').ncard : ℝ) =
          (n : ℝ) := by
      exact_mod_cast hB_split
    linarith

end SmallReduction

/-! ### 5. Counterexample to the Literal `≥` Statement and Main Reduction -/

section CounterexampleAndMainReduction

/-- Counterexample refuting the literal lower bound `Nat.card V - (1 / 3) * g (2 * Nat.card V) ≤
Q.ncard` in the source statement of the half-density blue-vertex reduction: for the concrete
non-decreasing function `g(m) = (1 - √(1 - 1 / 2)) * √⌈(1 - √(1 - 1 / 2)) * m⌉₊`, `g` satisfies
every hypothesis of `small_reduction` (via `blue_reduction` applied to `large_root_n`), while the
directed 3-cycle `Digraph.cycleFinThree` is loopless and source-free yet every quasi-kernel has
cardinality `1 < 3 - (1 / 3) * g 6`. -/
theorem not_small_reduction_ge_literal :
    let g : ℕ → ℝ := fun m ↦
      (1 - Real.sqrt (1 - 1 / 2)) * Real.sqrt ⌈(1 - Real.sqrt (1 - 1 / 2)) * (m : ℝ)⌉₊
    (∀ m, 0 ≤ g m) ∧ Monotone g ∧ 0 < g 6 ∧
    (∀ (m : ℕ) (E : Digraph (Fin m)) (B : Set (Fin m)),
      E.IsLoopless → (m : ℝ) / 2 ≤ (B.ncard : ℝ) →
      ∃ Q : Set (Fin m), E.IsStepKernel 2 Q ∧
        g m ≤ (((E.closedOutImage Q ∩ B).ncard : ℕ) : ℝ)) ∧
    Digraph.cycleFinThree.IsLoopless ∧
    (∀ v : Fin 3, ¬ Digraph.cycleFinThree.IsSource v) ∧
    ¬ ∃ Q : Set (Fin 3), Digraph.cycleFinThree.IsStepKernel 2 Q ∧
      (Nat.card (Fin 3) : ℝ) - (1 / 3 : ℝ) * g (2 * Nat.card (Fin 3)) ≤ (Q.ncard : ℝ) := by
  intro g
  let c : ℝ := 1 - Real.sqrt (1 - 1 / 2)
  have hsqrt_lt_one : Real.sqrt (1 - 1 / 2) < 1 := by
    calc
      Real.sqrt (1 - 1 / 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 1 := Real.sqrt_one
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc_le_one : c ≤ 1 := by
    have hnn : 0 ≤ Real.sqrt (1 - 1 / 2) := Real.sqrt_nonneg _
    dsimp [c]
    linarith
  have hg_nonneg : ∀ m, 0 ≤ g m := fun m ↦
    mul_nonneg hc_pos.le (Real.sqrt_nonneg _)
  have hg_mono : Monotone g := by
    intro a b hab
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr ?_)) hc_pos.le
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) hc_pos.le)
  have hg6_pos : 0 < g 6 := by
    have hceil_pos : 0 < ⌈c * (6 : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
    exact mul_pos hc_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hceil_pos))
  have hg_hyp : ∀ (m : ℕ) (E : Digraph (Fin m)) (B : Set (Fin m)),
      E.IsLoopless → (m : ℝ) / 2 ≤ (B.ncard : ℝ) →
      ∃ Q : Set (Fin m), E.IsStepKernel 2 Q ∧
        g m ≤ (((E.closedOutImage Q ∩ B).ncard : ℕ) : ℝ) := by
    intro m E B hE hB
    have hf_mono : Monotone (fun k : ℕ ↦ Real.sqrt (k : ℝ)) :=
      fun _ _ hab ↦ Real.sqrt_le_sqrt (Nat.cast_le.mpr hab)
    have hf_root : ∀ (k : ℕ) (E₀ : Digraph (Fin k)), E₀.IsLoopless →
        ∃ Q : Set (Fin k), E₀.IsStepKernel 2 Q ∧
          Real.sqrt (k : ℝ) ≤ ((E₀.closedOutImage Q).ncard : ℝ) := by
      intro k E₀ hE₀
      obtain ⟨Q, hQ, hle⟩ := large_root_n hE₀
      rw [Nat.card_fin k] at hle
      exact ⟨Q, hQ, hle⟩
    have hB' : (1 / 2 : ℝ) * (Nat.card (Fin m) : ℝ) ≤ (B.ncard : ℝ) := by
      rw [Nat.card_fin]
      linarith
    obtain ⟨Q, hQ, hle⟩ := blue_reduction hf_mono hf_root hE (by norm_num : (0 : ℝ) < 1 / 2) hB'
    rw [Nat.card_fin m] at hle
    exact ⟨Q, hQ, hle⟩
  have hnsrc : ∀ v : Fin 3, ¬ Digraph.cycleFinThree.IsSource v := by
    intro v hv
    rw [Digraph.isSource_iff] at hv
    fin_cases v
    · exact hv 2 (by simp)
    · exact hv 0 (by simp)
    · exact hv 1 (by simp)
  refine ⟨hg_nonneg, hg_mono, hg6_pos, hg_hyp, Digraph.isLoopless_cycleFinThree, hnsrc, ?_⟩
  rintro ⟨Q, hQ, hge⟩
  have h01 : Digraph.cycleFinThree.Adj 0 1 := by simp
  have h12 : Digraph.cycleFinThree.Adj 1 2 := by simp
  have h20 : Digraph.cycleFinThree.Adj 2 0 := by simp
  have hsub : Q.Subsingleton := by
    intro a ha b hb
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hQ.isStableSet ha hb h01).elim
    · exact (hQ.isStableSet hb ha h20).elim
    · exact (hQ.isStableSet hb ha h01).elim
    · rfl
    · exact (hQ.isStableSet ha hb h12).elim
    · exact (hQ.isStableSet ha hb h20).elim
    · exact (hQ.isStableSet hb ha h12).elim
    · rfl
  have hQ_le_one : Q.ncard ≤ 1 := by
    rcases Q.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hQ_eq : Q = {x} := Set.ext fun y ↦ ⟨fun hy ↦ hsub hy hx, fun hy ↦ hy.symm ▸ hx⟩
      rw [hQ_eq, Set.ncard_singleton]
  have hQ_real : (Q.ncard : ℝ) ≤ 1 := by exact_mod_cast hQ_le_one
  have hceil6_le : ⌈c * (6 : ℝ)⌉₊ ≤ 6 := by
    refine Nat.ceil_le.mpr ?_
    push_cast
    linarith
  have hsqrt_le_three : Real.sqrt (⌈c * (6 : ℝ)⌉₊ : ℝ) ≤ 3 := by
    have hle9 : (⌈c * (6 : ℝ)⌉₊ : ℝ) ≤ 3 ^ 2 := by
      have h1 : (⌈c * (6 : ℝ)⌉₊ : ℝ) ≤ 6 := by exact_mod_cast hceil6_le
      linarith
    calc
      Real.sqrt (⌈c * (6 : ℝ)⌉₊ : ℝ) ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt hle9
      _ = 3 := Real.sqrt_sq (by norm_num)
  have hg6_le : g 6 ≤ 3 := by
    calc
      g 6 = c * Real.sqrt (⌈c * (6 : ℝ)⌉₊ : ℝ) := rfl
      _ ≤ 1 * 3 := mul_le_mul hc_le_one hsqrt_le_three (Real.sqrt_nonneg _) zero_le_one
      _ = 3 := one_mul 3
  rw [Nat.card_fin 3] at hge
  change (3 : ℝ) - (1 / 3 : ℝ) * g 6 ≤ (Q.ncard : ℝ) at hge
  linarith

/-- **Main Reduction from Large to Small Quasi-Kernels**: if `f : ℕ → ℝ` is non-decreasing and
every finite loopless digraph on `m` vertices admits a quasi-kernel `Q` with
`f m ≤ (E.closedOutImage Q).ncard`, then every source-free finite loopless digraph `D` admits a
quasi-kernel `Q` satisfying
`Q.ncard ≤ Nat.card V - ((√2 - 1) / (3 * √2)) * f ⌈(2 - √2) * Nat.card V⌉₊`. -/
theorem main_reduction {f : ℕ → ℝ} (hf_mono : Monotone f)
    (hf : ∀ (m : ℕ) (E : Digraph (Fin m)), E.IsLoopless →
      ∃ Q : Set (Fin m), E.IsStepKernel 2 Q ∧ f m ≤ ((E.closedOutImage Q).ncard : ℝ))
    {V : Type*} [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    (hsrc : ∀ v : V, ¬ D.IsSource v) :
    ∃ Q : Set V, D.IsStepKernel 2 Q ∧
      (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) -
        (Real.sqrt 2 - 1) / (3 * Real.sqrt 2) * f ⌈(2 - Real.sqrt 2) * (Nat.card V : ℝ)⌉₊ := by
  let c : ℝ := 1 - Real.sqrt (1 - 1 / 2)
  let g : ℕ → ℝ := fun m ↦ c * f ⌈c * (m : ℝ)⌉₊
  have hg : ∀ (m : ℕ) (E : Digraph (Fin m)) (B : Set (Fin m)),
      E.IsLoopless → (m : ℝ) / 2 ≤ (B.ncard : ℝ) →
      ∃ Q : Set (Fin m), E.IsStepKernel 2 Q ∧
        g m ≤ (((E.closedOutImage Q ∩ B).ncard : ℕ) : ℝ) := by
    intro m E B hE hB
    have hB' : (1 / 2 : ℝ) * (Nat.card (Fin m) : ℝ) ≤ (B.ncard : ℝ) := by
      rw [Nat.card_fin]
      linarith
    obtain ⟨Q, hQ, hle⟩ := blue_reduction hf_mono hf hE (by norm_num : (0 : ℝ) < 1 / 2) hB'
    rw [Nat.card_fin m] at hle
    exact ⟨Q, hQ, hle⟩
  obtain ⟨Q, hQ, hQ_le⟩ := small_reduction hg hD hsrc
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := hsqrt2_pos.ne'
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hc_eq : c = 1 - 1 / Real.sqrt 2 := by
    dsimp [c]
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have h2_div : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 :=
    (div_eq_iff hsqrt2_ne).mpr hsq2.symm
  have harg : c * ((2 * Nat.card V : ℕ) : ℝ) = (2 - Real.sqrt 2) * (Nat.card V : ℝ) := by
    rw [hc_eq, Nat.cast_mul, Nat.cast_ofNat]
    calc
      (1 - 1 / Real.sqrt 2) * (2 * (Nat.card V : ℝ))
          = (2 - 2 / Real.sqrt 2) * (Nat.card V : ℝ) := by ring
      _ = (2 - Real.sqrt 2) * (Nat.card V : ℝ) := by rw [h2_div]
  have hcoeff : (1 / 3 : ℝ) * c = (Real.sqrt 2 - 1) / (3 * Real.sqrt 2) := by
    rw [hc_eq, eq_div_iff (mul_ne_zero (by norm_num) hsqrt2_ne)]
    calc
      (1 / 3 : ℝ) * (1 - 1 / Real.sqrt 2) * (3 * Real.sqrt 2)
          = Real.sqrt 2 - (1 / Real.sqrt 2) * Real.sqrt 2 := by ring
      _ = Real.sqrt 2 - 1 := by rw [one_div_mul_cancel hsqrt2_ne]
  have hg_eval : (1 / 3 : ℝ) * g (2 * Nat.card V) =
      (Real.sqrt 2 - 1) / (3 * Real.sqrt 2) * f ⌈(2 - Real.sqrt 2) * (Nat.card V : ℝ)⌉₊ := by
    dsimp [g]
    rw [← mul_assoc, hcoeff, harg]
  rw [hg_eval] at hQ_le
  exact ⟨Q, hQ, hQ_le⟩

end CounterexampleAndMainReduction

end Papers.arxiv_2610_29659
