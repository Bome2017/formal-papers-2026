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

public import Papers.arxiv_2610_29659.WeakLargeBound
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.EReal.Operations

/-!
# Extremal Extendability Functions and Recursive Bounds (Parts 1–5)

This module formalizes the extremal extendability functions and parts (1)–(5) of Proposition 1
from Section 3.1 of Rutschmann's paper
(`arxiv.tex`) under standard Lean axioms. Part (6) (the iterated
exponential-amplification bound) and Theorem 1 live in
`Papers/arxiv_2610_29659/LargeQuasiKernel.lean`.

## Main declarations

- `Papers.arxiv_2610_29659.extendableVertBound`,
  `Papers.arxiv_2610_29659.extendableOutDegBound`,
  `Papers.arxiv_2610_29659.extendableInDegBound`
- `Papers.arxiv_2610_29659.extendableVertBound_mono`,
  `Papers.arxiv_2610_29659.extendableOutDegBound_mono`,
  `Papers.arxiv_2610_29659.extendableInDegBound_mono`,
  `Papers.arxiv_2610_29659.extendableVertBound_one`,
  `Papers.arxiv_2610_29659.extendableOutDegBound_one`,
  `Papers.arxiv_2610_29659.extendableInDegBound_one`
- `Papers.arxiv_2610_29659.extendableVertBound_ge_quadratic`,
  `Papers.arxiv_2610_29659.extendableVertBound_ge_add_outDegBound`,
  `Papers.arxiv_2610_29659.extendableVertBound_ge_mul_outDegBound`,
  `Papers.arxiv_2610_29659.extendableVertBound_ge_log_outDegBound`,
  `Papers.arxiv_2610_29659.extendableOutDegBound_ge_log_vertBound`

## Source correspondence

- `arxiv.tex` (Section 3.1, lines 422–495).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_29659

open scoped ENNReal

/-! ### 1. Extremal Extendability Functions and Universal APIs -/

section ExtremalFunctions

/-- For fixed `A n : ℕ`, `extendableVertBound A n` ($f(n)$) is the largest element of `ℕ∞` such
that every finite loopless digraph on at least `n` vertices whose quasi-kernels all have closed
out-neighborhood of cardinality at most `A` contains at least `f(n)` extendable vertices. -/
noncomputable def extendableVertBound (A n : ℕ) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | ∀ (m : ℕ), n ≤ m → ∀ (D : Digraph (Fin m)),
    D.IsLoopless → (∀ Q : Set (Fin m), D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) →
    k ≤ (extendableVertSet D).ncard})

/-- Definitional unfolding of `extendableVertBound`. -/
lemma extendableVertBound_def (A n : ℕ) :
    extendableVertBound A n =
      sSup ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | ∀ (m : ℕ), n ≤ m → ∀ (D : Digraph (Fin m)),
        D.IsLoopless → (∀ Q : Set (Fin m), D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) →
        k ≤ (extendableVertSet D).ncard}) := rfl

/-- For fixed `A n : ℕ`, `extendableOutDegBound A n` ($g(n)$) is the largest element of `ℕ∞` such
that every finite loopless digraph on at least `n` vertices whose quasi-kernels all have closed
out-neighborhood of cardinality at most `A` contains an extendable vertex with at least `g(n)`
extendable out-neighbors. -/
noncomputable def extendableOutDegBound (A n : ℕ) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | ∀ (m : ℕ), n ≤ m → ∀ (D : Digraph (Fin m)),
    D.IsLoopless → (∀ Q : Set (Fin m), D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) →
    ∃ u : Fin m, IsExtendableVert D u ∧
      k ≤ (D.outNeighborSet u ∩ extendableVertSet D).ncard})

/-- Definitional unfolding of `extendableOutDegBound`. -/
lemma extendableOutDegBound_def (A n : ℕ) :
    extendableOutDegBound A n =
      sSup ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | ∀ (m : ℕ), n ≤ m → ∀ (D : Digraph (Fin m)),
        D.IsLoopless → (∀ Q : Set (Fin m), D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) →
        ∃ u : Fin m, IsExtendableVert D u ∧
          k ≤ (D.outNeighborSet u ∩ extendableVertSet D).ncard}) := rfl

/-- Variant of `extendableOutDegBound` counting extendable in-neighbors `D.inNeighborSet u`
instead of extendable out-neighbors. -/
noncomputable def extendableInDegBound (A n : ℕ) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | ∀ (m : ℕ), n ≤ m → ∀ (D : Digraph (Fin m)),
    D.IsLoopless → (∀ Q : Set (Fin m), D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) →
    ∃ u : Fin m, IsExtendableVert D u ∧
      k ≤ (D.inNeighborSet u ∩ extendableVertSet D).ncard})

/-- Definitional unfolding of `extendableInDegBound`. -/
lemma extendableInDegBound_def (A n : ℕ) :
    extendableInDegBound A n =
      sSup ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | ∀ (m : ℕ), n ≤ m → ∀ (D : Digraph (Fin m)),
        D.IsLoopless → (∀ Q : Set (Fin m), D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) →
        ∃ u : Fin m, IsExtendableVert D u ∧
          k ≤ (D.inNeighborSet u ∩ extendableVertSet D).ncard}) := rfl

private noncomputable def equivFinNatCard (V : Type*) [Finite V] : V ≃ Fin (Nat.card V) :=
  let _ : Fintype V := Fintype.ofFinite V
  Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm

private lemma transport_bound_to_fin {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {A : ℕ}
    (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) :
    let e := equivFinNatCard V
    (D.mapEquiv e).IsLoopless ∧
      (∀ Q' : Set (Fin (Nat.card V)), (D.mapEquiv e).IsStepKernel 2 Q' →
        ((D.mapEquiv e).closedOutImage Q').ncard ≤ A) ∧
      (extendableVertSet (D.mapEquiv e)).ncard = (extendableVertSet D).ncard := by
  intro e
  let φ := D.isoMapEquiv e
  refine ⟨φ.isLoopless_iff.mp hD, fun Q' hQ' ↦ ?_, ?_⟩
  · have hQ : D.IsStepKernel 2 (φ.symm '' Q') := (Digraph.Iso.isStepKernel_image_iff φ.symm).mpr hQ'
    have himg : φ.symm '' (D.mapEquiv e).closedOutImage Q' = D.closedOutImage (φ.symm '' Q') :=
      Digraph.Iso.image_closedOutImage φ.symm Q'
    rw [← Set.ncard_image_of_injective _ φ.symm.injective, himg]
    exact hQA _ hQ
  · rw [← Iso.image_extendableVertSet φ, Set.ncard_image_of_injective _ φ.injective]

/-- Every finite loopless digraph on `V` with `n ≤ Nat.card V` and all quasi-kernels of closed
out-neighborhood size at most `A` has at least `extendableVertBound A n` extendable vertices. -/
theorem extendableVertBound_le_ncard {V : Type*} [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {A n : ℕ} (hn : n ≤ Nat.card V)
    (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) :
    extendableVertBound A n ≤ ((extendableVertSet D).ncard : ℕ∞) := by
  rw [extendableVertBound_def]
  refine sSup_le ?_
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨hD', hQA', hcard⟩ := transport_bound_to_fin hD hQA
  rw [Nat.cast_le, ← hcard]
  exact hk (Nat.card V) hn (D.mapEquiv (equivFinNatCard V)) hD' hQA'

/-- Witnessing a single valid digraph on at least `n` vertices forces
`extendableVertBound A n ≠ ⊤`. -/
theorem extendableVertBound_ne_top_of_exists {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {A n : ℕ} (hn : n ≤ Nat.card V)
    (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) :
    extendableVertBound A n ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _) (extendableVertBound_le_ncard hD hn hQA)

/-- To prove `(k : ℕ∞) ≤ extendableVertBound A n`, it suffices to prove
`k ≤ (extendableVertSet D).ncard` for all valid loopless digraphs `D : Digraph (Fin m)` with
`n ≤ m`. -/
theorem natCast_le_extendableVertBound {A n k : ℕ}
    (hk : ∀ (m : ℕ), n ≤ m → ∀ (D : Digraph (Fin m)), D.IsLoopless →
      (∀ Q : Set (Fin m), D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) →
      k ≤ (extendableVertSet D).ncard) :
    (k : ℕ∞) ≤ extendableVertBound A n := by
  rw [extendableVertBound_def]
  exact le_sSup ⟨k, hk, rfl⟩

private lemma exists_le_of_natCast_lt_sSup {S : Set ℕ} {b : ℕ}
    (hb : (b : ℕ∞) < sSup ((Nat.cast : ℕ → ℕ∞) '' S)) : ∃ k ∈ S, b < k := by
  obtain ⟨x, ⟨k, hk, rfl⟩, hxk⟩ := lt_sSup_iff.mp hb
  exact ⟨k, hk, Nat.cast_lt.mp hxk⟩

private lemma exists_sSup_eq_natCast {S : Set ℕ} (hne : S.Nonempty)
    (htop : sSup ((Nat.cast : ℕ → ℕ∞) '' S) ≠ ⊤) :
    ∃ k ∈ S, sSup ((Nat.cast : ℕ → ℕ∞) '' S) = (k : ℕ∞) := by
  have hlt : sSup ((Nat.cast : ℕ → ℕ∞) '' S) < ⊤ := lt_top_iff_ne_top.mpr htop
  have hne' : Nonempty ((Nat.cast : ℕ → ℕ∞) '' S) :=
    ⟨(hne.some : ℕ∞), hne.some, hne.some_mem, rfl⟩
  obtain ⟨k, hk, heq⟩ := @ENat.sSup_mem_of_nonempty_of_lt_top _ hne' hlt
  exact ⟨k, hk, heq.symm⟩

private lemma exists_isExtendableVert_degBound_le {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {A n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ Nat.card V)
    (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A)
    (NV : V → Set V) (NFin : ∀ {m : ℕ}, Digraph (Fin m) → Fin m → Set (Fin m))
    (hN_iso : ∀ (u' : Fin (Nat.card V)),
      (D.isoMapEquiv (equivFinNatCard V)).symm ''
        NFin (D.mapEquiv (equivFinNatCard V)) u' =
          NV ((equivFinNatCard V).symm u')) :
    let B : ℕ∞ := sSup ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | ∀ (m : ℕ), n ≤ m →
      ∀ (E : Digraph (Fin m)), E.IsLoopless →
      (∀ Q : Set (Fin m), E.IsStepKernel 2 Q → (E.closedOutImage Q).ncard ≤ A) →
      ∃ u : Fin m, IsExtendableVert E u ∧ k ≤ (NFin E u ∩ extendableVertSet E).ncard})
    ∃ u : V, IsExtendableVert D u ∧ B ≤ ((NV u ∩ extendableVertSet D).ncard : ℕ∞) := by
  intro B
  let e := equivFinNatCard V
  obtain ⟨hD', hQA', _⟩ := transport_bound_to_fin hD hQA
  have hne : Nonempty V := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card V)).1
  have h0_mem : 0 ∈ {k : ℕ | ∀ (m : ℕ), n ≤ m → ∀ (E : Digraph (Fin m)),
      E.IsLoopless → (∀ Q : Set (Fin m), E.IsStepKernel 2 Q → (E.closedOutImage Q).ncard ≤ A) →
      ∃ u : Fin m, IsExtendableVert E u ∧ k ≤ (NFin E u ∩ extendableVertSet E).ncard} := by
    intro m hm E hE _
    have hneE : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
    obtain ⟨u, hu⟩ := IsLoopless.exists_isExtendableVert hE
    exact ⟨u, hu, Nat.zero_le _⟩
  by_cases htop : B = ⊤
  · exfalso
    have hlt : (Nat.card V : ℕ∞) < B := htop ▸ ENat.natCast_lt_top _
    obtain ⟨k, hk, hgt⟩ := exists_le_of_natCast_lt_sSup hlt
    obtain ⟨u', -, hk_le⟩ := hk (Nat.card V) hn (D.mapEquiv e) hD' hQA'
    have hcard_le : (NFin (D.mapEquiv e) u' ∩ extendableVertSet (D.mapEquiv e)).ncard ≤
        Nat.card V := by
      have h1 := Set.ncard_le_ncard
        (Set.subset_univ (NFin (D.mapEquiv e) u' ∩ extendableVertSet (D.mapEquiv e)))
        Set.finite_univ
      simpa only [Set.ncard_univ, Nat.card_fin] using h1
    omega
  · obtain ⟨k, hk, heq⟩ := exists_sSup_eq_natCast ⟨0, h0_mem⟩ htop
    obtain ⟨u', hu', hk_le⟩ := hk (Nat.card V) hn (D.mapEquiv e) hD' hQA'
    let φ := D.isoMapEquiv e
    have hcoe : (φ.symm : Fin (Nat.card V) → V) = e.symm := rfl
    have hu : IsExtendableVert D (e.symm u') := by
      rw [← hcoe]
      exact (Iso.isExtendableVert_iff φ.symm).mpr hu'
    have himg : φ.symm '' (NFin (D.mapEquiv e) u' ∩ extendableVertSet (D.mapEquiv e)) =
        NV (e.symm u') ∩ extendableVertSet D := by
      rw [Set.image_inter φ.symm.injective, hN_iso u', Iso.image_extendableVertSet φ.symm]
    refine ⟨e.symm u', hu, ?_⟩
    rw [show B = (k : ℕ∞) from heq, ← himg, Set.ncard_image_of_injective _ φ.symm.injective,
      Nat.cast_le]
    exact hk_le

/-- Every finite loopless digraph on `V` with `1 ≤ n ≤ Nat.card V` and all quasi-kernels of closed
out-neighborhood size at most `A` contains an extendable vertex with at least
`extendableOutDegBound A n` extendable out-neighbors. -/
theorem exists_isExtendableVert_extendableOutDegBound_le {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {A n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ Nat.card V)
    (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) :
    ∃ u : V, IsExtendableVert D u ∧
      extendableOutDegBound A n ≤ ((D.outNeighborSet u ∩ extendableVertSet D).ncard : ℕ∞) :=
  exists_isExtendableVert_degBound_le hD hn1 hn hQA D.outNeighborSet (fun E u ↦ E.outNeighborSet u)
    (fun u' ↦ (Digraph.Iso.outNeighborSet_apply
      (D.isoMapEquiv (equivFinNatCard V)).symm u').symm)

/-- Witnessing a single valid digraph on at least `n ≥ 1` vertices forces
`extendableOutDegBound A n ≠ ⊤`. -/
theorem extendableOutDegBound_ne_top_of_exists {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {A n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ Nat.card V)
    (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) :
    extendableOutDegBound A n ≠ ⊤ := by
  obtain ⟨u, -, hle⟩ := exists_isExtendableVert_extendableOutDegBound_le hD hn1 hn hQA
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle

/-- To prove `(k : ℕ∞) ≤ extendableOutDegBound A n`, it suffices to prove that every valid loopless
digraph `D : Digraph (Fin m)` with `n ≤ m` has an extendable vertex with at least `k` extendable
out-neighbors. -/
theorem natCast_le_extendableOutDegBound {A n k : ℕ}
    (hk : ∀ (m : ℕ), n ≤ m → ∀ (D : Digraph (Fin m)), D.IsLoopless →
      (∀ Q : Set (Fin m), D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) →
      ∃ u : Fin m, IsExtendableVert D u ∧ k ≤ (D.outNeighborSet u ∩ extendableVertSet D).ncard) :
    (k : ℕ∞) ≤ extendableOutDegBound A n := by
  rw [extendableOutDegBound_def]
  exact le_sSup ⟨k, hk, rfl⟩

/-- Every finite loopless digraph on `V` with `1 ≤ n ≤ Nat.card V` and all quasi-kernels of closed
out-neighborhood size at most `A` contains an extendable vertex with at least
`extendableInDegBound A n` extendable in-neighbors. -/
theorem exists_isExtendableVert_extendableInDegBound_le {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {A n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ Nat.card V)
    (hQA : ∀ Q : Set V, D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) :
    ∃ u : V, IsExtendableVert D u ∧
      extendableInDegBound A n ≤ ((D.inNeighborSet u ∩ extendableVertSet D).ncard : ℕ∞) :=
  exists_isExtendableVert_degBound_le hD hn1 hn hQA D.inNeighborSet (fun E u ↦ E.inNeighborSet u)
    (fun u' ↦ (Digraph.Iso.inNeighborSet_apply
      (D.isoMapEquiv (equivFinNatCard V)).symm u').symm)

/-- To prove `(k : ℕ∞) ≤ extendableInDegBound A n`, it suffices to prove that every valid loopless
digraph `D : Digraph (Fin m)` with `n ≤ m` has an extendable vertex with at least `k` extendable
in-neighbors. -/
theorem natCast_le_extendableInDegBound {A n k : ℕ}
    (hk : ∀ (m : ℕ), n ≤ m → ∀ (D : Digraph (Fin m)), D.IsLoopless →
      (∀ Q : Set (Fin m), D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) →
      ∃ u : Fin m, IsExtendableVert D u ∧ k ≤ (D.inNeighborSet u ∩ extendableVertSet D).ncard) :
    (k : ℕ∞) ≤ extendableInDegBound A n := by
  rw [extendableInDegBound_def]
  exact le_sSup ⟨k, hk, rfl⟩

/-- If `extendableVertBound A n ≠ ⊤`, there exists a valid loopless digraph `D : Digraph (Fin m)`
with `n ≤ m`, and hence for every `1 ≤ m' ≤ n` both `extendableVertBound A m'` and
`extendableOutDegBound A m'` are finite (`≠ ⊤`). -/
theorem exists_valid_digraph_of_extendableVertBound_ne_top {A n : ℕ}
    (hfin : extendableVertBound A n ≠ ⊤) :
    ∃ (m : ℕ) (D : Digraph (Fin m)), n ≤ m ∧ D.IsLoopless ∧
      (∀ Q : Set (Fin m), D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) := by
  by_contra hnot
  have htop : extendableVertBound A n = ⊤ := top_le_iff.mp (ENat.iSup_natCast ▸ iSup_le fun k ↦ by
    refine natCast_le_extendableVertBound fun m hm D hD hQA ↦ ?_
    exfalso
    exact hnot ⟨m, D, hm, hD, hQA⟩)
  exact hfin htop

/-- If `extendableVertBound A n ≠ ⊤` and `m ≤ n`, then `extendableVertBound A m ≠ ⊤`. -/
theorem extendableVertBound_ne_top_of_le {A m n : ℕ} (hmn : m ≤ n)
    (hfin : extendableVertBound A n ≠ ⊤) : extendableVertBound A m ≠ ⊤ := by
  obtain ⟨m₀, D, hm₀, hD, hQA⟩ := exists_valid_digraph_of_extendableVertBound_ne_top hfin
  exact extendableVertBound_ne_top_of_exists hD (by simpa only [Nat.card_fin] using hmn.trans hm₀)
    hQA

/-- If `extendableVertBound A n ≠ ⊤` and `1 ≤ m ≤ n`, then `extendableOutDegBound A m ≠ ⊤`. -/
theorem extendableOutDegBound_ne_top_of_le {A m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hfin : extendableVertBound A n ≠ ⊤) : extendableOutDegBound A m ≠ ⊤ := by
  obtain ⟨m₀, D, hm₀, hD, hQA⟩ := exists_valid_digraph_of_extendableVertBound_ne_top hfin
  exact extendableOutDegBound_ne_top_of_exists hD hm1
    (by simpa only [Nat.card_fin] using hmn.trans hm₀) hQA

/-- If `extendableOutDegBound A n ≠ ⊤`, there exists a valid loopless digraph `D : Digraph (Fin m)`
with `n ≤ m`. -/
theorem exists_valid_digraph_of_extendableOutDegBound_ne_top {A n : ℕ}
    (hfin : extendableOutDegBound A n ≠ ⊤) :
    ∃ (m : ℕ) (D : Digraph (Fin m)), n ≤ m ∧ D.IsLoopless ∧
      (∀ Q : Set (Fin m), D.IsStepKernel 2 Q → (D.closedOutImage Q).ncard ≤ A) := by
  by_contra hnot
  have htop : extendableOutDegBound A n = ⊤ :=
    top_le_iff.mp (ENat.iSup_natCast ▸ iSup_le fun k ↦ by
      refine natCast_le_extendableOutDegBound fun m hm D hD hQA ↦ ?_
      exfalso
      exact hnot ⟨m, D, hm, hD, hQA⟩)
  exact hfin htop

/-- If `extendableOutDegBound A n ≠ ⊤` and `m ≤ n`, then `extendableVertBound A m ≠ ⊤`. -/
theorem extendableVertBound_ne_top_of_outDegBound_ne_top {A m n : ℕ} (hmn : m ≤ n)
    (hfin : extendableOutDegBound A n ≠ ⊤) : extendableVertBound A m ≠ ⊤ := by
  obtain ⟨m₀, D, hm₀, hD, hQA⟩ := exists_valid_digraph_of_extendableOutDegBound_ne_top hfin
  exact extendableVertBound_ne_top_of_exists hD (by simpa only [Nat.card_fin] using hmn.trans hm₀)
    hQA

end ExtremalFunctions

/-! ### 2. Proposition 1: Recursive Bounds for `extendableVertBound` and `extendableOutDegBound` -/

section RecursiveBounds

private lemma coe_ennreal_enat_of_ne_top {x : ℕ∞} (hx : x ≠ ⊤) :
    ((x : ℝ≥0∞) : EReal) = ((x.toNat : ℝ) : EReal) := by
  have hx_eq : x = (x.toNat : ℕ∞) := (ENat.natCast_toNat hx).symm
  conv_lhs => rw [hx_eq]
  norm_cast

private lemma coe_ennreal_enat_top : (((⊤ : ℕ∞) : ℝ≥0∞) : EReal) = ⊤ := by
  rw [ENat.toENNReal_top, EReal.coe_ennreal_top]

/-- Monotonicity of `extendableVertBound A` in `n`. -/
theorem extendableVertBound_mono (A : ℕ) : Monotone (extendableVertBound A) := by
  intro n₁ n₂ h₁₂
  rw [extendableVertBound_def, extendableVertBound_def]
  refine sSup_le ?_
  rintro _ ⟨k, hk, rfl⟩
  exact le_sSup ⟨k, fun m hm D hD hQA ↦ hk m (h₁₂.trans hm) D hD hQA, rfl⟩

/-- Monotonicity of `extendableOutDegBound A` in `n`. -/
theorem extendableOutDegBound_mono (A : ℕ) : Monotone (extendableOutDegBound A) := by
  intro n₁ n₂ h₁₂
  rw [extendableOutDegBound_def, extendableOutDegBound_def]
  refine sSup_le ?_
  rintro _ ⟨k, hk, rfl⟩
  exact le_sSup ⟨k, fun m hm D hD hQA ↦ hk m (h₁₂.trans hm) D hD hQA, rfl⟩

/-- Monotonicity of `extendableInDegBound A` in `n`. -/
theorem extendableInDegBound_mono (A : ℕ) : Monotone (extendableInDegBound A) := by
  intro n₁ n₂ h₁₂
  rw [extendableInDegBound_def, extendableInDegBound_def]
  refine sSup_le ?_
  rintro _ ⟨k, hk, rfl⟩
  exact le_sSup ⟨k, fun m hm D hD hQA ↦ hk m (h₁₂.trans hm) D hD hQA, rfl⟩

private lemma valid_bot_fin_one {A : ℕ} (hA : 0 < A) :
    (⊥ : Digraph (Fin 1)).IsLoopless ∧
      (∀ Q : Set (Fin 1), (⊥ : Digraph (Fin 1)).IsStepKernel 2 Q →
        ((⊥ : Digraph (Fin 1)).closedOutImage Q).ncard ≤ A) := by
  refine ⟨Digraph.isLoopless_bot, fun Q _ ↦ ?_⟩
  have h1 : ((⊥ : Digraph (Fin 1)).closedOutImage Q).ncard ≤ (Set.univ : Set (Fin 1)).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  rw [Set.ncard_univ, Nat.card_fin] at h1
  omega

/-- Proposition 1(1): for `0 < A`, `extendableVertBound A 1 = 1`. -/
theorem extendableVertBound_one {A : ℕ} (hA : 0 < A) : extendableVertBound A 1 = 1 := by
  obtain ⟨hD, hQA⟩ := valid_bot_fin_one hA
  refine le_antisymm ?_ ?_
  · have hle := extendableVertBound_le_ncard hD (by simp : 1 ≤ Nat.card (Fin 1)) hQA
    have hcard : (extendableVertSet (⊥ : Digraph (Fin 1))).ncard ≤ 1 := by
      have h1 := Set.ncard_le_ncard
        (Set.subset_univ (extendableVertSet (⊥ : Digraph (Fin 1)))) Set.finite_univ
      simpa only [Set.ncard_univ, Nat.card_fin] using h1
    exact hle.trans (Nat.cast_le.mpr hcard)
  · exact_mod_cast natCast_le_extendableVertBound fun m hm D hD' _ ↦ by
      have hne : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
      obtain ⟨u, hu⟩ := IsLoopless.exists_isExtendableVert hD'
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, mem_extendableVertSet_iff.mpr hu⟩

/-- Proposition 1(1): for `0 < A`, `extendableOutDegBound A 1 = 0`. -/
theorem extendableOutDegBound_one {A : ℕ} (hA : 0 < A) : extendableOutDegBound A 1 = 0 := by
  obtain ⟨hD, hQA⟩ := valid_bot_fin_one hA
  obtain ⟨u, -, hle⟩ :=
    exists_isExtendableVert_extendableOutDegBound_le hD le_rfl (by simp : 1 ≤ Nat.card (Fin 1)) hQA
  have hbot : (⊥ : Digraph (Fin 1)).outNeighborSet u = ∅ := by
    ext v
    simp
  rw [hbot, Set.empty_inter, Set.ncard_empty, Nat.cast_zero, nonpos_iff_eq_zero] at hle
  exact hle

/-- For `0 < A`, `extendableInDegBound A 1 = 0`. -/
theorem extendableInDegBound_one {A : ℕ} (hA : 0 < A) : extendableInDegBound A 1 = 0 := by
  obtain ⟨hD, hQA⟩ := valid_bot_fin_one hA
  obtain ⟨u, -, hle⟩ :=
    exists_isExtendableVert_extendableInDegBound_le hD le_rfl (by simp : 1 ≤ Nat.card (Fin 1)) hQA
  have hbot : (⊥ : Digraph (Fin 1)).inNeighborSet u = ∅ := by
    ext v
    simp
  rw [hbot, Set.empty_inter, Set.ncard_empty, Nat.cast_zero, nonpos_iff_eq_zero] at hle
  exact hle

/-- If `Digraph.LargeClosedQuasiKernelConjecture` holds and `n > 2 * A`, then there exist no valid
loopless digraphs on at least `n` vertices with all quasi-kernels of closed out-image size at most
`A`, so `extendableInDegBound A n = ⊤` (as well as `extendableVertBound A n = ⊤`). -/
theorem extendableInDegBound_eq_top_of_largeClosedQuasiKernelConjecture
    (hConj : Digraph.LargeClosedQuasiKernelConjecture) {A n : ℕ} (hn : 2 * A < n) :
    extendableInDegBound A n = ⊤ := by
  refine top_le_iff.mp (ENat.iSup_natCast ▸ iSup_le fun k ↦ ?_)
  refine natCast_le_extendableInDegBound fun m hm D hD hQA ↦ ?_
  exfalso
  obtain ⟨Q, hQ, hcov⟩ := hConj m D hD
  have hleA : (D.closedOutImage Q).ncard ≤ A := hQA Q hQ
  have hlt : (A : ℝ) < (m : ℝ) / 2 := by
    have h1 : (2 * A : ℝ) < (m : ℝ) := by exact_mod_cast hn.trans_le hm
    linarith
  have hreal : (m : ℝ) / 2 ≤ (A : ℝ) := hcov.trans (by exact_mod_cast hleA)
  linarith

/-- Proposition 1(2): for `0 < A` and `1 ≤ n`, `n^2 / (3 * A^2) ≤ extendableVertBound A n` in
`EReal`. -/
theorem extendableVertBound_ge_quadratic {A : ℕ} (hA : 0 < A) {n : ℕ} (hn : 1 ≤ n) :
    (((n : ℝ) ^ 2 / (3 * (A : ℝ) ^ 2) : ℝ) : EReal) ≤
      ((extendableVertBound A n : ℝ≥0∞) : EReal) := by
  by_cases htop : extendableVertBound A n = ⊤
  · rw [htop, coe_ennreal_enat_top]
    exact le_top
  · rw [coe_ennreal_enat_of_ne_top htop, EReal.coe_le_coe_iff]
    have hnat : (⌈(n : ℝ) ^ 2 / (3 * (A : ℝ) ^ 2)⌉₊ : ℕ∞) ≤ extendableVertBound A n := by
      refine natCast_le_extendableVertBound fun m hm E hE hQA_E ↦ ?_
      have hm_pos : 1 ≤ m := hn.trans hm
      have hweak := weak_extendable_vertices hE (by simpa only [Nat.card_fin] using hm_pos) hQA_E
      have hm_r : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hsq : (n : ℝ) ^ 2 / (3 * (A : ℝ) ^ 2) ≤ (m : ℝ) ^ 2 / (3 * (A : ℝ) ^ 2) := by
        gcongr
      have hfin : (n : ℝ) ^ 2 / (3 * (A : ℝ) ^ 2) ≤ ((extendableVertSet E).ncard : ℝ) :=
        hsq.trans (by simpa only [Nat.card_fin] using hweak.1.trans hweak.2)
      exact Nat.ceil_le.mpr hfin
    have hceil_le : ⌈(n : ℝ) ^ 2 / (3 * (A : ℝ) ^ 2)⌉₊ ≤ (extendableVertBound A n).toNat := by
      rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat htop]
      exact hnat
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)

/-- Proposition 1(3): for `0 < A` and `A < n`,
`extendableVertBound A (n - A) + extendableOutDegBound A n ≤ extendableVertBound A n`. -/
theorem extendableVertBound_ge_add_outDegBound {A : ℕ} (hA : 0 < A) {n : ℕ} (hn : A < n) :
    extendableVertBound A (n - A) + extendableOutDegBound A n ≤ extendableVertBound A n := by
  by_cases htop : extendableVertBound A n = ⊤
  · rw [htop]
    exact le_top
  · have htop_sub : extendableVertBound A (n - A) ≠ ⊤ :=
      extendableVertBound_ne_top_of_le (Nat.sub_le n A) htop
    have htop_out : extendableOutDegBound A n ≠ ⊤ :=
      extendableOutDegBound_ne_top_of_le (by omega) le_rfl htop
    rw [← ENat.natCast_toNat htop_sub, ← ENat.natCast_toNat htop_out, ← Nat.cast_add]
    refine natCast_le_extendableVertBound fun m hm D hD hQA ↦ ?_
    have hm1 : 1 ≤ m := by omega
    obtain ⟨u, hu, hout⟩ := exists_isExtendableVert_extendableOutDegBound_le hD (by omega)
      (by simpa only [Nat.card_fin] using le_rfl) hQA
    let U : Set (Fin m) := clStepSet D {u}
    have hU_cl : IsCLSubset D U := IsCLSubset.clStepSet_singleton D u
    have hpart : U.ncard + (D.closedOutImage {u}).ncard = m := by
      simpa only [Nat.card_fin] using ncard_clStepSet D {u}
    have hclosed_le : (D.closedOutImage {u}).ncard ≤ A := by
      obtain ⟨Q, huQ, hQ⟩ := isExtendableVert_iff.mp hu
      exact (Set.ncard_le_ncard (D.closedOutImage_mono_right (Set.singleton_subset_iff.mpr huQ))
        (Set.toFinite _)).trans (hQA Q hQ)
    have hU_ge : n - A ≤ Nat.card U := by
      rw [Nat.card_coe_set_eq]
      omega
    have hQA' : ∀ Q' : Set U, (D.induce U).IsStepKernel 2 Q' →
        ((D.induce U).closedOutImage Q').ncard ≤ A :=
      fun Q' hQ' ↦ hU_cl.ncard_closedOutImage_induce_le hD hQA hQ'
    have hU_ext := extendableVertBound_le_ncard (hD.induce U) hU_ge hQA'
    have hU_ext_nat : (extendableVertBound A (n - A)).toNat ≤
        (extendableVertSet (D.induce U)).ncard := by
      rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat htop_sub]
      exact hU_ext
    have hU_sub : ((↑) '' extendableVertSet (D.induce U) : Set (Fin m)) ⊆
        extendableVertSet D ∩ U := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨mem_extendableVertSet_iff.mpr
        (hU_cl.isExtendableVert_val hD (mem_extendableVertSet_iff.mp hv)), v.2⟩
    have hU_nc_le : (extendableVertSet (D.induce U)).ncard ≤ (extendableVertSet D ∩ U).ncard := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact Set.ncard_le_ncard hU_sub (Set.toFinite _)
    have hout_nat : (extendableOutDegBound A n).toNat ≤
        (D.outNeighborSet u ∩ extendableVertSet D).ncard := by
      rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat htop_out]
      exact (extendableOutDegBound_mono A hm).trans hout
    have hdisj :
        Disjoint (extendableVertSet D ∩ U) (D.outNeighborSet u ∩ extendableVertSet D) := by
      refine Set.disjoint_left.mpr fun w ⟨_, hwU⟩ ⟨hwOut, _⟩ ↦ ?_
      rw [mem_clStepSet_iff, D.closedOutImage_singleton,
        Digraph.mem_closedOutNeighborhood_iff] at hwU
      exact hwU (.inr (Digraph.mem_outNeighborSet_iff.mp hwOut))
    have hunion_sub :
        (extendableVertSet D ∩ U) ∪ (D.outNeighborSet u ∩ extendableVertSet D) ⊆
          extendableVertSet D :=
      Set.union_subset Set.inter_subset_left Set.inter_subset_right
    have hsum_le :
        (extendableVertSet D ∩ U).ncard + (D.outNeighborSet u ∩ extendableVertSet D).ncard ≤
          (extendableVertSet D).ncard := by
      rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
      exact Set.ncard_le_ncard hunion_sub (Set.toFinite _)
    omega

/-- Discrete iteration of Proposition 1(3): if `(r + 1) * A < n`, then
`(r + 1) * extendableOutDegBound A (n - r * A) ≤ extendableVertBound A n`. -/
theorem extendableVertBound_ge_mul_outDegBound {A : ℕ} (hA : 0 < A) :
    ∀ {n r : ℕ}, (r + 1) * A < n →
      ((r + 1 : ℕ) : ℕ∞) * extendableOutDegBound A (n - r * A) ≤ extendableVertBound A n := by
  intro n r
  induction r generalizing n with
  | zero =>
    intro hr
    simp only [Nat.zero_add, Nat.cast_one, one_mul, Nat.zero_mul, Nat.sub_zero]
    have h3 := extendableVertBound_ge_add_outDegBound hA (by omega : A < n)
    exact le_add_self.trans h3
  | succ r ih =>
    intro hr
    have hAn : A < n := by
      have : A ≤ (r + 1 + 1) * A := Nat.le_mul_of_pos_left A (by omega)
      omega
    have h3 := extendableVertBound_ge_add_outDegBound hA hAn
    have hsub_lt : (r + 1) * A < n - A := by
      have : (r + 1 + 1) * A = (r + 1) * A + A := by ring
      omega
    have hih := ih hsub_lt
    have hsub_eq : n - A - r * A = n - (r + 1) * A := by
      rw [Nat.sub_sub, Nat.add_mul, Nat.one_mul, add_comm A (r * A)]
    rw [hsub_eq] at hih
    have hmono : extendableOutDegBound A (n - (r + 1) * A) ≤ extendableOutDegBound A n :=
      extendableOutDegBound_mono A (Nat.sub_le _ _)
    calc
      ((r + 1 + 1 : ℕ) : ℕ∞) * extendableOutDegBound A (n - (r + 1) * A)
          = ((r + 1 : ℕ) : ℕ∞) * extendableOutDegBound A (n - (r + 1) * A) +
              extendableOutDegBound A (n - (r + 1) * A) := by
            push_cast
            ring
      _ ≤ extendableVertBound A (n - A) + extendableOutDegBound A n := add_le_add hih hmono
      _ ≤ extendableVertBound A n := h3

private lemma exp_bound_four_lt {x ub : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hub : (∑ m ∈ Finset.range 4, x ^ m / m.factorial) +
      x ^ 4 * (4 + 1) / (Nat.factorial 4 * 4) < ub) :
    Real.exp x < ub :=
  (Real.exp_bound' hx0 hx1 (n := 4) (by norm_num)).trans_lt hub

private lemma log_seven_gt : (194 / 100 : ℝ) < Real.log 7 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num),
    show (194 / 100 : ℝ) = 1 + 94 / 100 by norm_num, Real.exp_add]
  have h94 : Real.exp (94 / 100 : ℝ) < 257 / 100 :=
    exp_bound_four_lt (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  exact (mul_lt_mul' Real.exp_one_lt_d9.le h94 (Real.exp_pos _).le (by norm_num)).trans
    (by norm_num)

private lemma two_lt_log_of_eight_le {n : ℕ} (hn : 8 ≤ n) : (2 : ℝ) < Real.log n := by
  rw [← Real.exp_lt_exp, Real.exp_log (by positivity),
    show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  exact ((pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le
    (by norm_num)).trans (by norm_num : (2.7182818286 : ℝ) ^ 2 < 8)).trans_le (by exact_mod_cast hn)

/-- Proposition 1(4): for `0 < A` and `max 6 A < n`,
`(n / (A * ln n)) * g(⌈(1 - 1 / ln n) * n⌉) ≤ f(n)` in `EReal`. -/
theorem extendableVertBound_ge_log_outDegBound {A : ℕ} (hA : 0 < A) {n : ℕ} (hn : max 6 A < n) :
    (((n : ℝ) / ((A : ℝ) * Real.log n) : ℝ) : EReal) *
        ((extendableOutDegBound A ⌈(1 - 1 / Real.log n) * (n : ℝ)⌉₊ : ℝ≥0∞) : EReal) ≤
      ((extendableVertBound A n : ℝ≥0∞) : EReal) := by
  have hn7 : 7 ≤ n := by omega
  have hAn : A < n := by omega
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_gt1 : 1 < Real.log n := by
    rw [← Real.exp_lt_exp, Real.exp_log hn_pos]
    exact Real.exp_one_lt_three.trans_le (by exact_mod_cast (by omega : 3 ≤ n))
  by_cases htop : extendableVertBound A n = ⊤
  · rw [htop, coe_ennreal_enat_top]; exact le_top
  · have hn_sub : 1 ≤ ⌈(1 - 1 / Real.log n) * (n : ℝ)⌉₊ := by
      have hlt1 : 1 / Real.log n < 1 := (div_lt_one hlog_pos).mpr hlog_gt1
      exact Nat.ceil_pos.mpr (by nlinarith)
    have hn_le : ⌈(1 - 1 / Real.log n) * (n : ℝ)⌉₊ ≤ n := by
      refine Nat.ceil_le.mpr ?_
      have hle1 : 1 - 1 / Real.log n ≤ 1 := by linarith [show 0 ≤ 1 / Real.log n by positivity]
      nlinarith
    have htop_g : extendableOutDegBound A ⌈(1 - 1 / Real.log n) * (n : ℝ)⌉₊ ≠ ⊤ :=
      extendableOutDegBound_ne_top_of_le hn_sub hn_le htop
    rw [coe_ennreal_enat_of_ne_top htop, coe_ennreal_enat_of_ne_top htop_g, ← EReal.coe_mul,
      EReal.coe_le_coe_iff]
    let r : ℕ := ⌊(n : ℝ) / ((A : ℝ) * Real.log n)⌋₊
    have hr_pos_div : 0 ≤ (n : ℝ) / ((A : ℝ) * Real.log n) := by positivity
    have hr1_ge : (n : ℝ) / ((A : ℝ) * Real.log n) ≤ (r : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hrA_le : ((r * A : ℕ) : ℝ) ≤ (n : ℝ) / Real.log n := by
      rw [Nat.cast_mul]
      calc (r : ℝ) * (A : ℝ)
          ≤ ((n : ℝ) / ((A : ℝ) * Real.log n)) * (A : ℝ) :=
            mul_le_mul_of_nonneg_right (Nat.floor_le hr_pos_div) hA_pos.le
        _ = (n : ℝ) / Real.log n := by field_simp
    have hr_bound : (r + 1) * A < n := by
      by_cases hr0 : r = 0
      · rw [hr0, zero_add, one_mul]; exact hAn
      · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
        have h1_le : (1 : ℝ) ≤ (n : ℝ) / ((A : ℝ) * Real.log n) :=
          (show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr1).trans (Nat.floor_le hr_pos_div)
        have hA_le_div : (A : ℝ) ≤ (n : ℝ) / Real.log n := by
          rw [le_div_iff₀ (mul_pos hA_pos hlog_pos), one_mul] at h1_le
          exact (le_div_iff₀ hlog_pos).mpr (by linarith)
        have hsum_le : (((r + 1) * A : ℕ) : ℝ) ≤ 2 * (n : ℝ) / Real.log n := by
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          have h1 : (r : ℝ) * (A : ℝ) ≤ (n : ℝ) / Real.log n := by
            simpa only [Nat.cast_mul] using hrA_le
          linarith [show (n : ℝ) / Real.log n + (n : ℝ) / Real.log n =
            2 * (n : ℝ) / Real.log n by ring]
        rcases eq_or_lt_of_le hn7 with rfl | hn8
        · have hlog7 : (194 / 100 : ℝ) < Real.log ((7 : ℕ) : ℝ) := by
            simpa only [Nat.cast_ofNat] using log_seven_gt
          have hr_le_div : (r : ℝ) * (A : ℝ) * Real.log ((7 : ℕ) : ℝ) ≤ 7 := by
            have hmul := mul_le_mul_of_nonneg_right
              (Nat.floor_le hr_pos_div : (r : ℝ) ≤ _) (mul_pos hA_pos hlog_pos).le
            change (r : ℝ) * ((A : ℝ) * Real.log ((7 : ℕ) : ℝ)) ≤ _ at hmul
            have hsimp :
                ((7 : ℕ) : ℝ) / ((A : ℝ) * Real.log ((7 : ℕ) : ℝ)) *
                    ((A : ℝ) * Real.log ((7 : ℕ) : ℝ)) = 7 := by field_simp; norm_num
            rw [hsimp] at hmul; linarith
          have hrA_lt : r * A ≤ 3 := by
            have hlt4 : (r : ℝ) * (A : ℝ) < 4 := by
              have h1 := mul_le_mul_of_nonneg_left hlog7.le
                (show 0 ≤ (r : ℝ) * (A : ℝ) by positivity)
              have h7 : ((7 : ℕ) : ℝ) = 7 := by norm_num
              rw [h7] at hr_le_div; linarith
            exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp (by push_cast; exact_mod_cast hlt4))
          have hr_le3 : r ≤ 3 := (Nat.le_mul_of_pos_right r hA).trans hrA_lt
          have hA_le3 : A ≤ 3 := (Nat.le_mul_of_pos_left A hr1).trans hrA_lt
          interval_cases r <;> interval_cases A <;> omega
        · have hlog8 := two_lt_log_of_eight_le hn8
          have hlt_n : 2 * (n : ℝ) / Real.log n < (n : ℝ) := by
            rw [div_lt_iff₀ hlog_pos]; nlinarith
          exact_mod_cast hsum_le.trans_lt hlt_n
    have hmul_enat := extendableVertBound_ge_mul_outDegBound hA hr_bound
    have hrA_lt_n : r * A < n := by
      have : r * A ≤ (r + 1) * A := Nat.mul_le_mul_right A (by omega); omega
    have hceil_le_sub : ⌈(1 - 1 / Real.log n) * (n : ℝ)⌉₊ ≤ n - r * A := by
      refine Nat.ceil_le.mpr ?_
      rw [show (1 - 1 / Real.log n) * (n : ℝ) = (n : ℝ) - (n : ℝ) / Real.log n by field_simp,
        Nat.cast_sub hrA_lt_n.le]
      linarith
    have hprod_nat :
        (r + 1) * (extendableOutDegBound A ⌈(1 - 1 / Real.log n) * (n : ℝ)⌉₊).toNat ≤
          (extendableVertBound A n).toNat := by
      rw [← Nat.cast_le (α := ℕ∞), Nat.cast_mul, ENat.natCast_toNat htop_g,
        ENat.natCast_toNat htop]
      exact (mul_le_mul_right (extendableOutDegBound_mono A hceil_le_sub) _).trans hmul_enat
    have hprod_real :
        (((r + 1 : ℕ) : ℝ)) *
            ((extendableOutDegBound A ⌈(1 - 1 / Real.log n) * (n : ℝ)⌉₊).toNat : ℝ) ≤
          ((extendableVertBound A n).toNat : ℝ) := by exact_mod_cast hprod_nat
    calc
      ((n : ℝ) / ((A : ℝ) * Real.log n)) *
          ((extendableOutDegBound A ⌈(1 - 1 / Real.log n) * (n : ℝ)⌉₊).toNat : ℝ)
          ≤ (((r + 1 : ℕ) : ℝ)) *
              ((extendableOutDegBound A ⌈(1 - 1 / Real.log n) * (n : ℝ)⌉₊).toNat : ℝ) := by
            push_cast; exact mul_le_mul_of_nonneg_right hr1_ge (Nat.cast_nonneg _)
      _ ≤ ((extendableVertBound A n).toNat : ℝ) := hprod_real

/-- Lower bound on `extendableOutDegBound A m₁` from iterated CL steps removing at most
`(R₂ - 1) * A` vertices down to size `m₂`. -/
theorem natCast_le_extendableOutDegBound_of_rem {A m₁ m₂ R₂ : ℕ} (hA : 0 < A)
    (hR₂_pos : 1 ≤ R₂) (hrem : (R₂ - 1) * A < m₁) (hm₂_le : m₂ ≤ m₁ - (R₂ - 1) * A)
    (htop_f₂ : extendableVertBound A m₂ ≠ ⊤) :
    (((R₂ * ((extendableVertBound A m₂).toNat / (2 * A)) + 1) / 2 : ℕ) : ℕ∞) ≤
      extendableOutDegBound A m₁ := by
  let F₂ := (extendableVertBound A m₂).toNat
  refine natCast_le_extendableOutDegBound fun m hm D hD hQA ↦ ?_
  have hrem_m : (R₂ - 1) * A < m := hrem.trans_le hm
  have hrem_ext : ∀ U : Set (Fin m), IsCLSubset D U → Nat.card (Fin m) - (R₂ - 1) * A ≤ U.ncard →
      2 * (F₂ / 2) ≤ (extendableVertSet (D.induce U)).ncard := by
    intro U hU hU_nc
    rw [Nat.card_fin] at hU_nc
    have hU_ge : m₂ ≤ Nat.card U := by rw [Nat.card_coe_set_eq]; omega
    have hQA' : ∀ Q' : Set U, (D.induce U).IsStepKernel 2 Q' →
        ((D.induce U).closedOutImage Q').ncard ≤ A :=
      fun Q' hQ' ↦ hU.ncard_closedOutImage_induce_le hD hQA hQ'
    have hF_le := extendableVertBound_le_ncard (hD.induce U) hU_ge hQA'
    have hF_nat : F₂ ≤ (extendableVertSet (D.induce U)).ncard := by
      rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat htop_f₂]
      exact hF_le
    omega
  obtain ⟨u, hu, hdeg⟩ := exists_extendableVert_outDeg_of_iterated_cl hD hA hQA hR₂_pos
    (by simpa only [Nat.card_fin] using hrem_m) hrem_ext
  rw [Nat.div_div_eq_div_mul] at hdeg
  dsimp only [F₂] at hdeg
  exact ⟨u, hu, by omega⟩

/-- Proposition 1(5): for `0 < A` and `3 ≤ n`,
`(n / (2 * A * ln n)) * ⌊f(⌈(1 - 1 / ln n) * n⌉) / (2 * A)⌋ ≤ g(n)` in `EReal`. -/
theorem extendableOutDegBound_ge_log_vertBound {A : ℕ} (hA : 0 < A) {n : ℕ} (hn : 3 ≤ n) :
    (((n : ℝ) / (2 * (A : ℝ) * Real.log n) : ℝ) : EReal) *
        ((((ENat.toENNReal (ENat.map (fun x : ℕ ↦ x / (2 * A))
          (extendableVertBound A ⌈(1 - 1 / Real.log n) * (n : ℝ)⌉₊))) : ℝ≥0∞) : EReal)) ≤
      ((extendableOutDegBound A n : ℝ≥0∞) : EReal) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_gt1 : 1 < Real.log n := by
    rw [← Real.exp_lt_exp, Real.exp_log hn_pos]
    exact Real.exp_one_lt_three.trans_le (by exact_mod_cast hn)
  have hn₁_le : ⌈(1 - 1 / Real.log n) * (n : ℝ)⌉₊ ≤ n := by
    refine Nat.ceil_le.mpr ?_
    have hle1 : 1 - 1 / Real.log n ≤ 1 := by linarith [show 0 ≤ 1 / Real.log n by positivity]
    nlinarith
  by_cases htop : extendableOutDegBound A n = ⊤
  · rw [htop, coe_ennreal_enat_top]
    exact le_top
  · have htop_f : extendableVertBound A ⌈(1 - 1 / Real.log n) * (n : ℝ)⌉₊ ≠ ⊤ :=
      extendableVertBound_ne_top_of_outDegBound_ne_top hn₁_le htop
    let F := (extendableVertBound A ⌈(1 - 1 / Real.log n) * (n : ℝ)⌉₊).toNat
    have hmap_eq :
        (((ENat.toENNReal (ENat.map (fun x : ℕ ↦ x / (2 * A))
          (extendableVertBound A ⌈(1 - 1 / Real.log n) * (n : ℝ)⌉₊))) : ℝ≥0∞) : EReal) =
          (((F / (2 * A) : ℕ) : ℝ) : EReal) := by
      have hne_eq :
          extendableVertBound A ⌈(1 - 1 / Real.log n) * (n : ℝ)⌉₊ = (F : ℕ∞) :=
        (ENat.natCast_toNat htop_f).symm
      rw [hne_eq]
      have hmap_nat : (ENat.map (fun x : ℕ ↦ x / (2 * A)) (F : ℕ∞) : ℕ∞) =
          ((F / (2 * A) : ℕ) : ℕ∞) := rfl
      rw [hmap_nat]
      norm_cast
    rw [coe_ennreal_enat_of_ne_top htop, hmap_eq, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    let R : ℕ := ⌈(n : ℝ) / ((A : ℝ) * Real.log n)⌉₊
    have hdiv_pos : 0 < (n : ℝ) / ((A : ℝ) * Real.log n) := by positivity
    have hR_pos : 1 ≤ R := Nat.ceil_pos.mpr hdiv_pos
    have hR_lt : (R : ℝ) < (n : ℝ) / ((A : ℝ) * Real.log n) + 1 := Nat.ceil_lt_add_one hdiv_pos.le
    have hrem_real : (((R - 1) * A : ℕ) : ℝ) < (n : ℝ) / Real.log n := by
      rw [Nat.cast_mul, Nat.cast_sub hR_pos, Nat.cast_one]
      have hmul := mul_lt_mul_of_pos_right
        (by linarith : (R : ℝ) - 1 < (n : ℝ) / ((A : ℝ) * Real.log n)) hA_pos
      have hsimp : (n : ℝ) / ((A : ℝ) * Real.log n) * (A : ℝ) = (n : ℝ) / Real.log n := by
        field_simp
      linarith
    have hrem_lt_n : (R - 1) * A < n := by
      have hdiv_lt : (n : ℝ) / Real.log n < (n : ℝ) := (div_lt_iff₀ hlog_pos).mpr (by nlinarith)
      exact_mod_cast hrem_real.trans hdiv_lt
    have hceil_le_sub : ⌈(1 - 1 / Real.log n) * (n : ℝ)⌉₊ ≤ n - (R - 1) * A := by
      refine Nat.ceil_le.mpr ?_
      have hmul_eq : (1 - 1 / Real.log n) * (n : ℝ) = (n : ℝ) - (n : ℝ) / Real.log n := by
        field_simp
      rw [hmul_eq, Nat.cast_sub hrem_lt_n.le]
      linarith
    have hnat_out :=
      natCast_le_extendableOutDegBound_of_rem hA hR_pos hrem_lt_n hceil_le_sub htop_f
    have hnat_le : (R * (F / (2 * A)) + 1) / 2 ≤ (extendableOutDegBound A n).toNat := by
      rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat htop]
      exact hnat_out
    have hdiv_real :
        ((R : ℝ) * ((F / (2 * A) : ℕ) : ℝ)) / 2 ≤ ((extendableOutDegBound A n).toNat : ℝ) := by
      have h1 : (R * (F / (2 * A)) : ℕ) ≤ 2 * (extendableOutDegBound A n).toNat := by omega
      have h2 :
          ((R : ℝ) * ((F / (2 * A) : ℕ) : ℝ)) ≤ 2 * ((extendableOutDegBound A n).toNat : ℝ) := by
        exact_mod_cast h1
      linarith
    have hR_ge : (n : ℝ) / ((A : ℝ) * Real.log n) ≤ (R : ℝ) := Nat.le_ceil _
    calc
      ((n : ℝ) / (2 * (A : ℝ) * Real.log n)) * ((F / (2 * A) : ℕ) : ℝ)
          = (((n : ℝ) / ((A : ℝ) * Real.log n)) * ((F / (2 * A) : ℕ) : ℝ)) / 2 := by ring
      _ ≤ ((R : ℝ) * ((F / (2 * A) : ℕ) : ℝ)) / 2 := by gcongr
      _ ≤ ((extendableOutDegBound A n).toNat : ℝ) := hdiv_real


end RecursiveBounds

end Papers.arxiv_2610_29659
