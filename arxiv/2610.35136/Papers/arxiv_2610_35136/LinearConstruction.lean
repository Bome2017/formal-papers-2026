module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sharp Bounds for
   Graph-Codes Avoiding Complete Bipartite Differences", arXiv:2610.35136 (v1),
   https://arxiv.org/abs/2610.35136. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Papers.arxiv_2610_35136.Defs
public import TauCeti.InformationTheory.Coding.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Linear Graph-Code Constructions via Syndromes and BCH Labels

This module formalizes the binary linear `K_{s,t}`-code constructions from Section 2.3 and
Section 4 of `arXiv:2610.35136v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `edgeSyndromeMap`: the `ZMod 2`-linear syndrome map sending a binary edge-indicator vector to
  the sum of the edge labels on active edges.
* `exists_linearCode_of_edgeSyndrome_ne_zero`: the syndrome construction showing that if every
  copy of `K_{A,B}` with `|A| = s` and `|B| = t` has nonzero syndrome in `Fin r → ZMod 2`, then
  `ker σ` is a binary linear `K_{s,t}`-code of codimension at most `r` and density at least `2⁻ʳ`.
* `exists_evenSubset_nonzero_sum_vectors`: modified BCH vertex vectors in `Fin (h * ⌈log₂ n⌉) →
  ZMod 2` whose sum over every nonempty even subset of size at most `2h` is nonzero, proved via
  `GaloisField 2 m` and Vandermonde nonsingularity.
* `exists_linearCode_of_vertexVectors_ne_zero`: multiplicative edge-labeling over
  `GaloisField 2 r` turning vertex vectors with nonzero sums on sets of sizes `s, t` into a
  binary linear `K_{s,t}`-code of codimension at most `r`.
* `minLinearCodimension_even_le`, `linearGraphCodeDensity_even_ge`,
  `linearGraphCodeDensity_even_isBigO`, and their symmetric `(s, t)` counterparts: the linear
  lower bound `d^{lin}_{K_{s,t}}(n) ≥ 2^{-h⌈log₂ n⌉} ≥ Ω_{s,t}(n^{-h})` whenever at least one
  of `s, t` is even and `2h` is the largest even part size.

## Source correspondence

`paper.tex` (`arXiv:2610.35136v1`, Section 2.3 & Section 4):
* Lemma 2.3 (`paper.tex:539-558`)
* Lemma 4.1 (`paper.tex:704-744`)
* Lemma 4.2 (`paper.tex:754-780`)
* Proposition 4.3 (`paper.tex:792-823`)
-/

public section

namespace Papers.arxiv_2610_35136

open scoped SimpleGraph symmDiff

/-! ### 1. Edge Syndrome Linear Map and Kernel Construction -/

/-- The `ZMod 2`-linear syndrome map assigning to each binary edge vector `v` the weighted sum
`∑ e, v e • c e` of edge labels `c : NonDiagEdge n → V`. -/
noncomputable def edgeSyndromeMap {n : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (c : NonDiagEdge n → V) : (NonDiagEdge n → ZMod 2) →ₗ[ZMod 2] V where
  toFun v := ∑ e : NonDiagEdge n, v e • c e
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

theorem edgeSyndromeMap_def {n : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (c : NonDiagEdge n → V) :
    ⇑(edgeSyndromeMap c) = fun v ↦ ∑ e : NonDiagEdge n, v e • c e := by
  dsimp [edgeSyndromeMap]

@[simp]
theorem edgeSyndromeMap_apply {n : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (c : NonDiagEdge n → V) (v : NonDiagEdge n → ZMod 2) :
    edgeSyndromeMap c v = ∑ e : NonDiagEdge n, v e • c e := by
  dsimp [edgeSyndromeMap]

theorem edgeSyndromeMap_edgeVecEquiv {n : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (c : NonDiagEdge n → V) (G : SimpleGraph (Fin n))
    [DecidablePred (· ∈ G.edgeSet)] :
    edgeSyndromeMap c (edgeVecEquiv n G) =
      ∑ e : NonDiagEdge n, if e.1 ∈ G.edgeSet then c e else 0 := by
  rw [edgeSyndromeMap_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [edgeVecEquiv_apply G e, ite_smul, one_smul, zero_smul]

theorem edgeSyndromeMap_edgeVecEquiv_symmDiff {n : ℕ} {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (c : NonDiagEdge n → V) (G G' : SimpleGraph (Fin n)) :
    edgeSyndromeMap c (edgeVecEquiv n (G ∆ G')) =
      edgeSyndromeMap c (edgeVecEquiv n G) + edgeSyndromeMap c (edgeVecEquiv n G') := by
  rw [edgeVecEquiv_symmDiff, map_add]

theorem edgeSyndromeMap_completeBipartiteFinsetGraph_attach {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] (c : NonDiagEdge n → V)
    {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    edgeSyndromeMap c (edgeVecEquiv n (completeBipartiteFinsetGraph A B)) =
      ∑ i ∈ A.attach, ∑ j ∈ B.attach,
        c ⟨s(i.1, j.1), Sym2.mk_isDiag_iff.not.mpr
          (ne_of_mem_of_not_mem i.2 (Finset.disjoint_right.mp hAB j.2))⟩ := by
  classical
  rw [edgeSyndromeMap_edgeVecEquiv]
  rw [← Finset.sum_filter]
  symm
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ ↦
      ⟨s(p.1.1, p.2.1), Sym2.mk_isDiag_iff.not.mpr
        (ne_of_mem_of_not_mem p.1.2 (Finset.disjoint_right.mp hAB p.2.2))⟩)
    ?_ ?_ ?_ ?_
  · intro p _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (mem_edgeSet_completeBipartiteFinsetGraph_iff hAB _).mpr
      ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    have hsym : s(i₁.1, j₁.1) = s(i₂.1, j₂.1) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hsym with ⟨hi, hj⟩ | ⟨hij, hji⟩
    · exact Prod.ext (Subtype.ext hi) (Subtype.ext hj)
    · exfalso
      exact Finset.disjoint_left.mp hAB i₁.2 (hij ▸ j₂.2)
  · intro e he
    obtain ⟨_, hedge⟩ := Finset.mem_filter.mp he
    obtain ⟨i, hiA, j, hjB, hei⟩ :=
      (mem_edgeSet_completeBipartiteFinsetGraph_iff hAB e.1).mp hedge
    refine ⟨(⟨i, hiA⟩, ⟨j, hjB⟩), Finset.mem_product.mpr
      ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, ?_⟩
    exact Subtype.ext hei.symm
  · intro _ _
    rfl

theorem edgeSyndromeMap_completeBipartiteFinsetGraph {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] (c : NonDiagEdge n → V)
    {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    edgeSyndromeMap c (edgeVecEquiv n (completeBipartiteFinsetGraph A B)) =
      ∑ i ∈ A, ∑ j ∈ B,
        if h : i ≠ j then c ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩ else 0 := by
  rw [edgeSyndromeMap_completeBipartiteFinsetGraph_attach c hAB]
  trans ∑ i ∈ A.attach, ∑ j ∈ B.attach,
      if h : i.1 ≠ j.1 then c ⟨s(i.1, j.1), Sym2.mk_isDiag_iff.not.mpr h⟩ else 0
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hne : i.1 ≠ j.1 := ne_of_mem_of_not_mem i.2 (Finset.disjoint_right.mp hAB j.2)
    split_ifs
    rfl
  · have hB : ∀ i : Fin n,
        (∑ j ∈ B.attach,
          if h : i ≠ j.1 then c ⟨s(i, j.1), Sym2.mk_isDiag_iff.not.mpr h⟩ else 0) =
        ∑ j ∈ B, if h : i ≠ j then c ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩ else 0 :=
      fun i ↦ Finset.sum_attach B
        (fun j ↦ if h : i ≠ j then c ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩ else 0)
    simp_rw [hB]
    exact Finset.sum_attach A fun i ↦
      ∑ j ∈ B, if h : i ≠ j then c ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩ else 0

theorem edgeSyndromeMap_symEdgeLabel_completeBipartiteFinsetGraph {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] (f : Fin n → Fin n → V)
    (hf : ∀ i j, f i j = f j i) {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    edgeSyndromeMap (fun e : NonDiagEdge n ↦ Sym2.lift ⟨f, hf⟩ e.1)
      (edgeVecEquiv n (completeBipartiteFinsetGraph A B)) =
      ∑ i ∈ A, ∑ j ∈ B, f i j := by
  rw [edgeSyndromeMap_completeBipartiteFinsetGraph_attach _ hAB]
  simp_rw [Sym2.lift_mk, Finset.sum_attach (s := B)]
  exact Finset.sum_attach A fun i ↦ ∑ j ∈ B, f i j

/-- If every copy of `K_{A,B}` with `|A| = s` and `|B| = t` has nonzero syndrome, then the kernel
of `edgeSyndromeMap c` is a `K_{s,t}`-code. -/
theorem ker_edgeSyndromeMap_isCompleteBipartiteCode {n s t : ℕ} {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] (hs : 1 ≤ s) (ht : 1 ≤ t)
    (c : NonDiagEdge n → V)
    (hc : ∀ A B : Finset (Fin n), Disjoint A B → A.card = s → B.card = t →
      edgeSyndromeMap c (edgeVecEquiv n (completeBipartiteFinsetGraph A B)) ≠ 0) :
    IsCompleteBipartiteCode s t n (codeGraphs (LinearMap.ker (edgeSyndromeMap c))) := by
  rw [isCompleteBipartiteCode_codeGraphs_iff hs ht]
  intro A B hAB hA hB hmem
  rw [mem_codeGraphs_iff, LinearMap.mem_ker] at hmem
  exact hc A B hAB hA hB hmem

/-- The kernel of `edgeSyndromeMap c` into a `ZMod 2`-vector space of dimension at most `r` has
codimension at most `r`. -/
theorem linearCodeCodim_ker_edgeSyndromeMap_le {n r : ℕ} {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    (hr : Module.finrank (ZMod 2) V ≤ r) (c : NonDiagEdge n → V) :
    linearCodeCodim (LinearMap.ker (edgeSyndromeMap c)) ≤ r := by
  have hnull := LinearMap.finrank_range_add_finrank_ker (edgeSyndromeMap c)
  rw [finrank_edgeSpace n] at hnull
  have hrange : Module.finrank (ZMod 2) (LinearMap.range (edgeSyndromeMap c)) ≤ r :=
    (Submodule.finrank_le (LinearMap.range (edgeSyndromeMap c))).trans hr
  rw [linearCodeCodim_def]
  omega

/-- Generic finite-dimensional version of the syndrome construction (Lemma 2.3). -/
theorem exists_linearCode_of_edgeSyndrome_ne_zero_of_finrank_le {n s t r : ℕ} {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hr : Module.finrank (ZMod 2) V ≤ r)
    (c : NonDiagEdge n → V)
    (hc : ∀ A B : Finset (Fin n), Disjoint A B → A.card = s → B.card = t →
      edgeSyndromeMap c (edgeVecEquiv n (completeBipartiteFinsetGraph A B)) ≠ 0) :
    ∃ C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n),
      IsCompleteBipartiteCode s t n (codeGraphs C) ∧
        linearCodeCodim C ≤ r ∧
        (2⁻¹ : ℝ) ^ r ≤ ((codeGraphs C).card : ℝ) / (2 ^ (n.choose 2) : ℝ) := by
  let C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n) := LinearMap.ker (edgeSyndromeMap c)
  have hcode : IsCompleteBipartiteCode s t n (codeGraphs C) :=
    ker_edgeSyndromeMap_isCompleteBipartiteCode hs ht c hc
  have hcodim : linearCodeCodim C ≤ r := linearCodeCodim_ker_edgeSyndromeMap_le hr c
  have hdens : (2⁻¹ : ℝ) ^ r ≤ ((codeGraphs C).card : ℝ) / (2 ^ (n.choose 2) : ℝ) := by
    have hcard : (Fintype.card (SimpleGraph (Fin n)) : ℝ) = (2 ^ (n.choose 2) : ℝ) := by
      exact_mod_cast card_simpleGraph_fin n
    rw [← hcard, codeGraphs_density_eq C, inv_pow, inv_pow]
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hcodim
  exact ⟨C, hcode, hcodim, hdens⟩

/-- Syndrome construction (Lemma 2.3): if every `K_{A,B}` with `|A| = s` and `|B| = t` has
nonzero syndrome in `Fin r → ZMod 2`, then `ker (edgeSyndromeMap c)` is a binary linear
`K_{s,t}`-code of codimension at most `r` and density at least `2⁻ʳ`. -/
theorem linearCode_ker_edgeSyndrome_spec {n s t r : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (c : NonDiagEdge n → (Fin r → ZMod 2))
    (hc : ∀ A B : Finset (Fin n), Disjoint A B → A.card = s → B.card = t →
      edgeSyndromeMap c (edgeVecEquiv n (completeBipartiteFinsetGraph A B)) ≠ 0) :
    let C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n) := LinearMap.ker (edgeSyndromeMap c)
    IsCompleteBipartiteCode s t n (codeGraphs C) ∧
      linearCodeCodim C ≤ r ∧
      (2⁻¹ : ℝ) ^ r ≤ ((codeGraphs C).card : ℝ) / (2 ^ (n.choose 2) : ℝ) := by
  intro C
  have hcode : IsCompleteBipartiteCode s t n (codeGraphs C) :=
    ker_edgeSyndromeMap_isCompleteBipartiteCode hs ht c hc
  have hr : Module.finrank (ZMod 2) (Fin r → ZMod 2) ≤ r := by
    rw [Module.finrank_fin_fun]
  have hcodim : linearCodeCodim C ≤ r := linearCodeCodim_ker_edgeSyndromeMap_le hr c
  have hdens : (2⁻¹ : ℝ) ^ r ≤ ((codeGraphs C).card : ℝ) / (2 ^ (n.choose 2) : ℝ) := by
    have hcard : (Fintype.card (SimpleGraph (Fin n)) : ℝ) = (2 ^ (n.choose 2) : ℝ) := by
      exact_mod_cast card_simpleGraph_fin n
    rw [← hcard, codeGraphs_density_eq C, inv_pow, inv_pow]
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hcodim
  exact ⟨hcode, hcodim, hdens⟩

/-- Existential form of the syndrome construction (Lemma 2.3). -/
theorem exists_linearCode_of_edgeSyndrome_ne_zero {n s t r : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (c : NonDiagEdge n → (Fin r → ZMod 2))
    (hc : ∀ A B : Finset (Fin n), Disjoint A B → A.card = s → B.card = t →
      edgeSyndromeMap c (edgeVecEquiv n (completeBipartiteFinsetGraph A B)) ≠ 0) :
    ∃ C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n),
      IsCompleteBipartiteCode s t n (codeGraphs C) ∧
        linearCodeCodim C ≤ r ∧
        (2⁻¹ : ℝ) ^ r ≤ ((codeGraphs C).card : ℝ) / (2 ^ (n.choose 2) : ℝ) := by
  have hr : Module.finrank (ZMod 2) (Fin r → ZMod 2) ≤ r := by
    rw [Module.finrank_fin_fun]
  exact exists_linearCode_of_edgeSyndrome_ne_zero_of_finrank_le hs ht hr c hc

/-! ### 2. Even-Subset Vertex Labels via BCH Construction (Lemma 4.1) -/

/-- Modified BCH vertex labeling (Lemma 4.1): for `n ≥ 2` and `h ≥ 1`, letting `m = ⌈log₂ n⌉`,
there exist binary vectors `b : Fin n → (Fin (h * m) → ZMod 2)` whose sum over every nonempty
even subset `S ⊆ Fin n` of size at most `2h` is nonzero. -/
theorem exists_evenSubset_nonzero_sum_vectors {n h : ℕ} (hn : 2 ≤ n) (_hh : 1 ≤ h) :
    ∃ b : Fin n → (Fin (h * Nat.clog 2 n) → ZMod 2),
      ∀ S : Finset (Fin n), S.Nonempty → Even S.card → S.card ≤ 2 * h →
        ∑ i ∈ S, b i ≠ 0 := by
  let m : ℕ := Nat.clog 2 n
  have hm : m ≠ 0 := by
    intro hm0
    have hle : n ≤ 2 ^ m := Nat.le_pow_clog (by decide : 1 < 2) n
    rw [hm0, pow_zero] at hle
    omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 m
  have hle_card : n ≤ 2 ^ m := Nat.le_pow_clog (by decide : 1 < 2) n
  let eK : Fin (2 ^ m) ≃ K := (Finite.equivFinOfCardEq (GaloisField.card 2 m hm)).symm
  let x : Fin n → K := fun i ↦ eK (Fin.castLE hle_card i)
  have hx_inj : Function.Injective x := eK.injective.comp (Fin.castLE_injective hle_card)
  have hfinrank :
      Module.finrank (ZMod 2) (Fin h → K) =
        Module.finrank (ZMod 2) (Fin (h * m) → ZMod 2) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, GaloisField.finrank 2 hm, Module.finrank_fin_fun]
  let ψ : (Fin h → K) ≃ₗ[ZMod 2] (Fin (h * m) → ZMod 2) :=
    LinearEquiv.ofFinrankEq (Fin h → K) (Fin (h * m) → ZMod 2) hfinrank
  let b : Fin n → (Fin (h * m) → ZMod 2) := fun i ↦ ψ (fun j : Fin h ↦ x i ^ (2 * j.1 + 1))
  refine ⟨b, fun S hSne hSeven hSle hsum ↦ ?_⟩
  have hsum_pre : ∑ i ∈ S, (fun j : Fin h ↦ x i ^ (2 * j.1 + 1)) = 0 := by
    apply ψ.injective
    rw [map_sum, map_zero]
    exact hsum
  have hodd_sum : ∀ j : Fin h, ∑ i ∈ S, x i ^ (2 * j.1 + 1) = 0 := fun j ↦ by
    have hj := congrFun hsum_pre j
    simpa only [Finset.sum_apply, Pi.zero_apply] using hj
  let p : ℕ → K := fun k ↦ ∑ i ∈ S, x i ^ k
  have hp0 : p 0 = 0 := by
    simp only [p, pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    obtain ⟨t, ht⟩ := hSeven
    rw [ht]
    push_cast
    have h2 : (2 : K) = 0 := by
      simpa using (CharP.cast_eq_zero K 2)
    rw [show (t : K) + t = 2 * t by ring, h2, zero_mul]
  have hp_double : ∀ k : ℕ, p (2 * k) = (p k) ^ 2 := fun k ↦ by
    simp only [p]
    rw [sum_pow_char (p := 2)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← pow_mul, mul_comm k 2]
  have hp_zero : ∀ k : ℕ, k ≤ 2 * h → p k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rcases eq_or_ne k 0 with rfl | hk0
      · exact hp0
      · by_cases hev : k % 2 = 0
        · have hdiv : k = 2 * (k / 2) := by omega
          have hlt : k / 2 < k := by omega
          have hle2 : k / 2 ≤ 2 * h := by omega
          rw [hdiv, hp_double, ih (k / 2) hlt hle2]
          ring
        · have hj_lt : k / 2 < h := by omega
          have hkj : k = 2 * (k / 2) + 1 := by omega
          rw [hkj]
          exact hodd_sum ⟨k / 2, hj_lt⟩
  let v : ℕ := S.card
  let eS : Fin v ≃ ↥S := (S.equivFin).symm
  let y : Fin v → K := fun r ↦ x (eS r).1
  have hy_inj : Function.Injective y :=
    hx_inj.comp (Subtype.val_injective.comp eS.injective)
  have hv_all_zero : ∀ k : Fin v, ∑ r : Fin v, (1 : K) * y r ^ (k : ℕ) = 0 := fun k ↦ by
    simp only [one_mul, y]
    have heq : (∑ r : Fin v, x (eS r).1 ^ (k : ℕ)) = ∑ i ∈ S, x i ^ (k : ℕ) := by
      rw [Equiv.sum_comp eS (fun a : ↥S ↦ x a.1 ^ (k : ℕ))]
      exact Finset.sum_coe_sort S (fun i ↦ x i ^ (k : ℕ))
    rw [heq]
    exact hp_zero k.1 (le_trans k.isLt.le hSle)
  have hzero_vec := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hy_inj hv_all_zero
  have hvpos : 0 < v := Finset.card_pos.mpr hSne
  have h10 : (1 : K) = 0 := congrFun hzero_vec ⟨0, hvpos⟩
  exact one_ne_zero h10

/-! ### 3. Multiplicative Field Edge-Labeling (Lemma 4.2) -/

/-- Binary linear code construction from vertex vectors (Lemma 4.2): if `w : Fin n → (Fin r →
ZMod 2)` has nonzero sum on every vertex subset of size `s` or `t`, then identifying `Fin r →
ZMod 2` with `GaloisField 2 r` and labeling edge `(i, j)` by `φ(w i) * φ(w j)` produces a binary
linear `K_{s,t}`-code of codimension at most `r` and density at least `2⁻ʳ`. -/
theorem exists_linearCode_of_vertexVectors_ne_zero {n s t r : ℕ}
    (_hn : 1 ≤ n) (hs : 1 ≤ s) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (w : Fin n → (Fin r → ZMod 2))
    (hw : ∀ S : Finset (Fin n), (S.card = s ∨ S.card = t) → ∑ i ∈ S, w i ≠ 0) :
    ∃ C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n),
      IsCompleteBipartiteCode s t n (codeGraphs C) ∧
        linearCodeCodim C ≤ r ∧
        (2⁻¹ : ℝ) ^ r ≤ ((codeGraphs C).card : ℝ) / (2 ^ (n.choose 2) : ℝ) := by
  have hr0 : r ≠ 0 := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 r
  have hfinrank :
      Module.finrank (ZMod 2) (Fin r → ZMod 2) = Module.finrank (ZMod 2) K := by
    rw [Module.finrank_fin_fun, GaloisField.finrank 2 hr0]
  let φ : (Fin r → ZMod 2) ≃ₗ[ZMod 2] K :=
    LinearEquiv.ofFinrankEq (Fin r → ZMod 2) K hfinrank
  let z : Fin n → K := fun i ↦ φ (w i)
  let c : NonDiagEdge n → K := fun e ↦
    Sym2.lift ⟨fun i j ↦ z i * z j, fun i j ↦ mul_comm (z i) (z j)⟩ e.1
  have hc : ∀ A B : Finset (Fin n), Disjoint A B → A.card = s → B.card = t →
      edgeSyndromeMap c (edgeVecEquiv n (completeBipartiteFinsetGraph A B)) ≠ 0 := by
    intro A B hAB hA hB
    have hfac :
        edgeSyndromeMap c (edgeVecEquiv n (completeBipartiteFinsetGraph A B)) =
          (∑ i ∈ A, z i) * (∑ j ∈ B, z j) := by
      change edgeSyndromeMap (fun e : NonDiagEdge n ↦
          Sym2.lift ⟨fun i j ↦ z i * z j, fun i j ↦ mul_comm (z i) (z j)⟩ e.1)
          (edgeVecEquiv n (completeBipartiteFinsetGraph A B)) = _
      rw [edgeSyndromeMap_symEdgeLabel_completeBipartiteFinsetGraph _ _ hAB]
      exact (Finset.sum_mul_sum A B z z).symm
    rw [hfac]
    have hzA : ∑ i ∈ A, z i ≠ 0 := by
      have hsum : ∑ i ∈ A, z i = φ (∑ i ∈ A, w i) := (map_sum φ w A).symm
      rw [hsum]
      exact φ.map_ne_zero_iff.mpr (hw A (Or.inl hA))
    have hzB : ∑ j ∈ B, z j ≠ 0 := by
      have hsum : ∑ j ∈ B, z j = φ (∑ j ∈ B, w j) := (map_sum φ w B).symm
      rw [hsum]
      exact φ.map_ne_zero_iff.mpr (hw B (Or.inr hB))
    exact mul_ne_zero hzA hzB
  have hdimK : Module.finrank (ZMod 2) K ≤ r := (GaloisField.finrank 2 hr0).le
  exact exists_linearCode_of_edgeSyndrome_ne_zero_of_finrank_le hs ht hdimK c hc

/-! ### 4. Linear Lower Bound (Proposition 4.3) -/

/-- Explicit linear `K_{u, 2h}`-code existence (Proposition 4.3): when `u ≥ 1`, `h ≥ 1`, either
`u` is odd or `u` is even with `u ≤ 2h`, and `n ≥ u + 2h`, there exists a binary linear
`K_{u, 2h}`-code of codimension at most `h * ⌈log₂ n⌉`. -/
theorem exists_linearCode_even_codimension_le {u h n : ℕ}
    (hu : 1 ≤ u) (hh : 1 ≤ h) (hu_cond : Odd u ∨ (Even u ∧ u ≤ 2 * h))
    (hn : u + 2 * h ≤ n) :
    ∃ C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge n),
      IsCompleteBipartiteCode u (2 * h) n (codeGraphs C) ∧
        linearCodeCodim C ≤ h * Nat.clog 2 n := by
  have hn2 : 2 ≤ n := by omega
  have ht : 1 ≤ 2 * h := by omega
  obtain ⟨b, hb⟩ := exists_evenSubset_nonzero_sum_vectors hn2 hh
  rcases hu_cond with hu_odd | ⟨hu_even, hu_le⟩
  · let c : NonDiagEdge n → (Fin (h * Nat.clog 2 n) → ZMod 2) := fun e ↦
      Sym2.lift ⟨fun i j ↦ b i + b j, fun i j ↦ add_comm (b i) (b j)⟩ e.1
    have hc : ∀ A B : Finset (Fin n), Disjoint A B → A.card = u → B.card = 2 * h →
        edgeSyndromeMap c (edgeVecEquiv n (completeBipartiteFinsetGraph A B)) ≠ 0 := by
      intro A B hAB hA hB
      have heval :
          edgeSyndromeMap c (edgeVecEquiv n (completeBipartiteFinsetGraph A B)) =
            ∑ i ∈ A, ∑ j ∈ B, (b i + b j) := by
        change edgeSyndromeMap (fun e : NonDiagEdge n ↦
            Sym2.lift ⟨fun i j ↦ b i + b j, fun i j ↦ add_comm (b i) (b j)⟩ e.1)
            (edgeVecEquiv n (completeBipartiteFinsetGraph A B)) = _
        exact edgeSyndromeMap_symEdgeLabel_completeBipartiteFinsetGraph _ _ hAB
      rw [heval]
      simp_rw [Finset.sum_add_distrib, Finset.sum_const]
      have hB_even : (∑ i ∈ A, B.card • b i) = 0 := by
        rw [← Finset.smul_sum]
        have hB2 : B.card = h + h := by omega
        rw [hB2, add_nsmul]
        ext k
        simp only [Pi.add_apply, Pi.zero_apply]
        have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
        exact h2 _
      have hA_odd : A.card • (∑ j ∈ B, b j) = ∑ j ∈ B, b j := by
        obtain ⟨k, hk⟩ := hu_odd
        have h2z : ∀ v : Fin (h * Nat.clog 2 n) → ZMod 2, 2 • v = 0 := fun v ↦ by
          rw [two_smul]
          ext j
          exact (by decide : ∀ x : ZMod 2, x + x = 0) (v j)
        rw [hA, hk, add_nsmul, one_nsmul, mul_nsmul, h2z, smul_zero, zero_add]
      rw [hB_even, zero_add, hA_odd]
      have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
      exact hb B hBne ⟨h, by omega⟩ (by omega)
    obtain ⟨C, hcode, hcodim, _⟩ := exists_linearCode_of_edgeSyndrome_ne_zero hu ht c hc
    exact ⟨C, hcode, hcodim⟩
  · have hm_pos : 1 ≤ h * Nat.clog 2 n := by
      have hm0 : Nat.clog 2 n ≠ 0 := by
        intro hm0
        have hle := Nat.le_pow_clog (by decide : 1 < 2) n
        rw [hm0, pow_zero] at hle
        omega
      exact Nat.mul_pos hh (Nat.pos_of_ne_zero hm0)
    have hw : ∀ S : Finset (Fin n), (S.card = u ∨ S.card = 2 * h) → ∑ i ∈ S, b i ≠ 0 := by
      rintro S (hSu | hS2h)
      · exact hb S (Finset.card_pos.mp (by omega)) (hSu ▸ hu_even) (by omega)
      · exact hb S (Finset.card_pos.mp (by omega)) ⟨h, by omega⟩ (by omega)
    obtain ⟨C, hcode, hcodim, _⟩ :=
      exists_linearCode_of_vertexVectors_ne_zero (by omega) hu ht hm_pos b hw
    exact ⟨C, hcode, hcodim⟩

/-- Codimension upper bound (Proposition 4.3) in normalized `K_{u, 2h}` form. -/
theorem minLinearCodimension_even_le {u h n : ℕ}
    (hu : 1 ≤ u) (hh : 1 ≤ h) (hu_cond : Odd u ∨ (Even u ∧ u ≤ 2 * h))
    (hn : u + 2 * h ≤ n) :
    minLinearCodimension u (2 * h) n ≤ h * Nat.clog 2 n := by
  obtain ⟨C, hcode, hcodim⟩ := exists_linearCode_even_codimension_le hu hh hu_cond hn
  exact (minLinearCodimension_le_of_linearCode hcode).trans hcodim

/-- Density lower bound `d^{lin}_{K_{u,2h}}(n) ≥ 2^{-h ⌈log₂ n⌉}` (Proposition 4.3). -/
theorem linearGraphCodeDensity_even_ge {u h n : ℕ}
    (hu : 1 ≤ u) (hh : 1 ≤ h) (hu_cond : Odd u ∨ (Even u ∧ u ≤ 2 * h))
    (hn : u + 2 * h ≤ n) :
    (2⁻¹ : ℝ) ^ (h * Nat.clog 2 n) ≤ linearGraphCodeDensity u (2 * h) n :=
  minLinearCodimension_le_iff_inv_pow_le.mp
    (minLinearCodimension_even_le hu hh hu_cond hn)

/-- Elementary `2^{-h ⌈log₂ n⌉} ≥ 2^{-h} n^{-h}` estimate for `n ≥ 2`. -/
theorem inv_two_pow_clog_ge_rpow {h n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ (-(h : ℝ)) * (n : ℝ) ^ (-(h : ℝ)) ≤ (2⁻¹ : ℝ) ^ (h * Nat.clog 2 n) := by
  have hm_pos : 1 ≤ Nat.clog 2 n := by
    by_contra hm0
    have hm_zero : Nat.clog 2 n = 0 := by omega
    have hle := Nat.le_pow_clog (by decide : 1 < 2) n
    rw [hm_zero, pow_zero] at hle
    omega
  have hpred : 2 ^ (Nat.clog 2 n).pred < n :=
    Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n)
  have hpow2 : 2 ^ Nat.clog 2 n ≤ 2 * n := by
    have hsucc : Nat.clog 2 n = (Nat.clog 2 n).pred + 1 :=
      (Nat.succ_pred_eq_of_pos hm_pos).symm
    have hmul : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n).pred := by
      nth_rw 1 [hsucc]
      rw [pow_succ']
    rw [hmul]
    omega
  have hpow_h : 2 ^ (h * Nat.clog 2 n) ≤ 2 ^ h * n ^ h := by
    calc 2 ^ (h * Nat.clog 2 n) = (2 ^ Nat.clog 2 n) ^ h := by rw [mul_comm, pow_mul]
      _ ≤ (2 * n) ^ h := Nat.pow_le_pow_left hpow2 h
      _ = 2 ^ h * n ^ h := mul_pow 2 n h
  have hpow_h_real : ((2 : ℝ) ^ (h * Nat.clog 2 n)) ≤ (2 : ℝ) ^ h * (n : ℝ) ^ h := by
    exact_mod_cast hpow_h
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ h * (n : ℝ) ^ h := by positivity
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (h * Nat.clog 2 n) := by positivity
  have hinv := (inv_le_inv₀ h2n_pos h2m_pos).mpr hpow_h_real
  rw [mul_inv] at hinv
  have h2rpow : (2 : ℝ) ^ (-(h : ℝ)) = ((2 : ℝ) ^ h)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hnrpow : (n : ℝ) ^ (-(h : ℝ)) = ((n : ℝ) ^ h)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [inv_pow, h2rpow, hnrpow]
  exact hinv

/-- Explicit polynomial density lower bound `d^{lin}_{K_{u,2h}}(n) ≥ 2^{-h} n^{-h}` for
`n ≥ u + 2h` (Proposition 4.3). -/
theorem linearGraphCodeDensity_even_rpow_ge {u h n : ℕ}
    (hu : 1 ≤ u) (hh : 1 ≤ h) (hu_cond : Odd u ∨ (Even u ∧ u ≤ 2 * h))
    (hn : u + 2 * h ≤ n) :
    (2 : ℝ) ^ (-(h : ℝ)) * (n : ℝ) ^ (-(h : ℝ)) ≤ linearGraphCodeDensity u (2 * h) n :=
  (inv_two_pow_clog_ge_rpow (by omega : 2 ≤ n)).trans
    (linearGraphCodeDensity_even_ge hu hh hu_cond hn)

/-- Asymptotic lower bound `d^{lin}_{K_{u,2h}}(n) = Ω_{u,h}(n^{-h})` (Proposition 4.3). -/
theorem linearGraphCodeDensity_even_isBigO {u h : ℕ}
    (hu : 1 ≤ u) (hh : 1 ≤ h) (hu_cond : Odd u ∨ (Even u ∧ u ≤ 2 * h)) :
    (fun n : ℕ ↦ (n : ℝ) ^ (-(h : ℝ))) =O[Filter.atTop]
      (fun n : ℕ ↦ linearGraphCodeDensity u (2 * h) n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 : ℝ) ^ (h : ℝ), Filter.eventually_atTop.mpr ⟨u + 2 * h, fun n hn ↦ ?_⟩⟩
  have hge := linearGraphCodeDensity_even_rpow_ge hu hh hu_cond hn
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (h : ℝ) := by positivity
  have hmul : (2 : ℝ) ^ (h : ℝ) * ((2 : ℝ) ^ (-(h : ℝ)) * (n : ℝ) ^ (-(h : ℝ))) ≤
      (2 : ℝ) ^ (h : ℝ) * linearGraphCodeDensity u (2 * h) n :=
    mul_le_mul_of_nonneg_left hge h2pos.le
  have hcancel : (2 : ℝ) ^ (h : ℝ) * (2 : ℝ) ^ (-(h : ℝ)) = 1 := by
    rw [Real.rpow_neg (by norm_num), mul_inv_cancel₀ h2pos.ne']
  have hn_nonneg : 0 ≤ (n : ℝ) ^ (-(h : ℝ)) := by positivity
  have hd_nonneg : 0 ≤ linearGraphCodeDensity u (2 * h) n := linearGraphCodeDensity_nonneg _ _ _
  rw [Real.norm_of_nonneg hn_nonneg, Real.norm_of_nonneg hd_nonneg]
  calc (n : ℝ) ^ (-(h : ℝ))
      = ((2 : ℝ) ^ (h : ℝ) * (2 : ℝ) ^ (-(h : ℝ))) * (n : ℝ) ^ (-(h : ℝ)) := by
          rw [hcancel, one_mul]
    _ = (2 : ℝ) ^ (h : ℝ) * ((2 : ℝ) ^ (-(h : ℝ)) * (n : ℝ) ^ (-(h : ℝ))) := by ring
    _ ≤ (2 : ℝ) ^ (h : ℝ) * linearGraphCodeDensity u (2 * h) n := hmul

private lemma normalize_even_pair {s t h : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (heven : Even s ∨ Even t)
    (hh : 2 * h = if Even s ∧ Even t then max s t else if Even s then s else t) :
    1 ≤ h ∧
      ((s = 2 * h ∧ (Odd t ∨ (Even t ∧ t ≤ 2 * h))) ∨
        (t = 2 * h ∧ (Odd s ∨ (Even s ∧ s ≤ 2 * h)))) := by
  by_cases hs_ev : Even s <;> by_cases ht_ev : Even t
  · simp only [hs_ev, ht_ev, and_self, ↓reduceIte] at hh
    rcases le_total s t with hst | hts
    · rw [max_eq_right hst] at hh
      have hh1 : 1 ≤ h := by omega
      exact ⟨hh1, Or.inr ⟨hh.symm, Or.inr ⟨hs_ev, hh ▸ hst⟩⟩⟩
    · rw [max_eq_left hts] at hh
      have hh1 : 1 ≤ h := by omega
      exact ⟨hh1, Or.inl ⟨hh.symm, Or.inr ⟨ht_ev, hh ▸ hts⟩⟩⟩
  · have ht_odd : Odd t := Nat.not_even_iff_odd.mp ht_ev
    simp only [hs_ev, ht_ev, and_false, ↓reduceIte] at hh
    have hh1 : 1 ≤ h := by
      rcases hs_ev with ⟨k, hk⟩
      omega
    exact ⟨hh1, Or.inl ⟨hh.symm, Or.inl ht_odd⟩⟩
  · have hs_odd : Odd s := Nat.not_even_iff_odd.mp hs_ev
    simp only [hs_ev, ht_ev, false_and, ↓reduceIte] at hh
    have hh1 : 1 ≤ h := by
      rcases ht_ev with ⟨k, hk⟩
      omega
    exact ⟨hh1, Or.inr ⟨hh.symm, Or.inl hs_odd⟩⟩
  · exact absurd heven (not_or.mpr ⟨hs_ev, ht_ev⟩)

/-- Symmetric codimension upper bound (Proposition 4.3): if at least one of `s, t` is even and
`2 * h` is the largest even part size, then `r_{s,t}(n) ≤ h * ⌈log₂ n⌉` for all `n ≥ s + t`. -/
theorem minLinearCodimension_le_of_even {s t h n : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (heven : Even s ∨ Even t)
    (hh : 2 * h = if Even s ∧ Even t then max s t else if Even s then s else t)
    (hn : s + t ≤ n) :
    minLinearCodimension s t n ≤ h * Nat.clog 2 n := by
  obtain ⟨hh1, ⟨rfl, ht_cond⟩ | ⟨rfl, hs_cond⟩⟩ := normalize_even_pair hs ht heven hh
  · rw [minLinearCodimension_comm]
    exact minLinearCodimension_even_le ht hh1 ht_cond (by omega)
  · exact minLinearCodimension_even_le hs hh1 hs_cond hn

/-- Symmetric density lower bound `d^{lin}_{K_{s,t}}(n) ≥ 2^{-h ⌈log₂ n⌉}` (Proposition 4.3). -/
theorem linearGraphCodeDensity_ge_of_even {s t h n : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (heven : Even s ∨ Even t)
    (hh : 2 * h = if Even s ∧ Even t then max s t else if Even s then s else t)
    (hn : s + t ≤ n) :
    (2⁻¹ : ℝ) ^ (h * Nat.clog 2 n) ≤ linearGraphCodeDensity s t n :=
  minLinearCodimension_le_iff_inv_pow_le.mp
    (minLinearCodimension_le_of_even hs ht heven hh hn)

/-- Symmetric explicit polynomial lower bound `d^{lin}_{K_{s,t}}(n) ≥ 2^{-h} n^{-h}` for
`n ≥ s + t` (Proposition 4.3). -/
theorem linearGraphCodeDensity_rpow_ge_of_even {s t h n : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (heven : Even s ∨ Even t)
    (hh : 2 * h = if Even s ∧ Even t then max s t else if Even s then s else t)
    (hn : s + t ≤ n) :
    (2 : ℝ) ^ (-(h : ℝ)) * (n : ℝ) ^ (-(h : ℝ)) ≤ linearGraphCodeDensity s t n :=
  (inv_two_pow_clog_ge_rpow (by
    obtain ⟨hh1, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := normalize_even_pair hs ht heven hh <;> omega)).trans
    (linearGraphCodeDensity_ge_of_even hs ht heven hh hn)

/-- Symmetric asymptotic lower bound `d^{lin}_{K_{s,t}}(n) = Ω_{s,t}(n^{-h})`
(Proposition 4.3). -/
theorem linearGraphCodeDensity_isBigO_of_even {s t h : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (heven : Even s ∨ Even t)
    (hh : 2 * h = if Even s ∧ Even t then max s t else if Even s then s else t) :
    (fun n : ℕ ↦ (n : ℝ) ^ (-(h : ℝ))) =O[Filter.atTop]
      (fun n : ℕ ↦ linearGraphCodeDensity s t n) := by
  obtain ⟨hh1, ⟨rfl, ht_cond⟩ | ⟨rfl, hs_cond⟩⟩ := normalize_even_pair hs ht heven hh
  · simpa only [linearGraphCodeDensity_comm] using
      linearGraphCodeDensity_even_isBigO ht hh1 ht_cond
  · exact linearGraphCodeDensity_even_isBigO hs hh1 hs_cond

end Papers.arxiv_2610_35136
