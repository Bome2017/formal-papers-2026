module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ha Thi Thu Hien, Thanh Vu,
"Stabilization index of V-number of powers of edge ideals of graphs",
arXiv:2609.09632 (v1), https://arxiv.org/abs/2609.09632v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_09632.MinimalPrimes

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Embedded Primes, Admissible Pairs, and `vstab(I(G)) ≤ λ(U, V)`

This module formalizes the Section 3 admissible-pair upper bound and embedded-prime
decomposition of Hien–Vu (`arXiv:2609.09632`), proven unconditionally under standard Lean axioms:

1. **Factor-critical non-bipartiteness and `muStar` API**:
   Proves `IsFactorCritical.not_isBipartite`, `muStarConnected_congr_fintype`,
   `muStarConnected_eq_of_iso`, and `muStar_eq_sum_connectedComponents`.
2. **Admissible-pair upper bound (`lem_admissible`)**:
   Proves `lem_admissible_witness_of_nonempty` via parallelizations of factor-critical
   components, the contracted power graph on `(G.induce U).ConnectedComponent ⊕ ↥Vset`, a
   spanning-tree involution matching for `c ∈ closedNbhd G U ∪ openNbhd G Vset`, and
   `tutte_obstruction_no_matching` for exterior monomials, yielding `lem_admissible`.
3. **Constructing an admissible pair from an embedded prime (`lem_construct_U_V`)**:
   Proves `construct_U_V_of_colon_eq` via twin saturation of Gallai–Edmonds components of size
   at least `3`, component bijection with `(G.induce U).ConnectedComponent`, `thm_GE_structure`
   tightness for `((G.graphPower 2).induce (U ∪ Vset)).Connected`, and deduces
   `lem_construct_U_V_admissible` and `lem_construct_U_V`.

## Main declarations

- `Papers.arxiv_2609_09632.IsFactorCritical.not_isBipartite`
- `Papers.arxiv_2609_09632.muStarConnected_congr_fintype`,
  `Papers.arxiv_2609_09632.muStarConnected_eq_of_iso`,
  `Papers.arxiv_2609_09632.muStar_eq_sum_connectedComponents`
- `Papers.arxiv_2609_09632.lem_admissible_witness_of_nonempty`,
  `Papers.arxiv_2609_09632.lem_admissible`
- `Papers.arxiv_2609_09632.construct_U_V_of_colon_eq`,
  `Papers.arxiv_2609_09632.lem_construct_U_V_admissible`,
  `Papers.arxiv_2609_09632.lem_construct_U_V`

## Source correspondence

- `stablizationVNumber.tex` (Section 3: Definition of `μ^*`
  lines 496–502, Lemma `lem_admissible` lines 504–553, Lemma `lem_construct_U_V` lines 567–595).

## Formalization notes

- In `stablizationVNumber.tex` line 538 (`lem_admissible`), the inclusion `I(G)^t : f ⊆ P_C`
  cannot be justified by `c ∉ C → c ∉ N_G(supp f)` because bridge vertices `c(v)` lie in
  `C ∩ supp(f)` and can have neighbors outside `C`. Here we prove `I(G)^t : f ⊆ P_C` directly
  using the Tutte odd-component obstruction `tutte_obstruction_no_matching`.
-/

public section

namespace Papers.arxiv_2609_09632

open MvPolynomial SimpleGraph

/-! ### Private Parallelization, Matching, and Trivial-Graph Helpers -/

section PrivateHelpers

private lemma sigmaFin_ext {V : Type*} {b : V → ℕ} {v₁ v₂ : V}
    {i₁ : Fin (b v₁)} {i₂ : Fin (b v₂)} (hv : v₁ = v₂) (hi : i₁.1 = i₂.1) :
    (⟨v₁, i₁⟩ : Σ v : V, Fin (b v)) = ⟨v₂, i₂⟩ := by
  subst hv; exact congrArg (Sigma.mk v₁) (Fin.ext hi)

private def sigmaFinAddEquiv {V : Type*} (a δ : V → ℕ) :
    (Σ v : V, Fin ((a + δ) v)) ≃ (Σ v : V, Fin (a v)) ⊕ (Σ v : V, Fin (δ v)) where
  toFun p := if h : p.2.1 < a p.1 then Sum.inl ⟨p.1, ⟨p.2.1, h⟩⟩
    else Sum.inr ⟨p.1, ⟨p.2.1 - a p.1, by have := p.2.2; simp only [Pi.add_apply] at *; omega⟩⟩
  invFun
    | Sum.inl x => ⟨x.1, ⟨x.2.1, by simp only [Pi.add_apply]; omega⟩⟩
    | Sum.inr y => ⟨y.1, ⟨a y.1 + y.2.1, by simp only [Pi.add_apply]; omega⟩⟩
  left_inv := fun ⟨v, ⟨i, hi⟩⟩ ↦ by
    by_cases h : i < a v
    · simp [h]
    · simp only [h, ↓reduceDIte]; exact sigmaFin_ext rfl (by dsimp only; omega)
  right_inv
    | Sum.inl ⟨v, ⟨i, hi⟩⟩ => by simp [hi]
    | Sum.inr ⟨v, ⟨j, hj⟩⟩ => by
      have hnot : ¬ (a v + j < a v) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg Sum.inr (sigmaFin_ext rfl (by dsimp only; omega))

private noncomputable def sigmaFinSingleOneEquiv {V : Type*} (c : V) :
    (Σ v : V, Fin (Finsupp.single c (1 : ℕ) v)) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨c, ⟨0, by simp⟩⟩
  left_inv := fun ⟨v, ⟨i, hi⟩⟩ ↦ by
    have hv : v = c := by_contra fun h ↦ by rw [Finsupp.single_eq_of_ne h] at hi; omega
    subst hv; simp only [Finsupp.single_eq_same] at hi
    exact sigmaFin_ext rfl (by dsimp only; omega)
  right_inv _ := rfl

private def parallelizationIsoComap {V W : Type*} {G : SimpleGraph V} {b : V → ℕ}
    {π : W → V} (e : (Σ v : V, Fin (b v)) ≃ W) (hπ : ∀ x, π (e x) = x.1) :
    parallelization G b ≃g G.comap π where
  toEquiv := e
  map_rel_iff' := fun {_ _} ↦ by simp only [SimpleGraph.comap_adj, hπ, parallelization_adj]

private lemma isMatchOn_map_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (φ : H₁ ≃g H₂) {m : W₁ → Option W₁}
    (hm : H₁.IsMatchOn Finset.univ m) :
    let m' : W₂ → Option W₂ := fun y ↦ (m (φ.symm y)).map φ
    H₂.IsMatchOn Finset.univ m' ∧ matchedOn Finset.univ m' = matchedOn Finset.univ m := by
  classical
  refine ⟨⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp huv
    exact ⟨Finset.mem_univ _, Finset.mem_univ _,
      by simpa [φ.apply_symm_apply u] using φ.map_rel_iff.mpr (hm.1 (φ.symm u) w hw).2.2⟩
  · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp huv
    exact Option.map_eq_some_iff.mpr
      ⟨φ.symm u, by simpa using hm.2 (φ.symm u) w hw, φ.apply_symm_apply u⟩
  · rw [matchedOn_def, matchedOn_def]
    refine Finset.card_bij (fun y _ ↦ φ.symm y) (fun y hy ↦ by simpa [Option.isSome_map] using hy)
      (fun _ _ _ _ h ↦ φ.symm.injective h) (fun x hx ↦ ⟨φ x, ?_, φ.symm_apply_apply x⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    simp [φ.symm_apply_apply x, Option.isSome_map, hx]

private lemma maxMatchedOn_univ_le_of_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (φ : H₁ ≃g H₂) :
    H₁.maxMatchedOn Finset.univ ≤ H₂.maxMatchedOn Finset.univ := by
  obtain ⟨m, hm, hmax⟩ := H₁.exists_isMatchOn_maxMatchedOn Finset.univ
  obtain ⟨hm', hcard⟩ := isMatchOn_map_iso φ hm
  exact hmax ▸ hcard ▸ matchedOn_le_maxMatchedOn hm'

private lemma maxMatchedOn_univ_eq_of_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (φ : H₁ ≃g H₂) :
    H₁.maxMatchedOn Finset.univ = H₂.maxMatchedOn Finset.univ :=
  le_antisymm (maxMatchedOn_univ_le_of_iso φ) (maxMatchedOn_univ_le_of_iso φ.symm)

private lemma matchedOn_eq_card_of_forall_ne_none {W : Type*} [Fintype W]
    {m : W → Option W} (hne : ∀ x : W, m x ≠ none) :
    matchedOn Finset.univ m = Fintype.card W := by
  classical
  have hunm : unmatchedOn Finset.univ m = 0 := by
    rw [unmatchedOn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun x _ ↦ hne x
  have hsum := matchedOn_add_unmatchedOn Finset.univ m
  rw [Finset.card_univ, hunm, add_zero] at hsum; exact hsum

private lemma card_parallelization_eq {V : Type*} [Fintype V] (a : V →₀ ℕ) :
    Fintype.card (Σ v : V, Fin (a v)) = a.sum fun _ e ↦ e := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.card_sigma]; simp only [Fintype.card_fin]

private lemma edgeIdeal_eq_bot_of_subsingleton {V k : Type*} [Subsingleton V] [CommSemiring k]
    (G : SimpleGraph V) : G.edgeIdeal k = ⊥ := by
  have hbot : G = ⊥ := by
    ext u v; simp only [bot_adj, iff_false]
    exact fun hadj ↦ G.ne_of_adj hadj (Subsingleton.elim u v)
  rw [hbot, SimpleGraph.edgeIdeal_def]; simp [bot_adj]

private lemma one_le_of_colon_pow_eq_coordVarIdeal {V k : Type*} [Field k]
    {I : Ideal (MvPolynomial V k)} {t : ℕ} {f : MvPolynomial V k} {C : Set V}
    (hcol : (I ^ t).colon {f} = coordVarIdeal k C) : 1 ≤ t := by
  by_contra ht0
  rw [show t = 0 by omega, pow_zero, Ideal.one_eq_top] at hcol
  exact (isPrime_coordVarIdeal k C).ne_top (hcol.symm.trans
    (eq_top_iff.mpr fun _ _ ↦ Submodule.mem_colon_singleton.mpr Submodule.mem_top))

private lemma gallaiEdmondsD_union_A_eq_univ {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) (hC : gallaiEdmondsC K Finset.univ = ∅) :
    K.gallaiEdmondsD Finset.univ ∪ K.gallaiEdmondsA Finset.univ = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun x ↦ by
    by_contra hnot; rw [Finset.mem_union, not_or] at hnot
    exact Finset.notMem_empty x
      (hC ▸ mem_gallaiEdmondsC.mpr ⟨Finset.mem_univ _, hnot.1, hnot.2⟩)

end PrivateHelpers

/-! ### 1. Factor-Critical Non-Bipartiteness and `muStar` API -/

section FactorCriticalAndMuStar

/-- Any finite factor-critical simple graph on at least `3` vertices is non-bipartite. -/
theorem IsFactorCritical.not_isBipartite {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hfc : H.IsFactorCritical) (h3 : 3 ≤ Fintype.card W) : ¬ H.IsBipartite := by
  classical
  rintro ⟨c⟩
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  let B₀ : Finset W := Finset.univ.filter fun w ↦ c w = 0
  let B₁ : Finset W := Finset.univ.filter fun w ↦ c w = 1
  have hB1_eq : B₁ = Finset.univ.filter fun w ↦ c w ≠ 0 := by
    ext w; rcases hfin2 (c w) with h | h <;> simp [B₁, h]
  have hsum : B₀.card + B₁.card = Fintype.card W := by
    rw [hB1_eq, ← Finset.card_univ]; exact Finset.card_filter_add_card_filter_not _
  have hbal : ∀ v : W, (B₀.erase v).card = (B₁.erase v).card := fun v ↦ by
    obtain ⟨τ, hinv, _, hadj⟩ := hfc.exists_involution_adj v
    refine Finset.card_bij (fun x hx ↦ (τ ⟨x, (Finset.mem_erase.mp hx).1⟩).1)
      (fun x hx ↦ by
        obtain ⟨hxv, hx0⟩ := Finset.mem_erase.mp hx
        have h1 : c (τ ⟨x, hxv⟩).1 = 1 := (hfin2 _).resolve_left fun h0 ↦
          c.valid (hadj ⟨x, hxv⟩) ((Finset.mem_filter.mp hx0).2.trans h0.symm)
        exact Finset.mem_erase.mpr ⟨(τ ⟨x, hxv⟩).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by
        have hτ := congrArg τ (Subtype.ext heq : τ ⟨x₁, (Finset.mem_erase.mp hx₁).1⟩ =
          τ ⟨x₂, (Finset.mem_erase.mp hx₂).1⟩)
        rw [hinv, hinv] at hτ; exact congrArg Subtype.val hτ)
      (fun y hy ↦ by
        obtain ⟨hyv, hy1⟩ := Finset.mem_erase.mp hy
        have h0 : c (τ ⟨y, hyv⟩).1 = 0 := (hfin2 _).resolve_right fun h1 ↦
          c.valid (hadj ⟨y, hyv⟩) ((Finset.mem_filter.mp hy1).2.trans h1.symm)
        exact ⟨(τ ⟨y, hyv⟩).1, Finset.mem_erase.mpr
          ⟨(τ ⟨y, hyv⟩).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩,
          congrArg Subtype.val (hinv ⟨y, hyv⟩)⟩)
  have hne_part : ∀ S T : Finset W, S.card + T.card = Fintype.card W →
      (∀ v, (S.erase v).card = (T.erase v).card) → S.Nonempty := fun S T hst heq ↦ by
    by_contra hS; rw [Finset.not_nonempty_iff_eq_empty] at hS
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hS, Finset.card_empty] at hst; omega : 0 < T.card)
    have hb := heq v
    rw [hS, Finset.erase_empty, Finset.card_empty, Finset.card_erase_of_mem hv] at hb
    rw [hS, Finset.card_empty] at hst; omega
  obtain ⟨v₀, hv₀⟩ := hne_part B₀ B₁ hsum hbal
  obtain ⟨v₁, hv₁⟩ := hne_part B₁ B₀ (by omega) (fun v ↦ (hbal v).symm)
  have hv₀1 : v₀ ∉ B₁ := fun h ↦ absurd
    ((Finset.mem_filter.mp hv₀).2.symm.trans (Finset.mem_filter.mp h).2) (by decide)
  have hv₁0 : v₁ ∉ B₀ := fun h ↦ absurd
    ((Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp hv₁).2) (by decide)
  have hb0 := hbal v₀; have hb1 := hbal v₁
  rw [Finset.card_erase_of_mem hv₀, Finset.erase_eq_self.mpr hv₀1] at hb0
  rw [Finset.card_erase_of_mem hv₁, Finset.erase_eq_self.mpr hv₁0] at hb1
  have hc0 := Finset.card_pos.mpr ⟨v₀, hv₀⟩; have hc1 := Finset.card_pos.mpr ⟨v₁, hv₁⟩
  omega

/-- Independence of `muStarConnected` from the choice of `Fintype` instance on `W`. -/
theorem muStarConnected_congr_fintype {W : Type*} (inst₁ inst₂ : Fintype W)
    (H : SimpleGraph W) :
    @muStarConnected W inst₁ H = @muStarConnected W inst₂ H := by
  have : inst₁ = inst₂ := Subsingleton.elim inst₁ inst₂; subst this; rfl

private lemma muStarConnected_mem_of_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (φ : H₁ ≃g H₂) {n : ℕ}
    (h : ∃ a₁ : W₁ → ℕ, (∀ v, 0 < a₁ v) ∧ (parallelization H₁ a₁).IsFactorCritical ∧
      2 * n + 1 = ∑ v : W₁, a₁ v) :
    ∃ a₂ : W₂ → ℕ, (∀ w, 0 < a₂ w) ∧ (parallelization H₂ a₂).IsFactorCritical ∧
      2 * n + 1 = ∑ w : W₂, a₂ w := by
  obtain ⟨a₁, ha₁_pos, ha₁_fc, ha₁_sum⟩ := h
  refine ⟨fun w ↦ a₁ (φ.symm w), fun w ↦ ha₁_pos _, ?_, ?_⟩
  · let iso : parallelization H₂ (fun w ↦ a₁ (φ.symm w)) ≃g parallelization H₁ a₁ :=
      { toEquiv := Equiv.sigmaCongrLeft (β := fun v ↦ Fin (a₁ v)) φ.symm.toEquiv
        map_rel_iff' := fun {x y} ↦ by
          rcases x with ⟨_, _⟩; rcases y with ⟨_, _⟩
          simp only [parallelization_adj, Equiv.sigmaCongrLeft_apply]; exact φ.symm.map_rel_iff }
    exact (Iso.isFactorCritical_iff iso).mpr ha₁_fc
  · rw [ha₁_sum]; exact (Fintype.sum_equiv φ.symm.toEquiv _ a₁ (fun _ ↦ rfl)).symm

/-- Graph isomorphisms preserve `muStarConnected`. -/
theorem muStarConnected_eq_of_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (φ : H₁ ≃g H₂) :
    muStarConnected H₁ = muStarConnected H₂ := by
  rw [muStarConnected_def, muStarConnected_def]
  exact congrArg sInf (Set.ext fun _ ↦
    ⟨muStarConnected_mem_of_iso φ, muStarConnected_mem_of_iso φ.symm⟩)

/-- On any finite graph `H`, `muStar H` equals the finite sum of `muStarConnected` over its
connected components. -/
theorem muStar_eq_sum_connectedComponents {W : Type*} [Finite W] (H : SimpleGraph W)
    [Fintype H.ConnectedComponent] :
    muStar H = ∑ C : H.ConnectedComponent,
      have : Fintype C := Fintype.ofFinite C
      muStarConnected C.toSimpleGraph := by
  rw [muStar_def, finsum_eq_sum_of_fintype]

end FactorCriticalAndMuStar

/-! ### 2. Admissible-Pair Upper Bound (`lem_admissible`) -/

section AdmissibleUpperBound

private lemma exists_ancestor_chain {W : Type*} {H : SimpleGraph W} (hconn : H.Connected)
    (v₀ : W) (parent : W → W)
    (hp_dist : ∀ v, v ≠ v₀ → H.dist v₀ (parent v) < H.dist v₀ v) :
    ∀ n : ℕ, ∀ v : W, H.dist v₀ v ≤ n →
      ∃ (s : ℕ) (seq : Fin (s + 1) → W),
        seq ⟨0, by omega⟩ = v₀ ∧ seq ⟨s, by omega⟩ = v ∧
        (∀ r : Fin s, (seq r.succ ≠ v₀ ∧ parent (seq r.succ) = seq r.castSucc) ∧
          H.dist v₀ (seq r.castSucc) < H.dist v₀ (seq r.succ))
  | 0, v, hle =>
    ⟨0, fun _ ↦ v₀, rfl, (hconn.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)),
      fun r ↦ Fin.elim0 r⟩
  | n + 1, v, hle => by
    by_cases hv : v = v₀
    · exact ⟨0, fun _ ↦ v₀, rfl, hv.symm, fun r ↦ Fin.elim0 r⟩
    · obtain ⟨s, seq, hs0, hss, hstep⟩ := exists_ancestor_chain hconn v₀ parent hp_dist n
        (parent v) (by have := hp_dist v hv; omega)
      let seq' : Fin (s + 2) → W := fun k ↦ if hk : k.1 < s + 1 then seq ⟨k.1, hk⟩ else v
      refine ⟨s + 1, seq', ?_,
        by dsimp only [seq']; rw [dite_eq_right (Nat.lt_irrefl _)], fun r ↦ ?_⟩
      · dsimp only [seq']; rw [dite_eq_left (Nat.zero_lt_succ s)]; exact hs0
      · have hcas : r.castSucc.1 < s + 1 := r.2
        by_cases hr : r.1 = s
        · have hsuc : ¬ r.succ.1 < s + 1 := by simp [hr]
          dsimp only [seq']; rw [dite_eq_right hsuc, dite_eq_left hcas]
          rw [show (⟨r.castSucc.1, hcas⟩ : Fin (s + 1)) = ⟨s, by omega⟩ from Fin.ext hr, hss]
          exact ⟨⟨hv, rfl⟩, hp_dist v hv⟩
        · have hsuc : r.succ.1 < s + 1 := by simp [Fin.val_succ]; omega
          dsimp only [seq']; rw [dite_eq_left hsuc, dite_eq_left hcas]
          exact hstep ⟨r.1, by omega⟩

private def nodeVert {V : Type*} (G : SimpleGraph V) (U Vset : Set V) :
    (G.induce U).ConnectedComponent ⊕ ↥Vset → Set V
  | Sum.inl Cu => Subtype.val '' Cu.supp
  | Sum.inr v => {v.1}

private def contractedGraph {V : Type*} (G : SimpleGraph V) (U Vset : Set V) :
    SimpleGraph ((G.induce U).ConnectedComponent ⊕ ↥Vset) where
  Adj x y := x ≠ y ∧ ∃ c : V,
    (∃ u ∈ nodeVert G U Vset x, G.Adj u c) ∧ (∃ w ∈ nodeVert G U Vset y, G.Adj w c)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.choose, h.2.choose_spec.2, h.2.choose_spec.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma nodeVert_subset {V : Type*} {G : SimpleGraph V} {U Vset : Set V}
    (x : (G.induce U).ConnectedComponent ⊕ ↥Vset) : nodeVert G U Vset x ⊆ U ∪ Vset := by
  rcases x with Cu | v
  · rintro _ ⟨y, _, rfl⟩; exact Or.inl y.2
  · rintro _ rfl; exact Or.inr v.2

private lemma nodeVert_adj_eq {V : Type*} {G : SimpleGraph V} {U Vset : Set V}
    (hV_ind : G.IsIndepSet Vset) (hUV_disj_nb : Disjoint (openNbhd G U) Vset)
    {x y : (G.induce U).ConnectedComponent ⊕ ↥Vset} {u w : V}
    (hu : u ∈ nodeVert G U Vset x) (hw : w ∈ nodeVert G U Vset y) (hadj : G.Adj u w) :
    x = y := by
  rcases x with Cu₁ | v₁ <;> rcases y with Cu₂ | v₂
  · rcases hu with ⟨y₁, hy₁, rfl⟩; rcases hw with ⟨y₂, hy₂, rfl⟩
    have hadjU : (G.induce U).Adj y₁ y₂ := hadj
    exact congrArg Sum.inl (((ConnectedComponent.mem_supp_iff Cu₁ y₁).mp hy₁).symm.trans
      ((ConnectedComponent.sound hadjU.reachable).trans
        ((ConnectedComponent.mem_supp_iff Cu₂ y₂).mp hy₂)))
  · rcases hu with ⟨y₁, _, rfl⟩
    exact (Set.disjoint_left.mp hUV_disj_nb
      (mem_openNbhd_iff.mpr ⟨y₁.1, y₁.2, hadj⟩) (hw ▸ v₂.2)).elim
  · rcases hw with ⟨y₂, _, rfl⟩
    exact (Set.disjoint_left.mp hUV_disj_nb
      (mem_openNbhd_iff.mpr ⟨y₂.1, y₂.2, hadj.symm⟩) (hu ▸ v₁.2)).elim
  · dsimp only [nodeVert] at hu hw; rw [Set.mem_singleton_iff] at hu hw; subst hu hw
    exact (hV_ind v₁.2 v₂.2 hadj.ne hadj).elim

private lemma contractedGraph_connected {V : Type*} {G : SimpleGraph V} {U Vset : Set V}
    (hsnb : IsStronglyNonBipartite (G.induce U)) (hUne : U.Nonempty)
    (hV_ind : G.IsIndepSet Vset) (hUV_disj_nb : Disjoint (openNbhd G U) Vset)
    (hconn2 : ((G.graphPower 2).induce (U ∪ Vset : Set V)).Connected) :
    (contractedGraph G U Vset).Connected := by
  classical
  have hUV_disj : Disjoint U Vset := Set.disjoint_left.mpr fun u huU huV ↦
    Set.disjoint_left.mp hUV_disj_nb (subset_openNbhd_of_isStronglyNonBipartite hsnb huU) huV
  let φ : ↥(U ∪ Vset) → (G.induce U).ConnectedComponent ⊕ ↥Vset := fun w ↦
    if hw : w.1 ∈ U then Sum.inl ((G.induce U).connectedComponentMk ⟨w.1, hw⟩)
    else Sum.inr ⟨w.1, w.2.resolve_left hw⟩
  have hmem_φ : ∀ w : ↥(U ∪ Vset), w.1 ∈ nodeVert G U Vset (φ w) := fun w ↦ by
    dsimp only [φ]; by_cases hw : w.1 ∈ U
    · rw [dite_eq_left hw]; exact ⟨⟨w.1, hw⟩, (ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩
    · rw [dite_eq_right hw]; exact rfl
  have hsurj : Function.Surjective φ := by
    rintro (Cu | v)
    · obtain ⟨y, hy⟩ := Cu.nonempty_supp
      refine ⟨⟨y.1, Or.inl y.2⟩, ?_⟩
      dsimp only [φ]; rw [dite_eq_left y.2]
      exact congrArg Sum.inl ((ConnectedComponent.mem_supp_iff Cu y).mp hy)
    · have hvU : v.1 ∉ U := fun h ↦ Set.disjoint_left.mp hUV_disj h v.2
      refine ⟨⟨v.1, Or.inr v.2⟩, ?_⟩; dsimp only [φ]; rw [dite_eq_right hvU]
  have hreach_walk : ∀ {a b : ↥(U ∪ Vset)},
      ((G.graphPower 2).induce (U ∪ Vset : Set V)).Walk a b →
      (contractedGraph G U Vset).Reachable (φ a) (φ b) := by
    intro a b p; induction p with
    | nil => exact Reachable.refl _
    | @cons a b _ hadj _ ih =>
      refine Reachable.trans ?_ ih
      by_cases heq : φ a = φ b
      · rw [heq]
      · refine Adj.reachable ⟨heq, ?_⟩
        obtain ⟨hne, hed⟩ := graphPower_adj.mp hadj
        have hnadj : ¬ G.Adj a.1 b.1 := fun hG ↦
          heq (nodeVert_adj_eq hV_ind hUV_disj_nb (hmem_φ a) (hmem_φ b) hG)
        have hgt1 : ((1 : ℕ) : ℕ∞) < G.edist a.1 b.1 :=
          lt_of_not_ge fun h ↦ (edist_le_one_iff_adj_or_eq.mp h).elim hnadj hne
        obtain ⟨c₀, hc₀⟩ := (edist_eq_two_iff.mp (le_antisymm hed (Order.succ_le_of_lt hgt1))).2.2
        exact ⟨c₀, ⟨a.1, hmem_φ a, (G.mem_commonNeighbors.mp hc₀).1⟩,
          ⟨b.1, hmem_φ b, (G.mem_commonNeighbors.mp hc₀).2⟩⟩
  obtain ⟨u₀, hu₀⟩ := hUne
  have : Nonempty ((G.induce U).ConnectedComponent ⊕ ↥Vset) :=
    ⟨Sum.inl ((G.induce U).connectedComponentMk ⟨u₀, hu₀⟩)⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hsurj x; obtain ⟨b, rfl⟩ := hsurj y
  obtain ⟨p⟩ := hconn2 a b; exact hreach_walk p

private lemma exists_adj_of_connected_nontrivial {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) [Nontrivial V] (u : V) : ∃ v : V, G.Adj u v := by
  obtain ⟨w, hwu⟩ := exists_ne u; obtain ⟨p⟩ := hconn u w
  cases p with
  | nil => exact (hwu rfl).elim
  | @cons _ v _ hadj _ => exact ⟨v, hadj⟩

/-- **Admissible-pair algebraic witness (`U` nonempty)**: when `IsAdmissiblePair G U Vset`
and `U.Nonempty`, `1 ≤ λ(U, Vset)` and there exists a homogeneous polynomial `f` of degree
`2 * λ(U, Vset) - 1` such that `I(G)^{λ(U, Vset)} : {f} = P_{N_G[U] ∪ N_G(Vset)}`. -/
theorem lem_admissible_witness_of_nonempty {V k : Type*} [Finite V] [Field k]
    {G : SimpleGraph V} (_hconn : G.Connected) {U Vset : Set V}
    (hadm : IsAdmissiblePair G U Vset) (hUne : U.Nonempty) :
    1 ≤ lambdaInvariant G U Vset ∧
      ∃ f : MvPolynomial V k,
        f.IsHomogeneous f.totalDegree ∧
        f.totalDegree = 2 * lambdaInvariant G U Vset - 1 ∧
        ((G.edgeIdeal k) ^ (lambdaInvariant G U Vset)).colon {f} =
          coordVarIdeal k (closedNbhd G U ∪ openNbhd G Vset) := by
  classical
  have := Fintype.ofFinite V
  rw [isAdmissiblePair_iff] at hadm
  obtain ⟨hU_or, hV_ind, hUV_disj_nb, hconn2, hcov⟩ := hadm
  have hsnb : IsStronglyNonBipartite (G.induce U) :=
    hU_or.resolve_left (Set.nonempty_iff_ne_empty.mp hUne)
  have hclosed : closedNbhd G U = openNbhd G U :=
    openNbhd_induce_eq_self_of_isStronglyNonBipartite hsnb
  let C : Set V := closedNbhd G U ∪ openNbhd G Vset
  have hC_eq : C = openNbhd G (U ∪ Vset) := by simp only [C, hclosed, openNbhd_union]
  let CompsU := (G.induce U).ConnectedComponent
  have : Fintype CompsU := Fintype.ofFinite CompsU
  have hhex_aC : ∀ Cu : CompsU, ∃ a : Cu → ℕ, (∀ y, 0 < a y) ∧
      (parallelization Cu.toSimpleGraph a).IsFactorCritical ∧
      2 * muStarConnected Cu.toSimpleGraph + 1 = ∑ y : Cu, a y := fun Cu ↦
    muStarConnected_spec Cu.connected_toSimpleGraph (isStronglyNonBipartite_iff.mp hsnb Cu)
  choose a_C ha_C_pos ha_C_fc ha_C_sum using hhex_aC
  let H₂ := contractedGraph G U Vset
  have hH2_conn : H₂.Connected := contractedGraph_connected hsnb hUne hV_ind hUV_disj_nb hconn2
  let X := CompsU ⊕ ↥Vset
  obtain ⟨u₀, hu₀⟩ := hUne
  let x₀ : X := Sum.inl ((G.induce U).connectedComponentMk ⟨u₀, hu₀⟩)
  have : Nonempty CompsU := ⟨(G.induce U).connectedComponentMk ⟨u₀, hu₀⟩⟩
  have hcomp_pos : 0 < componentCount (G.induce U) := by
    rw [componentCount_def, Nat.card_eq_fintype_card]; exact Fintype.card_pos
  have hlam_ge1 : 1 ≤ lambdaInvariant G U Vset := by rw [lambdaInvariant_def]; omega
  have hparent_ex : ∀ x : X, x ≠ x₀ →
      ∃ p : X, H₂.Adj p x ∧ H₂.dist x₀ p < H₂.dist x₀ x := fun x hx ↦ by
    obtain ⟨q, hq⟩ := hH2_conn.exists_walk_length_eq_dist x₀ x
    have hpos : 0 < q.length := hq ▸ hH2_conn.pos_dist_of_ne (Ne.symm hx)
    cases hrev : q.reverse with
    | nil =>
      have hl : q.reverse.length = 0 := by rw [hrev]; rfl
      rw [Walk.length_reverse] at hl; omega
    | @cons _ p _ hadj q' =>
      have hl : q.length = q'.length + 1 := by rw [← Walk.length_reverse, hrev, Walk.length_cons]
      refine ⟨p, hadj.symm, ?_⟩
      calc H₂.dist x₀ p = H₂.dist p x₀ := dist_comm
        _ ≤ q'.length := dist_le q'
        _ < q.length := by omega
        _ = H₂.dist x₀ x := hq
  let parent : X → X := fun x ↦ if hx : x = x₀ then x₀ else (hparent_ex x hx).choose
  have hp_adj : ∀ x : X, x ≠ x₀ → H₂.Adj (parent x) x := fun x hx ↦ by
    simp only [parent, dite_eq_right hx]; exact (hparent_ex x hx).choose_spec.1
  have hp_dist : ∀ x : X, x ≠ x₀ → H₂.dist x₀ (parent x) < H₂.dist x₀ x := fun x hx ↦ by
    simp only [parent, dite_eq_right hx]; exact (hparent_ex x hx).choose_spec.2
  have hbridge_ex : ∀ x : X, x ≠ x₀ →
      ∃ c p_v x_v : V, p_v ∈ nodeVert G U Vset (parent x) ∧ G.Adj p_v c ∧
        x_v ∈ nodeVert G U Vset x ∧ G.Adj x_v c := fun x hx ↦ by
    obtain ⟨_, c, ⟨pv, hpv, hp_c⟩, ⟨xv, hxv, hx_c⟩⟩ := hp_adj x hx
    exact ⟨c, pv, xv, hpv, hp_c, hxv, hx_c⟩
  let c_node (x : X) : V := if hx : x = x₀ then u₀ else (hbridge_ex x hx).choose
  let p_end (x : X) : V := if hx : x = x₀ then u₀ else (hbridge_ex x hx).choose_spec.choose
  let x_end (x : X) : V :=
    if hx : x = x₀ then u₀ else (hbridge_ex x hx).choose_spec.choose_spec.choose
  have hbridge : ∀ x ≠ x₀, p_end x ∈ nodeVert G U Vset (parent x) ∧
      G.Adj (p_end x) (c_node x) ∧ x_end x ∈ nodeVert G U Vset x ∧
      G.Adj (x_end x) (c_node x) := fun x hx ↦ by
    simp only [p_end, c_node, x_end, dite_eq_right hx]
    exact (hbridge_ex x hx).choose_spec.choose_spec.choose_spec
  let NodeCopy : X → Type _
    | Sum.inl Cu => Σ y : Cu, Fin (a_C Cu y)
    | Sum.inr v => {w : V // w = v.1}
  let instFintypeNode : ∀ x : X, Fintype (NodeCopy x) :=
    fun x ↦ by rcases x with _ | _ <;> infer_instance
  have instDecEqNode : ∀ x : X, DecidableEq (NodeCopy x) :=
    fun x ↦ by rcases x with _ | _ <;> infer_instance
  have hnode_ne : ∀ x : X, Nonempty (NodeCopy x) := fun
    | Sum.inl Cu => let ⟨y, hy⟩ := Cu.nonempty_supp; ⟨⟨⟨y, hy⟩, ⟨0, ha_C_pos Cu _⟩⟩⟩
    | Sum.inr v => ⟨⟨v.1, rfl⟩⟩
  let W₀ := (Σ x : X, NodeCopy x) ⊕ {x : X // x ≠ x₀}
  let nodeProj : ∀ {x : X}, NodeCopy x → V
    | Sum.inl _, ⟨y, _⟩ => y.1.1
    | Sum.inr _, w => w.1
  let π₀ : W₀ → V
    | Sum.inl ⟨_, q⟩ => nodeProj q
    | Sum.inr ⟨x, _⟩ => c_node x
  have hnodeProj_mem : ∀ {x : X} (q : NodeCopy x), nodeProj q ∈ nodeVert G U Vset x := by
    rintro (Cu | v) q
    · exact ⟨q.1.1, q.1.2, rfl⟩
    · exact q.2
  have hcard_node_inl : ∀ Cu : CompsU,
      Fintype.card (NodeCopy (Sum.inl Cu)) =
        2 * muStarConnected Cu.toSimpleGraph + 1 := fun Cu ↦ by
    change Fintype.card (Σ y : Cu, Fin (a_C Cu y)) = _
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact (ha_C_sum Cu).symm
  have hcard_node_inr : ∀ v : ↥Vset, Fintype.card (NodeCopy (Sum.inr v)) = 1 := fun v ↦ by
    have : Unique (NodeCopy (Sum.inr v)) := ⟨⟨⟨v.1, rfl⟩⟩, fun w ↦ Subtype.ext w.2⟩
    exact Fintype.card_unique
  have hX : Fintype.card X = componentCount (G.induce U) + Vset.ncard := by
    rw [Fintype.card_sum, componentCount_def, Nat.card_eq_fintype_card,
      ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hcard_compl : Fintype.card {x : X // x ≠ x₀} =
      componentCount (G.induce U) + Vset.ncard - 1 := by
    have hsplit := Fintype.card_subtype_compl (fun x : X ↦ x = x₀)
    have hu1 : Fintype.card {x : X // x = x₀} = 1 := Fintype.card_unique
    change Fintype.card {x : X // x ≠ x₀} = Fintype.card X - Fintype.card {x : X // x = x₀}
      at hsplit
    omega
  have hcard_W0 : Fintype.card W₀ = 2 * lambdaInvariant G U Vset - 1 := by
    have h1 : Fintype.card (Σ x : X, NodeCopy x) =
        2 * muStar (G.induce U) + componentCount (G.induce U) + Vset.ncard := by
      have hsum_inl : (∑ Cu : CompsU, Fintype.card (NodeCopy (Sum.inl Cu))) =
          2 * muStar (G.induce U) + componentCount (G.induce U) := by
        rw [muStar_eq_sum_connectedComponents, componentCount_def, Nat.card_eq_fintype_card,
          ← Finset.card_univ, show (Finset.univ : Finset CompsU).card = ∑ _Cu : CompsU, 1 by simp,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun Cu _ ↦ ?_
        have : Fintype Cu := Fintype.ofFinite Cu
        exact (hcard_node_inl Cu).trans (congrArg (fun m ↦ 2 * m + 1)
          (muStarConnected_congr_fintype _ _ _))
      have hsum_inr : (∑ v : ↥Vset, Fintype.card (NodeCopy (Sum.inr v))) = Vset.ncard := by
        simp only [hcard_node_inr, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      rw [Fintype.card_sigma, Fintype.sum_sum_type, hsum_inl, hsum_inr]
    rw [Fintype.card_sum, h1, hcard_compl, lambdaInvariant_def]; omega
  let a_f : V →₀ ℕ := finsuppOfFun (fun v ↦ Fintype.card {w : W₀ // π₀ w = v})
  have ha_f_apply : ∀ v : V, a_f v = Fintype.card {w : W₀ // π₀ w = v} :=
    fun v ↦ finsuppOfFun_apply _ v
  let eW : (Σ v : V, Fin (a_f v)) ≃ W₀ :=
    (Equiv.sigmaCongrRight fun v ↦
      (Fin.castOrderIso (ha_f_apply v)).toEquiv.trans
        (Fintype.equivFin {w : W₀ // π₀ w = v}).symm).trans
      (Equiv.sigmaFiberEquiv π₀)
  have hπW : ∀ p : Σ v : V, Fin (a_f v), π₀ (eW p) = p.1 := fun ⟨v, i⟩ ↦
    ((Fintype.equivFin {w : W₀ // π₀ w = v}).symm
      ((Fin.castOrderIso (ha_f_apply v)).toEquiv i)).2
  have hf_hom : (monomial a_f (1 : k)).IsHomogeneous (monomial a_f (1 : k)).totalDegree := by
    rw [totalDegree_monomial _ (one_ne_zero : (1 : k) ≠ 0)]
    exact isHomogeneous_monomial 1 (by simp [Finsupp.degree_apply, Finsupp.sum])
  have hf_deg : (monomial a_f (1 : k)).totalDegree = 2 * lambdaInvariant G U Vset - 1 := by
    rw [totalDegree_monomial _ (one_ne_zero : (1 : k) ≠ 0), Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simpa [Fintype.card_sigma, Fintype.card_fin] using (Fintype.card_congr eW).trans hcard_W0
  refine ⟨hlam_ge1, monomial a_f (1 : k), hf_hom, hf_deg,
    colon_eq_coordVarIdeal_iff_parallelization.mpr ⟨?_, ?_⟩⟩
  · intro c hc
    have hc' : c ∈ openNbhd G (U ∪ Vset) := hC_eq ▸ (hc : c ∈ C)
    obtain ⟨u_tgt, hu_tgt, huc_adj⟩ := mem_openNbhd_iff.mp hc'
    let x_tgt : X :=
      if hu : u_tgt ∈ U then Sum.inl ((G.induce U).connectedComponentMk ⟨u_tgt, hu⟩)
      else Sum.inr ⟨u_tgt, hu_tgt.resolve_left hu⟩
    have hu_mem_tgt : u_tgt ∈ nodeVert G U Vset x_tgt := by
      dsimp only [x_tgt]; by_cases hu : u_tgt ∈ U
      · rw [dite_eq_left hu]
        exact ⟨⟨u_tgt, hu⟩, (ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩
      · rw [dite_eq_right hu]; exact rfl
    have h_lift : ∀ (x : X) (u : V), u ∈ nodeVert G U Vset x →
        ∃ q : NodeCopy x, nodeProj q = u := by
      rintro (Cu | v) u hu
      · rcases hu with ⟨y, hy, rfl⟩; exact ⟨⟨⟨y, hy⟩, ⟨0, ha_C_pos Cu _⟩⟩, rfl⟩
      · dsimp only [nodeVert] at hu; rw [Set.mem_singleton_iff] at hu; exact ⟨⟨v.1, rfl⟩, hu.symm⟩
    obtain ⟨q_tgt, hq_tgt⟩ := h_lift x_tgt u_tgt hu_mem_tgt
    obtain ⟨s, seq, hs0, hss, hstep⟩ :=
      exists_ancestor_chain hH2_conn x₀ parent hp_dist (H₂.dist x₀ x_tgt) x_tgt le_rfl
    have hmono : StrictMono (fun r : Fin (s + 1) ↦ H₂.dist x₀ (seq r)) :=
      Fin.strictMono_iff_lt_succ.mpr fun r ↦ (hstep r).2
    have hseq_inj : Function.Injective seq := fun _ _ hij ↦
      hmono.injective (congrArg (H₂.dist x₀) hij)
    have hnext_ne_tgt : ∀ r : Fin s, seq r.castSucc ≠ x_tgt := fun r heq ↦ by
      have h1 := congrArg Fin.val (hseq_inj (heq.trans hss.symm)); have := r.2; dsimp at h1; omega
    have hmem_iff : ∀ x : X, (∃ i : Fin (s + 1), seq i = x) ↔
        x = x_tgt ∨ ∃ r : Fin s, seq r.castSucc = x := by
      intro x; constructor
      · rintro ⟨i, rfl⟩; cases i using Fin.lastCases with
        | last => exact Or.inl hss | cast r => exact Or.inr ⟨r, rfl⟩
      · rintro (rfl | ⟨r, rfl⟩)
        · exact ⟨Fin.last s, hss⟩
        · exact ⟨r.castSucc, rfl⟩
    have hsucc_iff : ∀ {z : X}, z ≠ x₀ →
        ((∃ r : Fin s, seq r.succ = z) ↔ ∃ i : Fin (s + 1), seq i = z) := by
      intro z hz; constructor
      · rintro ⟨r, hr⟩; exact ⟨r.succ, hr⟩
      · rintro ⟨i, hi⟩; cases i using Fin.cases with
        | zero => exact (hz (hi ▸ hs0)).elim | succ r => exact ⟨r, hi⟩
    have hnot_mem_ne_x0 : ∀ {x : X}, (¬ ∃ i : Fin (s + 1), seq i = x) → x ≠ x₀ :=
      fun hx h ↦ hx ⟨⟨0, by omega⟩, hs0.trans h.symm⟩
    have hex_node : ∀ x : X, ∃ q : NodeCopy x,
        (x = x_tgt → nodeProj q = u_tgt) ∧
        (∀ r : Fin s, seq r.castSucc = x → nodeProj q = p_end (seq r.succ)) ∧
        ((¬ ∃ i : Fin (s + 1), seq i = x) → nodeProj q = x_end x) := by
      intro x; by_cases hxt : x = x_tgt
      · subst hxt; exact ⟨q_tgt, fun _ ↦ hq_tgt, fun r hr ↦ (hnext_ne_tgt r hr).elim,
          fun h ↦ (h ⟨Fin.last s, hss⟩).elim⟩
      · by_cases hxp : ∃ r : Fin s, seq r.castSucc = x
        · obtain ⟨q, hq⟩ := h_lift x _ (hxp.choose_spec ▸ (hstep hxp.choose).1.2 ▸
            (hbridge _ (hstep hxp.choose).1.1).1)
          refine ⟨q, fun h ↦ (hxt h).elim, fun r' hr' ↦ ?_,
            fun h ↦ (h ⟨hxp.choose.castSucc, hxp.choose_spec⟩).elim⟩
          exact (Fin.castSucc_inj.mp (hseq_inj (hr'.trans hxp.choose_spec.symm))) ▸ hq
        · have hno : ¬ ∃ i : Fin (s + 1), seq i = x := fun h ↦ ((hmem_iff x).mp h).elim hxt hxp
          obtain ⟨q, hq⟩ := h_lift x _ (hbridge x (hnot_mem_ne_x0 hno)).2.2.1
          exact ⟨q, fun h ↦ (hxt h).elim, fun r hr ↦ (hxp ⟨r, hr⟩).elim, fun _ ↦ hq⟩
    let exNode (x : X) : NodeCopy x := (hex_node x).choose
    have hex_spec (x : X) := (hex_node x).choose_spec
    have hnode_inv_ex : ∀ (x : X) (q₀ : NodeCopy x),
        ∃ ι : {q : NodeCopy x // q ≠ q₀} → {q : NodeCopy x // q ≠ q₀},
          (∀ q, ι (ι q) = q) ∧ (∀ q, G.Adj (nodeProj q.1) (nodeProj (ι q).1)) := by
      intro x q₀; rcases x with Cu | v
      · obtain ⟨τ_fc, hτ_inv, _, hτ_adj⟩ := (ha_C_fc Cu).exists_involution_adj q₀
        exact ⟨τ_fc, hτ_inv, fun q ↦ parallelization_adj.mp (hτ_adj q)⟩
      · have hemp : IsEmpty {q : NodeCopy (Sum.inr v) // q ≠ q₀} :=
          ⟨fun q ↦ q.2 (Subtype.ext (q.1.2.trans q₀.2.symm))⟩
        exact ⟨fun q ↦ hemp.elim q, fun q ↦ hemp.elim q, fun q ↦ hemp.elim q⟩
    let nodeInv (x : X) (q₀ : NodeCopy x) := (hnode_inv_ex x q₀).choose
    have hnodeInv_spec (x : X) (q₀ : NodeCopy x) := (hnode_inv_ex x q₀).choose_spec
    let W₁ := W₀ ⊕ Unit
    let π₁ : W₁ → V := Sum.elim π₀ (fun _ ↦ c)
    let H₁ : SimpleGraph W₁ := G.comap π₁
    let τ : W₁ → W₁
      | Sum.inr () => Sum.inl (Sum.inl ⟨x_tgt, exNode x_tgt⟩)
      | Sum.inl (Sum.inl ⟨x, q⟩) =>
        if hq : q = exNode x then
          if hxt : x = x_tgt then Sum.inr ()
          else if hxp : ∃ r : Fin s, seq r.castSucc = x then
            Sum.inl (Sum.inr ⟨seq hxp.choose.succ, (hstep hxp.choose).1.1⟩)
          else
            Sum.inl (Sum.inr ⟨x, hnot_mem_ne_x0 fun h ↦ ((hmem_iff x).mp h).elim hxt hxp⟩)
        else Sum.inl (Sum.inl ⟨x, (nodeInv x (exNode x) ⟨q, hq⟩).1⟩)
      | Sum.inl (Sum.inr ⟨z, _⟩) =>
        if hzp : ∃ r : Fin s, seq r.succ = z then
          Sum.inl (Sum.inl ⟨seq hzp.choose.castSucc, exNode (seq hzp.choose.castSucc)⟩)
        else Sum.inl (Sum.inl ⟨z, exNode z⟩)
    have hτ_inv : ∀ p : W₁, τ (τ p) = p := by
      rintro ((⟨x, q⟩ | ⟨z, hz⟩) | ⟨⟩)
      · dsimp only [τ]; by_cases hq : q = exNode x
        · subst hq; rw [dite_eq_left rfl]; by_cases hxt : x = x_tgt
          · subst hxt; simp only [↓reduceDIte]
          · rw [dite_eq_right hxt]; by_cases hxp : ∃ r : Fin s, seq r.castSucc = x
            · rw [dite_eq_left hxp]; set r := hxp.choose
              have hzp : ∃ r' : Fin s, seq r'.succ = seq r.succ := ⟨r, rfl⟩
              dsimp only [τ]; rw [dite_eq_left hzp]
              rw [show hzp.choose = r from
                Fin.ext (Nat.succ.inj (congrArg Fin.val (hseq_inj hzp.choose_spec)))]
              exact congrArg (fun y ↦ Sum.inl (Sum.inl y))
                (Sigma.ext hxp.choose_spec (by rw [hxp.choose_spec]))
            · rw [dite_eq_right hxp]
              have hzp : ¬ ∃ r : Fin s, seq r.succ = x := by
                rintro ⟨r, hr⟩; exact ((hmem_iff x).mp ⟨r.succ, hr⟩).elim hxt hxp
              dsimp only [τ]; rw [dite_eq_right hzp]
        · rw [dite_eq_right hq]; dsimp only [τ]
          rw [dite_eq_right (nodeInv x (exNode x) ⟨q, hq⟩).2]
          exact congrArg (fun z : {y : NodeCopy x // y ≠ exNode x} ↦
            (Sum.inl (Sum.inl ⟨x, z.1⟩) : W₁)) ((hnodeInv_spec x (exNode x)).1 ⟨q, hq⟩)
      · dsimp only [τ]; by_cases hzp : ∃ r : Fin s, seq r.succ = z
        · rw [dite_eq_left hzp]; set r := hzp.choose
          have hxp : ∃ r' : Fin s, seq r'.castSucc = seq r.castSucc := ⟨r, rfl⟩
          dsimp only [τ]; rw [dite_eq_left rfl, dite_eq_right (hnext_ne_tgt r), dite_eq_left hxp]
          rw [show hxp.choose = r from Fin.castSucc_inj.mp (hseq_inj hxp.choose_spec)]
          exact congrArg (fun y ↦ Sum.inl (Sum.inr y)) (Subtype.ext hzp.choose_spec)
        · rw [dite_eq_right hzp]
          have hno : ¬ ∃ i : Fin (s + 1), seq i = z := fun h ↦ hzp ((hsucc_iff hz).mpr h)
          have hxt : z ≠ x_tgt := fun heq ↦ hno ⟨Fin.last s, hss.trans heq.symm⟩
          have hxp : ¬ ∃ r : Fin s, seq r.castSucc = z := by
            rintro ⟨r, hr⟩; exact hno ⟨r.castSucc, hr⟩
          dsimp only [τ]; rw [dite_eq_left rfl, dite_eq_right hxt, dite_eq_right hxp]
      · dsimp only [τ]; rw [dite_eq_left rfl, dite_eq_left rfl]
    have hτ_adj : ∀ p : W₁, H₁.Adj p (τ p) := by
      rintro ((⟨x, q⟩ | ⟨z, hz⟩) | ⟨⟩)
      · dsimp only [τ]; by_cases hq : q = exNode x
        · subst hq; rw [dite_eq_left rfl]; by_cases hxt : x = x_tgt
          · subst hxt; rw [dite_eq_left rfl]
            change G.Adj (nodeProj (exNode x_tgt)) c
            rw [(hex_spec x_tgt).1 rfl]; exact huc_adj
          · rw [dite_eq_right hxt]; by_cases hxp : ∃ r : Fin s, seq r.castSucc = x
            · rw [dite_eq_left hxp]; set r := hxp.choose
              change G.Adj (nodeProj (exNode x)) (c_node (seq r.succ))
              rw [← hxp.choose_spec, (hex_spec _).2.1 r rfl]; exact (hbridge _ (hstep r).1.1).2.1
            · rw [dite_eq_right hxp]
              have hno : ¬ ∃ i : Fin (s + 1), seq i = x :=
                fun h ↦ ((hmem_iff x).mp h).elim hxt hxp
              change G.Adj (nodeProj (exNode x)) (c_node x)
              rw [(hex_spec x).2.2 hno]; exact (hbridge x (hnot_mem_ne_x0 hno)).2.2.2
        · rw [dite_eq_right hq]; exact (hnodeInv_spec x (exNode x)).2 ⟨q, hq⟩
      · dsimp only [τ]; by_cases hzp : ∃ r : Fin s, seq r.succ = z
        · rw [dite_eq_left hzp]; set r := hzp.choose
          change G.Adj (c_node z) (nodeProj (exNode (seq r.castSucc)))
          rw [(hex_spec _).2.1 r rfl, hzp.choose_spec]; exact (hbridge z hz).2.1.symm
        · rw [dite_eq_right hzp]
          have hno : ¬ ∃ i : Fin (s + 1), seq i = z := fun h ↦ hzp ((hsucc_iff hz).mpr h)
          change G.Adj (c_node z) (nodeProj (exNode z))
          rw [(hex_spec z).2.2 hno]; exact (hbridge z hz).2.2.2.symm
      · dsimp only [τ]; change G.Adj c (nodeProj (exNode x_tgt))
        rw [(hex_spec x_tgt).1 rfl]; exact huc_adj.symm
    let m : W₁ → Option W₁ := fun p ↦ some (τ p)
    have hm : H₁.IsMatchOn Finset.univ m :=
      ⟨fun p _ hpq ↦ ⟨Finset.mem_univ _, Finset.mem_univ _, (Option.some.inj hpq) ▸ hτ_adj p⟩,
       fun p _ hpq ↦ by rw [← Option.some.inj hpq, Option.some.injEq, hτ_inv p]⟩
    let e₁ := (sigmaFinAddEquiv (⇑a_f) (⇑(Finsupp.single c (1 : ℕ)))).trans
      (Equiv.sumCongr eW (sigmaFinSingleOneEquiv c))
    have hπ₁ : ∀ p : Σ v : V, Fin ((⇑a_f + ⇑(Finsupp.single c (1 : ℕ))) v), π₁ (e₁ p) = p.1 := by
      intro ⟨v, ⟨i, hi⟩⟩
      simp only [e₁, Equiv.trans_apply, Equiv.sumCongr_apply, sigmaFinAddEquiv, Equiv.coe_fn_mk]
      by_cases h : i < a_f v
      · simp only [h, ↓reduceDIte, Sum.map_inl, π₁, Sum.elim_inl]; exact hπW ⟨v, ⟨i, h⟩⟩
      · simp only [h, ↓reduceDIte, Sum.map_inr, sigmaFinSingleOneEquiv, Equiv.coe_fn_mk,
          π₁, Sum.elim_inr]
        by_contra hvc
        simp only [Pi.add_apply, Finsupp.single_eq_of_ne (Ne.symm hvc)] at hi; omega
    rw [maxMatchedOn_univ_eq_of_iso (parallelizationIsoComap e₁ hπ₁),
      show 2 * lambdaInvariant G U Vset = Fintype.card W₁ from
        by rw [Fintype.card_sum, Fintype.card_unit, hcard_W0]; omega,
      ← matchedOn_eq_card_of_forall_ne_none (fun p ↦ Option.some_ne_none (τ p))]
    exact matchedOn_le_maxMatchedOn hm
  · intro δ hδ
    let W_δ := W₀ ⊕ (Σ v : V, Fin (δ v))
    let π_δ : W_δ → V := Sum.elim π₀ Sigma.fst
    let e_δ := (sigmaFinAddEquiv (⇑a_f) (⇑δ)).trans (Equiv.sumCongr eW (Equiv.refl _))
    have hπ_δ : ∀ p : Σ v : V, Fin ((⇑a_f + ⇑δ) v), π_δ (e_δ p) = p.1 := by
      intro ⟨v, ⟨i, hi⟩⟩
      simp only [e_δ, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl,
        sigmaFinAddEquiv, Equiv.coe_fn_mk]
      by_cases h : i < a_f v
      · simp only [h, ↓reduceDIte, Sum.map_inl, π_δ, Sum.elim_inl]; exact hπW ⟨v, ⟨i, h⟩⟩
      · simp only [h, ↓reduceDIte, Sum.map_inr, id_eq, π_δ, Sum.elim_inr]
    rw [maxMatchedOn_univ_eq_of_iso (parallelizationIsoComap e_δ hπ_δ)]
    let K_node (x : X) : Finset W_δ := Finset.univ.map
      ⟨fun q : NodeCopy x ↦ Sum.inl (Sum.inl ⟨x, q⟩),
       fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp (Sum.inl.inj (Sum.inl.inj h))).2⟩
    have hK_inj : Function.Injective K_node := fun x₁ x₂ heq ↦ by
      obtain ⟨q₁⟩ := hnode_ne x₁
      have hmem : Sum.inl (Sum.inl ⟨x₁, q₁⟩) ∈ K_node x₂ :=
        heq ▸ Finset.mem_map.mpr ⟨q₁, Finset.mem_univ _, rfl⟩
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp hmem
      exact (Sigma.ext_iff.mp (Sum.inl.inj (Sum.inl.inj h))).1.symm
    let Comps' : Finset (Finset W_δ) := Finset.univ.image K_node
    let inA' : Finset W_δ := Finset.univ.map
      ⟨fun b : {x : X // x ≠ x₀} ↦ Sum.inl (Sum.inr b), fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)⟩
    let inExt' : Finset W_δ := Finset.univ.map
      ⟨fun y : Σ v : V, Fin (δ v) ↦ Sum.inr y, fun _ _ h ↦ Sum.inr.inj h⟩
    have hdisjComps' : (Comps' : Set (Finset W_δ)).PairwiseDisjoint id := by
      rintro K₁ hK₁ K₂ hK₂ hne
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK₁)
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK₂)
      exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hp1; obtain ⟨_, _, h⟩ := Finset.mem_map.mp hp2
        exact hne (congrArg K_node (Sigma.ext_iff.mp (Sum.inl.inj (Sum.inl.inj h))).1.symm)
    have hodd' : ∀ K' ∈ Comps', K'.Nonempty ∧ Odd K'.card := fun K' hK' ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hK'; obtain ⟨q⟩ := hnode_ne x
      refine ⟨⟨_, Finset.mem_map.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩, ?_⟩
      rw [Finset.card_map, Finset.card_univ]
      rcases x with Cu | v
      · rw [hcard_node_inl Cu]; exact ⟨_, rfl⟩
      · rw [hcard_node_inr v]; exact ⟨0, rfl⟩
    have hbi_eq : Comps'.biUnion id = Finset.univ.map
        ⟨fun p : Σ x : X, NodeCopy x ↦ Sum.inl (Sum.inl p),
          fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)⟩ := by
      ext p; constructor
      · intro hp; obtain ⟨_, hK, hpK⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hK; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hpK
        exact Finset.mem_map.mpr ⟨⟨x, q⟩, Finset.mem_univ _, rfl⟩
      · intro hp; obtain ⟨⟨x, q⟩, _, rfl⟩ := Finset.mem_map.mp hp
        exact Finset.mem_biUnion.mpr ⟨K_node x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩,
          Finset.mem_map.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩
    have hdisjSA : Disjoint (Comps'.biUnion id) inA' := by
      rw [hbi_eq, Finset.disjoint_left]; rintro _ h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2
      cases Sum.inl.inj h
    have hdisjSE : Disjoint (Comps'.biUnion id) inExt' := by
      rw [hbi_eq, Finset.disjoint_left]; rintro _ h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2; cases h
    have hdisjAE : Disjoint inA' inExt' := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2; cases h
    have huniv' : Comps'.biUnion id ∪ inA' ∪ inExt' = Finset.univ := by
      rw [hbi_eq]; ext p; refine ⟨fun _ ↦ Finset.mem_univ p, fun _ ↦ ?_⟩
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, inA', inExt']
      rcases p with ((p | b) | y)
      exacts [Or.inl (Or.inl ⟨p, rfl⟩), Or.inl (Or.inr ⟨b, rfl⟩), Or.inr ⟨y, rfl⟩]
    have htarget' : (Comps'.biUnion id).card + inA'.card + 1 = 2 * lambdaInvariant G U Vset := by
      rw [hbi_eq, Finset.card_map, Finset.card_map, Finset.card_univ, Finset.card_univ,
        ← Fintype.card_sum]
      change Fintype.card W₀ + 1 = _; rw [hcard_W0]; omega
    have hhall' : inA'.card + 1 ≤ Comps'.card := by
      rw [Finset.card_map, Finset.card_univ, Finset.card_image_of_injective _ hK_inj,
        Finset.card_univ, hcard_compl, hX]
      omega
    have hmem_δ : ∀ y : Σ v : V, Fin (δ v), y.1 ∈ (δ.support : Set V) := fun y ↦
      Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (by have := y.2.2; omega))
    have hnb' : ∀ K' ∈ Comps', ∀ p ∈ K', ∀ q, (G.comap π_δ).Adj p q → q ∈ K' ∨ q ∈ inA' := by
      intro K' hK' p hp q hadj
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hK'
      obtain ⟨q₀, _, rfl⟩ := Finset.mem_map.mp hp
      have hp_mem : π_δ (Sum.inl (Sum.inl ⟨x, q₀⟩)) ∈ nodeVert G U Vset x := hnodeProj_mem q₀
      have hq_C : π_δ q ∈ C := hC_eq ▸ mem_openNbhd_iff.mpr ⟨_, nodeVert_subset x hp_mem, hadj⟩
      rcases q with ((⟨x', q'⟩ | b) | y)
      · have := nodeVert_adj_eq hV_ind hUV_disj_nb hp_mem (hnodeProj_mem q') hadj
        subst this; exact Or.inl (Finset.mem_map.mpr ⟨q', Finset.mem_univ _, rfl⟩)
      · exact Or.inr (Finset.mem_map.mpr ⟨b, Finset.mem_univ _, rfl⟩)
      · exact (hδ (hmem_δ y) hq_C).elim
    have hind' : ∀ p ∈ inExt', ∀ q ∈ inExt', ¬ (G.comap π_δ).Adj p q := by
      intro p hp q hq hadj
      obtain ⟨y₁, _, rfl⟩ := Finset.mem_map.mp hp; obtain ⟨y₂, _, rfl⟩ := Finset.mem_map.mp hq
      exact (hcov hadj).elim (fun hc ↦ hδ (hmem_δ y₁) hc) (fun hc ↦ hδ (hmem_δ y₂) hc)
    exact tutte_obstruction_no_matching hdisjComps' hodd' hdisjSA hdisjSE hdisjAE
      huniv' htarget' hhall' hnb' hind'

/-- **Admissible-pair upper bound (`lem_admissible`)**: for any finite connected graph `G`
and any admissible pair `(U, Vset)` of `G`,
`vStabIndex (G.edgeIdeal k) ≤ lambdaInvariant G U Vset`. -/
theorem lem_admissible {V k : Type*} [Finite V] [Field k] {G : SimpleGraph V}
    (hconn : G.Connected) {U Vset : Set V} (hadm : IsAdmissiblePair G U Vset) :
    vStabIndex (G.edgeIdeal k) ≤ lambdaInvariant G U Vset := by
  by_cases hUe : U = ∅
  · subst hUe; rw [isAdmissiblePair_iff] at hadm
    obtain ⟨_, hind, _, hconn2, hcov⟩ := hadm
    rw [Set.empty_union] at hconn2; rw [closedNbhd_empty, Set.empty_union] at hcov
    rw [lambdaInvariant_empty_left]
    exact (lem_kappa_2 hconn).trans (kappaInvariant_le (Set.toFinite Vset) hind hconn2 hcov)
  · obtain ⟨hlam1, f, hf_hom, hdeg, hcol⟩ :=
      lem_admissible_witness_of_nonempty (k := k) hconn hadm (Set.nonempty_iff_ne_empty.mpr hUe)
    by_cases hnt : Nontrivial V
    · rw [lem_index_0 hconn]
      obtain ⟨u₀⟩ := hconn.nonempty
      obtain ⟨v₀, hadj⟩ := exists_adj_of_connected_nontrivial hconn u₀
      have hGne : G ≠ ⊥ := SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨u₀, v₀, hadj⟩
      have hP : coordVarIdeal k (closedNbhd G U ∪ openNbhd G Vset) ∈
          ((G.edgeIdeal k) ^ (lambdaInvariant G U Vset)).associatedPrimes :=
        mem_associatedPrimes_of_colon_eq (isPrime_coordVarIdeal k _) hcol
      have hle := hdeg ▸ vNumber_le_of_isHomogeneous hP hf_hom hcol
      have hge := two_mul_sub_one_le_vNumber_edgeIdeal_pow (k := k) hGne hlam1
      exact Nat.sInf_le ⟨hlam1, by omega⟩
    · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
      rw [edgeIdeal_eq_bot_of_subsingleton, vStabIndex_bot]
      exact hlam1

end AdmissibleUpperBound

/-! ### 3. Constructing an Admissible Pair from an Embedded Prime (`lem_construct_U_V`) -/

section ConstructUV

private lemma twin_mem_gallaiEdmondsD {V : Type*} [Fintype V] {G : SimpleGraph V} {a : V →₀ ℕ}
    {x y : Σ v : V, Fin (a v)} (hxy : x.1 = y.1)
    (hx : x ∈ (parallelization G a).gallaiEdmondsD Finset.univ) :
    y ∈ (parallelization G a).gallaiEdmondsD Finset.univ := by
  classical
  let K := parallelization G a
  have hfst : ∀ z : Σ v : V, Fin (a v), (Equiv.swap x y z).1 = z.1 := fun z ↦ by
    by_cases hzx : z = x
    · subst hzx; simp [hxy]
    · by_cases hzy : z = y
      · subst hzy; simp [hxy]
      · simp [Equiv.swap_apply_of_ne_of_ne hzx hzy]
  let φ : K ≃g K :=
    { toEquiv := Equiv.swap x y
      map_rel_iff' := fun {_ _} ↦ by simp only [K, parallelization_adj, hfst] }
  obtain ⟨_, m, hm, hmax, hmx⟩ := mem_gallaiEdmondsD.mp hx
  obtain ⟨hm', hcard⟩ := isMatchOn_map_iso φ hm
  refine mem_gallaiEdmondsD.mpr
    ⟨Finset.mem_univ _, fun z ↦ (m (φ.symm z)).map φ, hm', hcard.trans hmax, ?_⟩
  change (m ((Equiv.swap x y).symm y)).map _ = none
  rw [Equiv.symm_swap, Equiv.swap_apply_right, hmx]; rfl

private lemma twin_saturated_of_three_le_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : V →₀ ℕ} {M : Finset (Σ v : V, Fin (a v))}
    (hM : M ∈ (parallelization G a).gallaiEdmondsComps Finset.univ)
    (hcard : 3 ≤ M.card) {y : Σ v : V, Fin (a v)}
    (hy : y.1 ∈ M.image Sigma.fst) : y ∈ M := by
  let K := parallelization G a
  have hprops := K.gallaiEdmondsComps_props Finset.univ
  obtain ⟨x, hxM, hxy⟩ := Finset.mem_image.mp hy
  have hyD : y ∈ K.gallaiEdmondsD Finset.univ :=
    twin_mem_gallaiEdmondsD hxy ((hprops.1 M hM).2.1 hxM)
  obtain ⟨w, hwM, hxw⟩ := Finset.exists_mem_ne (by omega : 1 < M.card) x
  obtain ⟨p⟩ := (hprops.1 M hM).2.2 ⟨x, hxM⟩ ⟨w, hwM⟩
  cases p with
  | nil => exact (hxw rfl).elim
  | @cons _ z _ hadj _ =>
    exact hprops.2.1 M hM z.1 z.2 y hyD
      (parallelization_adj.mpr (by rw [← hxy]; exact (parallelization_adj.mp hadj).symm))

private lemma not_isBipartite_parallelization {W : Type*} {H : SimpleGraph W} {b : W → ℕ}
    (hnb : ¬ (parallelization H b).IsBipartite) : ¬ H.IsBipartite :=
  fun hbp ↦ hnb (hbp.of_hom (parallelizationProj H b))

private lemma connected_induce_image_fst {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a : V →₀ ℕ} {M : Finset (Σ v : V, Fin (a v))}
    (hconn : ((parallelization G a).induce (M : Set (Σ v : V, Fin (a v)))).Connected) :
    (G.induce (M.image Sigma.fst : Set V)).Connected := by
  have : Nonempty (M.image Sigma.fst : Set V) :=
    let ⟨⟨x, hx⟩⟩ := hconn.nonempty
    ⟨⟨x.1, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx, rfl⟩)⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp (Finset.mem_coe.mp u.2)
  obtain ⟨y, hy, hyv⟩ := Finset.mem_image.mp (Finset.mem_coe.mp v.2)
  let proj : (parallelization G a).induce (M : Set (Σ v : V, Fin (a v))) →g
      G.induce (M.image Sigma.fst : Set V) :=
    ⟨fun z ↦ ⟨z.1.1, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z.1, z.2, rfl⟩)⟩,
      fun h ↦ parallelization_adj.mp h⟩
  obtain ⟨p⟩ := hconn ⟨x, hx⟩ ⟨y, hy⟩
  rw [show u = proj ⟨x, hx⟩ from Subtype.ext hxu.symm,
    show v = proj ⟨y, hy⟩ from Subtype.ext hyv.symm]
  exact ⟨p.map proj⟩

private lemma powerTwo_induce_D_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a : V →₀ ℕ} {t : ℕ} (ht : 1 ≤ t)
    (hcard_K : Fintype.card (Σ v : V, Fin (a v)) = 2 * t - 1)
    (hmax_K : (parallelization G a).maxMatchedOn Finset.univ = 2 * (t - 1))
    (hCempty : gallaiEdmondsC (parallelization G a) Finset.univ = ∅)
    (hComps_card : ((parallelization G a).gallaiEdmondsComps Finset.univ).card =
      ((parallelization G a).gallaiEdmondsA Finset.univ).card + 1) :
    ((G.graphPower 2).induce
      (Sigma.fst '' ((parallelization G a).gallaiEdmondsD Finset.univ :
        Set (Σ v : V, Fin (a v))))).Connected := by
  classical
  let K := parallelization G a
  let D := K.gallaiEdmondsD Finset.univ
  let A := K.gallaiEdmondsA Finset.univ
  let Comps := K.gallaiEdmondsComps Finset.univ
  let X : Set V := Sigma.fst '' (D : Set (Σ v : V, Fin (a v)))
  let H₂ := (G.graphPower 2).induce X
  have hprops := K.gallaiEdmondsComps_props Finset.univ
  have hstruct := (thm_GE_structure K).2.2.1
  have hComps_eq : Comps.card = A.card + 1 := hComps_card
  have hDA_univ : D ∪ A = Finset.univ := gallaiEdmondsD_union_A_eq_univ K hCempty
  obtain ⟨M₀, hM₀⟩ := Finset.card_pos.mp (hComps_eq ▸ Nat.succ_pos _ : 0 < Comps.card)
  obtain ⟨d₀, hd₀M₀⟩ := (hprops.1 M₀ hM₀).1
  have hd₀D : d₀ ∈ D := (hprops.1 M₀ hM₀).2.1 hd₀M₀
  have hx₀X : d₀.1 ∈ X := ⟨d₀, hd₀D, rfl⟩
  by_contra hnot_conn
  let W₁ : Set V := {v ∈ X | ∃ hv : v ∈ X, H₂.Reachable ⟨d₀.1, hx₀X⟩ ⟨v, hv⟩}
  have hM_reach : ∀ {M : Finset (Σ v : V, Fin (a v))}, M ∈ Comps →
      ∀ {d₁ d₂ : Σ v : V, Fin (a v)}, d₁ ∈ M → d₂ ∈ M → d₁.1 ∈ W₁ → d₂.1 ∈ W₁ := by
    intro M hM d₁ d₂ hd₁M hd₂M ⟨_, _, hreach₁⟩
    have hproj_reach : ∀ {u v : ↥(M : Set (Σ v : V, Fin (a v)))},
        (K.induce (M : Set (Σ v : V, Fin (a v)))).Walk u v →
        H₂.Reachable ⟨u.1.1, ⟨u.1, (hprops.1 M hM).2.1 u.2, rfl⟩⟩
          ⟨v.1.1, ⟨v.1, (hprops.1 M hM).2.1 v.2, rfl⟩⟩ := by
      intro u v p; induction p with
      | nil => exact Reachable.refl _
      | @cons aw bw _ hadj _ ih =>
        have hGadj : G.Adj aw.1.1 bw.1.1 := parallelization_adj.mp hadj
        have hH2adj : H₂.Adj ⟨aw.1.1, ⟨aw.1, (hprops.1 M hM).2.1 aw.2, rfl⟩⟩
            ⟨bw.1.1, ⟨bw.1, (hprops.1 M hM).2.1 bw.2, rfl⟩⟩ := graphPower_adj.mpr
          ⟨hGadj.ne, (Walk.cons hGadj .nil).edist_le.trans (Nat.cast_le.mpr (by simp))⟩
        exact Reachable.trans hH2adj.reachable ih
    obtain ⟨p⟩ := (hprops.1 M hM).2.2 ⟨d₁, hd₁M⟩ ⟨d₂, hd₂M⟩
    have hx₂ : d₂.1 ∈ X := ⟨d₂, (hprops.1 M hM).2.1 hd₂M, rfl⟩
    exact ⟨hx₂, hx₂, hreach₁.trans (hproj_reach p)⟩
  let Comps₁ := Comps.filter fun M ↦ ∃ d ∈ M, d.1 ∈ W₁
  let Comps₂ := Comps \ Comps₁
  have hM₀_in : M₀ ∈ Comps₁ :=
    Finset.mem_filter.mpr ⟨hM₀, d₀, hd₀M₀, hx₀X, hx₀X, Reachable.refl _⟩
  have hComps₂_ne : Comps₂.Nonempty := by
    by_contra hnot₂
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hnot₂
    apply hnot_conn; have : Nonempty X := ⟨⟨d₀.1, hx₀X⟩⟩
    refine ⟨fun ⟨u, huX⟩ ⟨v, hvX⟩ ↦ ?_⟩
    have hreach : ∀ z (hz : z ∈ X), H₂.Reachable ⟨d₀.1, hx₀X⟩ ⟨z, hz⟩ := fun z hz ↦ by
      obtain ⟨dz, hdzD, hdz_eq⟩ := id hz
      have hzD : dz ∈ Comps.biUnion id := hprops.2.2.2.symm ▸ hdzD
      obtain ⟨Mz, hMz, hdzMz⟩ := Finset.mem_biUnion.mp hzD
      obtain ⟨d₁, hd₁Mz, hW₁⟩ := (Finset.mem_filter.mp (hnot₂ hMz)).2
      obtain ⟨_, hzX, hreach⟩ := hM_reach hMz hd₁Mz hdzMz hW₁
      exact (Subtype.ext hdz_eq : (⟨dz.1, hzX⟩ : X) = ⟨z, hz⟩) ▸ hreach
    exact (hreach u huX).symm.trans (hreach v hvX)
  let A₁ := A.filter fun y ↦ ∃ d ∈ Comps₁.biUnion id, K.Adj y d
  let A₂ := A.filter fun y ↦ ∃ d ∈ Comps₂.biUnion id, K.Adj y d
  have hA_disj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
    obtain ⟨-, d₁, hd₁, hy₁_adj⟩ := Finset.mem_filter.mp hy₁
    obtain ⟨-, d₂, hd₂, hy₂_adj⟩ := Finset.mem_filter.mp hy₂
    obtain ⟨M₁, hM₁, hd₁M₁⟩ := Finset.mem_biUnion.mp hd₁
    obtain ⟨M₂, hM₂, hd₂M₂⟩ := Finset.mem_biUnion.mp hd₂
    obtain ⟨d₁', hd₁'M₁, hd₁'W₁⟩ := (Finset.mem_filter.mp hM₁).2
    have hd₁W₁ := hM_reach (Finset.mem_filter.mp hM₁).1 hd₁'M₁ hd₁M₁ hd₁'W₁
    have hd₂_notW₁ : d₂.1 ∉ W₁ := fun hd₂W₁ ↦ (Finset.mem_sdiff.mp hM₂).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hM₂).1, d₂, hd₂M₂, hd₂W₁⟩)
    have hx₂ : d₂.1 ∈ X := ⟨d₂, (hprops.1 M₂ (Finset.mem_sdiff.mp hM₂).1).2.1 hd₂M₂, rfl⟩
    have hne_d : d₁.1 ≠ d₂.1 := fun h ↦ hd₂_notW₁ (h ▸ hd₁W₁)
    have hgp : H₂.Adj ⟨d₁.1, hd₁W₁.1⟩ ⟨d₂.1, hx₂⟩ := graphPower_adj.mpr
      ⟨hne_d, (Walk.cons (parallelization_adj.mp hy₁_adj).symm
        (Walk.cons (parallelization_adj.mp hy₂_adj) .nil)).edist_le⟩
    exact hd₂_notW₁ ⟨hx₂, hx₂, hd₁W₁.2.2.trans hgp.reachable⟩
  have hall_bound : ∀ {Comps' A' : Finset _} {d_omit : Σ v : V, Fin (a v)},
      Comps' ⊆ Comps → (∀ M ∈ Comps', d_omit ∉ M) → d_omit ∈ D →
      (∀ y ∈ A, ∀ d ∈ Comps'.biUnion id, K.Adj y d → y ∈ A') → Comps'.card ≤ A'.card := by
    intro Comps' A' d_omit hsub hnot_omit hd_omit hAin
    obtain ⟨-, m, hm, hm_max, hmd⟩ := mem_gallaiEdmondsD.mp hd_omit
    have hm_none : ∀ z, m z = none ↔ z = d_omit := by
      have hunm : unmatchedOn Finset.univ m = 1 := by
        have hsum := matchedOn_add_unmatchedOn Finset.univ m
        rw [Finset.card_univ, hm_max, hcard_K, hmax_K] at hsum; omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (unmatchedOn_def Finset.univ m ▸ hunm)
      have hdu : d_omit = u :=
        Finset.mem_singleton.mp (hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmd⟩)
      subst hdu; intro z
      simpa using show z ∈ Finset.univ.filter (fun w ↦ m w = none) ↔ z ∈ ({d_omit} : Finset _)
        from by rw [hu]
    have hex_match : ∀ M ∈ Comps', ∃ y ∈ A', ∃ x ∈ M, m x = some y := fun M hM ↦ by
      obtain ⟨x, ⟨hxM, hx_cond⟩, _⟩ := (hstruct m hm hm_max).2.1 M (hsub hM)
      rcases hx_cond with hx_none | ⟨y, hxy, hy_notM⟩
      · exact (hnot_omit M hM ((hm_none x).mp hx_none ▸ hxM)).elim
      · have hyA : y ∈ A := (Finset.mem_union.mp (hDA_univ.symm ▸ Finset.mem_univ y)).elim
          (fun hyD ↦ (hy_notM (hprops.2.1 M (hsub hM) x hxM y hyD (hm.1 x y hxy).2.2)).elim) id
        exact ⟨y, hAin y hyA x (Finset.mem_biUnion.mpr ⟨M, hM, hxM⟩) (hm.1 x y hxy).2.2.symm,
          x, hxM, hxy⟩
    choose matchA hmatchA matchX hmatchX hmatchEq using hex_match
    refine Finset.card_le_card_of_injOn
      (fun M ↦ if h : M ∈ Comps' then matchA M h else d_omit) (fun M hM ↦ ?_) ?_
    · have hM' : M ∈ Comps' := Finset.mem_coe.mp hM
      dsimp only; rw [dite_eq_left hM']; exact Finset.mem_coe.mpr (hmatchA M hM')
    · intro M₁ hM₁ M₂ hM₂ heq
      have hM₁' : M₁ ∈ Comps' := Finset.mem_coe.mp hM₁
      have hM₂' : M₂ ∈ Comps' := Finset.mem_coe.mp hM₂
      dsimp only at heq; rw [dite_eq_left hM₁', dite_eq_left hM₂'] at heq
      have hx₁₂ : matchX M₁ hM₁' = matchX M₂ hM₂' := Option.some.inj
        ((hm.2 _ _ (hmatchEq M₁ hM₁')).symm.trans (heq ▸ hm.2 _ _ (hmatchEq M₂ hM₂')))
      by_contra hne
      exact Finset.disjoint_left.mp (hprops.2.2.1 (hsub hM₁') (hsub hM₂') hne)
        (hmatchX M₁ hM₁') (hx₁₂ ▸ hmatchX M₂ hM₂')
  obtain ⟨M₂, hM₂⟩ := hComps₂_ne
  obtain ⟨d₂, hd₂M₂⟩ := (hprops.1 M₂ (Finset.mem_sdiff.mp hM₂).1).1
  have h1_le : Comps₁.card ≤ A₁.card := hall_bound (Finset.filter_subset _ _)
    (fun M hM hd₂M ↦ Finset.disjoint_left.mp
      (hprops.2.2.1 (Finset.mem_filter.mp hM).1 (Finset.mem_sdiff.mp hM₂).1
        (fun heq ↦ (Finset.mem_sdiff.mp hM₂).2 (heq ▸ hM))) hd₂M hd₂M₂)
    ((hprops.1 M₂ (Finset.mem_sdiff.mp hM₂).1).2.1 hd₂M₂)
    (fun y hy d hd hadj ↦ Finset.mem_filter.mpr ⟨hy, d, hd, hadj⟩)
  have h2_le : Comps₂.card ≤ A₂.card := hall_bound Finset.sdiff_subset
    (fun M hM hd₀M ↦ Finset.disjoint_left.mp (hprops.2.2.1 (Finset.mem_sdiff.mp hM).1 hM₀
        (fun heq ↦ (Finset.mem_sdiff.mp hM).2 (heq ▸ hM₀_in))) hd₀M hd₀M₀)
    hd₀D (fun y hy d hd hadj ↦ Finset.mem_filter.mpr ⟨hy, d, hd, hadj⟩)
  have hA_sum : A₁.card + A₂.card ≤ A.card := (Finset.card_union_of_disjoint hA_disj).symm ▸
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hComps_sum : Comps₂.card + Comps₁.card = Comps.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ Comps)
  omega

/-- **Constructive admissible-pair extraction from a colon prime**: for any finite connected
nontrivial graph `G`, if `((G.edgeIdeal k) ^ t).colon {f} = coordVarIdeal k C` with
`f.totalDegree = 2 * t - 1`, then there exists an admissible pair `(U, Vset)` satisfying
`C = closedNbhd G U ∪ openNbhd G Vset`, `lambdaInvariant G U Vset ≤ t`, and
`U = ∅ → G.IsMinimalVertexCover C`. -/
theorem construct_U_V_of_colon_eq {V k : Type*} [Finite V] [Field k]
    {G : SimpleGraph V} (hconn : G.Connected) [Nontrivial V] {t : ℕ}
    {f : MvPolynomial V k} {C : Set V}
    (hdeg : f.totalDegree = 2 * t - 1)
    (hcol : ((G.edgeIdeal k) ^ t).colon {f} = coordVarIdeal k C) :
    ∃ U Vset : Set V, IsAdmissiblePair G U Vset ∧
      C = closedNbhd G U ∪ openNbhd G Vset ∧
      lambdaInvariant G U Vset ≤ t ∧
      (U = ∅ → G.IsMinimalVertexCover C) := by
  classical
  have := Fintype.ofFinite V
  have hPprime : (coordVarIdeal k C).IsPrime := isPrime_coordVarIdeal k C
  have ht : 1 ≤ t := one_le_of_colon_pow_eq_coordVarIdeal hcol
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨v₁, hadj_v⟩ := exists_adj_of_connected_nontrivial hconn v₀
  have hGne : G ≠ ⊥ := SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨v₀, v₁, hadj_v⟩
  obtain ⟨a, -, ha_col, ha_deg_le⟩ :=
    exists_monomial_colon_eq_of_colon_eq ((isMonomialIdeal_edgeIdeal G).pow t) hcol
  have hPa : coordVarIdeal k C ∈ ((G.edgeIdeal k) ^ t).associatedPrimes :=
    mem_associatedPrimes_of_colon_eq hPprime ha_col
  have ha_deg_ge := two_mul_sub_one_le_localVNumber_edgeIdeal_pow hGne ht hPa
  have ha_le_local : localVNumber ((G.edgeIdeal k) ^ t) (coordVarIdeal k C) ≤
      (monomial a (1 : k)).totalDegree := localVNumber_le_totalDegree_of_monomial ha_col
  have ha_deg : (a.sum fun _ e ↦ e) = 2 * t - 1 := by
    rw [← totalDegree_monomial (R := k) a (one_ne_zero : (1 : k) ≠ 0)]; omega
  have hcov : G.IsVertexCover C := isVertexCover_of_coordVarIdeal_mem_associatedPrimes_pow hPa
  have hC : C.Nonempty := (hcov hadj_v).elim (fun h ↦ ⟨v₀, h⟩) (fun h ↦ ⟨v₁, h⟩)
  let K := parallelization G a
  let D := K.gallaiEdmondsD Finset.univ
  let A := K.gallaiEdmondsA Finset.univ
  let Comps := K.gallaiEdmondsComps Finset.univ
  have hclaim1 := claim1_mem_cover_iff_mem_openNbhd_D ht ha_deg hC ha_col
  have hCempty := claim2_gallaiEdmondsC_eq_empty ht ha_deg hcov hC ha_col
  have hComps_card := card_gallaiEdmondsComps_eq_card_A_add_one ht ha_deg hC ha_col
  have hComps_eq : Comps.card = A.card + 1 := hComps_card
  have hmax_K := parallelization_maxMatchedOn_eq_of_colon_eq ht ha_deg hC ha_col
  have hcard_K : Fintype.card (Σ v : V, Fin (a v)) = 2 * t - 1 :=
    (card_parallelization_eq a).trans ha_deg
  have hDA_univ : D ∪ A = Finset.univ := gallaiEdmondsD_union_A_eq_univ K hCempty
  have hDA_card : D.card + A.card = 2 * t - 1 := by
    rw [← Finset.card_union_of_disjoint (K.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ),
      hDA_univ, Finset.card_univ, hcard_K]
  have hprops := K.gallaiEdmondsComps_props Finset.univ
  have hstruct := thm_GE_structure K
  let Comps₃ := Comps.filter fun M ↦ 3 ≤ M.card
  let Comps₁ := Comps.filter fun M ↦ M.card = 1
  have hComps_part : ∀ M ∈ Comps, M.card = 1 ∨ 3 ≤ M.card := fun M hM ↦ by
    obtain ⟨r, hr⟩ := (K.gallai_edmonds_structure Finset.univ).1 M hM
    have hpos : 0 < M.card := Finset.card_pos.mpr (hprops.1 M hM).1; omega
  have hComps_disj : Disjoint Comps₁ Comps₃ := Finset.disjoint_left.mpr fun M h1 h3 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h3).2; omega
  have hComps_union : Comps₁ ∪ Comps₃ = Comps := Finset.ext fun M ↦ by
    simp only [Finset.mem_union, Comps₁, Comps₃, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hM ↦ (hComps_part M hM).elim (fun h1 ↦ Or.inl ⟨hM, h1⟩) (fun h3 ↦ Or.inr ⟨hM, h3⟩)⟩
  let U : Set V := {v : V | ∃ M ∈ Comps₃, ∃ x ∈ M, x.1 = v}
  let Vset : Set V := {v : V | ∃ M ∈ Comps₁, ∃ x ∈ M, x.1 = v}
  have hno_adj_between : ∀ {M₁ M₂ : Finset (Σ v : V, Fin (a v))},
      M₁ ∈ Comps → M₂ ∈ Comps → M₁ ≠ M₂ →
      ∀ {x₁ x₂ : Σ v : V, Fin (a v)}, x₁ ∈ M₁ → x₂ ∈ M₂ → ¬ G.Adj x₁.1 x₂.1 :=
    fun hM₁ hM₂ hne _ _ hx₁ hx₂ hadj ↦ Finset.disjoint_left.mp (hprops.2.2.1 hM₁ hM₂ hne)
      (hprops.2.1 _ hM₁ _ hx₁ _ ((hprops.1 _ hM₂).2.1 hx₂) (parallelization_adj.mpr hadj)) hx₂
  have hproj_disj : ∀ {M₁ M₂ : Finset (Σ v : V, Fin (a v))},
      M₁ ∈ Comps₃ → M₂ ∈ Comps → M₁ ≠ M₂ →
      Disjoint (M₁.image Sigma.fst : Set V) (M₂.image Sigma.fst : Set V) := by
    intro M₁ M₂ hM₁ hM₂ hne; rw [Set.disjoint_left]; intro v hv1 hv2
    obtain ⟨x₂, hx₂, hx₂v⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv2)
    have hM₁' := Finset.mem_filter.mp hM₁
    exact Finset.disjoint_left.mp (hprops.2.2.1 hM₁'.1 hM₂ hne)
      (twin_saturated_of_three_le_card hM₁'.1 hM₁'.2 (hx₂v.symm ▸ Finset.mem_coe.mp hv1)) hx₂
  have hV_ind : G.IsIndepSet Vset := by
    rw [isIndepSet_iff]
    rintro _ ⟨M₁, hM₁, x₁, hx₁, rfl⟩ _ ⟨M₂, hM₂, x₂, hx₂, rfl⟩ hne hadj
    have hM₁' := Finset.mem_filter.mp hM₁; have hM₂' := Finset.mem_filter.mp hM₂
    by_cases hMeq : M₁ = M₂
    · subst hMeq; obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hM₁'.2
      exact hne (congrArg Sigma.fst ((Finset.mem_singleton.mp (hz ▸ hx₁)).trans
        (Finset.mem_singleton.mp (hz ▸ hx₂)).symm))
    · exact hno_adj_between hM₁'.1 hM₂'.1 hMeq hx₁ hx₂ hadj
  have hUV_disj_nb : Disjoint (openNbhd G U) Vset := by
    rw [Set.disjoint_left]; rintro v hvU ⟨M₂, hM₂, x₂, hx₂, rfl⟩
    obtain ⟨u, ⟨M₁, hM₁, x₁, hx₁, rfl⟩, hadj⟩ := mem_openNbhd_iff.mp hvU
    have hM₁' := Finset.mem_filter.mp hM₁; have hM₂' := Finset.mem_filter.mp hM₂
    exact hno_adj_between hM₁'.1 hM₂'.1 (fun heq ↦ by rw [heq] at hM₁'; omega) hx₁ hx₂ hadj
  have hUV_eq_D : U ∪ Vset = Sigma.fst '' (D : Set (Σ v : V, Fin (a v))) := by
    ext v; simp only [U, Vset, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro (⟨M, hM, x, hx, rfl⟩ | ⟨M, hM, x, hx, rfl⟩) <;>
        exact ⟨x, (hprops.1 M (Finset.mem_filter.mp hM).1).2.1 hx, rfl⟩
    · rintro ⟨x, hxD, rfl⟩
      change x ∈ K.gallaiEdmondsD Finset.univ at hxD; rw [← hprops.2.2.2] at hxD
      obtain ⟨M, hM, hxM⟩ := Finset.mem_biUnion.mp hxD
      rcases Finset.mem_union.mp (hComps_union.symm ▸ hM : M ∈ Comps₁ ∪ Comps₃) with h1 | h3
      · exact Or.inr ⟨M, h1, x, hxM, rfl⟩
      · exact Or.inl ⟨M, h3, x, hxM, rfl⟩
  have hconn2 : ((G.graphPower 2).induce (U ∪ Vset : Set V)).Connected := by
    rw [hUV_eq_D]; exact powerTwo_induce_D_connected ht hcard_K hmax_K hCempty hComps_card
  have hM_snb_and_mu : ∀ M : ↥Comps₃,
      (G.induce (M.1.image Sigma.fst : Set V)).Connected ∧
      ¬ (G.induce (M.1.image Sigma.fst : Set V)).IsBipartite ∧
      2 * muStarConnected (G.induce (M.1.image Sigma.fst : Set V)) + 1 ≤ M.1.card := by
    intro M; have hM' := Finset.mem_filter.mp M.2
    let UM : Set V := (M.1.image Sigma.fst : Set V); let a_M : UM → ℕ := fun u ↦ a u.1
    have ha_M_pos : ∀ u : UM, 0 < a_M u := fun ⟨u, hu⟩ ↦ by
      obtain ⟨x, _, hxu⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      change 0 < a u; rw [← hxu]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) x.2.2
    let eM : {x : Σ v : V, Fin (a v) // x ∈ M.1} ≃ (Σ u : UM, Fin (a_M u)) :=
      { toFun := fun ⟨x, hxM⟩ ↦
          ⟨⟨x.1, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hxM, rfl⟩)⟩, x.2⟩
        invFun := fun ⟨⟨u, hu⟩, i⟩ ↦
          ⟨⟨u, i⟩, twin_saturated_of_three_le_card hM'.1 hM'.2 (Finset.mem_coe.mp hu)⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have hisoM : K.induce (M.1 : Set (Σ v : V, Fin (a v))) ≃g parallelization (G.induce UM) a_M :=
      { toEquiv := eM
        map_rel_iff' := fun {x y} ↦ (parallelization_adj (G := G.induce UM)).trans
          (parallelization_adj (x := x.1) (y := y.1)).symm }
    have hfcM : (parallelization (G.induce UM) a_M).IsFactorCritical :=
      (Iso.isFactorCritical_iff hisoM).mp (hstruct.1 M.1 hM'.1)
    have hcard_par : Fintype.card (Σ u : UM, Fin (a_M u)) = M.1.card := by
      simpa using Fintype.card_congr eM.symm
    have hsum_eq : ∑ u : UM, a_M u = M.1.card := by
      rw [← hcard_par, Fintype.card_sigma]; simp only [Fintype.card_fin]
    obtain ⟨r, hr⟩ := (K.gallai_edmonds_structure Finset.univ).1 M.1 hM'.1
    have hmu : muStarConnected (G.induce (M.1.image Sigma.fst : Set V)) ≤ r := by
      convert muStarConnected_le ha_M_pos hfcM (k := r) (by rw [hsum_eq]; exact hr.symm)
    exact ⟨connected_induce_image_fst (hprops.1 M.1 hM'.1).2.2,
      not_isBipartite_parallelization
        (IsFactorCritical.not_isBipartite hfcM (hcard_par.symm ▸ hM'.2)), by omega⟩
  let baseOfM : ↥Comps₃ → ↥U := fun M ↦
    let x := (hprops.1 M.1 (Finset.mem_filter.mp M.2).1).1.choose
    ⟨x.1, M.1, M.2, x, (hprops.1 M.1 (Finset.mem_filter.mp M.2).1).1.choose_spec, rfl⟩
  let compOfM : ↥Comps₃ → (G.induce U).ConnectedComponent :=
    fun M ↦ (G.induce U).connectedComponentMk (baseOfM M)
  have hcomp_supp_iff : ∀ (M : ↥Comps₃) (w : ↥U),
      w ∈ (compOfM M).supp ↔ w.1 ∈ (M.1.image Sigma.fst : Set V) := by
    intro M w; rw [ConnectedComponent.mem_supp_iff]
    have hbase_mem : (baseOfM M).1 ∈ (M.1.image Sigma.fst : Set V) := Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨_, (hprops.1 M.1 (Finset.mem_filter.mp M.2).1).1.choose_spec, rfl⟩)
    constructor
    · intro heq; obtain ⟨p⟩ := ConnectedComponent.exact heq.symm
      suffices ∀ {a b : ↥U} (q : (G.induce U).Walk a b),
          a.1 ∈ (M.1.image Sigma.fst : Set V) → b.1 ∈ (M.1.image Sigma.fst : Set V) from
        this p hbase_mem
      intro a b q; induction q with
      | nil => exact id
      | @cons _ b₁ _ hadj _ ih =>
        intro ha₁; apply ih; obtain ⟨M', hM', x', hx', hx'_eq⟩ := b₁.2
        obtain ⟨x₁, hx₁, hx₁_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha₁)
        by_cases hMeq : M.1 = M'
        · exact hMeq ▸ Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x', hx', hx'_eq⟩)
        · exact (hno_adj_between (Finset.mem_filter.mp M.2).1 (Finset.mem_filter.mp hM').1
            hMeq hx₁ hx' (by rw [hx₁_eq, hx'_eq]; exact hadj)).elim
    · intro hwM
      obtain ⟨p⟩ := (hM_snb_and_mu M).1 ⟨(baseOfM M).1, hbase_mem⟩ ⟨w.1, hwM⟩
      let embM : G.induce (M.1.image Sigma.fst : Set V) →g G.induce U :=
        ⟨fun z ↦ ⟨z.1, M.1, M.2,
          let ⟨x, hx, hxz⟩ := Finset.mem_image.mp (Finset.mem_coe.mp z.2); ⟨x, hx, hxz⟩⟩,
          fun h ↦ h⟩
      exact (ConnectedComponent.sound ⟨p.map embM⟩).symm
  have hcomp_inj : Function.Injective compOfM := fun M₁ M₂ heq ↦ by
    have hmem : (baseOfM M₂).1 ∈ (M₁.1.image Sigma.fst : Set V) :=
      (hcomp_supp_iff M₁ (baseOfM M₂)).mp (by rw [ConnectedComponent.mem_supp_iff, heq])
    have hmem₂ : (baseOfM M₂).1 ∈ (M₂.1.image Sigma.fst : Set V) := Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨_, (hprops.1 M₂.1 (Finset.mem_filter.mp M₂.2).1).1.choose_spec, rfl⟩)
    exact by_contra fun hne ↦ Set.disjoint_left.mp
      (hproj_disj M₁.2 (Finset.mem_filter.mp M₂.2).1 (fun h ↦ hne (Subtype.ext h))) hmem hmem₂
  have hcomp_surj : Function.Surjective compOfM := fun Cu ↦ by
    obtain ⟨w, hw⟩ := Cu.nonempty_supp; obtain ⟨M, hM, x, hx, hxw⟩ := w.2
    exact ⟨⟨M, hM⟩, ((ConnectedComponent.mem_supp_iff _ _).mp ((hcomp_supp_iff ⟨M, hM⟩ w).mpr
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx, hxw⟩)))).symm.trans
      ((ConnectedComponent.mem_supp_iff _ _).mp hw)⟩
  let eComps : ↥Comps₃ ≃ (G.induce U).ConnectedComponent :=
    Equiv.ofBijective compOfM ⟨hcomp_inj, hcomp_surj⟩
  have hiso_comp : ∀ M : ↥Comps₃,
      (compOfM M).toSimpleGraph ≃g G.induce (M.1.image Sigma.fst : Set V) := fun M ↦
    { toEquiv :=
        { toFun := fun z ↦ ⟨z.1.1, (hcomp_supp_iff M z.1).mp z.2⟩
          invFun := fun z ↦ ⟨⟨z.1, M.1, M.2,
            let ⟨x, hx, hxz⟩ := Finset.mem_image.mp (Finset.mem_coe.mp z.2); ⟨x, hx, hxz⟩⟩,
            (hcomp_supp_iff M _).mpr z.2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have hU_or : U = ∅ ∨ IsStronglyNonBipartite (G.induce U) := by
    by_cases hUe : U = ∅
    · exact Or.inl hUe
    · refine Or.inr (isStronglyNonBipartite_iff.mpr fun Cu ↦ ?_)
      obtain ⟨M, rfl⟩ := hcomp_surj Cu
      exact fun hbp ↦ (hM_snb_and_mu M).2.1 (hbp.of_hom (hiso_comp M).symm.toHom)
  have hclosed_U : closedNbhd G U = openNbhd G U :=
    hU_or.elim (fun hUe ↦ by rw [hUe, closedNbhd_empty, openNbhd_empty])
      openNbhd_induce_eq_self_of_isStronglyNonBipartite
  have hC_eq : C = closedNbhd G U ∪ openNbhd G Vset := by
    rw [hclosed_U, ← openNbhd_union, hUV_eq_D]; ext v
    simp only [mem_openNbhd_iff, Set.mem_image, Finset.mem_coe, exists_exists_and_eq_and]
    exact hclaim1 v
  have hadm : IsAdmissiblePair G U Vset :=
    isAdmissiblePair_iff.mpr ⟨hU_or, hV_ind, hUV_disj_nb, hconn2, hC_eq ▸ hcov⟩
  have hcomp_count : componentCount (G.induce U) = Comps₃.card := by
    rw [componentCount_def, Nat.card_congr eComps.symm, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hmu_le : 2 * muStar (G.induce U) + Comps₃.card ≤ ∑ M ∈ Comps₃, M.card := by
    have : Fintype (G.induce U).ConnectedComponent := Fintype.ofFinite _
    rw [muStar_eq_sum_connectedComponents]
    have hsum_eq :
        (∑ Cu : (G.induce U).ConnectedComponent,
          have : Fintype Cu := Fintype.ofFinite Cu; muStarConnected Cu.toSimpleGraph) =
        ∑ M : ↥Comps₃, muStarConnected (G.induce (M.1.image Sigma.fst : Set V)) := by
      refine (Fintype.sum_equiv eComps
        (fun M ↦ muStarConnected (G.induce (M.1.image Sigma.fst : Set V)))
        (fun Cu ↦ have : Fintype Cu := Fintype.ofFinite Cu; muStarConnected Cu.toSimpleGraph)
        fun M ↦ ?_).symm
      have : Fintype (compOfM M) := Fintype.ofFinite (compOfM M)
      exact (muStarConnected_eq_of_iso (hiso_comp M)).symm.trans
        (muStarConnected_congr_fintype _ _ _)
    rw [hsum_eq, Finset.mul_sum, ← Fintype.card_coe Comps₃, ← Finset.card_univ,
      show (Finset.univ : Finset ↥Comps₃).card = ∑ _M : ↥Comps₃, 1 by simp,
      ← Finset.sum_add_distrib, ← Finset.sum_coe_sort Comps₃ (fun M ↦ M.card)]
    exact Finset.sum_le_sum fun M _ ↦ (hM_snb_and_mu M).2.2
  have hsum_1 : ∑ M ∈ Comps₁, M.card = Comps₁.card :=
    (Finset.sum_congr rfl fun _ hM ↦ (Finset.mem_filter.mp hM).2).trans
      (by simp only [Finset.sum_const, smul_eq_mul, mul_one]; rfl)
  have hV_card : Vset.ncard ≤ Comps₁.card := by
    have hV_fin : Vset = (((Comps₁.biUnion id).image Sigma.fst : Finset V) : Set V) := by
      ext v; simp only [Vset, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image,
        Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨M, hM, x, hx, hxv⟩ ↦ ⟨x, ⟨M, hM, hx⟩, hxv⟩,
        fun ⟨x, ⟨M, hM, hx⟩, hxv⟩ ↦ ⟨M, hM, x, hx, hxv⟩⟩
    rw [hV_fin, Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by
      rw [Finset.card_biUnion (fun _ h₁ _ h₂ hne ↦
        hprops.2.2.1 (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne)]
      simpa only [id_eq] using hsum_1.le)
  have hbiD : D = Comps.biUnion id := hprops.2.2.2.symm
  have hD_sum : D.card = (∑ M ∈ Comps₁, M.card) + (∑ M ∈ Comps₃, M.card) := by
    rw [hbiD, Finset.card_biUnion hprops.2.2.1]
    change (∑ M ∈ Comps, M.card) = _; rw [← hComps_union, Finset.sum_union hComps_disj]
  have hComps_sum_card : Comps.card = Comps₁.card + Comps₃.card := by
    rw [← hComps_union, Finset.card_union_of_disjoint hComps_disj]
  have hlam_le : lambdaInvariant G U Vset ≤ t := by rw [lambdaInvariant_def, hcomp_count]; omega
  refine ⟨U, Vset, hadm, hC_eq, hlam_le, fun hUe ↦ ?_⟩
  rw [hUe, closedNbhd_empty, Set.empty_union] at hC_eq
  exact hC_eq ▸ isMinimalVertexCover_openNbhd_of_isIndepSet hV_ind (hC_eq ▸ hcov)

/-- **Embedded-prime admissible-pair extraction (`lem_construct_U_V` with `IsAdmissiblePair`)**:
if `G` is finite and connected and `((G.edgeIdeal k) ^ t).colon {f} = coordVarIdeal k C` is an
embedded prime of `(G.edgeIdeal k) ^ t` with `f.totalDegree = 2 * t - 1`, then there exists an
admissible pair `(U, Vset)` with `U.Nonempty`, `C = closedNbhd G U ∪ openNbhd G Vset`, and
`lambdaInvariant G U Vset ≤ t`. -/
theorem lem_construct_U_V_admissible {V k : Type*} [Finite V] [Field k] {G : SimpleGraph V}
    (hconn : G.Connected) {t : ℕ} {f : MvPolynomial V k} {C : Set V}
    (hdeg : f.totalDegree = 2 * t - 1)
    (hcol : ((G.edgeIdeal k) ^ t).colon {f} = coordVarIdeal k C)
    (hemb : coordVarIdeal k C ∈ ((G.edgeIdeal k) ^ t).associatedPrimes ∧
      coordVarIdeal k C ∉ ((G.edgeIdeal k) ^ t).minimalPrimes) :
    ∃ U Vset : Set V, U.Nonempty ∧ IsAdmissiblePair G U Vset ∧
      C = closedNbhd G U ∪ openNbhd G Vset ∧ lambdaInvariant G U Vset ≤ t := by
  have hPprime : (coordVarIdeal k C).IsPrime := isPrime_coordVarIdeal k C
  have ht : 1 ≤ t := one_le_of_colon_pow_eq_coordVarIdeal hcol
  by_cases hnt : Nontrivial V
  · obtain ⟨U, Vset, hadm, hC_eq, hlam_le, hUmin⟩ := construct_U_V_of_colon_eq hconn hdeg hcol
    have hUne : U.Nonempty := by
      by_contra hUempty; rw [Set.not_nonempty_iff_eq_empty] at hUempty
      exact hemb.2 (mem_edgeIdeal_pow_minimalPrimes_of_mem ht
        (mem_edgeIdeal_minimalPrimes_iff.mpr ⟨C, hUmin hUempty, rfl⟩))
    exact ⟨U, Vset, hUne, hadm, hC_eq, hlam_le⟩
  · exfalso; have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    have hIbot : (G.edgeIdeal k) ^ t = ⊥ := by
      rw [edgeIdeal_eq_bot_of_subsingleton]; exact zero_pow (by omega)
    have hf0 : f ≠ 0 := fun hf0 ↦ hPprime.ne_top (hcol.symm.trans (eq_top_iff.mpr fun _ _ ↦
      Submodule.mem_colon_singleton.mpr (by simp [hf0])))
    have hPbot : coordVarIdeal k C = ⊥ := by
      rw [← hcol, hIbot]; ext x
      simp only [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_bot, mul_eq_zero]
      exact ⟨fun h ↦ h.resolve_right hf0, Or.inl⟩
    exact hemb.2 (hPbot ▸ by rw [hIbot]; exact ⟨⟨Ideal.isPrime_bot, le_rfl⟩, fun _ _ _ ↦ bot_le⟩)

/-- **Embedded-prime decomposition (`lem_construct_U_V`)**: if `G` is finite and connected and
`((G.edgeIdeal k) ^ t).colon {f} = coordVarIdeal k C` is an embedded associated prime of
`(G.edgeIdeal k) ^ t` with `f.totalDegree = 2 * t - 1`, then there exist `U, Vset : Set V` with
`U.Nonempty`, `IsStronglyNonBipartite (G.induce U)`, `G.IsIndepSet Vset`,
`Disjoint (closedNbhd G U) Vset`, `((G.graphPower 2).induce (U ∪ Vset)).Connected`,
`C = closedNbhd G U ∪ openNbhd G Vset`, and `lambdaInvariant G U Vset ≤ t`. -/
theorem lem_construct_U_V {V k : Type*} [Finite V] [Field k] {G : SimpleGraph V}
    (hconn : G.Connected) {t : ℕ} {f : MvPolynomial V k} {C : Set V}
    (hdeg : f.totalDegree = 2 * t - 1)
    (hcol : ((G.edgeIdeal k) ^ t).colon {f} = coordVarIdeal k C)
    (hemb : coordVarIdeal k C ∈ ((G.edgeIdeal k) ^ t).associatedPrimes ∧
      coordVarIdeal k C ∉ ((G.edgeIdeal k) ^ t).minimalPrimes) :
    ∃ U Vset : Set V, U.Nonempty ∧ IsStronglyNonBipartite (G.induce U) ∧
      G.IsIndepSet Vset ∧ Disjoint (closedNbhd G U) Vset ∧
      ((G.graphPower 2).induce (U ∪ Vset : Set V)).Connected ∧
      C = closedNbhd G U ∪ openNbhd G Vset ∧ lambdaInvariant G U Vset ≤ t := by
  obtain ⟨U, Vset, hUne, hadm, hC_eq, hlam_le⟩ :=
    lem_construct_U_V_admissible hconn hdeg hcol hemb
  rw [isAdmissiblePair_iff] at hadm
  obtain ⟨hU_or, hV_ind, hUV_disj_nb, hconn2, _⟩ := hadm
  have hsnb : IsStronglyNonBipartite (G.induce U) :=
    hU_or.resolve_left (Set.nonempty_iff_ne_empty.mp hUne)
  have hclosed : closedNbhd G U = openNbhd G U :=
    openNbhd_induce_eq_self_of_isStronglyNonBipartite hsnb
  exact ⟨U, Vset, hUne, hsnb, hV_ind, hclosed ▸ hUV_disj_nb, hconn2, hC_eq, hlam_le⟩

end ConstructUV

end Papers.arxiv_2609_09632
