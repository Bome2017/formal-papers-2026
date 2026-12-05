module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Édouard Bonnet, Jadwiga Czyżewska, Tomáš
   Masařík, Marcin Pilipczuk, Paweł Rzążewski, "QPTAS for MWIS and finding large sparse induced
   subgraphs in graphs with few independent long holes", arXiv:2602.18317,
   https://arxiv.org/abs/2602.18317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18317.BlobMinors
public import Papers.arxiv_2602_18317.MWIS
public import Papers.arxiv_2602_18317.TreewidthHyperfinite

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blob-Graph Reduction and QPTAS for Hereditary Packings and $(\mathsf{tw} \le r, \psi)$-MWIS
(`arXiv:2602.18317`, Sections 1 and 4)

Formalizes the remaining main results of `arXiv:2602.18317` unconditionally under standard Lean
axioms:

* **Lemma 3 (`lem:useblobs`, `main.tex:812-817`)**: exact equality between maximum-weight induced
  $\mathcal{H}$-packings in $(G, w)$ and maximum-weight independent sets in
  $(G^\circ[\mathcal{X}], w^\circ)$.
* **Theorem 4 (`thm:hyperfinite`, `main.tex:824-870`)**: quasipolynomial-time approximation scheme
  for maximum induced $\mathcal{H}$-packing for any hereditary weakly hyperfinite graph class
  $\mathcal{H}$ (returning either an $s C_t$ induced-minor model or a $(1 - \varepsilon)$-optimal
  induced $\mathcal{H}$-packing).
* **Theorem 2 (`thm:pack`, `main.tex:365-373, 874-887`)**: quasipolynomial-time approximation
  scheme for unweighted $(\mathsf{tw} \le r, \psi)$-MWIS for every $r \ge 0$ and every hereditary
  $\mathsf{CMSO}_2$ sentence $\psi$.
* Concrete non-degenerate joint non-vacuity witnesses exercising Theorems 1, 2, 3, and 4.

## Main definitions

* `Papers.arxiv_2602_18317.boundedClass`: size-bounded restriction of a graph class.
* `Papers.arxiv_2602_18317.hyperfinitePackingQPTAS`: step-counted QPTAS for Theorem 4.
* `Papers.arxiv_2602_18317.twPsiClass`, `twPsiPackingQPTAS`: class and QPTAS for Theorem 2.

## Main results

* `Papers.arxiv_2602_18317.lemma_use_blobs`: Lemma 3 (`lem:useblobs`).
* `Papers.arxiv_2602_18317.theorem_hyperfinite`: Theorem 4 (`thm:hyperfinite`).
* `Papers.arxiv_2602_18317.theorem_pack`: Theorem 2 (`thm:pack`).
-/

public section

namespace Papers.arxiv_2602_18317

open SimpleGraph Cslib.Algorithms.Lean

/-! ### 1. Lemma 3 (`lem:useblobs`) -/

section Lemma3

/-- Size-bounded restriction of a graph class `ℋ`: graphs in `ℋ` with at most `c` vertices. -/
def boundedClass (ℋ : GraphClass) (c : ℕ) : GraphClass :=
  fun {V} _ G ↦ Nat.card V ≤ c ∧ ℋ G

/-- `boundedClass ℋ c` is isomorphism-closed whenever `ℋ` is isomorphism-closed. -/
theorem IsIsoClosed.boundedClass {ℋ : GraphClass} (hiso : IsIsoClosed ℋ) (c : ℕ) :
    IsIsoClosed (boundedClass ℋ c) := by
  rw [isIsoClosed_iff]
  intro V W _ _ G H ⟨e⟩ ⟨hcard, hℋ⟩
  refine ⟨?_, isIsoClosed_iff.mp hiso ⟨e⟩ hℋ⟩
  rwa [← Nat.card_congr e.toEquiv]

private lemma connected_induce_supp {V : Type*} {G : SimpleGraph V} (C : G.ConnectedComponent) :
    (G.induce C.supp).Connected := by
  classical
  obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
  rw [connected_iff]
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨v₀, hv₀⟩⟩⟩
  obtain ⟨p⟩ := ConnectedComponent.exact (ha.trans hb.symm)
  have hsub : ∀ z ∈ p.support, z ∈ C.supp := by
    intro z hz
    have hreach : G.Reachable a z := ⟨p.takeUntil z hz⟩
    exact (ConnectedComponent.eq.mpr hreach).symm.trans ha
  exact ⟨p.induce C.supp hsub⟩

/-- The vertex union of an independent set `ℐ` in an induced subgraph `G°[𝒳]` (where every blob
belongs to `ℋ`) is an induced `ℋ`-packing whose vertex subsets are pairwise disjoint. -/
theorem isInducedPacking_biUnion_of_indepSet {V : Type} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {ℋ : GraphClass} (hiso : IsIsoClosed ℋ)
    {𝒳 : Set (FinBlobVertex G)} (h𝒳 : ∀ X ∈ 𝒳, ℋ (G.induce (X.1 : Set V)))
    {ℐ : Finset ↥𝒳} (hℐ : ((finBlobGraph G).induce 𝒳).IsIndepSet (ℐ : Set ↥𝒳)) :
    Set.PairwiseDisjoint (ℐ : Set ↥𝒳) (fun X ↦ X.1.1) ∧
      IsInducedPacking G ℋ (ℐ.biUnion fun X ↦ X.1.1) := by
  have hℐ_notouch : ∀ X ∈ ℐ, ∀ Y ∈ ℐ, X ≠ Y →
      ¬ SetsTouch G (X.1.1 : Set V) (Y.1.1 : Set V) := by
    intro X hX Y hY hXY hst
    have hX1Y1 : X.1 ≠ Y.1 := fun h ↦ hXY (Subtype.ext h)
    exact hℐ (Finset.mem_coe.mpr hX) (Finset.mem_coe.mpr hY) hXY
      (finBlobGraph_adj_iff_setsTouch.mpr ⟨hX1Y1, hst⟩)
  have hdisj_ℐ : Set.PairwiseDisjoint (ℐ : Set ↥𝒳) (fun X ↦ X.1.1) := by
    intro X hX Y hY hXY
    change Disjoint X.1.1 Y.1.1
    rw [Finset.disjoint_left]
    intro v hvX hvY
    exact hℐ_notouch X hX Y hY hXY
      (setsTouch_iff.mpr (Or.inl ⟨v, Finset.mem_coe.mpr hvX, Finset.mem_coe.mpr hvY⟩))
  refine ⟨hdisj_ℐ, ?_⟩
  let S : Finset V := ℐ.biUnion fun X ↦ X.1.1
  rw [isInducedPacking_iff]
  intro C
  obtain ⟨⟨v₀, hv₀⟩, hC₀⟩ := C.nonempty_supp
  rcases Finset.mem_biUnion.mp hv₀ with ⟨X, hXℐ, hv₀X⟩
  have hsupp : C.supp = {u : ↥(S : Set V) | u.1 ∈ X.1.1} := by
    ext ⟨u, huS⟩
    simp only [ConnectedComponent.mem_supp_iff]
    constructor
    · intro hCu
      obtain ⟨p⟩ := ConnectedComponent.exact (hC₀.trans hCu.symm)
      have hstay : ∀ {a b : ↥(S : Set V)} (q : (G.induce (S : Set V)).Walk a b),
          a.1 ∈ X.1.1 → b.1 ∈ X.1.1 := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons x y z hxy q' ih =>
          intro hxX
          rcases Finset.mem_biUnion.mp y.2 with ⟨Y, hYℐ, hyY⟩
          by_cases hXY : X = Y
          · exact ih (hXY ▸ hyY)
          · exact absurd
              (setsTouch_iff.mpr (Or.inr ⟨x.1, Finset.mem_coe.mpr hxX,
                y.1, Finset.mem_coe.mpr hyY, hxy⟩))
              (hℐ_notouch X hXℐ Y hYℐ hXY)
      exact hstay p hv₀X
    · intro huX
      obtain ⟨p⟩ := X.1.2 ⟨v₀, Finset.mem_coe.mpr hv₀X⟩ ⟨u, Finset.mem_coe.mpr huX⟩
      let ι : G.induce (X.1.1 : Set V) →g G.induce (S : Set V) :=
        { toFun := fun z ↦ ⟨z.1, Finset.mem_biUnion.mpr ⟨X, hXℐ, Finset.mem_coe.mp z.2⟩⟩
          map_rel' := fun h ↦ h }
      exact (ConnectedComponent.eq.mpr ⟨p.map ι⟩).symm.trans hC₀
  let e : G.induce (X.1.1 : Set V) ≃g (G.induce (S : Set V)).induce C.supp :=
    { toFun := fun z ↦
        ⟨⟨z.1, Finset.mem_biUnion.mpr ⟨X, hXℐ, Finset.mem_coe.mp z.2⟩⟩,
          hsupp.symm ▸ Finset.mem_coe.mp z.2⟩
      invFun := fun z ↦ ⟨z.1.1, Finset.mem_coe.mpr ((Set.ext_iff.mp hsupp z.1).mp z.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  exact isIsoClosed_iff.mp hiso ⟨e⟩ (h𝒳 X.1 X.2)

/-- **Lemma 3 (`lem:useblobs`, `main.tex:812-817`)**:
For any graph `G`, weight function `w`, and isomorphism-closed class `ℋ`, letting
`𝒳 = {X ⊆ V(G) | G[X] is connected and G[X] ∈ ℋ}` and `w°(X) = ∑_{v ∈ X} w(v)`,
the maximum weight of an induced `ℋ`-packing in `(G, w)` equals the maximum weight of an
independent set in `(G°[𝒳], w°)`. -/
theorem lemma_use_blobs {V : Type} [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    {ℋ : GraphClass} (hiso : IsIsoClosed ℋ)
    [Fintype ↥({X : FinBlobVertex G | ℋ (G.induce (X.1 : Set V))} : Set (FinBlobVertex G))] :
    let 𝒳 : Set (FinBlobVertex G) := {X | ℋ (G.induce (X.1 : Set V))}
    let wBlob : ↥𝒳 → ℝ := fun X ↦ vertexSetWeight w X.1.1
    maxPackingWeight G w ℋ = maxIndepWeight ((finBlobGraph G).induce 𝒳) wBlob := by
  classical
  intro 𝒳 wBlob
  apply le_antisymm
  · obtain ⟨S, hS_pack, hS_eq⟩ := exists_maxPackingWeight G w ℋ
    rw [← hS_eq]
    let GS := G.induce (S : Set V)
    have : Fintype GS.ConnectedComponent := Fintype.ofFinite _
    let compSet (C : GS.ConnectedComponent) : Finset V :=
      S.filter fun v ↦ ∃ hv : v ∈ S, GS.connectedComponentMk ⟨v, hv⟩ = C
    have hcomp_iso : ∀ C : GS.ConnectedComponent,
        (G.induce (compSet C : Set V)) ≃g (GS.induce C.supp) := by
      intro C
      refine
        { toFun := fun x ↦ ⟨⟨x.1, (Finset.mem_filter.mp (Finset.mem_coe.mp x.2)).1⟩, by
            rcases (Finset.mem_filter.mp (Finset.mem_coe.mp x.2)).2 with ⟨_, hC⟩
            exact hC⟩
          invFun := fun y ↦ ⟨y.1.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨y.1.2, y.1.2, y.2⟩)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    have hcomp_conn : ∀ C : GS.ConnectedComponent, (G.induce (compSet C : Set V)).Connected :=
      fun C ↦ (hcomp_iso C).connected_iff.mpr (connected_induce_supp C)
    have hcomp_mem : ∀ C : GS.ConnectedComponent,
        (⟨compSet C, hcomp_conn C⟩ : FinBlobVertex G) ∈ 𝒳 :=
      fun C ↦ isIsoClosed_iff.mp hiso ⟨(hcomp_iso C).symm⟩ (isInducedPacking_iff.mp hS_pack C)
    let bOf : GS.ConnectedComponent → ↥𝒳 := fun C ↦ ⟨⟨compSet C, hcomp_conn C⟩, hcomp_mem C⟩
    have hbOf_inj : Function.Injective bOf := by
      intro C₁ C₂ heq
      have hset : compSet C₁ = compSet C₂ := congrArg (fun X : ↥𝒳 ↦ X.1.1) heq
      obtain ⟨⟨v, hv⟩, hC₁⟩ := C₁.nonempty_supp
      have hv1 : v ∈ compSet C₁ := Finset.mem_filter.mpr ⟨hv, hv, hC₁⟩
      have hv2 : v ∈ compSet C₂ := hset ▸ hv1
      rcases (Finset.mem_filter.mp hv2).2 with ⟨_, hC₂⟩
      exact hC₁.symm.trans hC₂
    let ℐ : Finset ↥𝒳 := Finset.univ.image bOf
    have hℐ_indep : ((finBlobGraph G).induce 𝒳).IsIndepSet (ℐ : Set ↥𝒳) := by
      intro X hX Y hY hXY hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hX) with ⟨C₁, -, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hY) with ⟨C₂, -, rfl⟩
      have hC_ne : C₁ ≠ C₂ := fun h ↦ hXY (congrArg bOf h)
      have htouch : SetsTouch G (compSet C₁ : Set V) (compSet C₂ : Set V) :=
        (finBlobGraph_adj_iff_setsTouch.mp hadj).2
      rcases setsTouch_iff.mp htouch with ⟨v, hv1, hv2⟩ | ⟨x, hx, y, hy, hxy⟩
      · rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hv1)).2 with ⟨_, h1⟩
        rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hv2)).2 with ⟨_, h2⟩
        exact hC_ne (h1.symm.trans h2)
      · rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2 with ⟨hxS, h1⟩
        rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2 with ⟨hyS, h2⟩
        have hxy' : GS.Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := hxy
        exact hC_ne (h1.symm.trans ((ConnectedComponent.eq.mpr hxy'.reachable).trans h2))
    have hdisj_comp :
        Set.PairwiseDisjoint (Finset.univ : Finset GS.ConnectedComponent) compSet := by
      intro C₁ _ C₂ _ hne
      change Disjoint (compSet C₁) (compSet C₂)
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases (Finset.mem_filter.mp hv1).2 with ⟨_, h1⟩
      rcases (Finset.mem_filter.mp hv2).2 with ⟨_, h2⟩
      exact hne (h1.symm.trans h2)
    have hbiUnion : Finset.univ.biUnion compSet = S := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compSet, Finset.mem_filter]
      exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨GS.connectedComponentMk ⟨v, hv⟩, hv, hv, rfl⟩⟩
    have hwt : vertexSetWeight w S = vertexSetWeight wBlob ℐ := by
      rw [← hbiUnion, vertexSetWeight_biUnion_eq_weight hdisj_comp,
        vertexSetWeight_image (fun C₁ _ C₂ _ h ↦ hbOf_inj h)]
      rfl
    rw [hwt]
    exact vertexSetWeight_le_maxIndepWeight hℐ_indep
  · obtain ⟨ℐ, hℐ_indep, hℐ_eq⟩ := exists_maxIndepWeight ((finBlobGraph G).induce 𝒳) wBlob
    rw [← hℐ_eq]
    obtain ⟨hdisj_ℐ, hS_pack⟩ :=
      isInducedPacking_biUnion_of_indepSet hiso (fun _ hX ↦ hX) hℐ_indep
    have hwt : vertexSetWeight wBlob ℐ = vertexSetWeight w (ℐ.biUnion fun X ↦ X.1.1) :=
      (vertexSetWeight_biUnion_eq_weight hdisj_ℐ).symm
    rw [hwt]
    exact vertexSetWeight_le_maxPackingWeight hS_pack

end Lemma3

/-! ### 2. Quasipolynomial Composition and Step-Counted Blob-Graph Construction -/

section BlobConstruction

/-- Composing a quasipolynomial time bound with a polynomial vertex blowup `N ≤ (n + 1) ^ B`
and an additive polynomial term `A * (n + 2) ^ B` yields a quasipolynomial time bound in `n`. -/
theorem isQuasipolyBound_comp_poly {T : ℕ → ℕ} (hT : IsQuasipolyBound T) (A B : ℕ) :
    ∃ T' : ℕ → ℕ, IsQuasipolyBound T' ∧
      ∀ n N : ℕ, N ≤ (n + 1) ^ B → A * (n + 2) ^ B + T N ≤ T' n := by
  obtain ⟨c₀, d₀, hc₀⟩ := isQuasipolyBound_iff.mp hT
  let U (N : ℕ) : ℕ := (N + 2) ^ (c₀ * (Nat.log 2 (N + 2)) ^ d₀ + c₀)
  have hU_mono : ∀ {a b : ℕ}, a ≤ b → U a ≤ U b := by
    intro a b hab
    have hbase : a + 2 ≤ b + 2 := by omega
    have hlog : Nat.log 2 (a + 2) ≤ Nat.log 2 (b + 2) := Nat.log_mono_right hbase
    have hexp : c₀ * (Nat.log 2 (a + 2)) ^ d₀ + c₀ ≤ c₀ * (Nat.log 2 (b + 2)) ^ d₀ + c₀ := by
      have hp := Nat.pow_le_pow_left hlog d₀
      exact Nat.add_le_add_right (Nat.mul_le_mul_left c₀ hp) c₀
    exact (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right (by omega) hexp)
  let T' (n : ℕ) : ℕ := A * (n + 2) ^ B + U ((n + 1) ^ B)
  refine ⟨T', ?_, fun n N hN ↦ Nat.add_le_add_left ((hc₀ N).trans (hU_mono hN)) _⟩
  rw [isQuasipolyBound_iff]
  let E := B + 2
  let c₁ : ℕ := (A + B) + E * (c₀ * (2 * E) ^ d₀ + c₀) + 2
  refine ⟨c₁, d₀, fun n ↦ ?_⟩
  have hbase_ge2 : 2 ≤ n + 2 := by omega
  have hL_ge1 : 1 ≤ Nat.log 2 (n + 2) :=
    le_trans (by decide : 1 ≤ Nat.log 2 2) (Nat.log_mono_right (b := 2) hbase_ge2)
  have hpoly_le : (n + 1) ^ B + 2 ≤ (n + 2) ^ E := by
    have h1 : (n + 1) ^ B ≤ (n + 2) ^ B := Nat.pow_le_pow_left (by omega) B
    have hge1 : 1 ≤ (n + 2) ^ B := Nat.one_le_pow B _ (by omega)
    have h2 : 2 ≤ 2 * (n + 2) ^ B := by omega
    have h3 : 3 ≤ (n + 2) ^ 2 := by
      have : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
      omega
    calc (n + 1) ^ B + 2 ≤ (n + 2) ^ B + 2 * (n + 2) ^ B := Nat.add_le_add h1 h2
      _ = (n + 2) ^ B * 3 := by ring
      _ ≤ (n + 2) ^ B * (n + 2) ^ 2 := Nat.mul_le_mul_left _ h3
      _ = (n + 2) ^ E := by rw [← pow_add]
  have hlog_bound : Nat.log 2 ((n + 1) ^ B + 2) ≤ 2 * E * Nat.log 2 (n + 2) := by
    have h1 : Nat.log 2 ((n + 1) ^ B + 2) ≤ Nat.log 2 ((n + 2) ^ E) := Nat.log_mono_right hpoly_le
    have hlt2 : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n + 2)
    have hpow_lt : (n + 2) ^ E < 2 ^ (E * (Nat.log 2 (n + 2) + 1)) := by
      rw [pow_mul']
      exact Nat.pow_lt_pow_left hlt2 (by omega)
    have hlog_le : Nat.log 2 ((n + 2) ^ E) ≤ E * (Nat.log 2 (n + 2) + 1) := by
      by_contra hgt
      push Not at hgt
      have hge : 2 ^ (E * (Nat.log 2 (n + 2) + 1)) ≤ (n + 2) ^ E := by
        have := Nat.pow_log_le_self 2 (show (n + 2) ^ E ≠ 0 by positivity)
        exact (Nat.pow_le_pow_right (by omega) (le_of_lt hgt)).trans this
      omega
    have h2L : Nat.log 2 (n + 2) + 1 ≤ 2 * Nat.log 2 (n + 2) := by omega
    have hmul : E * (Nat.log 2 (n + 2) + 1) ≤ E * (2 * Nat.log 2 (n + 2)) :=
      Nat.mul_le_mul_left E h2L
    have heq : E * (2 * Nat.log 2 (n + 2)) = 2 * E * Nat.log 2 (n + 2) := by ring
    omega
  have hU_le : U ((n + 1) ^ B) ≤
      (n + 2) ^ (E * (c₀ * (2 * E) ^ d₀ * (Nat.log 2 (n + 2)) ^ d₀ + c₀)) := by
    have hpow_base := Nat.pow_le_pow_left hpoly_le
      (c₀ * (Nat.log 2 ((n + 1) ^ B + 2)) ^ d₀ + c₀)
    rw [← pow_mul] at hpow_base
    have hlog_pow : (Nat.log 2 ((n + 1) ^ B + 2)) ^ d₀ ≤
        (2 * E) ^ d₀ * (Nat.log 2 (n + 2)) ^ d₀ := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left hlog_bound d₀
    have hexp_le :
        E * (c₀ * (Nat.log 2 ((n + 1) ^ B + 2)) ^ d₀ + c₀) ≤
          E * (c₀ * (2 * E) ^ d₀ * (Nat.log 2 (n + 2)) ^ d₀ + c₀) := by
      have h1 : c₀ * (Nat.log 2 ((n + 1) ^ B + 2)) ^ d₀ ≤
          c₀ * ((2 * E) ^ d₀ * (Nat.log 2 (n + 2)) ^ d₀) := Nat.mul_le_mul_left c₀ hlog_pow
      rw [← mul_assoc] at h1
      exact Nat.mul_le_mul_left E (Nat.add_le_add_right h1 c₀)
    exact hpow_base.trans (Nat.pow_le_pow_right (by omega) hexp_le)
  have hA_le : A * (n + 2) ^ B ≤ (n + 2) ^ (A + B) := by
    have hA_pow : A ≤ (n + 2) ^ A :=
      (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hbase_ge2 A)
    rw [pow_add]
    exact Nat.mul_le_mul_right _ hA_pow
  have hexp_tot1 : A + B + 1 ≤ c₁ * (Nat.log 2 (n + 2)) ^ d₀ + c₁ := by
    dsimp only [c₁]; omega
  have hexp_tot2 : E * (c₀ * (2 * E) ^ d₀ * (Nat.log 2 (n + 2)) ^ d₀ + c₀) + 1 ≤
      c₁ * (Nat.log 2 (n + 2)) ^ d₀ + c₁ := by
    have halg : E * (c₀ * (2 * E) ^ d₀ * (Nat.log 2 (n + 2)) ^ d₀ + c₀) =
        E * (c₀ * (2 * E) ^ d₀) * (Nat.log 2 (n + 2)) ^ d₀ + E * c₀ := by ring
    rw [halg]
    have hc1 : c₁ = A + B + E * (c₀ * (2 * E) ^ d₀) + E * c₀ + 2 := by dsimp only [c₁]; ring
    have h1 : E * (c₀ * (2 * E) ^ d₀) ≤ c₁ := by omega
    have h2 : E * c₀ + 1 ≤ c₁ := by omega
    have h3 : E * (c₀ * (2 * E) ^ d₀) * (Nat.log 2 (n + 2)) ^ d₀ ≤
        c₁ * (Nat.log 2 (n + 2)) ^ d₀ := Nat.mul_le_mul_right _ h1
    omega
  have hM1 : A * (n + 2) ^ B ≤ (n + 2) ^ (c₁ * (Nat.log 2 (n + 2)) ^ d₀ + c₁ - 1) :=
    hA_le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hM2 : U ((n + 1) ^ B) ≤ (n + 2) ^ (c₁ * (Nat.log 2 (n + 2)) ^ d₀ + c₁ - 1) :=
    hU_le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hpos_exp : 1 ≤ c₁ * (Nat.log 2 (n + 2)) ^ d₀ + c₁ := by dsimp only [c₁]; omega
  calc T' n = A * (n + 2) ^ B + U ((n + 1) ^ B) := rfl
    _ ≤ 2 * (n + 2) ^ (c₁ * (Nat.log 2 (n + 2)) ^ d₀ + c₁ - 1) := by omega
    _ ≤ (n + 2) * (n + 2) ^ (c₁ * (Nat.log 2 (n + 2)) ^ d₀ + c₁ - 1) :=
        Nat.mul_le_mul_right _ hbase_ge2
    _ = (n + 2) ^ (c₁ * (Nat.log 2 (n + 2)) ^ d₀ + c₁) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos_exp]

/-- The set of connected vertex subsets of size at most `c` inducing a graph in `ℋ`. -/
abbrev boundedBlobSet {V : Type} (G : SimpleGraph V) (ℋ : GraphClass) (c : ℕ) :
    Set (FinBlobVertex G) :=
  {X | boundedClass ℋ c (G.induce (X.1 : Set V))}

/-- Canonical `Fintype` structure on `boundedBlobSet G ℋ c`. -/
@[instance_reducible]
noncomputable def blobSetFintype {V : Type} [Fintype V] (G : SimpleGraph V) (ℋ : GraphClass)
    (c : ℕ) : Fintype ↥(boundedBlobSet G ℋ c) :=
  Fintype.ofFinite _

/-- Step-counted construction of an `AdjListRep` for
`(finBlobGraph G).induce (boundedBlobSet G ℋ c)` by enumerating all subsets of size at most `c`,
filtering connected `ℋ`-blobs, deduplicating, and recording touching pairs
(`main.tex:837-841`). -/
noncomputable def timedBuildBlobRep {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (rep : AdjListRep G) (ℋ : GraphClass) (c : ℕ) :
    let : Fintype ↥(boundedBlobSet G ℋ c) := blobSetFintype G ℋ c
    TimeM ℕ (AdjListRep ((finBlobGraph G).induce (boundedBlobSet G ℋ c))) := by
  classical
  let : Fintype ↥(boundedBlobSet G ℋ c) := blobSetFintype G ℋ c
  let 𝒳 := boundedBlobSet G ℋ c
  let Gblob := (finBlobGraph G).induce 𝒳
  let tSubs := timedSubsetsUpTo rep.verts c
  let subs : List (Finset V) := tSubs.ret
  let rawFilt : List (Finset V) :=
    subs.dedup.filter fun S ↦
      decide ((G.induce (S : Set V)).Connected ∧ boundedClass ℋ c (G.induce (S : Set V)))
  let vertsB : List ↥𝒳 := rawFilt.attach.map fun ⟨S, hS⟩ ↦
    let hp : (G.induce (S : Set V)).Connected ∧ boundedClass ℋ c (G.induce (S : Set V)) :=
      of_decide_eq_true (List.mem_filter.mp hS).2
    ⟨⟨S, hp.1⟩, hp.2⟩
  let adjB : ↥𝒳 → List ↥𝒳 := fun X ↦ vertsB.filter fun Y ↦ decide (Gblob.Adj X Y)
  have hverts_nd : vertsB.Nodup := by
    have hraw_nd : rawFilt.Nodup := (List.nodup_dedup subs).filter _
    rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr hraw_nd)]
    rintro ⟨S₁, h₁⟩ _ ⟨S₂, h₂⟩ _ heq
    have hS : S₁ = S₂ := congrArg (fun X : ↥𝒳 ↦ X.1.1) heq
    exact Subtype.ext hS
  have hmem_verts : ∀ X : ↥𝒳, X ∈ vertsB := by
    intro X
    have hcard : X.1.1.card ≤ c := by
      have h1 : Nat.card ↥(X.1.1 : Set V) ≤ c := X.2.1
      simpa using h1
    have hsub_mem : X.1.1 ∈ subs :=
      mem_timedSubsetsUpTo rep.verts c X.1.1
        (fun v _ ↦ List.mem_toFinset.mpr (rep.mem_verts v)) hcard
    have hraw_mem : X.1.1 ∈ rawFilt := by
      rw [List.mem_filter]
      exact ⟨List.mem_dedup.mpr hsub_mem, decide_eq_true ⟨X.1.2, X.2⟩⟩
    exact List.mem_map.mpr ⟨⟨X.1.1, hraw_mem⟩, List.mem_attach _ _, rfl⟩
  let repB : AdjListRep Gblob :=
    { verts := vertsB
      verts_nodup := hverts_nd
      mem_verts := hmem_verts
      adj := adjB
      adj_nodup := fun _ ↦ hverts_nd.filter _
      mem_adj_iff := fun X Y ↦ by
        simp only [adjB, List.mem_filter, hmem_verts Y, true_and, decide_eq_true_eq] }
  exact ⟨repB, tSubs.time + (subs.length * subs.length * ((c + 1) * (c + 1) + 2) + 1)⟩

/-- Cardinality and polynomial time bounds for `timedBuildBlobRep`. -/
theorem timedBuildBlobRep_spec {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (rep : AdjListRep G) (ℋ : GraphClass) (c : ℕ) :
    let : Fintype ↥(boundedBlobSet G ℋ c) := blobSetFintype G ℋ c
    Fintype.card ↥(boundedBlobSet G ℋ c) ≤ (Fintype.card V + 1) ^ c ∧
      (timedBuildBlobRep rep ℋ c).time ≤
        10 * (c + 2) ^ 2 * (Fintype.card V + 2) ^ (2 * c + 2) := by
  classical
  let : Fintype ↥(boundedBlobSet G ℋ c) := blobSetFintype G ℋ c
  have hlen := timedSubsetsUpTo_length_le rep.verts c
  have htime := timedSubsetsUpTo_time_le rep.verts c
  rw [rep.verts_length] at hlen htime
  set subs := (timedSubsetsUpTo rep.verts c).ret
  have hcard : Fintype.card ↥(boundedBlobSet G ℋ c) ≤ (Fintype.card V + 1) ^ c := by
    have hvl := (timedBuildBlobRep rep ℋ c).ret.verts_length
    have hle_subs : (timedBuildBlobRep rep ℋ c).ret.verts.length ≤ subs.length := by
      dsimp only [timedBuildBlobRep]
      rw [List.length_map, List.length_attach]
      exact (List.length_filter_le _ _).trans (List.dedup_sublist subs).length_le
    omega
  refine ⟨hcard, ?_⟩
  change (timedSubsetsUpTo rep.verts c).time +
      (subs.length * subs.length * ((c + 1) * (c + 1) + 2) + 1) ≤
    10 * (c + 2) ^ 2 * (Fintype.card V + 2) ^ (2 * c + 2)
  have hsq : subs.length * subs.length ≤ (Fintype.card V + 1) ^ (2 * c) := by
    calc subs.length * subs.length
        ≤ (Fintype.card V + 1) ^ c * (Fintype.card V + 1) ^ c := Nat.mul_le_mul hlen hlen
      _ = (Fintype.card V + 1) ^ (2 * c) := by rw [← pow_add, two_mul]
  have hpow1 : (Fintype.card V + 1) ^ (c + 1) ≤ (Fintype.card V + 2) ^ (2 * c + 2) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hpow2 : (Fintype.card V + 1) ^ (2 * c) ≤ (Fintype.card V + 2) ^ (2 * c + 2) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hge1 : 1 ≤ (Fintype.card V + 2) ^ (2 * c + 2) := Nat.one_le_pow _ _ (by omega)
  have hmul1 : subs.length * subs.length * ((c + 1) * (c + 1) + 2) ≤
      (Fintype.card V + 2) ^ (2 * c + 2) * ((c + 1) * (c + 1) + 2) :=
    Nat.mul_le_mul_right _ (hsq.trans hpow2)
  have hmul2 : 4 * (c + 1) * (Fintype.card V + 1) ^ (c + 1) ≤
      4 * (c + 1) * (Fintype.card V + 2) ^ (2 * c + 2) :=
    Nat.mul_le_mul_left _ hpow1
  have hc_bound : 4 * (c + 1) + ((c + 1) * (c + 1) + 2) + 2 ≤ 10 * (c + 2) ^ 2 := by nlinarith
  have hmul3 := Nat.mul_le_mul_right ((Fintype.card V + 2) ^ (2 * c + 2)) hc_bound
  nlinarith

end BlobConstruction

/-! ### 3. Theorem 4 (`thm:hyperfinite`) -/

section Theorem4

/-- Step-counted QPTAS for maximum induced `ℋ`-packing on weakly hyperfinite hereditary graph
classes (`thm:hyperfinite`, `main.tex:824-870`). -/
noncomputable def hyperfinitePackingQPTAS (ℋ : GraphClass) (hhyp : IsWeaklyHyperfinite ℋ)
    (s t : ℕ) (ε : ℝ) (hε0 : 0 < ε)
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (rep : AdjListRep G) : TimeM ℕ (HyperfiniteOutcome V s t) := by
  classical
  let c : ℕ := (isWeaklyHyperfinite_iff.mp hhyp (ε / 2) (by linarith)).choose
  let 𝒳 := boundedBlobSet G ℋ c
  let : Fintype ↥𝒳 := blobSetFintype G ℋ c
  let t' : ℕ := max t 4
  let wBlob : ↥𝒳 → ℝ := fun X ↦ (X.1.1.card : ℝ)
  exact seqM (timedBuildBlobRep rep ℋ c) fun repB ↦
    seqM (mwisQPTAS repB wBlob s t' (by omega) (ε / 2)) fun out ↦
      match out with
      | .minorModel B =>
        let M : (Σ _ : Fin s, Fin t) → Set V :=
          if h : IsInducedMinor (sFoldCycle s t) G then (isInducedMinor_iff.mp h).choose
          else fun _ ↦ ∅
        charge (s * t' * (Fintype.card V + 1) ^ 2 + 1) ⟨.minorModel M, 0⟩
      | .indepSet ℐ =>
        charge (ℐ.card * (c + 1) + 1) ⟨.packing (ℐ.biUnion fun X ↦ X.1.1), 0⟩

/-- Existence of an induced `ℋ`-packing attaining `maxPackingSize G ℋ`. -/
private lemma exists_maxPackingSize {V : Type} [Fintype V] (G : SimpleGraph V) (ℋ : GraphClass) :
    ∃ S : Finset V, IsInducedPacking G ℋ S ∧ S.card = maxPackingSize G ℋ := by
  classical
  let P := (Finset.univ : Finset (Finset V)).filter fun S ↦ IsInducedPacking G ℋ S
  have hne : P.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, ?_⟩⟩
    rw [isInducedPacking_iff]
    intro C
    obtain ⟨⟨_, hx⟩, _⟩ := C.nonempty_supp
    exact absurd hx (by simp)
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image P Finset.card hne
  refine ⟨S, (Finset.mem_filter.mp hS).2,
    le_antisymm (card_le_maxPackingSize (Finset.mem_filter.mp hS).2) ?_⟩
  exact maxPackingSize_le fun T hT ↦ hmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩)

/-- **Theorem 4 (`thm:hyperfinite`, `main.tex:824-870`)**:
For every hereditary weakly hyperfinite graph class `ℋ`, positive integers `s, t`, and `ε ∈ (0, 1)`,
there is a quasipolynomial-time algorithm (`hyperfinitePackingQPTAS`) that, given any finite graph
`G`, returns either:
* an induced minor model of `s C_t` in `G`, or
* an induced `ℋ`-packing `S` of size at least `(1 - ε) * maxPackingSize G ℋ`. -/
theorem theorem_hyperfinite (ℋ : GraphClass) (hher : IsHereditaryClass ℋ)
    (hhyp : IsWeaklyHyperfinite ℋ)
    (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ T : ℕ → ℕ, IsQuasipolyBound T ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        (rep : AdjListRep G),
        let res := hyperfinitePackingQPTAS ℋ hhyp s t ε hε0 rep
        res.time ≤ T (Fintype.card V) ∧
        match res.ret with
        | .minorModel B => IsInducedMinorModel (sFoldCycle s t) G B
        | .packing S =>
          IsInducedPacking G ℋ S ∧ (1 - ε) * (maxPackingSize G ℋ : ℝ) ≤ (S.card : ℝ) := by
  classical
  let c : ℕ := (isWeaklyHyperfinite_iff.mp hhyp (ε / 2) (by linarith)).choose
  have hc_spec := (isWeaklyHyperfinite_iff.mp hhyp (ε / 2) (by linarith)).choose_spec
  let t' : ℕ := max t 4
  have ht'1 : 1 ≤ t' := by omega
  have ht'4 : 4 ≤ t' := le_max_right t 4
  have htt' : t ≤ t' := le_max_left t 4
  obtain ⟨T_mwis, hT_mwis_qp, hT_mwis_spec⟩ :=
    theorem_mwis s t' hs ht'1 (ε / 2) (by linarith) (by linarith)
  let B_exp : ℕ := 2 * c + 2
  let A_coef : ℕ := 10 * (c + 2) ^ 2 + s * t' + (c + 1) + 4
  obtain ⟨T, hT_qp, hT_bound⟩ := isQuasipolyBound_comp_poly hT_mwis_qp A_coef B_exp
  refine ⟨T, hT_qp, fun V _ _ G rep ↦ ?_⟩
  let 𝒳 := boundedBlobSet G ℋ c
  let Gblob := (finBlobGraph G).induce 𝒳
  let : Fintype ↥𝒳 := blobSetFintype G ℋ c
  let wBlob : ↥𝒳 → ℝ := fun X ↦ (X.1.1.card : ℝ)
  have hwBlob : ∀ X : ↥𝒳, 0 ≤ wBlob X := fun _ ↦ Nat.cast_nonneg _
  obtain ⟨hcard_blob, hbuild_t⟩ := timedBuildBlobRep_spec rep ℋ c
  let repB := (timedBuildBlobRep rep ℋ c).ret
  have hmwis := hT_mwis_spec ↥𝒳 Gblob repB wBlob hwBlob
  obtain ⟨hmwis_t, hmwis_ret⟩ := hmwis
  have hcard_le_B : Fintype.card ↥𝒳 ≤ (Fintype.card V + 1) ^ B_exp :=
    hcard_blob.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [B_exp]; omega))
  have hT_inst := hT_bound (Fintype.card V) (Fintype.card ↥𝒳) hcard_le_B
  simp only [hyperfinitePackingQPTAS, seqM_ret, seqM_time]
  cases hout : (mwisQPTAS repB wBlob s t' ht'1 (ε / 2)).ret with
  | minorModel B =>
    rw [hout] at hmwis_ret
    have hminor : IsInducedMinor (sFoldCycle s t) G :=
      exists_sFoldCycle_model_of_finBlobGraph_induce ht htt' ht'4 hmwis_ret
    refine ⟨?_, ?_⟩
    · have hpow_sq : (Fintype.card V + 1) ^ 2 ≤ (Fintype.card V + 2) ^ B_exp :=
        (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hge1 : 1 ≤ (Fintype.card V + 2) ^ B_exp := Nat.one_le_pow _ _ (by omega)
      have hst_bound : s * t' * (Fintype.card V + 1) ^ 2 + 1 ≤
          (s * t' + 1) * (Fintype.card V + 2) ^ B_exp := by
        have := Nat.mul_le_mul_left (s * t') hpow_sq
        nlinarith
      have htot : (timedBuildBlobRep rep ℋ c).time +
          ((mwisQPTAS repB wBlob s t' ht'1 (ε / 2)).time +
            (s * t' * (Fintype.card V + 1) ^ 2 + 1 + 0)) ≤
          A_coef * (Fintype.card V + 2) ^ B_exp + T_mwis (Fintype.card ↥𝒳) := by
        dsimp only [A_coef, B_exp] at hbuild_t hst_bound ⊢
        nlinarith
      exact htot.trans hT_inst
    · simp only [hminor, ↓reduceDIte]
      exact (isInducedMinor_iff.mp hminor).choose_spec
  | indepSet ℐ =>
    rw [hout] at hmwis_ret
    obtain ⟨hℐ_indep, hℐ_w⟩ := hmwis_ret
    refine ⟨?_, ?_⟩
    · have hℐ_card : ℐ.card ≤ (Fintype.card V + 2) ^ B_exp :=
        (Finset.card_le_univ ℐ).trans (hcard_le_B.trans (Nat.pow_le_pow_left (by omega) _))
      have hge1 : 1 ≤ (Fintype.card V + 2) ^ B_exp := Nat.one_le_pow _ _ (by omega)
      have hpost : ℐ.card * (c + 1) + 1 ≤ (c + 2) * (Fintype.card V + 2) ^ B_exp := by
        have := Nat.mul_le_mul_right (c + 1) hℐ_card
        nlinarith
      have htot : (timedBuildBlobRep rep ℋ c).time +
          ((mwisQPTAS repB wBlob s t' ht'1 (ε / 2)).time +
            (ℐ.card * (c + 1) + 1 + 0)) ≤
          A_coef * (Fintype.card V + 2) ^ B_exp + T_mwis (Fintype.card ↥𝒳) := by
        dsimp only [A_coef, B_exp] at hbuild_t hpost ⊢
        have hcoef : 10 * (c + 2) ^ 2 + (c + 2) ≤ 10 * (c + 2) ^ 2 + s * t' + (c + 1) + 4 := by
          omega
        have hmul := Nat.mul_le_mul_right ((Fintype.card V + 2) ^ (2 * c + 2)) hcoef
        have hex : (10 * (c + 2) ^ 2 + (c + 2)) * (Fintype.card V + 2) ^ (2 * c + 2) =
            10 * (c + 2) ^ 2 * (Fintype.card V + 2) ^ (2 * c + 2) +
              (c + 2) * (Fintype.card V + 2) ^ (2 * c + 2) := by ring
        omega
      exact htot.trans hT_inst
    · obtain ⟨hiso, hher_ind⟩ := isHereditaryClass_iff.mp hher
      obtain ⟨hdisj_ℐ, hS_pack⟩ :=
        isInducedPacking_biUnion_of_indepSet hiso (fun (_ : FinBlobVertex G) (hX : _ ∈ 𝒳) ↦ hX.2)
          hℐ_indep
      refine ⟨hS_pack, ?_⟩
      let S : Finset V := ℐ.biUnion fun X ↦ X.1.1
      have hScard_eq : (S.card : ℝ) = vertexSetWeight wBlob ℐ := by
        rw [← vertexSetWeight_const_one S, vertexSetWeight_biUnion_eq_weight hdisj_ℐ]
        exact vertexSetWeight_congr fun X _ ↦ vertexSetWeight_const_one X.1.1
      rw [hScard_eq]
      -- Construct `S'` from an optimum `ℋ`-packing `S*` (`main.tex:852-868`).
      obtain ⟨Sstar, hSstar_pack, hSstar_opt⟩ := exists_maxPackingSize G ℋ
      rw [← hSstar_opt]
      let GS := G.induce (Sstar : Set V)
      have : Fintype GS.ConnectedComponent := Fintype.ofFinite _
      let compSet (C : GS.ConnectedComponent) : Finset V :=
        Sstar.filter fun v ↦ ∃ hv : v ∈ Sstar, GS.connectedComponentMk ⟨v, hv⟩ = C
      have hcomp_iso : ∀ C : GS.ConnectedComponent,
          (G.induce (compSet C : Set V)) ≃g (GS.induce C.supp) := fun C ↦
        { toFun := fun x ↦ ⟨⟨x.1, (Finset.mem_filter.mp (Finset.mem_coe.mp x.2)).1⟩, by
            rcases (Finset.mem_filter.mp (Finset.mem_coe.mp x.2)).2 with ⟨_, hC⟩; exact hC⟩
          invFun := fun y ↦ ⟨y.1.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨y.1.2, y.1.2, y.2⟩)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := fun {_ _} ↦ Iff.rfl }
      have hcomp_in_ℋ : ∀ C : GS.ConnectedComponent, ℋ (G.induce (compSet C : Set V)) :=
        fun C ↦ isIsoClosed_iff.mp hiso ⟨(hcomp_iso C).symm⟩ (isInducedPacking_iff.mp hSstar_pack C)
      have hcomp_shrink : ∀ C : GS.ConnectedComponent,
          ∃ C' : Finset V, C' ⊆ compSet C ∧
            (1 - ε / 2) * ((compSet C).card : ℝ) ≤ (C'.card : ℝ) ∧
            ∀ D : (G.induce (C' : Set V)).ConnectedComponent, D.supp.ncard ≤ c := by
        intro C
        obtain ⟨Q, hQ_card, hQ_comp⟩ := hc_spec ↥(compSet C : Set V)
          (G.induce (compSet C : Set V)) (hcomp_in_ℋ C)
        let C' : Finset V := compSet C \ Q.image Subtype.val
        refine ⟨C', Finset.sdiff_subset, ?_, ?_⟩
        · have hsub_Q : Q.image Subtype.val ⊆ compSet C := by
            intro v hv; rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩; exact Finset.mem_coe.mp x.2
          have hcard_C' : C'.card = (compSet C).card - (Q.image Subtype.val).card :=
            Finset.card_sdiff_of_subset hsub_Q
          have hQimg_le : (Q.image Subtype.val).card ≤ Q.card := Finset.card_image_le
          have hQimg_le_C : (Q.image Subtype.val).card ≤ (compSet C).card :=
            Finset.card_le_card hsub_Q
          have hcard_r : (C'.card : ℝ) = ((compSet C).card : ℝ) -
              ((Q.image Subtype.val).card : ℝ) := by
            rw [hcard_C', Nat.cast_sub hQimg_le_C]
          have hQ_r : ((Q.image Subtype.val).card : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hQimg_le
          have hFcard : Fintype.card ↥(compSet C : Set V) = (compSet C).card := Fintype.card_coe _
          rw [hFcard] at hQ_card
          linarith
        · intro D
          let eC' : (G.induce (C' : Set V)) ≃g
              (G.induce (compSet C : Set V)).induce (Q : Set ↥(compSet C : Set V))ᶜ :=
            { toFun := fun x ↦
                ⟨⟨x.1, Finset.mem_coe.mpr (Finset.mem_sdiff.mp (Finset.mem_coe.mp x.2)).1⟩,
                  fun hmem ↦ (Finset.mem_sdiff.mp (Finset.mem_coe.mp x.2)).2
                    (Finset.mem_image.mpr ⟨_, hmem, rfl⟩)⟩
              invFun := fun y ↦
                ⟨y.1.1, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp y.1.2,
                  fun himg ↦ by
                    rcases Finset.mem_image.mp himg with ⟨z, hzQ, hzy⟩
                    have hyz : y.1 = z := Subtype.ext hzy.symm
                    exact y.2 (Finset.mem_coe.mpr (hyz ▸ hzQ))⟩)⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_rel_iff' := fun {_ _} ↦ Iff.rfl }
          obtain ⟨v₀, hv₀⟩ := D.nonempty_supp
          let D' := ((G.induce (compSet C : Set V)).induce (Q : Set ↥(compSet C : Set V))ᶜ
            ).connectedComponentMk (eC' v₀)
          have himg : eC' '' D.supp ⊆ D'.supp := by
            rintro _ ⟨x, hx, rfl⟩
            obtain ⟨p⟩ := ConnectedComponent.exact (hv₀.trans hx.symm)
            exact (ConnectedComponent.eq.mpr ⟨p.map eC'.toHom⟩).symm
          have hcard_le : D.supp.ncard ≤ D'.supp.ncard := by
            rw [← Set.ncard_image_of_injective D.supp eC'.injective]
            exact Set.ncard_le_ncard himg (Set.toFinite _)
          exact hcard_le.trans (hQ_comp D')
      choose C' hC'_sub hC'_card hC'_comp using hcomp_shrink
      let S' : Finset V := Finset.univ.biUnion C'
      have hcomp_disj : Pairwise fun C₁ C₂ : GS.ConnectedComponent ↦
          Disjoint (compSet C₁) (compSet C₂) := by
        intro C₁ C₂ hne
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rcases (Finset.mem_filter.mp hv1).2 with ⟨_, h1⟩
        rcases (Finset.mem_filter.mp hv2).2 with ⟨_, h2⟩
        exact hne (h1.symm.trans h2)
      have hcomp_noedge : ∀ C₁ C₂ : GS.ConnectedComponent, C₁ ≠ C₂ →
          ∀ u ∈ compSet C₁, ∀ v ∈ compSet C₂, ¬ G.Adj u v := by
        intro C₁ C₂ hne u hu v hv huv
        rcases (Finset.mem_filter.mp hu).2 with ⟨huS, h1⟩
        rcases (Finset.mem_filter.mp hv).2 with ⟨hvS, h2⟩
        have huv' : GS.Adj ⟨u, huS⟩ ⟨v, hvS⟩ := huv
        exact hne (h1.symm.trans ((ConnectedComponent.eq.mpr huv'.reachable).trans h2))
      have hC'_disj : Set.PairwiseDisjoint (Finset.univ : Finset GS.ConnectedComponent) C' :=
        fun C₁ _ C₂ _ hne ↦ (hcomp_disj hne).mono (hC'_sub C₁) (hC'_sub C₂)
      have hS'_pack : IsInducedPacking G (boundedClass ℋ c) S' := by
        rw [isInducedPacking_iff]
        intro D
        obtain ⟨⟨v₀, hv₀⟩, hD₀⟩ := D.nonempty_supp
        rcases Finset.mem_biUnion.mp hv₀ with ⟨C, -, hv₀C⟩
        have hallC : ∀ x : ↥(S' : Set V), x ∈ D.supp → x.1 ∈ C' C := by
          intro x hx
          obtain ⟨p⟩ := ConnectedComponent.exact (hD₀.trans hx.symm)
          have hw : ∀ {a b : ↥(S' : Set V)} (q : (G.induce (S' : Set V)).Walk a b),
              a.1 ∈ C' C → b.1 ∈ C' C := by
            intro a b q
            induction q with
            | nil => exact id
            | @cons y z w hyz q' ih =>
              intro hyC
              rcases Finset.mem_biUnion.mp z.2 with ⟨C₂, -, hzC₂⟩
              by_cases hCC₂ : C = C₂
              · exact ih (hCC₂ ▸ hzC₂)
              · exact absurd hyz (hcomp_noedge C C₂ hCC₂ y.1 (hC'_sub C hyC) z.1 (hC'_sub C₂ hzC₂))
          exact hw p hv₀C
        -- Map `D` into a connected component of `G[C' C]`.
        let D_C : (G.induce (C' C : Set V)).ConnectedComponent :=
          (G.induce (C' C : Set V)).connectedComponentMk ⟨v₀, Finset.mem_coe.mpr hv₀C⟩
        have hlift : ∀ {a b : ↥(S' : Set V)} (q : (G.induce (S' : Set V)).Walk a b)
            (ha : a.1 ∈ C' C) (hb : b.1 ∈ C' C) (hqa : ∀ z ∈ q.support, z.1 ∈ C' C),
            (G.induce (C' C : Set V)).Reachable
              ⟨a.1, Finset.mem_coe.mpr ha⟩ ⟨b.1, Finset.mem_coe.mpr hb⟩ := by
          intro a b q
          induction q with
          | nil => intro _ _ _; exact Reachable.refl _
          | @cons y z w hyz q' ih =>
            intro hy hw hq
            have hz : z.1 ∈ C' C := hq z (by simp)
            have hstep : (G.induce (C' C : Set V)).Adj
                ⟨y.1, Finset.mem_coe.mpr hy⟩ ⟨z.1, Finset.mem_coe.mpr hz⟩ := hyz
            exact hstep.reachable.trans (ih hz hw (fun t ht ↦ hq t (List.mem_cons_of_mem y ht)))
        have hmem_DC : ∀ x : ↥D.supp,
            (⟨x.1.1, Finset.mem_coe.mpr (hallC x.1 x.2)⟩ : ↥(C' C : Set V)) ∈ D_C.supp := by
          intro x
          obtain ⟨p⟩ := ConnectedComponent.exact (hD₀.trans x.2.symm)
          have hsub : ∀ z ∈ p.support, z.1 ∈ C' C := fun z hz ↦
            hallC z ((ConnectedComponent.eq.mpr ⟨p.takeUntil z hz⟩).symm.trans hD₀)
          exact (ConnectedComponent.eq.mpr (hlift p hv₀C (hallC x.1 x.2) hsub)).symm
        let f : ↥D.supp → ↥D_C.supp :=
          fun x ↦ ⟨⟨x.1.1, Finset.mem_coe.mpr (hallC x.1 x.2)⟩, hmem_DC x⟩
        have hf_inj : Function.Injective f := fun x y hxy ↦
          Subtype.ext (Subtype.ext (congrArg (fun z : ↥D_C.supp ↦ z.1.1) hxy))
        have hcard_D : Nat.card ↥D.supp ≤ c := by
          have h1 := Nat.card_le_card_of_injective f hf_inj
          have h2 : Nat.card ↥D_C.supp = D_C.supp.ncard := Nat.card_coe_set_eq _
          exact (h1.trans (le_of_eq h2)).trans (hC'_comp C D_C)
        -- Also `((G[S'])[D.supp])` embeds isomorphically as an induced subgraph of `G[compSet C]`.
        let subSet : Set ↥(compSet C : Set V) :=
          {z | ∃ x : ↥D.supp, x.1.1 = z.1}
        let eH : ((G.induce (S' : Set V)).induce D.supp) ≃g
            ((G.induce (compSet C : Set V)).induce subSet) :=
          { toFun := fun x ↦
              ⟨⟨x.1.1, Finset.mem_coe.mpr (hC'_sub C (hallC x.1 x.2))⟩, ⟨x, rfl⟩⟩
            invFun := fun y ↦ y.2.choose
            left_inv := fun x ↦ by
              have hspec := (⟨x, rfl⟩ : ∃ t : ↥D.supp, t.1.1 = x.1.1).choose_spec
              exact Subtype.ext (Subtype.ext hspec)
            right_inv := fun y ↦ by
              apply Subtype.ext; apply Subtype.ext; exact y.2.choose_spec
            map_rel_iff' := fun {_ _} ↦ Iff.rfl }
        have hD_in_ℋ : ℋ ((G.induce (S' : Set V)).induce D.supp) :=
          isIsoClosed_iff.mp hiso ⟨eH.symm⟩ (hher_ind _ subSet (hcomp_in_ℋ C))
        exact ⟨hcard_D, hD_in_ℋ⟩
      have hS'_ge : (1 - ε / 2) * (Sstar.card : ℝ) ≤ (S'.card : ℝ) := by
        have hbiU : Finset.univ.biUnion compSet = Sstar := by
          ext v
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compSet, Finset.mem_filter]
          exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨GS.connectedComponentMk ⟨v, hv⟩, hv, hv, rfl⟩⟩
        have hSstar_sum :
            (Sstar.card : ℝ) = ∑ C : GS.ConnectedComponent, ((compSet C).card : ℝ) := by
          conv_lhs => rw [← hbiU]
          rw [Finset.card_biUnion (fun C₁ _ C₂ _ hne ↦ hcomp_disj hne), Nat.cast_sum]
        have hS'_sum : (S'.card : ℝ) = ∑ C : GS.ConnectedComponent, ((C' C).card : ℝ) := by
          rw [Finset.card_biUnion hC'_disj, Nat.cast_sum]
        rw [hSstar_sum, hS'_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun C _ ↦ hC'_card C
      have huse := lemma_use_blobs G (fun _ ↦ (1 : ℝ)) (hiso.boundedClass c)
      have hw1 : (fun X : ↥𝒳 ↦ vertexSetWeight (fun _ ↦ (1 : ℝ)) X.1.1) = wBlob := by
        funext X; exact vertexSetWeight_const_one X.1.1
      have hS'_le_max : (S'.card : ℝ) ≤ maxIndepWeight Gblob wBlob := by
        rw [← hw1, ← huse, ← vertexSetWeight_const_one S']
        exact vertexSetWeight_le_maxPackingWeight hS'_pack
      have hSstar_nn : (0 : ℝ) ≤ (Sstar.card : ℝ) := Nat.cast_nonneg _
      have h1_half_nn : (0 : ℝ) ≤ 1 - ε / 2 := by linarith
      have hquad : (1 - ε) ≤ (1 - ε / 2) * (1 - ε / 2) := by nlinarith
      calc (1 - ε) * (Sstar.card : ℝ)
          ≤ (1 - ε / 2) * (1 - ε / 2) * (Sstar.card : ℝ) :=
            mul_le_mul_of_nonneg_right hquad hSstar_nn
        _ = (1 - ε / 2) * ((1 - ε / 2) * (Sstar.card : ℝ)) := by ring
        _ ≤ (1 - ε / 2) * (S'.card : ℝ) := mul_le_mul_of_nonneg_left hS'_ge h1_half_nn
        _ ≤ (1 - ε / 2) * maxIndepWeight Gblob wBlob :=
            mul_le_mul_of_nonneg_left hS'_le_max h1_half_nn
        _ ≤ vertexSetWeight wBlob ℐ := hℐ_w

end Theorem4

/-! ### 4. Theorem 2 (`thm:pack`) -/

section Theorem2

/-- The graph class `{H | H.treewidth ≤ r ∧ ψ.Satisfies H}` for `(tw ≤ r, ψ)`-MWIS. -/
def twPsiClass (r : ℕ) (ψ : CMSO2Sentence) : GraphClass :=
  fun {_} _ H ↦ H.treewidth ≤ r ∧ ψ.Satisfies H

/-- `twPsiClass r ψ` is hereditary whenever `ψ` is hereditary. -/
theorem isHereditaryClass_twPsiClass (r : ℕ) {ψ : CMSO2Sentence} (hψ : ψ.IsHereditary) :
    IsHereditaryClass (twPsiClass r ψ) := by
  rw [isHereditaryClass_iff]
  refine ⟨?_, ?_⟩
  · rw [isIsoClosed_iff]
    intro V W _ _ G H ⟨e⟩ ⟨htw, hsat⟩
    exact ⟨e.treewidth_eq ▸ htw, (ψ.satisfies_iso_iff e).mp hsat⟩
  · intro V _ G S ⟨htw, hsat⟩
    exact ⟨(treewidth_induce_le G S).trans htw, (CMSO2Sentence.isHereditary_iff.mp hψ).1 G S hsat⟩

/-- `twPsiClass r ψ` is weakly hyperfinite (`main.tex:883-885`). -/
theorem isWeaklyHyperfinite_twPsiClass (r : ℕ) (ψ : CMSO2Sentence) :
    IsWeaklyHyperfinite (twPsiClass r ψ) :=
  (weaklyHyperfinite_treewidthLe r).mono fun _ h ↦ h.1

private lemma satisfies_of_empty_type {V : Type} [Finite V] [IsEmpty V] (G : SimpleGraph V)
    {ψ : CMSO2Sentence} (h0 : ψ.Satisfies (⊥ : SimpleGraph (Fin 0))) : ψ.Satisfies G := by
  let e : (⊥ : SimpleGraph (Fin 0)) ≃g G :=
    { toFun := fun x ↦ x.elim0
      invFun := fun x ↦ (IsEmpty.false x).elim
      left_inv := fun x ↦ x.elim0
      right_inv := fun x ↦ (IsEmpty.false x).elim
      map_rel_iff' := fun {a _} ↦ a.elim0 }
  exact (ψ.satisfies_iso_iff e).mp h0

private lemma treewidth_eq_zero_of_isEmpty {V : Type*} [Finite V] [IsEmpty V] (G : SimpleGraph V) :
    G.treewidth = 0 := by
  have hbot : G = ⊥ := by ext x _; exact (IsEmpty.false x).elim
  rw [hbot]; exact treewidth_bot

private lemma isTwPsiSolution_of_inducedPacking_aux {r : ℕ} {ψ : CMSO2Sentence}
    (hψ : ψ.IsHereditary) (h0 : ψ.Satisfies (⊥ : SimpleGraph (Fin 0))) :
    ∀ (k : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = k →
      (∀ C : G.ConnectedComponent, twPsiClass r ψ (G.induce C.supp)) →
      twPsiClass r ψ G := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro V _ G hk hcomp
    classical
    by_cases hempty : IsEmpty V
    · exact ⟨by rw [treewidth_eq_zero_of_isEmpty G]; exact Nat.zero_le r,
        satisfies_of_empty_type G h0⟩
    · rw [not_isEmpty_iff] at hempty
      obtain ⟨v₀⟩ := hempty
      let C₀ := G.connectedComponentMk v₀
      let G₁ := G.induce C₀.supp
      let G₂ := G.induce C₀.suppᶜ
      have hG₁ : twPsiClass r ψ G₁ := hcomp C₀
      have hcard₂ : Fintype.card ↥C₀.suppᶜ < k := by
        have hlt : (Finset.univ.filter fun x : V ↦ x ∉ C₀.supp).card < Fintype.card V := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun h ↦ ?_⟩
          have hv₀ : v₀ ∈ Finset.univ.filter fun x : V ↦ x ∉ C₀.supp :=
            h.symm ▸ Finset.mem_univ v₀
          exact (Finset.mem_filter.mp hv₀).2 rfl
        have heq : Fintype.card ↥C₀.suppᶜ = (Finset.univ.filter fun x : V ↦ x ∉ C₀.supp).card := by
          simp [Fintype.card_subtype]
        omega
      have hG₂ : twPsiClass r ψ G₂ := by
        apply ih (Fintype.card ↥C₀.suppᶜ) hcard₂ ↥C₀.suppᶜ G₂ rfl
        intro D
        obtain ⟨⟨w₀, hw₀⟩, hD₀⟩ := D.nonempty_supp
        let Cw := G.connectedComponentMk w₀
        have hCw_ne : Cw ≠ C₀ := fun h ↦ hw₀ h
        let eD : G₂.induce D.supp ≃g G.induce Cw.supp :=
          { toFun := fun x ↦ ⟨x.1.1, by
              obtain ⟨p⟩ := ConnectedComponent.exact (hD₀.trans x.2.symm)
              let ι : G₂ →g G := ⟨Subtype.val, fun h ↦ h⟩
              exact (ConnectedComponent.eq.mpr ⟨p.map ι⟩).symm⟩
            invFun := fun y ↦
              have hy_notC₀ : y.1 ∉ C₀.supp := fun h ↦ hCw_ne (y.2.symm.trans h)
              ⟨⟨y.1, hy_notC₀⟩, by
                obtain ⟨p⟩ := ConnectedComponent.exact y.2.symm
                have hsub : ∀ z ∈ p.support, z ∉ C₀.supp := fun z hz hC ↦
                  hCw_ne ((ConnectedComponent.eq.mpr ⟨p.takeUntil z hz⟩).trans hC)
                exact (ConnectedComponent.eq.mpr ⟨p.induce C₀.suppᶜ hsub⟩).symm.trans hD₀⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := fun {_ _} ↦ Iff.rfl }
        exact isIsoClosed_iff.mp (isHereditaryClass_iff.mp (isHereditaryClass_twPsiClass r hψ)).1
          ⟨eD.symm⟩ (hcomp Cw)
      -- `G ≃g G₁ ⊕g G₂`.
      let eSum : G ≃g (G₁ ⊕g G₂) :=
        { toFun := fun x ↦
            if hx : G.connectedComponentMk x = C₀ then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
          invFun := Sum.elim Subtype.val Subtype.val
          left_inv := fun x ↦ by by_cases hx : G.connectedComponentMk x = C₀ <;> simp [hx]
          right_inv := fun x ↦ by
            cases x with
            | inl a =>
              have ha : G.connectedComponentMk a.1 = C₀ := a.2
              simp [ha]
            | inr b =>
              have hb : G.connectedComponentMk b.1 ≠ C₀ := b.2
              simp [hb]
          map_rel_iff' := by
            intro x y
            by_cases hx : G.connectedComponentMk x = C₀ <;>
              by_cases hy : G.connectedComponentMk y = C₀
            · simp [hx, hy, G₁]
            · simp only [Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, SimpleGraph.sum_adj, false_iff]
              intro hxy
              exact hy ((ConnectedComponent.eq.mpr hxy.reachable).symm.trans hx)
            · simp only [Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, SimpleGraph.sum_adj, false_iff]
              intro hxy
              exact hx ((ConnectedComponent.eq.mpr hxy.reachable).trans hy)
            · simp [hx, hy, G₂] }
      have hsum_in : twPsiClass r ψ (G₁ ⊕g G₂) :=
        ⟨treewidth_sum_le hG₁.1 hG₂.1, (CMSO2Sentence.isHereditary_iff.mp hψ).2 G₁ G₂ hG₁.2 hG₂.2⟩
      exact isIsoClosed_iff.mp (isHereditaryClass_iff.mp (isHereditaryClass_twPsiClass r hψ)).1
        ⟨eSum.symm⟩ hsum_in

/-- Whenever `K_0 ⊨ ψ`, induced `twPsiClass r ψ`-packings coincide with `(tw ≤ r, ψ)`-MWIS
solutions. -/
theorem isInducedPacking_twPsiClass_iff {V : Type} [Finite V] {G : SimpleGraph V} {r : ℕ}
    {ψ : CMSO2Sentence} (hψ : ψ.IsHereditary) (h0 : ψ.Satisfies (⊥ : SimpleGraph (Fin 0)))
    (S : Finset V) :
    IsInducedPacking G (twPsiClass r ψ) S ↔ IsTwPsiSolution G r ψ S := by
  have : Fintype V := Fintype.ofFinite V
  constructor
  · intro hpack
    have h := isTwPsiSolution_of_inducedPacking_aux hψ h0 (Fintype.card ↥(S : Set V))
      ↥(S : Set V) (G.induce (S : Set V)) rfl (isInducedPacking_iff.mp hpack)
    exact isTwPsiSolution_iff.mpr ⟨h.2, h.1⟩
  · intro hsol
    obtain ⟨hsat, htw⟩ := isTwPsiSolution_iff.mp hsol
    rw [isInducedPacking_iff]
    intro C
    exact (isHereditaryClass_iff.mp (isHereditaryClass_twPsiClass r hψ)).2
      (G.induce (S : Set V)) C.supp ⟨htw, hsat⟩

/-- Step-counted QPTAS for unweighted `(tw ≤ r, ψ)`-MWIS (`thm:pack`, `main.tex:365-373`). -/
noncomputable def twPsiPackingQPTAS (r s t : ℕ) (ε : ℝ) (hε0 : 0 < ε)
    (ψ : CMSO2Sentence) {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (rep : AdjListRep G) : TimeM ℕ (PackOutcome V s t) := by
  classical
  by_cases h1 : ψ.Satisfies (⊥ : SimpleGraph (Fin 1))
  · exact seqM (hyperfinitePackingQPTAS (twPsiClass r ψ) (isWeaklyHyperfinite_twPsiClass r ψ)
        s t ε hε0 rep) fun out ↦
      match out with
      | .minorModel B => ⟨.minorModel B, 1⟩
      | .packing S => ⟨.solution S, 1⟩
  · by_cases h0 : ψ.Satisfies (⊥ : SimpleGraph (Fin 0))
    · exact ⟨.solution ∅, 1⟩
    · exact ⟨.noSolution, 1⟩

/-- **Theorem 2 (`thm:pack`, `main.tex:365-373, 874-887`)**:
For every integer `r ≥ 0`, positive integers `s, t`, real `ε ∈ (0, 1)`, and hereditary
$\mathsf{CMSO}_2$ sentence `ψ`, there is a quasipolynomial-time algorithm (`twPsiPackingQPTAS`)
that, given any finite graph `G`, returns one of:
* an induced minor model of `s C_t` in `G`,
* a solution `S` to `(tw ≤ r, ψ)`-MWIS of size at least `(1 - ε) * maxTwPsiSize G r ψ`, or
* a verified report that no solution exists. -/
theorem theorem_pack (r s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (ψ : CMSO2Sentence) (hψ : ψ.IsHereditary) :
    ∃ T : ℕ → ℕ, IsQuasipolyBound T ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        (rep : AdjListRep G),
        let res := twPsiPackingQPTAS r s t ε hε0 ψ rep
        res.time ≤ T (Fintype.card V) ∧
        match res.ret with
        | .minorModel B => IsInducedMinorModel (sFoldCycle s t) G B
        | .solution S =>
          IsTwPsiSolution G r ψ S ∧ (1 - ε) * (maxTwPsiSize G r ψ : ℝ) ≤ (S.card : ℝ)
        | .noSolution => ∀ S : Finset V, ¬ IsTwPsiSolution G r ψ S := by
  classical
  have hnot_nonempty : ¬ ψ.Satisfies (⊥ : SimpleGraph (Fin 1)) →
      ∀ (V : Type) [Finite V] (G : SimpleGraph V) (S : Finset V), S.Nonempty →
        ¬ IsTwPsiSolution G r ψ S := by
    intro h1 V _ G S ⟨v, hv⟩ hsol
    obtain ⟨hsat, _⟩ := isTwPsiSolution_iff.mp hsol
    let S₁ : Set ↥(S : Set V) := {⟨v, hv⟩}
    have hsat1 : ψ.Satisfies ((G.induce (S : Set V)).induce S₁) :=
      (CMSO2Sentence.isHereditary_iff.mp hψ).1 _ S₁ hsat
    let e : ((G.induce (S : Set V)).induce S₁) ≃g (⊥ : SimpleGraph (Fin 1)) :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ ⟨⟨v, hv⟩, rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext hx.symm
        right_inv := fun i ↦ Fin.ext (by omega)
        map_rel_iff' := by
          intro a b
          have ha : a.1 = ⟨v, hv⟩ := a.2
          have hb : b.1 = ⟨v, hv⟩ := b.2
          constructor
          · intro h; simp at h
          · intro h; change G.Adj a.1.1 b.1.1 at h
            rw [ha, hb] at h; exact G.loopless.irrefl v h }
    exact h1 ((ψ.satisfies_iso_iff e).mp hsat1)
  by_cases h1 : ψ.Satisfies (⊥ : SimpleGraph (Fin 1))
  · have h0 : ψ.Satisfies (⊥ : SimpleGraph (Fin 0)) := by
      have hsat_emp := (CMSO2Sentence.isHereditary_iff.mp hψ).1
        (⊥ : SimpleGraph (Fin 1)) (∅ : Set (Fin 1)) h1
      let e0 : ((⊥ : SimpleGraph (Fin 1)).induce (∅ : Set (Fin 1))) ≃g (⊥ : SimpleGraph (Fin 0)) :=
        { toFun := fun x ↦ x.2.elim
          invFun := fun x ↦ x.elim0
          left_inv := fun x ↦ x.2.elim
          right_inv := fun x ↦ x.elim0
          map_rel_iff' := fun {a _} ↦ a.2.elim }
      exact (ψ.satisfies_iso_iff e0).mp hsat_emp
    obtain ⟨T₀, hT₀_qp, hT₀_spec⟩ := theorem_hyperfinite (twPsiClass r ψ)
      (isHereditaryClass_twPsiClass r hψ) (isWeaklyHyperfinite_twPsiClass r ψ)
      s t hs ht ε hε0 hε1
    obtain ⟨T, hT_qp, hT_bound⟩ := isQuasipolyBound_comp_poly hT₀_qp 1 1
    refine ⟨T, hT_qp, fun V _ _ G rep ↦ ?_⟩
    have hhyp := hT₀_spec V G rep
    obtain ⟨htime, hret⟩ := hhyp
    have hmax_eq : maxTwPsiSize G r ψ = maxPackingSize G (twPsiClass r ψ) :=
      le_antisymm
        (maxTwPsiSize_le fun S hS ↦
          card_le_maxPackingSize ((isInducedPacking_twPsiClass_iff hψ h0 S).mpr hS))
        (maxPackingSize_le fun S hS ↦
          card_le_maxTwPsiSize ((isInducedPacking_twPsiClass_iff hψ h0 S).mp hS))
    have ht_le : (hyperfinitePackingQPTAS (twPsiClass r ψ) (isWeaklyHyperfinite_twPsiClass r ψ)
        s t ε hε0 rep).time + 1 ≤ T (Fintype.card V) := by
      have h1_le : 1 ≤ 1 * (Fintype.card V + 2) ^ 1 := by simp only [pow_one, one_mul]; omega
      have hcard_le : Fintype.card V ≤ (Fintype.card V + 1) ^ 1 := by simp only [pow_one]; omega
      have hb := hT_bound (Fintype.card V) (Fintype.card V) hcard_le
      omega
    dsimp only [twPsiPackingQPTAS]
    simp only [h1, ↓reduceDIte, seqM_ret, seqM_time]
    cases hout : (hyperfinitePackingQPTAS (twPsiClass r ψ) (isWeaklyHyperfinite_twPsiClass r ψ)
        s t ε hε0 rep).ret with
    | minorModel B =>
      rw [hout] at hret
      exact ⟨ht_le, hret⟩
    | packing S =>
      rw [hout] at hret
      obtain ⟨hpack, happrox⟩ := hret
      refine ⟨ht_le, (isInducedPacking_twPsiClass_iff hψ h0 S).mp hpack, ?_⟩
      rwa [hmax_eq]
  · by_cases h0 : ψ.Satisfies (⊥ : SimpleGraph (Fin 0))
    · refine ⟨fun _ ↦ 1, isQuasipolyBound_iff.mpr
          ⟨1, 0, fun n ↦ Nat.one_le_pow _ _ (by omega)⟩, ?_⟩
      intro V _ _ G rep
      dsimp only [twPsiPackingQPTAS]
      simp only [h1, h0, ↓reduceDIte]
      have hsol0 : IsTwPsiSolution G r ψ ∅ := by
        rw [isTwPsiSolution_iff]
        have : IsEmpty ↥((∅ : Finset V) : Set V) := ⟨fun x ↦ by simpa using x.2⟩
        exact ⟨satisfies_of_empty_type _ h0,
          by rw [treewidth_eq_zero_of_isEmpty]; exact Nat.zero_le r⟩
      have hmax0 : maxTwPsiSize G r ψ = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine maxTwPsiSize_le fun S hS ↦ ?_
        by_cases hne : S.Nonempty
        · exact absurd hS (hnot_nonempty h1 V G S hne)
        · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨le_rfl, hsol0, by simp [hmax0]⟩
    · refine ⟨fun _ ↦ 1, isQuasipolyBound_iff.mpr
          ⟨1, 0, fun n ↦ Nat.one_le_pow _ _ (by omega)⟩, ?_⟩
      intro V _ _ G rep
      dsimp only [twPsiPackingQPTAS]
      simp only [h1, h0, ↓reduceDIte]
      refine ⟨le_rfl, fun S hS ↦ ?_⟩
      by_cases hne : S.Nonempty
      · exact hnot_nonempty h1 V G S hne hS
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hS
        obtain ⟨hsat, _⟩ := isTwPsiSolution_iff.mp hS
        let e0 : (G.induce ((∅ : Finset V) : Set V)) ≃g (⊥ : SimpleGraph (Fin 0)) :=
          { toFun := fun x ↦ absurd (Finset.mem_coe.mp x.2) (Finset.notMem_empty x.1)
            invFun := fun x ↦ x.elim0
            left_inv := fun x ↦ absurd (Finset.mem_coe.mp x.2) (Finset.notMem_empty x.1)
            right_inv := fun x ↦ x.elim0
            map_rel_iff' := fun {a _} ↦
              absurd (Finset.mem_coe.mp a.2) (Finset.notMem_empty a.1) }
        exact h0 ((ψ.satisfies_iso_iff e0).mp hsat)

end Theorem2

/-! ### 5. Concrete Non-Degenerate Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- The $\mathsf{CMSO}_2$ sentence asserting that a graph has no edges (`¬ ∃ e, e = e`). -/
def edgelessSentence : CMSO2Sentence :=
  CMSO2Formula.imp (CMSO2Formula.exE (CMSO2Formula.edgeEq 0 0)) CMSO2Formula.bot

/-- `edgelessSentence` characterizes edgeless graphs (`G = ⊥`). -/
theorem edgelessSentence_satisfies_iff {V : Type*} [Finite V] (G : SimpleGraph V) :
    edgelessSentence.Satisfies G ↔ G = ⊥ := by
  rw [CMSO2Sentence.satisfies_iff, edgelessSentence, CMSO2Formula.eval_imp,
    CMSO2Formula.eval_exE, CMSO2Formula.eval_bot]
  simp only [CMSO2Formula.eval_edgeEq, imp_false, not_exists]
  constructor
  · intro h
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    exact h ⟨s(u, v), huv⟩ trivial
  · rintro rfl ⟨e, he⟩ _
    induction e using Sym2.ind with
    | _ u v => exact he

/-- `edgelessSentence` is a nontrivial hereditary $\mathsf{CMSO}_2$ sentence: it is closed under
induced subgraphs and disjoint unions, holds on `K_1`, and fails on `K_2`. -/
theorem edgelessSentence_hereditary_nontrivial :
    edgelessSentence.IsHereditary ∧
      edgelessSentence.Satisfies (⊥ : SimpleGraph (Fin 1)) ∧
      ¬ edgelessSentence.Satisfies (⊤ : SimpleGraph (Fin 2)) := by
  refine ⟨CMSO2Sentence.isHereditary_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro V _ G S hG
    rw [edgelessSentence_satisfies_iff] at hG ⊢
    subst hG; ext a b; simp
  · intro V W _ _ G₁ G₂ h₁ h₂
    rw [edgelessSentence_satisfies_iff] at h₁ h₂ ⊢
    subst h₁; subst h₂
    ext x y; cases x <;> cases y <;> simp
  · rw [edgelessSentence_satisfies_iff]
  · rw [edgelessSentence_satisfies_iff]
    intro h
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    rw [h] at hadj
    exact hadj

/-- Concrete non-degenerate joint witness for Theorems 1, 2, 3, and 4 on non-trivial graphs
(`cycleGraph 5` with non-uniform positive weights, `sFoldCycle 1 4` in `blobGraph (sFoldCycle 1 4)`,
and `edgelessSentence` on `pathGraph 4`). -/
theorem nonvacuity_witness_all_main_theorems :
    (∃ T : ℕ → ℕ, IsQuasipolyBound T ∧
      let G := cycleGraph 5
      let w : Fin 5 → ℝ := fun i ↦ (i.val + 1 : ℝ)
      let res := mwisQPTAS (AdjListRep.ofGraph G) w 1 4 (by omega) (1 / 2)
      res.time ≤ T 5 ∧
      match res.ret with
      | .minorModel B => IsInducedMinorModel (sFoldCycle 1 4) G B
      | .indepSet I => G.IsIndepSet (I : Set (Fin 5)) ∧ (1 / 2) * maxIndepWeight G w ≤
          vertexSetWeight w I) ∧
    (EveryComponentIsHole (sFoldCycle 1 4) ∧
      IsInducedMinor (sFoldCycle 1 4) (blobGraph (sFoldCycle 1 4))) ∧
    (IsNonemptyClass (twPsiClass 1 edgelessSentence) ∧
      IsHereditaryClass (twPsiClass 1 edgelessSentence) ∧
      IsWeaklyHyperfinite (twPsiClass 1 edgelessSentence) ∧
      IsTwPsiSolution (pathGraph 4) 1 edgelessSentence ({0, 2} : Finset (Fin 4)) ∧
      ¬ IsTwPsiSolution (pathGraph 4) 1 edgelessSentence ({0, 1} : Finset (Fin 4))) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨T, hTqp, hTspec⟩ :=
      theorem_mwis 1 4 le_rfl (by omega) (1 / 2) (by norm_num) (by norm_num)
    have h5 := hTspec (Fin 5) (cycleGraph 5) (AdjListRep.ofGraph (cycleGraph 5))
      (fun i ↦ (i.val + 1 : ℝ)) (fun i ↦ by positivity)
    refine ⟨T, hTqp, ?_⟩
    dsimp only at h5 ⊢
    have hcard5 : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
    rw [hcard5, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h5
    refine ⟨h5.1, ?_⟩
    cases hret : (mwisQPTAS (AdjListRep.ofGraph (cycleGraph 5))
        (fun i : Fin 5 ↦ (i.val + 1 : ℝ)) 1 4 (by omega) (1 / 2)).ret with
    | minorModel B => rw [hret] at h5; exact h5.2
    | indepSet I => rw [hret] at h5; exact h5.2
  · have h4 : EveryComponentIsHole (sFoldCycle 1 4) := everyComponentIsHole_sFoldCycle 1 le_rfl
    refine ⟨h4, (theorem_blob_induced_minor_iff h4).mp
      (isInducedMinor_of_embedding (Embedding.refl (G := sFoldCycle 1 4)))⟩
  · obtain ⟨hher_e, hK1, _⟩ := edgelessSentence_hereditary_nontrivial
    refine ⟨isNonemptyClass_iff.mpr ⟨Fin 1, inferInstance, ⊥, by rw [treewidth_bot]; omega, hK1⟩,
      isHereditaryClass_twPsiClass 1 hher_e, isWeaklyHyperfinite_twPsiClass 1 edgelessSentence,
      ?_, ?_⟩
    · rw [isTwPsiSolution_iff]
      have hbot : (pathGraph 4).induce (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) = ⊥ := by
        ext ⟨a, ha⟩ ⟨b, hb⟩
        simp only [comap_adj, Function.Embedding.coe_subtype, bot_adj, iff_false]
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
      exact ⟨(edgelessSentence_satisfies_iff _).mpr hbot,
        by rw [hbot, treewidth_bot]; omega⟩
    · rw [isTwPsiSolution_iff]
      rintro ⟨hsat, -⟩
      have hbot := (edgelessSentence_satisfies_iff _).mp hsat
      have hadj : ((pathGraph 4).induce (({0, 1} : Finset (Fin 4)) : Set (Fin 4))).Adj
          ⟨0, by simp⟩ ⟨1, by simp⟩ := by
        change (pathGraph 4).Adj 0 1; decide
      rw [hbot] at hadj
      exact hadj

end NonVacuityWitnesses

end Papers.arxiv_2602_18317

end
