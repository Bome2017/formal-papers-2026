module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hidefumi Ohsugi, "Quadratic Gröbner bases
   for cut ideals of cycles and ring graphs", arXiv:2609.11512,
   https://arxiv.org/abs/2609.11512. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11512.GroebnerBasis
public import PaperLib.Combinatorics.SimpleGraph.CutIdeal
public import PaperLib.Combinatorics.SimpleGraph.CutCliqueSum
public import PaperLib.Combinatorics.SimpleGraph.RingGraph

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Quadratic Gröbner Bases for Cut Ideals of Connected Ring Graphs

This module connects the cycle cut ideal $I_{C_n}$ (`cycleCutIdeal K n`) to the graph-theoretic
cut ideal `(SimpleGraph.cycleGraph n).cutIdeal K` for every $n \ge 3$ and deduces the connected
ring-graph result (`cor:ringgraph`) and the disconnected-graph remark (`rem:disconnected`) of
`arXiv:2609.11512v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_11512.hasQuadraticGroebnerBasis_cycleGraph_rootedHeightOneCutIdeal`:
  for every $n \ge 3$ and field $K$, the rooted height-1 cut ideal of `SimpleGraph.cycleGraph n`
  admits a quadratic Gröbner basis.
* `Papers.arxiv_2609_11512.hasQuadraticGroebnerBasis_cutIdeal_of_isRingGraph_connected`:
  for every connected ring graph $G$ with at least one edge and every field $K$, the cut ideal
  `G.cutIdeal K` (indexed by `SimpleGraph.VertexBipartition V`) admits a quadratic Gröbner basis
  (`cor:ringgraph`).
* `Papers.arxiv_2609_11512.exists_cutExponent_eq_of_not_connected`,
  `Papers.arxiv_2609_11512.exists_linear_binomial_mem_cutIdeal_of_not_connected`,
  `Papers.arxiv_2609_11512.not_hasQuadraticGroebnerBasis_cutIdeal_of_not_connected`:
  disconnected graphs on a nonempty vertex set admit two distinct unordered vertex bipartitions
  in `SimpleGraph.VertexBipartition V` with identical cut vectors, hence a nonzero linear binomial
  in `G.cutIdeal K`, and therefore no quadratic Gröbner basis (`rem:disconnected`).
* `Papers.arxiv_2609_11512.diamondGraph_isRingGraph_hasQuadraticGroebnerBasis`:
  joint-satisfiability example on `SimpleGraph.diamondGraph` over $\mathbb{Q}$.

## Source correspondence

* `arXiv:2609.11512v1`, Section 1 (`cor:ringgraph`) and Section 5 (`rem:disconnected`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_11512

open Finset Finsupp MvPolynomial SimpleGraph
open scoped MonomialOrder

/-! ### Cycle edge and rooted-partition parameterization -/

private noncomputable def cycleEdgeEquiv {n : ℕ} (hn : 3 ≤ n) :
    Fin n ≃ (SimpleGraph.cycleGraph n).edgeSet :=
  have : NeZero n := ⟨by omega⟩
  Equiv.ofBijective
    (fun i : Fin n ↦
      ⟨s(i, i + 1), by rw [SimpleGraph.mem_edgeSet]; exact TauCeti.cycleGraph_adj_add_one hn i⟩)
    (by
      constructor
      · intro i j hij
        have hs : s(i, i + 1) = s(j, j + 1) := Subtype.ext_iff.mp hij
        rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact h1
        · exfalso
          have h2' : i + (1 + 1 : Fin n) = i := by
            calc i + (1 + 1 : Fin n) = (i + 1) + 1 := (add_assoc i 1 1).symm
              _ = j + 1 := by rw [h2]
              _ = i := h1.symm
          have hzero : (1 + 1 : Fin n) = 0 := by
            have h := congrArg (fun x : Fin n ↦ -i + x) h2'
            simpa [neg_add_cancel_left] using h
          have hval := congrArg Fin.val hzero
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < n)] at hval
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          have hadj := (SimpleGraph.cycleGraph_adj').mp he
          rcases hadj with huv | hvu
          · have hv : v + 1 = u := by
              apply Fin.ext
              simp only [Fin.val_add, Fin.val_one']
              rw [Nat.mod_eq_of_lt (by omega : 1 < n)]
              have huv' : (n - v.val + u.val) % n = 1 := by simpa [Fin.val_sub] using huv
              have hu_lt := u.isLt; have hv_lt := v.isLt
              by_cases hlt : v.val < u.val
              · have hmod : (n - v.val + u.val) % n = u.val - v.val := by
                  have hsplit : n - v.val + u.val = (u.val - v.val) + n := by omega
                  rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [Nat.mod_eq_of_lt (by omega : v.val + 1 < n)]; omega
              · have hle : n - v.val + u.val ≤ n := by omega
                rcases lt_or_eq_of_le hle with hlt2 | heq2
                · rw [Nat.mod_eq_of_lt hlt2] at huv'
                  have hv1 : v.val + 1 = n := by omega
                  rw [hv1, Nat.mod_self]; omega
                · rw [heq2, Nat.mod_self] at huv'; exact absurd huv' (by decide)
            refine ⟨v, Subtype.ext ?_⟩
            dsimp only
            rw [hv, Sym2.eq_swap]
          · have hu : u + 1 = v := by
              apply Fin.ext
              simp only [Fin.val_add, Fin.val_one']
              rw [Nat.mod_eq_of_lt (by omega : 1 < n)]
              have hvu' : (n - u.val + v.val) % n = 1 := by simpa [Fin.val_sub] using hvu
              have hu_lt := u.isLt; have hv_lt := v.isLt
              by_cases hlt : u.val < v.val
              · have hmod : (n - u.val + v.val) % n = v.val - u.val := by
                  have hsplit : n - u.val + v.val = (v.val - u.val) + n := by omega
                  rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [Nat.mod_eq_of_lt (by omega : u.val + 1 < n)]; omega
              · have hle : n - u.val + v.val ≤ n := by omega
                rcases lt_or_eq_of_le hle with hlt2 | heq2
                · rw [Nat.mod_eq_of_lt hlt2] at hvu'
                  have hu1 : u.val + 1 = n := by omega
                  rw [hu1, Nat.mod_self]; omega
                · rw [heq2, Nat.mod_self] at hvu'; exact absurd hvu' (by decide)
            refine ⟨u, Subtype.ext ?_⟩
            dsimp only
            rw [hu])

private lemma cycleEdgeEquiv_apply_val {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    have : NeZero n := ⟨by omega⟩
    (cycleEdgeEquiv hn i).1 = s(i, i + 1) := rfl

private def cycleTransitionCount {n : ℕ} (hn : 3 ≤ n) (S : Fin n → Bool) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun k ↦
    S ⟨k % n, Nat.mod_lt _ (by omega)⟩ ≠ S ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩).card

private lemma cycleTransitionCount_succ {n : ℕ} (hn : 3 ≤ n) (S : Fin n → Bool) (m : ℕ) :
    cycleTransitionCount hn S (m + 1) =
      cycleTransitionCount hn S m +
        if S ⟨m % n, Nat.mod_lt _ (by omega)⟩ ≠ S ⟨(m + 1) % n, Nat.mod_lt _ (by omega)⟩
        then 1 else 0 := by
  simp only [cycleTransitionCount, Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp

private lemma even_cycleTransitionCount_iff {n : ℕ} (hn : 3 ≤ n)
    (S : SimpleGraph.RootedPartition (Fin n) ⟨0, by omega⟩) (m : ℕ) :
    Even (cycleTransitionCount hn S.1 m) ↔ S.1 ⟨m % n, Nat.mod_lt _ (by omega)⟩ = false := by
  induction m with
  | zero =>
    have h0 : (⟨0 % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ := by
      ext; simp
    rw [h0]; simp [cycleTransitionCount, S.2]
  | succ m ih =>
    rw [cycleTransitionCount_succ]
    split_ifs with hneq
    · rw [Nat.even_add_one, ih]
      cases h1 : S.1 ⟨m % n, Nat.mod_lt _ (by omega)⟩ <;>
        cases h2 : S.1 ⟨(m + 1) % n, Nat.mod_lt _ (by omega)⟩ <;> simp_all
    · push Not at hneq
      rw [add_zero, ih, ← hneq]

private def cyclePartitionToEvenSubset {n : ℕ} (hn : 3 ≤ n)
    (S : SimpleGraph.RootedPartition (Fin n) ⟨0, by omega⟩) : EvenSubset n :=
  have : NeZero n := ⟨by omega⟩
  ⟨Finset.univ.filter fun i : Fin n ↦ S.1 i ≠ S.1 (i + 1), by
    have hn1 : 1 < n := by omega
    have hcard : (Finset.univ.filter fun i : Fin n ↦ S.1 i ≠ S.1 (i + 1)).card =
        cycleTransitionCount hn S.1 n := by
      dsimp only [cycleTransitionCount]
      refine Finset.card_bij (fun (i : Fin n) _ ↦ i.1) (fun i hi ↦ ?_)
        (fun i _ j _ hij ↦ Fin.ext hij) (fun k hk ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨i.2, ?_⟩
        have hi0 : (⟨i.1 % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i := by
          ext; exact Nat.mod_eq_of_lt i.2
        have hi1 : (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i + 1 := by
          ext; simp [Fin.val_add]
        rw [hi0, hi1]; exact hi
      · simp only [Finset.mem_filter, Finset.mem_range] at hk
        refine ⟨⟨k, hk.1⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hk0 : (⟨k % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨k, hk.1⟩ := by
          ext; exact Nat.mod_eq_of_lt hk.1
        have hk1 : (⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨k, hk.1⟩ + 1 := by
          ext; simp [Fin.val_add]
        have hS0 : S.1 ⟨k % n, Nat.mod_lt _ (by omega)⟩ = S.1 ⟨k, hk.1⟩ := congrArg S.1 hk0
        have hS1 : S.1 ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩ = S.1 (⟨k, hk.1⟩ + 1) :=
          congrArg S.1 hk1
        rw [← hS0, ← hS1]
        exact hk.2
    rw [hcard, even_cycleTransitionCount_iff hn S n]
    have hmod : (⟨n % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ := by
      ext; simp
    rw [hmod]; exact S.2⟩

private noncomputable def evenSubsetToCyclePartition {n : ℕ} (hn : 3 ≤ n) (A : EvenSubset n) :
    SimpleGraph.RootedPartition (Fin n) ⟨0, by omega⟩ :=
  ⟨fun i ↦ decide (Odd (prefixCount A.1 i.1)), by simp [prefixCount_def]⟩

private noncomputable def cyclePartitionEquivEvenSubset {n : ℕ} (hn : 3 ≤ n) :
    SimpleGraph.RootedPartition (Fin n) ⟨0, by omega⟩ ≃ EvenSubset n where
  toFun := cyclePartitionToEvenSubset hn
  invFun := evenSubsetToCyclePartition hn
  left_inv S := by
    have : NeZero n := ⟨by omega⟩
    have hn1 : 1 < n := by omega
    apply Subtype.ext; ext i
    have hpre : prefixCount (cyclePartitionToEvenSubset hn S).1 i.1 =
        cycleTransitionCount hn S.1 i.1 := by
      rw [prefixCount_def]
      dsimp only [cycleTransitionCount]
      refine Finset.card_bij (fun (j : Fin n) _ ↦ j.1) (fun j hj ↦ ?_)
        (fun j₁ _ j₂ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
      · simp only [Finset.mem_filter, cyclePartitionToEvenSubset] at hj
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨hj.2, ?_⟩
        have hj0 : (⟨j.1 % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = j := by
          ext; exact Nat.mod_eq_of_lt j.2
        have hj1 : (⟨(j.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = j + 1 := by
          ext; simp [Fin.val_add]
        rw [hj0, hj1]; exact hj.1.2
      · simp only [Finset.mem_filter, Finset.mem_range] at hk
        refine ⟨⟨k, lt_trans hk.1 i.2⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, cyclePartitionToEvenSubset]
        refine ⟨⟨Finset.mem_univ _, ?_⟩, hk.1⟩
        have hk0 : (⟨k % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨k, lt_trans hk.1 i.2⟩ := by
          ext; exact Nat.mod_eq_of_lt (lt_trans hk.1 i.2)
        have hk1 : (⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
            ⟨k, lt_trans hk.1 i.2⟩ + 1 := by
          ext; simp [Fin.val_add]
        have hS0 : S.1 ⟨k % n, Nat.mod_lt _ (by omega)⟩ = S.1 ⟨k, lt_trans hk.1 i.2⟩ :=
          congrArg S.1 hk0
        have hS1 : S.1 ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩ =
            S.1 (⟨k, lt_trans hk.1 i.2⟩ + 1) := congrArg S.1 hk1
        rw [← hS0, ← hS1]
        exact hk.2
    simp only [evenSubsetToCyclePartition, hpre]
    have heven := even_cycleTransitionCount_iff hn S i.1
    have hi0 : (⟨i.1 % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i := by
      ext; exact Nat.mod_eq_of_lt i.2
    rw [hi0] at heven
    by_cases hodd : Odd (cycleTransitionCount hn S.1 i.1)
    · have hnot : ¬ Even (cycleTransitionCount hn S.1 i.1) := Nat.not_even_iff_odd.mpr hodd
      have hSi : S.1 i = true := by
        cases h : S.1 i
        · exact absurd (heven.mpr h) hnot
        · rfl
      simp [hodd, hSi]
    · have hev : Even (cycleTransitionCount hn S.1 i.1) := Nat.not_odd_iff_even.mp hodd
      simp [hodd, heven.mp hev]
  right_inv A := by
    have : NeZero n := ⟨by omega⟩
    have hn1 : 1 < n := by omega
    apply Subtype.ext; ext i
    simp only [cyclePartitionToEvenSubset, evenSubsetToCyclePartition, Finset.mem_filter,
      Finset.mem_univ, true_and, ne_eq, decide_eq_decide]
    by_cases hlast : i.1 + 1 = n
    · have hi1 : (i + 1).1 = 0 := by
        simp [Fin.val_add, hlast]
      have hp0 : prefixCount A.1 0 = 0 := by simp [prefixCount_def]
      rw [hi1, hp0]
      simp only [Nat.not_odd_zero, iff_false]
      have hstep := prefixCount_step A.1 i
      rw [hlast, prefixCount_self] at hstep
      have heven := A.2
      by_cases hiA : i ∈ A.1 <;> simp_all [Nat.even_add_one]
    · have hi1 : (i + 1).1 = i.1 + 1 := by
        have hlt : i.1 + 1 < n := by omega
        simp [Fin.val_add, Nat.mod_eq_of_lt hlt]
      rw [hi1, prefixCount_step A.1 i]
      by_cases hiA : i ∈ A.1 <;> simp [hiA, Nat.odd_add_one, ← Nat.not_even_iff_odd]

/-- For every $n \ge 3$ and field $K$, the rooted height-1 cut ideal of `SimpleGraph.cycleGraph n`
admits a quadratic Gröbner basis, deduced from `hasQuadraticGroebnerBasis_cycleCutIdeal`. -/
theorem hasQuadraticGroebnerBasis_cycleGraph_rootedHeightOneCutIdeal
    (K : Type*) [Field K] (n : ℕ) (hn : 3 ≤ n) :
    MonomialOrder.HasQuadraticGroebnerBasis K
      ((SimpleGraph.cycleGraph n).rootedHeightOneCutIdeal K ⟨0, by omega⟩) := by
  classical
  have : NeZero n := ⟨by omega⟩
  let r₀ : Fin n := ⟨0, by omega⟩
  let eC := cyclePartitionEquivEvenSubset hn
  let eE := cycleEdgeEquiv hn
  obtain ⟨m, G, hG, hdeg⟩ := hasQuadraticGroebnerBasis_cycleCutIdeal K (by omega : 1 ≤ n)
  have hideal :
      (SimpleGraph.cycleGraph n).rootedHeightOneCutIdeal K r₀ =
        Ideal.map (MvPolynomial.rename eC.symm) (cycleCutIdeal K n) := by
    rw [SimpleGraph.rootedHeightOneCutIdeal_def, cycleCutIdeal_eq_toricIdeal,
      TauCeti.toricIdeal_eq_span, TauCeti.toricIdeal_eq_span, Ideal.map_span]
    congr 1; ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    have hinl : ∀ (w : SimpleGraph.RootedPartition (Fin n) r₀ →₀ ℕ) (i : Fin n),
        (Finsupp.linearCombination ℕ
          (fun S ↦ ((SimpleGraph.cycleGraph n).rootedCutExponent r₀ S, Finsupp.single () 1))
          w).1 (eE i) =
        (Finsupp.linearCombination ℕ (cycleCutExponent n) (w.mapDomain eC)) (Sum.inl i) := by
      intro w i; induction w using Finsupp.induction_linear with
      | zero => simp
      | add x y ihx ihy => simp [Finsupp.mapDomain_add, map_add, ihx, ihy]
      | single S k =>
        have hmem : i ∈ (cyclePartitionToEvenSubset hn S).1 ↔ S.1 i ≠ S.1 (i + 1) := by
          simp [cyclePartitionToEvenSubset]
        have hind : SimpleGraph.edgeCutIndicator (eE i).1 S.1 =
            if S.1 i = S.1 (i + 1) then 0 else 1 := rfl
        simp only [Finsupp.linearCombination_single, Prod.smul_fst, Finsupp.smul_apply,
          smul_eq_mul, Finsupp.mapDomain_single, cycleCutExponent_apply_inl,
          SimpleGraph.rootedCutExponent_def, SimpleGraph.cutExponent_apply, hind]
        have heC_S : eC S = cyclePartitionToEvenSubset hn S := rfl
        rw [heC_S]
        by_cases h : S.1 i = S.1 (i + 1)
        · have hnot : i ∉ (cyclePartitionToEvenSubset hn S).1 := fun hm ↦ (hmem.mp hm) h
          simp [h, hnot]
        · have hyes : i ∈ (cyclePartitionToEvenSubset hn S).1 := hmem.mpr h
          simp [h, hyes]
    have hunit : ∀ w : SimpleGraph.RootedPartition (Fin n) r₀ →₀ ℕ,
        (Finsupp.linearCombination ℕ
          (fun S ↦ ((SimpleGraph.cycleGraph n).rootedCutExponent r₀ S, Finsupp.single () 1))
          w).2 () = w.sum (fun _ k ↦ k) := by
      intro w; induction w using Finsupp.induction_linear with
      | zero => simp
      | add x y ihx ihy =>
        simp only [map_add, Prod.snd_add, Finsupp.add_apply]
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ihx, ihy]
      | single S k => simp [Finsupp.linearCombination_single]
    have hsum_A : ∀ (w' : EvenSubset n →₀ ℕ) (i : Fin n),
        (Finsupp.linearCombination ℕ (cycleCutExponent n) w') (Sum.inl i) +
        (Finsupp.linearCombination ℕ (cycleCutExponent n) w') (Sum.inr i) =
        w'.sum (fun _ k ↦ k) := by
      intro w' i; induction w' using Finsupp.induction_linear with
      | zero => simp
      | add x y ihx ihy =>
        simp only [map_add, Finsupp.add_apply]
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ← ihx, ← ihy]; omega
      | single A k =>
        simp only [Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul,
          cycleCutExponent_apply_inl, cycleCutExponent_apply_inr, Finsupp.sum_single_index]
        split_ifs <;> omega
    constructor
    · rintro ⟨u, v, huv, rfl⟩
      refine ⟨monomial (u.mapDomain eC) 1 - monomial (v.mapDomain eC) 1,
        ⟨u.mapDomain eC, v.mapDomain eC, ?_, rfl⟩, ?_⟩
      · ext x; rcases x with i | i
        · rw [← hinl u i, ← hinl v i, huv]
        · have hu1 := hsum_A (u.mapDomain eC) i
          have hv1 := hsum_A (v.mapDomain eC) i
          have hdeg : (u.mapDomain eC).sum (fun _ k ↦ k) = (v.mapDomain eC).sum (fun _ k ↦ k) := by
            rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
              Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
              ← hunit u, ← hunit v, huv]
          have hinl_eq :
              (Finsupp.linearCombination ℕ (cycleCutExponent n) (u.mapDomain eC)) (Sum.inl i) =
              (Finsupp.linearCombination ℕ (cycleCutExponent n) (v.mapDomain eC)) (Sum.inl i) := by
            rw [← hinl u i, ← hinl v i, huv]
          omega
      · simp only [map_sub, rename_monomial, ← Finsupp.mapDomain_comp, eC.symm_comp_self,
          Finsupp.mapDomain_id]
    · rintro ⟨_, ⟨u', v', huv', rfl⟩, rfl⟩
      refine ⟨u'.mapDomain eC.symm, v'.mapDomain eC.symm, ?_, ?_⟩
      · refine Prod.ext (Finsupp.ext fun e ↦ ?_) (Finsupp.ext fun _ ↦ ?_)
        · obtain ⟨i, rfl⟩ := eE.surjective e
          rw [hinl (u'.mapDomain eC.symm) i, hinl (v'.mapDomain eC.symm) i,
            ← Finsupp.mapDomain_comp, eC.self_comp_symm, Finsupp.mapDomain_id,
            ← Finsupp.mapDomain_comp, eC.self_comp_symm, Finsupp.mapDomain_id, huv']
        · rw [hunit, hunit,
            Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            ← hsum_A u' ⟨0, by omega⟩, ← hsum_A v' ⟨0, by omega⟩, huv']
      · simp only [map_sub, rename_monomial]
  let m' : MonomialOrder (SimpleGraph.RootedPartition (Fin n) r₀) :=
    { syn := m.syn
      isOrderedAddMonoid_syn := m.isOrderedAddMonoid_syn
      toSyn := (Finsupp.domCongr eC).trans m.toSyn
      toSyn_monotone := fun _ _ h ↦ m.toSyn_monotone (fun A ↦ h (eC.symm A)) }
  have hcoeff_ren : ∀ (p : MvPolynomial (EvenSubset n) K) (v : RootedPartition (Fin n) r₀ →₀ ℕ),
      (MvPolynomial.rename eC.symm p).coeff v = p.coeff (v.mapDomain eC) := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | monomial d a =>
      intro v
      rw [rename_monomial, coeff_monomial, coeff_monomial]
      by_cases hdv : d.mapDomain eC.symm = v
      · subst hdv
        rw [← Finsupp.mapDomain_comp, eC.self_comp_symm, Finsupp.mapDomain_id]
        simp
      · have hne2 : d ≠ v.mapDomain eC := fun h ↦ hdv (by
          rw [h, ← Finsupp.mapDomain_comp, eC.symm_comp_self, Finsupp.mapDomain_id])
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdv,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne2]
    | add p q ihp ihq =>
      intro v
      rw [map_add]
      exact (Finsupp.add_apply _ _ v).trans (congrArg₂ (· + ·) (ihp v) (ihq v))
  have hdeg_ren : ∀ (f : MvPolynomial (EvenSubset n) K) (hf : f ≠ 0),
      m'.degree (MvPolynomial.rename eC.symm f) = (m.degree f).mapDomain eC.symm := by
    intro f hf
    have hf' : MvPolynomial.rename eC.symm f ≠ 0 :=
      fun h ↦ hf ((rename_injective eC.symm eC.symm.injective) (h.trans (map_zero _).symm))
    apply m'.toSyn.injective
    refine le_antisymm (m'.degree_le_iff.2 fun u hu ↦ ?_) (m'.le_degree ?_)
    · rw [MvPolynomial.mem_support_iff, hcoeff_ren] at hu
      have hu' : u.mapDomain eC ∈ f.support := MvPolynomial.mem_support_iff.mpr hu
      have hle : m.toSyn (u.mapDomain eC) ≤ m.toSyn (m.degree f) := m.le_degree hu'
      have h1 : m'.toSyn u = m.toSyn (u.mapDomain eC) := by
        change m.toSyn (u.equivMapDomain eC) = m.toSyn (u.mapDomain eC)
        rw [Finsupp.equivMapDomain_eq_mapDomain]
      have h2 : m'.toSyn ((m.degree f).mapDomain eC.symm) = m.toSyn (m.degree f) := by
        change m.toSyn (((m.degree f).mapDomain eC.symm).equivMapDomain eC) = m.toSyn (m.degree f)
        rw [Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp,
          eC.self_comp_symm, Finsupp.mapDomain_id]
      rw [h1, h2]
      exact hle
    · rw [MvPolynomial.mem_support_iff, hcoeff_ren,
        ← Finsupp.mapDomain_comp, eC.self_comp_symm, Finsupp.mapDomain_id]
      exact MvPolynomial.mem_support_iff.mp (m.degree_mem_support hf)
  have hGB_iff_m := m.isGroebnerBasis_iff_forall_exists_degree_le_degree
    (G := (G : Set (MvPolynomial (EvenSubset n) K))) (I := cycleCutIdeal K n)
    (fun g _ hg0 ↦ (m.leadingCoeff_ne_zero_iff.mpr hg0).isUnit)
  have hGB_iff_m' := m'.isGroebnerBasis_iff_forall_exists_degree_le_degree
    (G := ((G.image (MvPolynomial.rename eC.symm) : Finset _) :
      Set (MvPolynomial (RootedPartition (Fin n) r₀) K)))
    (I := (SimpleGraph.cycleGraph n).rootedHeightOneCutIdeal K r₀)
    (fun g _ hg0 ↦ (m'.leadingCoeff_ne_zero_iff.mpr hg0).isUnit)
  refine ⟨m', G.image (MvPolynomial.rename eC.symm), ?_, ?_⟩
  · rw [hGB_iff_m']
    refine ⟨?_, ?_⟩
    · rw [Finset.coe_image, hideal]
      exact (Set.image_mono (hGB_iff_m.mp hG).1).trans Ideal.subset_span
    intro p hp hp0
    have hp_pre : MvPolynomial.rename eC p ∈ cycleCutIdeal K n := by
      rw [hideal, Ideal.mem_map_iff_of_surjective _ (rename_surjective eC.symm eC.symm.surjective)]
        at hp
      obtain ⟨q, hqI, hq_eq⟩ := hp
      have hqp : MvPolynomial.rename eC p = q := by
        rw [← hq_eq, ← AlgHom.comp_apply, rename_comp_rename, eC.self_comp_symm, rename_id]
        rfl
      rwa [hqp]
    have hp_pre0 : MvPolynomial.rename eC p ≠ 0 :=
      fun h ↦ hp0 ((rename_injective eC eC.injective) (h.trans (map_zero _).symm))
    obtain ⟨g, hgG, hg0, hgle⟩ := (hGB_iff_m.mp hG).2 _ hp_pre hp_pre0
    refine ⟨MvPolynomial.rename eC.symm g,
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨g, Finset.mem_coe.mp hgG, rfl⟩),
      fun h ↦ hg0 ((rename_injective eC.symm eC.symm.injective) (h.trans (map_zero _).symm)), ?_⟩
    have hp_eq : MvPolynomial.rename eC.symm (MvPolynomial.rename eC p) = p := by
      rw [← AlgHom.comp_apply, rename_comp_rename, eC.symm_comp_self, rename_id]; rfl
    rw [hdeg_ren g hg0, ← hp_eq, hdeg_ren _ hp_pre0]
    intro S
    have hmd : ∀ (v : EvenSubset n →₀ ℕ), (v.mapDomain eC.symm) S = v (eC S) := by
      intro v; induction v using Finsupp.induction with
      | zero => simp only [Finsupp.mapDomain_zero, Finsupp.zero_apply]
      | single_add x y w _ _ ih =>
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply,
          Finsupp.add_apply, ih, Finsupp.single_apply, Finsupp.single_apply]
        by_cases hxs : x = eC S
        · subst hxs
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Equiv.symm_apply_apply eC S) h,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · have hne2 : eC.symm x ≠ S := fun h ↦ hxs (by rw [← h, eC.apply_symm_apply])
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne2,
            ite_eq_right_iff.mpr fun h ↦ absurd h hxs]
    rw [hmd, hmd]
    exact hgle (eC S)
  · intro p hp hp0
    rw [Finset.mem_image] at hp
    obtain ⟨g, hgG, rfl⟩ := hp
    have hg0 : g ≠ 0 := fun h ↦ hp0 (by rw [h, map_zero])
    exact (hdeg g hgG hg0).rename_isHomogeneous

/-! ### Cut ideals of connected ring graphs and disconnected graphs -/

/-- If $G$ is a connected ring graph with at least one edge, then its cut ideal $I_G$ admits a
quadratic Gröbner basis over every field $K$. -/
theorem hasQuadraticGroebnerBasis_cutIdeal_of_isRingGraph_connected
    {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.IsRingGraph) (hconn : G.Connected) (hedge : G.edgeSet.Nonempty)
    (K : Type*) [Field K] :
    MonomialOrder.HasQuadraticGroebnerBasis K (G.cutIdeal K) :=
  SimpleGraph.hasQuadraticGroebnerBasis_cutIdeal_of_isRingGraph hG hconn hedge K
    (hasQuadraticGroebnerBasis_cycleGraph_rootedHeightOneCutIdeal K)

/-- If $G$ is a disconnected simple graph on a nonempty vertex set, there exist two distinct
unordered vertex bipartitions in `SimpleGraph.VertexBipartition V` with identical cut vectors. -/
theorem exists_cutExponent_eq_of_not_connected
    {V : Type*} [Nonempty V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hconn : ¬ G.Connected) :
    ∃ p₁ p₂ : SimpleGraph.VertexBipartition V,
      p₁ ≠ p₂ ∧ G.bipartitionCutExponent p₁ = G.bipartitionCutExponent p₂ :=
  G.exists_bipartitionCutExponent_eq_of_not_connected hconn

/-- If $G$ is a disconnected simple graph on a nonempty vertex set, then `G.cutIdeal K` contains a
nonzero linear binomial $X_{p_1} - X_{p_2}$ for distinct unordered vertex bipartitions
$p_1 \ne p_2$. -/
theorem exists_linear_binomial_mem_cutIdeal_of_not_connected
    {V : Type*} [Nonempty V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hconn : ¬ G.Connected) (K : Type*) [CommRing K] [Nontrivial K] :
    ∃ p₁ p₂ : SimpleGraph.VertexBipartition V,
      p₁ ≠ p₂ ∧
      (X p₁ - X p₂ : MvPolynomial (SimpleGraph.VertexBipartition V) K) ≠ 0 ∧
      X p₁ - X p₂ ∈ G.cutIdeal K :=
  G.linear_binomial_mem_cutIdeal_of_not_connected K hconn

/-- If $G$ is a disconnected simple graph on a nonempty vertex set, then `G.cutIdeal K` cannot
admit a quadratic Gröbner basis over any field $K$. -/
theorem not_hasQuadraticGroebnerBasis_cutIdeal_of_not_connected
    {V : Type*} [Nonempty V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hconn : ¬ G.Connected) (K : Type*) [Field K] :
    ¬ MonomialOrder.HasQuadraticGroebnerBasis K (G.cutIdeal K) :=
  G.not_hasQuadraticGroebnerBasis_cutIdeal_of_not_connected K hconn

/-- Concrete joint-satisfiability example: `SimpleGraph.diamondGraph` is a connected ring graph
with a nonempty edge set, and its cut ideal admits a quadratic Gröbner basis over $\mathbb{Q}$. -/
theorem diamondGraph_isRingGraph_hasQuadraticGroebnerBasis :
    SimpleGraph.diamondGraph.IsRingGraph ∧
      SimpleGraph.diamondGraph.Connected ∧
      SimpleGraph.diamondGraph.edgeSet.Nonempty ∧
      MonomialOrder.HasQuadraticGroebnerBasis ℚ (SimpleGraph.diamondGraph.cutIdeal ℚ) := by
  have hring : SimpleGraph.diamondGraph.IsRingGraph := SimpleGraph.isRingGraph_diamondGraph
  have hconn : SimpleGraph.diamondGraph.Connected :=
    SimpleGraph.isConnectedRingGraph_diamondGraph.connected
  have hedge : SimpleGraph.diamondGraph.edgeSet.Nonempty :=
    SimpleGraph.diamondGraph_edgeSet_nonempty
  exact ⟨hring, hconn, hedge,
    hasQuadraticGroebnerBasis_cutIdeal_of_isRingGraph_connected hring hconn hedge ℚ⟩

end Papers.arxiv_2609_11512
