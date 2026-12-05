module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthekeyan Chandrasekaran, Raymond Jiang,
   Krishna Kalathur, "Multi-tier Flexible Graph Connectivity", arXiv:2608.28313,
   https://arxiv.org/abs/2608.28313. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28313.LPSolver

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strength and Integrality Gap of the LP Relaxation (Section 2.3)

Formalizes Section 2.3 of *Multi-tier Flexible Graph Connectivity*
(`arXiv:2608.28313`, `main.tex`, L487-532):

* `IsTwoTierLPFeasible` (`eq:IP2`) and `IsIVLPFeasible` (`eq:IP3`), with
  `isTwoTierLPFeasible_iff_isLPFeasible` verifying `eq:IP2` is `IsLPFeasible` at `k = 2`.
* **Proposition (Section 2.3)** (`main.tex`, L506-515): `2-tier-IP` LP is strictly weaker than
  Ibrahimpur–Végh's `2-tier-IV-IP` LP (`isTwoTierLPFeasible_of_isIVLPFeasible` and
  `exists_strict_gap_twoTier_vs_IV`).
* **Lemma 2.14** (`lem:gap_2`, `main.tex`, L520-532): integrality gap of at least
  `2k(1 - 1/|V|)` for every `k ≥ 1` and `|V| ≥ 2` (`lp_integrality_gap_ge`).
-/

public section

namespace Papers.arxiv_2608_28313

open Finset
open Cslib.WeightedCut

section Section23LPStrength

/-- Feasibility for the explicit `2`-tier LP relaxation `2-tier-IP` (`eq:IP2`, `main.tex`,
L492-496) with safe edge set `S ⊆ E`, unsafe edge set `U = E \ S`, and parameters `(p, q)`. -/
def IsTwoTierLPFeasible {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (S : Finset (Sym2 V)) (p q : ℕ) (x : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1) ∧
    ∀ R : Finset V, IsNonTrivialCut R →
      ∀ J : Finset (Sym2 V), J ⊆ cutEdges G.edgeFinset R →
        posPart ((p : ℝ) - ((J ∩ S).card : ℝ)) *
          posPart (((p + q : ℕ) : ℝ) - (J.card : ℝ)) ≤
          posPart ((p : ℝ) - ((J ∩ S).card : ℝ)) * edgeWeight x (cutEdges G.edgeFinset R \ J) +
            posPart (((p + q : ℕ) : ℝ) - (J.card : ℝ)) *
              edgeWeight x (cutEdges (G.edgeFinset ∩ S) R \ J)

/-- Feasibility for Ibrahimpur–Végh's LP relaxation `2-tier-IV-IP` (`eq:IP3`, `main.tex`,
L499-504) with safe edge set `S ⊆ E`, unsafe edge set `U = E \ S`, and parameters `(p, q)`. -/
def IsIVLPFeasible {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (S : Finset (Sym2 V)) (p q : ℕ) (x : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1) ∧
    ∀ R : Finset V, IsNonTrivialCut R →
      ∀ J : Finset (Sym2 V), J ⊆ cutEdges G.edgeFinset R →
        posPart ((p : ℝ) - ((J ∩ S).card : ℝ)) *
          posPart (((p + q : ℕ) : ℝ) - (J.card : ℝ)) ≤
          posPart ((p : ℝ) - ((J ∩ S).card : ℝ)) * edgeWeight x (cutEdges G.edgeFinset R \ J) +
            posPart ((q : ℝ) - ((J ∩ (G.edgeFinset \ S)).card : ℝ)) *
              edgeWeight x (cutEdges (G.edgeFinset ∩ S) R \ J)

/-- `IsTwoTierLPFeasible` agrees identically with `IsLPFeasible` specialized to `k = 2` with
`T = (S, E)` and `Q = (p, p + q)`. -/
theorem isTwoTierLPFeasible_iff_isLPFeasible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset)
    (p q : ℕ) (x : Sym2 V → ℝ) :
    let T : TierSystem G 2 :=
      { tiers := ![S, G.edgeFinset]
        subset_edges := fun i ↦ by fin_cases i <;> [exact hS; exact Subset.rfl]
        mono := fun {i j} hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all
        top_eq := fun _ ↦ rfl }
    let Q : TierReq 2 :=
      { req := ![p, p + q]
        mono := fun {i j} hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all }
    IsTwoTierLPFeasible G S p q x ↔ IsLPFeasible T Q x := by
  intro T Q
  rw [isLPFeasible_iff]
  unfold IsTwoTierLPFeasible
  refine and_congr Iff.rfl (forall₂_congr fun R _ ↦ forall₂_congr fun J hJR ↦ ?_)
  rw [satisfiesCutConstraint_iff, cutConstraintLHS_eq_sum, cutConstraintRHS_eq_prod]
  have hJE : J ∩ G.edgeFinset = J :=
    Finset.inter_eq_left.mpr (hJR.trans (cutEdges_subset _ _))
  have hT0 : tierCutEdges T G.edgeFinset R 0 = cutEdges (G.edgeFinset ∩ S) R := by
    rw [tierCutEdges_eq_cutEdges_inter, ← cutEdges_inter]
    rfl
  have hT1 : tierCutEdges T G.edgeFinset R 1 = cutEdges G.edgeFinset R := by
    rw [tierCutEdges_eq_cutEdges_inter, ← cutEdges_inter]
    change cutEdges (G.edgeFinset ∩ G.edgeFinset) R = _
    rw [Finset.inter_self]
  rw [Fin.sum_univ_two, Fin.prod_univ_two]
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [he0, he1, Finset.prod_singleton, Finset.prod_singleton, hT0, hT1]
  change posPart ((p : ℝ) - ((J ∩ S).card : ℝ)) *
      posPart (((p + q : ℕ) : ℝ) - (J.card : ℝ)) ≤
      posPart ((p : ℝ) - ((J ∩ S).card : ℝ)) * edgeWeight x (cutEdges G.edgeFinset R \ J) +
        posPart (((p + q : ℕ) : ℝ) - (J.card : ℝ)) *
          edgeWeight x (cutEdges (G.edgeFinset ∩ S) R \ J) ↔
    posPart ((p : ℝ) - ((J ∩ S).card : ℝ)) *
      posPart (((p + q : ℕ) : ℝ) - ((J ∩ G.edgeFinset).card : ℝ)) ≤
      posPart (((p + q : ℕ) : ℝ) - ((J ∩ G.edgeFinset).card : ℝ)) *
        edgeWeight x (cutEdges (G.edgeFinset ∩ S) R \ J) +
      posPart ((p : ℝ) - ((J ∩ S).card : ℝ)) * edgeWeight x (cutEdges G.edgeFinset R \ J)
  rw [hJE, add_comm (posPart ((p : ℝ) - ((J ∩ S).card : ℝ)) * edgeWeight x _)]

/-- **Proposition (Section 2.3, Part 1)** (`main.tex`, L506-513): the LP relaxation of `2-tier-IP`
(`eq:IP2`) is weaker than Ibrahimpur–Végh's LP relaxation (`eq:IP3`): every feasible solution of
`eq:IP3` is feasible for `eq:IP2`. -/
theorem isTwoTierLPFeasible_of_isIVLPFeasible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {S : Finset (Sym2 V)} {p q : ℕ} {x : Sym2 V → ℝ}
    (hx : IsIVLPFeasible G S p q x) :
    IsTwoTierLPFeasible G S p q x := by
  refine ⟨hx.1, fun R hR J hJR ↦ ?_⟩
  have hIV := hx.2 R hR J hJR
  by_cases hp : p ≤ (J ∩ S).card
  · have hp0 : posPart ((p : ℝ) - ((J ∩ S).card : ℝ)) = 0 := by
      apply posPart_eq_zero
      have : (p : ℝ) ≤ ((J ∩ S).card : ℝ) := by exact_mod_cast hp
      linarith
    rw [hp0, zero_mul, zero_mul, zero_add]
    refine mul_nonneg (posPart_nonneg _) (edgeWeight_nonneg fun e he ↦ ?_)
    have heG := Finset.mem_of_mem_inter_left (cutEdges_subset _ _ (Finset.sdiff_subset he))
    exact (hx.1 e heG).1
  · push Not at hp
    have hJsub : J ⊆ G.edgeFinset := hJR.trans (cutEdges_subset _ _)
    have hsplit : J.card = (J ∩ S).card + (J ∩ (G.edgeFinset \ S)).card := by
      have hunion : J = (J ∩ S) ∪ (J ∩ (G.edgeFinset \ S)) := by
        ext e
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun h ↦ by
            by_cases heS : e ∈ S <;> [exact .inl ⟨h, heS⟩; exact .inr ⟨h, hJsub h, heS⟩],
          fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
      have hdisj : Disjoint (J ∩ S) (J ∩ (G.edgeFinset \ S)) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
      conv_lhs => rw [hunion]
      exact Finset.card_union_of_disjoint hdisj
    have hcoeff_le :
        posPart ((q : ℝ) - ((J ∩ (G.edgeFinset \ S)).card : ℝ)) ≤
          posPart (((p + q : ℕ) : ℝ) - (J.card : ℝ)) := by
      have hsub : (q : ℝ) - ((J ∩ (G.edgeFinset \ S)).card : ℝ) ≤
          ((p + q : ℕ) : ℝ) - (J.card : ℝ) := by
        have h1 : (J.card : ℝ) = ((J ∩ S).card : ℝ) + ((J ∩ (G.edgeFinset \ S)).card : ℝ) := by
          exact_mod_cast hsplit
        have h2 : ((J ∩ S).card : ℝ) < (p : ℝ) := by exact_mod_cast hp
        push_cast
        linarith
      exact posPart_mono hsub
    have hw_nonneg : 0 ≤ edgeWeight x (cutEdges (G.edgeFinset ∩ S) R \ J) :=
      edgeWeight_nonneg fun e he ↦
        (hx.1 e (Finset.mem_of_mem_inter_left (cutEdges_subset _ _ (Finset.sdiff_subset he)))).1
    exact hIV.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoeff_le hw_nonneg))

/-- **Proposition (Section 2.3, Part 2)** (`main.tex`, L514-515): on `K_2` with `S = E`,
`p = 1`, `q = 0`, and unit edge cost `c ≡ 1`, `2-tier-IP` LP achieves objective `1/2`, whereas
every feasible solution of `2-tier-IV-IP` LP has objective at least `1` (attained at `x ≡ 1`). -/
theorem exists_strict_gap_twoTier_vs_IV :
    let G : SimpleGraph (Fin 2) := ⊤
    let S : Finset (Sym2 (Fin 2)) := G.edgeFinset
    let c : Sym2 (Fin 2) → ℝ := fun _ ↦ 1
    (∃ x₂ : Sym2 (Fin 2) → ℝ, IsTwoTierLPFeasible G S 1 0 x₂ ∧ lpCost G c x₂ = 1 / 2) ∧
    (∀ x₃ : Sym2 (Fin 2) → ℝ, IsIVLPFeasible G S 1 0 x₃ → 1 ≤ lpCost G c x₃) ∧
    (∃ x₃ : Sym2 (Fin 2) → ℝ, IsIVLPFeasible G S 1 0 x₃ ∧ lpCost G c x₃ = 1) := by
  classical
  let G : SimpleGraph (Fin 2) := ⊤
  let S : Finset (Sym2 (Fin 2)) := G.edgeFinset
  let c : Sym2 (Fin 2) → ℝ := fun _ ↦ 1
  have hE_eq : G.edgeFinset = {s((0 : Fin 2), (1 : Fin 2))} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [G, SimpleGraph.mem_edgeFinset, Finset.mem_singleton, Sym2.eq_iff]
      fin_cases u <;> fin_cases v <;> decide
  have hcut_eq : ∀ R : Finset (Fin 2), IsNonTrivialCut R →
      cutEdges G.edgeFinset R = {s((0 : Fin 2), (1 : Fin 2))} := by
    intro R hR
    have hcard := (isNonTrivialCut_iff_card R).mp hR
    rw [Fintype.card_fin] at hcard
    have hR1 : R = {0} ∨ R = {1} := by
      have h1 : R.card = 1 := by omega
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
      fin_cases u <;> [exact .inl rfl; exact .inr rfl]
    ext e
    simp only [mem_cutEdges, hE_eq, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl, _⟩; rfl
    · rintro rfl
      refine ⟨rfl, ?_⟩
      rw [crossesCut_mk_iff]
      rcases hR1 with rfl | rfl <;> decide
  refine ⟨⟨fun _ ↦ 1 / 2, ?_, ?_⟩, ?_, ⟨fun _ ↦ 1, ?_, ?_⟩⟩
  · refine ⟨fun _ _ ↦ by norm_num, fun R hR J hJR ↦ ?_⟩
    rw [hcut_eq R hR] at hJR ⊢
    rcases Finset.subset_singleton_iff.mp hJR with rfl | rfl
    · have hSinter : G.edgeFinset ∩ S = G.edgeFinset := Finset.inter_self _
      rw [hSinter, hcut_eq R hR]
      simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, sub_zero,
        Finset.sdiff_empty, Nat.add_zero, Nat.cast_one, edgeWeight_eq_sum, Finset.sum_singleton]
      rw [posPart_eq_self (by norm_num)]
      norm_num
    · have hSsub : ({s((0 : Fin 2), (1 : Fin 2))} : Finset (Sym2 (Fin 2))) ∩ S =
          {s((0 : Fin 2), (1 : Fin 2))} := by
        simp [S, hE_eq]
      rw [hSsub, Finset.card_singleton, Nat.cast_one, sub_self, posPart_eq_zero le_rfl,
        zero_mul, zero_mul, zero_add, zero_mul]
  · rw [lpCost_eq_sum, hE_eq, Finset.sum_singleton]
    norm_num [c]
  · intro x₃ hx₃
    have hR0 : IsNonTrivialCut ({(0 : Fin 2)} : Finset (Fin 2)) := by
      rw [isNonTrivialCut_iff_card, Finset.card_singleton, Fintype.card_fin]
      omega
    have hcon := hx₃.2 {0} hR0 ∅ (Finset.empty_subset _)
    rw [hcut_eq {0} hR0] at hcon
    simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, sub_zero,
      Finset.sdiff_empty, Nat.cast_one, posPart_eq_zero le_rfl, zero_mul,
      add_zero, edgeWeight_eq_sum, Finset.sum_singleton] at hcon
    rw [posPart_eq_self (by norm_num)] at hcon
    rw [lpCost_eq_sum, hE_eq, Finset.sum_singleton]
    linarith
  · refine ⟨fun _ _ ↦ by norm_num, fun R hR J hJR ↦ ?_⟩
    rw [hcut_eq R hR] at hJR ⊢
    rcases Finset.subset_singleton_iff.mp hJR with rfl | rfl
    · simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, sub_zero,
        Finset.sdiff_empty, Nat.cast_one, posPart_eq_zero le_rfl, zero_mul,
        add_zero, edgeWeight_eq_sum, Finset.sum_singleton]
      rw [posPart_eq_self (by norm_num)]
    · have hSsub : ({s((0 : Fin 2), (1 : Fin 2))} : Finset (Sym2 (Fin 2))) ∩ S =
          {s((0 : Fin 2), (1 : Fin 2))} := by
        simp [S, hE_eq]
      rw [hSsub, Finset.card_singleton, Nat.cast_one, sub_self, posPart_eq_zero le_rfl,
        zero_mul, zero_mul, zero_add]
      exact mul_nonneg (posPart_nonneg _) (edgeWeight_nonneg fun _ _ ↦ by norm_num)
  · rw [lpCost_eq_sum, hE_eq, Finset.sum_singleton]
    norm_num [c]

/-- Undirected `n`-cycle graph `C_n` on `Fin n` (`n ≥ 3`): `u` and `v` are adjacent iff
`v = u + 1` or `u = v + 1` in `Fin n` (modulo `n`). -/
def cycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma cycleGraph_card_edgeFinset {n : ℕ} [Fintype (cycleGraph n).edgeSet] (hn : 3 ≤ n) :
    (cycleGraph n).edgeFinset.card = n := by
  classical
  let next : Fin n → Fin n := fun i ↦ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let φ : Fin n → Sym2 (Fin n) := fun i ↦ s(i, next i)
  have hmem : ∀ i : Fin n, φ i ∈ (cycleGraph n).edgeFinset := by
    intro i
    rw [SimpleGraph.mem_edgeFinset]
    refine ⟨?_, .inl rfl⟩
    intro h
    have hv := congrArg Fin.val h
    dsimp only [next] at hv
    by_cases hi : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hi] at hv; omega
    · have : i.val + 1 = n := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hinj : Function.Injective φ := by
    intro i j hij
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have hv1 := congrArg Fin.val h1
      have hv2 := congrArg Fin.val h2
      dsimp only [next] at hv1 hv2
      have hi := i.isLt
      have hj := j.isLt
      by_cases hi1 : i.val + 1 < n <;> by_cases hj1 : j.val + 1 < n
      · rw [Nat.mod_eq_of_lt hi1] at hv2
        rw [Nat.mod_eq_of_lt hj1] at hv1
        omega
      · rw [Nat.mod_eq_of_lt hi1] at hv2
        have hjn : j.val + 1 = n := by omega
        rw [hjn, Nat.mod_self] at hv1
        omega
      · have hin : i.val + 1 = n := by omega
        rw [hin, Nat.mod_self] at hv2
        rw [Nat.mod_eq_of_lt hj1] at hv1
        omega
      · have hin : i.val + 1 = n := by omega
        have hjn : j.val + 1 = n := by omega
        rw [hin, Nat.mod_self] at hv2
        rw [hjn, Nat.mod_self] at hv1
        omega
  have hsurj : (cycleGraph n).edgeFinset = Finset.univ.image φ := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨_, h1 | h2⟩
        · refine ⟨u, ?_⟩
          have : next u = v := Fin.ext h1
          simp [φ, this]
        · refine ⟨v, ?_⟩
          have : next v = u := Fin.ext h2
          simp [φ, this, Sym2.eq_swap]
      · rintro ⟨i, hi⟩
        rw [← hi]
        exact SimpleGraph.mem_edgeFinset.mp (hmem i)
  rw [hsurj, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma cycleGraph_two_le_cutEdges {n : ℕ} [Fintype (cycleGraph n).edgeSet] (hn : 3 ≤ n)
    {R : Finset (Fin n)} (hR : IsNonTrivialCut R) :
    2 ≤ (cutEdges (cycleGraph n).edgeFinset R).card := by
  classical
  let next : Fin n → Fin n := fun i ↦ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let φ : Fin n → Sym2 (Fin n) := fun i ↦ s(i, next i)
  have hmem : ∀ i : Fin n, φ i ∈ (cycleGraph n).edgeFinset := by
    intro i
    rw [SimpleGraph.mem_edgeFinset]
    refine ⟨?_, .inl rfl⟩
    intro h
    have hv := congrArg Fin.val h
    dsimp only [next] at hv
    by_cases hi : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hi] at hv; omega
    · have : i.val + 1 = n := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hiter_in : ∀ (u : Fin n) (t : ℕ), u ∈ R → (∀ x ∈ R, next x ∈ R) →
      (⟨(u.val + t) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∈ R := by
    intro u t hu hstep
    induction t with
    | zero => simpa [Nat.mod_eq_of_lt u.isLt] using hu
    | succ t ih =>
      have hnxt := hstep _ ih
      have hval : ((u.val + t) % n + 1) % n = (u.val + (t + 1)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      simpa [next, hval] using hnxt
  have hex_out : ∃ u ∈ R, next u ∉ R := by
    by_contra hall
    push Not at hall
    rcases hR.1 with ⟨u, hu⟩
    apply hR.2
    ext v
    simp only [Finset.mem_univ, iff_true]
    let t := (v.val + n - u.val) % n
    have ht : (u.val + t) % n = v.val := by
      have hu' := u.isLt
      have hv' := v.isLt
      have h1 : (u.val + (v.val + n - u.val) % n) % n = (u.val + (v.val + n - u.val)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have h2 : u.val + (v.val + n - u.val) = v.val + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hv']
    simpa [ht] using hiter_in u t hu hall
  have hex_in : ∃ v ∉ R, next v ∈ R := by
    by_contra hall
    push Not at hall
    have hcomp_ne : (Finset.univ \ R).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hR.2 (Finset.Subset.antisymm (Finset.subset_univ _) hemp)
    rcases hcomp_ne with ⟨v, hv⟩
    have hstep_c : ∀ x ∈ Finset.univ \ R, next x ∈ Finset.univ \ R := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hall x (Finset.mem_sdiff.mp hx).2⟩
    rcases hR.1 with ⟨u, hu⟩
    have hiter_c : ∀ (t : ℕ), (⟨(v.val + t) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∈
        Finset.univ \ R := by
      intro t
      induction t with
      | zero => simpa [Nat.mod_eq_of_lt v.isLt] using hv
      | succ t ih =>
        have hnxt := hstep_c _ ih
        have hval : ((v.val + t) % n + 1) % n = (v.val + (t + 1)) % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        simpa [next, hval] using hnxt
    let t := (u.val + n - v.val) % n
    have ht : (v.val + t) % n = u.val := by
      have hu' := u.isLt
      have hv' := v.isLt
      have h1 : (v.val + (u.val + n - v.val) % n) % n = (v.val + (u.val + n - v.val)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have h2 : v.val + (u.val + n - v.val) = u.val + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hu']
    have hu_in_c : u ∈ Finset.univ \ R := by simpa [ht] using hiter_c t
    exact (Finset.mem_sdiff.mp hu_in_c).2 hu
  rcases hex_out with ⟨u, huR, hunR⟩
  rcases hex_in with ⟨v, hvnR, hvR⟩
  have hne_edge : φ u ≠ φ v := by
    intro hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hvnR (h1 ▸ huR)
    · have hv1 := congrArg Fin.val h1
      have hv2 := congrArg Fin.val h2
      dsimp only [next] at hv1 hv2
      have hu' := u.isLt
      have hv' := v.isLt
      by_cases hu1 : u.val + 1 < n <;> by_cases hv1' : v.val + 1 < n
      · rw [Nat.mod_eq_of_lt hu1] at hv2
        rw [Nat.mod_eq_of_lt hv1'] at hv1
        omega
      · rw [Nat.mod_eq_of_lt hu1] at hv2
        have hvn : v.val + 1 = n := by omega
        rw [hvn, Nat.mod_self] at hv1
        omega
      · have hun : u.val + 1 = n := by omega
        rw [hun, Nat.mod_self] at hv2
        rw [Nat.mod_eq_of_lt hv1'] at hv1
        omega
      · have hun : u.val + 1 = n := by omega
        have hvn : v.val + 1 = n := by omega
        rw [hun, Nat.mod_self] at hv2
        rw [hvn, Nat.mod_self] at hv1
        omega
  have hsub : ({φ u, φ v} : Finset (Sym2 (Fin n))) ⊆ cutEdges (cycleGraph n).edgeFinset R := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact mem_cutEdges.mpr ⟨hmem u, (crossesCut_mk_iff R u (next u)).mpr (.inl ⟨huR, hunR⟩)⟩
    · rw [Finset.mem_singleton.mp he']
      exact mem_cutEdges.mpr ⟨hmem v, (crossesCut_mk_iff R v (next v)).mpr (.inr ⟨hvnR, hvR⟩)⟩
  calc
    2 = ({φ u, φ v} : Finset (Sym2 (Fin n))).card := (Finset.card_pair hne_edge).symm
    _ ≤ (cutEdges (cycleGraph n).edgeFinset R).card := Finset.card_le_card hsub

private lemma reachable_sup_edge_split {V : Type*} (H : SimpleGraph V) {u v x y : V}
    (hreach : (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Reachable x y) :
    H.Reachable x y ∨
      (H.Reachable x u ∧ H.Reachable v y) ∨
      (H.Reachable x v ∧ H.Reachable u y) := by
  rcases hreach with ⟨w⟩
  induction w with
  | nil => exact .inl .rfl
  | @cons a b c hadj _ ihw =>
    rcases hadj with hH | ⟨hEq, _⟩
    · rcases ihw with h0 | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact .inl (hH.reachable.trans h0)
      · exact .inr (.inl ⟨hH.reachable.trans ha, hb⟩)
      · exact .inr (.inr ⟨hH.reachable.trans ha, hb⟩)
    · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ihw with h0 | ⟨_, hb⟩ | ⟨_, hb⟩
        · exact .inr (.inl ⟨.rfl, h0⟩)
        · exact .inr (.inl ⟨.rfl, hb⟩)
        · exact .inl hb
      · rcases ihw with h0 | ⟨_, hb⟩ | ⟨_, hb⟩
        · exact .inr (.inr ⟨.rfl, h0⟩)
        · exact .inl hb
        · exact .inr (.inr ⟨.rfl, hb⟩)

private lemma card_ge_sub_one_of_all_cuts_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset (Sym2 V)}
    (hcut : ∀ R : Finset V, IsNonTrivialCut R → 1 ≤ (cutEdges F R).card) :
    Fintype.card V - 1 ≤ F.card := by
  classical
  rcases lt_or_ge (Fintype.card V) 2 with hV1 | hV2
  · omega
  · have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := hne
    have hconn : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨v₀, fun v ↦ ?_⟩
      by_contra hnr
      let R : Finset V := Finset.univ.filter fun x ↦
        (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable v₀ x
      have hRnt : IsNonTrivialCut R := by
        refine ⟨⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩⟩, fun huniv ↦ ?_⟩
        exact hnr (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ v)).2
      obtain ⟨e, he⟩ := Finset.card_pos.mp (hcut R hRnt)
      rcases mem_cutEdges.mp he with ⟨heF, hcr⟩
      induction e using Sym2.ind with
      | _ a b =>
        rcases (crossesCut_mk_iff R a b).mp hcr with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
          have hadj : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Adj a b := ⟨heF, hab⟩
          exact hb (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans hadj.reachable⟩)
        · have hab : b ≠ a := fun h ↦ ha (h ▸ hb)
          have heF' : s(b, a) ∈ (F : Set (Sym2 V)) := by simpa [Sym2.eq_swap] using heF
          have hadj : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Adj b a := ⟨heF', hab⟩
          exact ha (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.trans hadj.reachable⟩)
    have hcomp_bound : ∀ (S : Finset (Sym2 V)),
        Fintype.card V ≤ Nat.card (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent +
          S.card := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.coe_empty, SimpleGraph.fromEdgeSet_empty, Finset.card_empty, add_zero]
        have e : V ≃ (⊥ : SimpleGraph V).ConnectedComponent :=
          { toFun := (⊥ : SimpleGraph V).connectedComponentMk
            invFun := SimpleGraph.ConnectedComponent.lift id (fun _ _ w _ ↦ by
              cases w with
              | nil => rfl
              | cons hadj _ => exact False.elim hadj)
            left_inv := fun _ ↦ rfl
            right_inv := fun c ↦ by
              induction c using SimpleGraph.ConnectedComponent.ind with
              | h x => rfl }
        rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]
      | @insert e S heS ih =>
        rw [Finset.card_insert_of_notMem heS]
        let H := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
        let H' := SimpleGraph.fromEdgeSet ((insert e S : Finset (Sym2 V)) : Set (Sym2 V))
        have hle : H ≤ H' := SimpleGraph.fromEdgeSet_mono (by simp)
        induction e using Sym2.ind with
        | _ u v =>
          by_cases huv : u = v
          · subst huv
            have hHeq : H' = H := by
              ext a b
              simp only [H', H, SimpleGraph.fromEdgeSet_adj, Finset.coe_insert, Set.mem_insert_iff,
                Finset.mem_coe, Sym2.eq_iff]
              constructor
              · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hmem, hab⟩
                · exact absurd rfl hab
                · exact absurd rfl hab
                · exact ⟨hmem, hab⟩
              · rintro ⟨hmem, hab⟩
                exact ⟨.inr hmem, hab⟩
            change Fintype.card V ≤ Nat.card H'.ConnectedComponent + (S.card + 1)
            rw [hHeq]
            change Fintype.card V ≤ Nat.card H.ConnectedComponent + S.card at ih
            omega
          · have hH'eq : H' = H ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := by
              ext a b
              simp only [H', H, SimpleGraph.fromEdgeSet_adj, SimpleGraph.sup_adj, Finset.coe_insert,
                Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe]
              tauto
            let φ := SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
            let hftH : Fintype H.ConnectedComponent := Fintype.ofFinite _
            let hftH' : Fintype H'.ConnectedComponent := Fintype.ofFinite _
            rw [@Nat.card_eq_fintype_card _ hftH] at ih
            change Fintype.card V ≤ Nat.card H'.ConnectedComponent + (S.card + 1)
            rw [@Nat.card_eq_fintype_card _ hftH']
            have hcard_le : @Fintype.card _ hftH ≤ @Fintype.card _ hftH' + 1 := by
              let cu := H.connectedComponentMk u
              let cv := H.connectedComponentMk v
              have hcard_sub : (hftH.elems.erase cv).card ≤ hftH'.elems.card := by
                refine Finset.card_le_card_of_injOn φ (fun _ _ ↦ hftH'.complete _) ?_
                intro c₁ hc₁ c₂ hc₂ heq
                have h1 : c₁ ≠ cv := (Finset.mem_erase.mp hc₁).1
                have h2 : c₂ ≠ cv := (Finset.mem_erase.mp hc₂).1
                induction c₁ using SimpleGraph.ConnectedComponent.ind with
                | h x =>
                  induction c₂ using SimpleGraph.ConnectedComponent.ind with
                  | h y =>
                    have hreach : H'.Reachable x y := SimpleGraph.ConnectedComponent.exact heq
                    rw [hH'eq] at hreach
                    rcases reachable_sup_edge_split H hreach with hxy | ⟨_, hvy⟩ | ⟨hxv, _⟩
                    · exact SimpleGraph.ConnectedComponent.sound hxy
                    · exact absurd (SimpleGraph.ConnectedComponent.sound hvy.symm) h2
                    · exact absurd (SimpleGraph.ConnectedComponent.sound hxv) h1
              rw [Finset.card_erase_of_mem (hftH.complete cv)] at hcard_sub
              have hpos : 0 < hftH.elems.card := Finset.card_pos.mpr ⟨cv, hftH.complete cv⟩
              change hftH.elems.card ≤ hftH'.elems.card + 1
              omega
            omega
    have huniq : Unique (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent :=
      { default := (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).connectedComponentMk v₀
        uniq := fun c ↦ by
          induction c using SimpleGraph.ConnectedComponent.ind with
          | h x => exact SimpleGraph.ConnectedComponent.sound (hconn x v₀) }
    have h1 : Nat.card (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent = 1 :=
      Nat.card_unique
    have hb := hcomp_bound F
    rw [h1] at hb
    omega

/-- **Lemma 2.14** (`lem:gap_2`, `main.tex`, L520-532): for every `k ≥ 1` and `n ≥ 2`, there
exists a `k`-tier FGC instance on `n` vertices (`C_n` for `n ≥ 3`, `K_2` for `n = 2`) with unit
costs `c ≡ 1`, `T_1 = ⋯ = T_k = E`, `q_1 = ⋯ = q_k = 1`, such that every feasible integral
solution has cost at least `n - 1`, while there is an LP-feasible vector `x` with positive cost
satisfying `2k(1 - 1/n) · lpCost G c x ≤ edgeSetCost c F` for every feasible `F`. -/
theorem lp_integrality_gap_ge {k n : ℕ} (hk : 0 < k) (hn : 2 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : Fintype G.edgeSet)
      (T : TierSystem G k) (Q : TierReq k) (c : Sym2 (Fin n) → ℝ)
      (xLP : Sym2 (Fin n) → ℝ),
      (∀ e ∈ G.edgeFinset, 0 ≤ c e) ∧
      IsTierFGC T Q G.edgeFinset ∧
      IsLPFeasible T Q xLP ∧
      0 < lpCost G c xLP ∧
      ∀ F : Finset (Sym2 (Fin n)), IsTierFGC T Q F →
        (2 * (k : ℝ) * (1 - 1 / (n : ℝ))) * lpCost G c xLP ≤ edgeSetCost c F := by
  classical
  rcases eq_or_lt_of_le hn with rfl | hn3
  · let G : SimpleGraph (Fin 2) := ⊤
    let inst : Fintype G.edgeSet := Fintype.ofFinite _
    let T : TierSystem G k :=
      { tiers := fun _ ↦ G.edgeFinset
        subset_edges := fun _ ↦ Subset.rfl
        mono := fun _ _ _ ↦ Subset.rfl
        top_eq := fun _ ↦ rfl }
    let Q : TierReq k := { req := fun _ ↦ 1, mono := fun _ _ _ ↦ le_rfl }
    let c : Sym2 (Fin 2) → ℝ := fun _ ↦ 1
    let xLP : Sym2 (Fin 2) → ℝ := fun _ ↦ 1 / (k : ℝ)
    have hE_eq : G.edgeFinset = {s((0 : Fin 2), (1 : Fin 2))} := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [G, SimpleGraph.mem_edgeFinset, Finset.mem_singleton, Sym2.eq_iff]
        fin_cases u <;> fin_cases v <;> decide
    have hcut_eq : ∀ R : Finset (Fin 2), IsNonTrivialCut R →
        cutEdges G.edgeFinset R = {s((0 : Fin 2), (1 : Fin 2))} := by
      intro R hR
      have hcard := (isNonTrivialCut_iff_card R).mp hR
      rw [Fintype.card_fin] at hcard
      have hR1 : R = {0} ∨ R = {1} := by
        obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (show R.card = 1 by omega)
        fin_cases u <;> [exact .inl rfl; exact .inr rfl]
      ext e
      simp only [mem_cutEdges, hE_eq, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl, _⟩; rfl
      · rintro rfl
        refine ⟨rfl, (crossesCut_mk_iff R 0 1).mpr ?_⟩
        rcases hR1 with rfl | rfl <;> decide
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    refine ⟨G, inst, T, Q, c, xLP, fun _ _ ↦ by norm_num, ?_, ?_, ?_, ?_⟩
    · rw [isTierFGC_iff]
      refine ⟨Subset.rfl, fun R hR ↦ (isSafeCut_iff).mpr ⟨⟨0, hk⟩, ?_⟩⟩
      have : tierCutEdges T G.edgeFinset R ⟨0, hk⟩ = cutEdges G.edgeFinset R := by
        rw [tierCutEdges_eq_cutEdges_inter]
        exact Finset.inter_eq_left.mpr (cutEdges_subset _ _)
      rw [this, hcut_eq R hR, Finset.card_singleton]
    · rw [isLPFeasible_iff]
      refine ⟨fun _ _ ↦ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) hkpos.le⟩,
        fun R hR J hJR ↦ ?_⟩
      rw [satisfiesCutConstraint_iff]
      by_cases hJemp : J = ∅
      · subst hJemp
        rw [cutConstraintLHS_empty, cutConstraintRHS_empty]
        have hprod1 : tierReqProd Q = 1 := by rw [tierReqProd_eq_prod]; simp [Q]
        have hexcept1 : ∀ i : Fin k, tierReqProdExcept Q i = 1 := fun i ↦ by
          rw [tierReqProdExcept_eq_prod]; simp [Q]
        rw [hprod1]
        have hsum : ∑ i : Fin k, tierReqProdExcept Q i *
            edgeWeight xLP (tierCutEdges T G.edgeFinset R i) = 1 := by
          calc
            _ = ∑ _i : Fin k, (1 : ℝ) / (k : ℝ) := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  have ht : tierCutEdges T G.edgeFinset R i = cutEdges G.edgeFinset R := by
                    rw [tierCutEdges_eq_cutEdges_inter]
                    exact Finset.inter_eq_left.mpr (cutEdges_subset _ _)
                  rw [hexcept1 i, one_mul, ht, hcut_eq R hR, edgeWeight_eq_sum,
                    Finset.sum_singleton]
            _ = 1 := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  field_simp [hkpos.ne']
        linarith
      · have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJemp
        have hJE : J ∩ G.edgeFinset = J :=
          Finset.inter_eq_left.mpr (hJR.trans (cutEdges_subset _ _))
        have hrhs0 : cutConstraintRHS T Q J = 0 := by
          rw [cutConstraintRHS_eq_prod]
          refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) ?_
          dsimp only [Q, T]
          rw [hJE]
          apply posPart_eq_zero
          have : (1 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hJne.card_pos
          push_cast
          linarith
        rw [hrhs0]
        exact cutConstraintLHS_nonneg T Q (fun _ _ ↦ by positivity) R J
    · rw [lpCost_eq_sum, hE_eq, Finset.sum_singleton]
      dsimp only [c, xLP]
      positivity
    · intro F hF
      have hcostLP : lpCost G c xLP = 1 / (k : ℝ) := by
        rw [lpCost_eq_sum, hE_eq, Finset.sum_singleton]
        simp [c, xLP]
      have hFcard : 1 ≤ F.card := by
        have hR0 : IsNonTrivialCut ({(0 : Fin 2)} : Finset (Fin 2)) := by
          rw [isNonTrivialCut_iff_card, Finset.card_singleton, Fintype.card_fin]
          omega
        rcases (isSafeCut_iff).mp (((isTierFGC_iff).mp hF).2 {0} hR0) with ⟨i, hi⟩
        dsimp only [Q] at hi
        have hsub : tierCutEdges T F {0} i ⊆ F := by
          rw [tierCutEdges_eq_cutEdges_inter]
          exact Finset.inter_subset_left.trans (cutEdges_subset _ _)
        exact le_trans hi (Finset.card_le_card hsub)
      have hcostF : (1 : ℝ) ≤ edgeSetCost c F := by
        rw [edgeSetCost_eq_sum]
        simp only [c, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hFcard
      rw [hcostLP]
      have hval : (2 * (k : ℝ) * (1 - 1 / (2 : ℝ))) * (1 / (k : ℝ)) = 1 := by
        field_simp [hkpos.ne']
        ring
      push_cast
      linarith
  · let G : SimpleGraph (Fin n) := cycleGraph n
    let inst : Fintype G.edgeSet := Fintype.ofFinite _
    let T : TierSystem G k :=
      { tiers := fun _ ↦ G.edgeFinset
        subset_edges := fun _ ↦ Subset.rfl
        mono := fun _ _ _ ↦ Subset.rfl
        top_eq := fun _ ↦ rfl }
    let Q : TierReq k := { req := fun _ ↦ 1, mono := fun _ _ _ ↦ le_rfl }
    let c : Sym2 (Fin n) → ℝ := fun _ ↦ 1
    let xLP : Sym2 (Fin n) → ℝ := fun _ ↦ 1 / (2 * (k : ℝ))
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hEcard : G.edgeFinset.card = n := cycleGraph_card_edgeFinset hn3
    refine ⟨G, inst, T, Q, c, xLP, fun _ _ ↦ by norm_num, ?_, ?_, ?_, ?_⟩
    · rw [isTierFGC_iff]
      refine ⟨Subset.rfl, fun R hR ↦ (isSafeCut_iff).mpr ⟨⟨0, hk⟩, ?_⟩⟩
      have ht : tierCutEdges T G.edgeFinset R ⟨0, hk⟩ = cutEdges G.edgeFinset R := by
        rw [tierCutEdges_eq_cutEdges_inter]
        exact Finset.inter_eq_left.mpr (cutEdges_subset _ _)
      rw [ht]
      have h2 := cycleGraph_two_le_cutEdges hn3 hR
      dsimp only [Q, G]
      omega
    · rw [isLPFeasible_iff]
      refine ⟨fun _ _ ↦ ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩,
        fun R hR J hJR ↦ ?_⟩
      rw [satisfiesCutConstraint_iff]
      by_cases hJemp : J = ∅
      · subst hJemp
        rw [cutConstraintLHS_empty, cutConstraintRHS_empty]
        have hprod1 : tierReqProd Q = 1 := by rw [tierReqProd_eq_prod]; simp [Q]
        have hexcept1 : ∀ i : Fin k, tierReqProdExcept Q i = 1 := fun i ↦ by
          rw [tierReqProdExcept_eq_prod]; simp [Q]
        rw [hprod1]
        have hcut2 : (2 : ℝ) ≤ ((cutEdges G.edgeFinset R).card : ℝ) := by
          exact_mod_cast cycleGraph_two_le_cutEdges hn3 hR
        calc
          (1 : ℝ) = (k : ℝ) * (2 * (1 / (2 * (k : ℝ)))) := by field_simp [hkpos.ne']
          _ ≤ (k : ℝ) * (((cutEdges G.edgeFinset R).card : ℝ) * (1 / (2 * (k : ℝ)))) := by
                refine mul_le_mul_of_nonneg_left ?_ hkpos.le
                exact mul_le_mul_of_nonneg_right hcut2 (by positivity)
          _ = ∑ i : Fin k, tierReqProdExcept Q i *
                edgeWeight xLP (tierCutEdges T G.edgeFinset R i) := by
                have hterm : ∀ i : Fin k,
                    tierReqProdExcept Q i * edgeWeight xLP (tierCutEdges T G.edgeFinset R i) =
                      ((cutEdges G.edgeFinset R).card : ℝ) * (1 / (2 * (k : ℝ))) := fun i ↦ by
                  have ht : tierCutEdges T G.edgeFinset R i = cutEdges G.edgeFinset R := by
                    rw [tierCutEdges_eq_cutEdges_inter]
                    exact Finset.inter_eq_left.mpr (cutEdges_subset _ _)
                  rw [hexcept1 i, one_mul, ht, edgeWeight_eq_sum]
                  simp [xLP]
                simp [hterm]
      · have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJemp
        have hJE : J ∩ G.edgeFinset = J :=
          Finset.inter_eq_left.mpr (hJR.trans (cutEdges_subset _ _))
        have hrhs0 : cutConstraintRHS T Q J = 0 := by
          rw [cutConstraintRHS_eq_prod]
          refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) ?_
          dsimp only [Q, T]
          rw [hJE]
          apply posPart_eq_zero
          have : (1 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hJne.card_pos
          push_cast
          linarith
        rw [hrhs0]
        exact cutConstraintLHS_nonneg T Q (fun _ _ ↦ by positivity) R J
    · rw [lpCost_eq_sum]
      simp only [c, xLP, one_mul, Finset.sum_const, nsmul_eq_mul, hEcard]
      positivity
    · intro F hF
      have hcostLP : lpCost G c xLP = (n : ℝ) / (2 * (k : ℝ)) := by
        rw [lpCost_eq_sum]
        simp only [c, xLP, Finset.sum_const, nsmul_eq_mul, hEcard, mul_one_div]
      have hcut1 : ∀ R : Finset (Fin n), IsNonTrivialCut R → 1 ≤ (cutEdges F R).card := by
        intro R hR
        rcases (isSafeCut_iff).mp (((isTierFGC_iff).mp hF).2 R hR) with ⟨i, hi⟩
        dsimp only [Q] at hi
        have hsub : tierCutEdges T F R i ⊆ cutEdges F R := by
          rw [tierCutEdges_eq_cutEdges_inter]
          exact Finset.inter_subset_left
        exact le_trans hi (Finset.card_le_card hsub)
      have hFcard : n - 1 ≤ F.card := by
        simpa [Fintype.card_fin] using card_ge_sub_one_of_all_cuts_nonempty hcut1
      have hcostF : ((n : ℝ) - 1) ≤ edgeSetCost c F := by
        rw [edgeSetCost_eq_sum]
        simp only [c, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcast : ((n - 1 : ℕ) : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hFcard
        rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at hcast
        exact hcast
      rw [hcostLP]
      have hval : (2 * (k : ℝ) * (1 - 1 / (n : ℝ))) * ((n : ℝ) / (2 * (k : ℝ))) = (n : ℝ) - 1 := by
        field_simp [hkpos.ne', hnpos.ne']
      linarith

end Section23LPStrength

end Papers.arxiv_2608_28313
