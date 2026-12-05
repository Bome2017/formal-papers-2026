module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rabinovich, "Decidability of MSO
   Reparameterization over Countable Chains", arXiv:2605.18248,
   https://arxiv.org/abs/2605.18248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18248.Reparameterization
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Polynomial Growth Rate of MSO Point Interpretations (Theorem 5.1)

This module formalizes Section 5 (Theorem 5.1 / `th:growth`) of Alexander Rabinovich,
"Decidability of MSO Reparameterization over Countable Chains" (`arXiv:2605.18248`), proving
that for every MSO-definable class `C = chainClassOf ψ` of countable `k`-chains and every MSO
formula `φ(x_1, ..., x_m)` satisfiable over `C`, the growth function `g_φ(n, C)` satisfies
`g_φ(n, C) = Θ(n^d)` where `d = minReparamDim C φ` is computable.

## Main definitions

- `Papers.arxiv_2605_18248.tupleSet`: `I(S, M) = { a ∈ S^m | M ⊨ φ(a) }`.
- `Papers.arxiv_2605_18248.chainGrowth`: `g_φ(n, M) = max { |I(S, M)| | S ⊆ M, |S| ≤ n }`.
- `Papers.arxiv_2605_18248.classGrowth`: `g_φ(n, C) = max_{M ∈ C} g_φ(n, M)`.
- `Papers.arxiv_2605_18248.IsTheta`: asymptotic equivalence `f(n) = Θ(g(n))`.
- `Papers.arxiv_2605_18248.computeGrowthDegree`: computable growth degree matching
  `minReparamDim (chainClassOf ψ) φ`.

## Main results

- `Papers.arxiv_2605_18248.classGrowth_le_pow`: elementary upper bound `g_φ(n, C) ≤ n^m`.
- `Papers.arxiv_2605_18248.classGrowth_classOf_eq`: reduction of `g_φ(n, chainClassOf ψ)` to
  `g_{φ ∧ ψ}(n, Set.univ)`.
- `Papers.arxiv_2605_18248.classGrowth_upper_of_coordReparam`: upper bound `O(n^d)` from a
  `d`-dimensional coordinate reparameterization.
- `Papers.arxiv_2605_18248.th_growth`: Theorem 5.1 (`th:growth`) for satisfiable `φ` over `C`.
- `Papers.arxiv_2605_18248.th_growth_unsat_counterexample`: Case-1 counterexample showing that
  when `φ` is unsatisfiable over `C`, `g_φ(n, C) = 0 ≠ Θ(n^d)` for every `d ∈ ℕ`.

## References

- A. Rabinovich, *Decidability of MSO Reparameterization over Countable Chains*,
  arXiv:2605.18248 (2026).
-/

public section

namespace Papers.arxiv_2605_18248

/-! ### Growth Function Definitions and Basic Bounds (`main.tex:1076-1090`) -/

/-- `I(S, M) = { a ∈ S^m | M ⊨ φ(a) }` for a finite subset `S ⊆ M` (`main.tex:1076-1079`). -/
@[expose]
def tupleSet {k m : ℕ} (φ : ChainMSOFormula k m 0) (M : CountableChain k)
    (S : Finset M.carrier) : Set (Fin m → M.carrier) :=
  { a | (∀ i : Fin m, a i ∈ S) ∧ φ.Realize M.toChain a Fin.elim0 }

theorem tupleSet_finite {k m : ℕ} (φ : ChainMSOFormula k m 0) (M : CountableChain k)
    (S : Finset M.carrier) : (tupleSet φ M S).Finite := by
  have hSub : tupleSet φ M S ⊆ Set.pi Set.univ (fun _ : Fin m => (S : Set M.carrier)) :=
    fun a ha i _ => ha.1 i
  exact (Set.Finite.pi fun _ => S.finite_toSet).subset hSub

theorem tupleSet_ncard_le_pow {k m : ℕ} (φ : ChainMSOFormula k m 0) (M : CountableChain k)
    (S : Finset M.carrier) : (tupleSet φ M S).ncard ≤ S.card ^ m := by
  classical
  let allS : Finset (Fin m → M.carrier) :=
    (Finset.univ : Finset (Fin m → S)).image (fun f i => (f i).1)
  have hSub : tupleSet φ M S ⊆ (allS : Set (Fin m → M.carrier)) := by
    intro a ha
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨fun i => ⟨a i, ha.1 i⟩, Finset.mem_univ _, rfl⟩
  have hCard : allS.card ≤ S.card ^ m := by
    calc allS.card ≤ (Finset.univ : Finset (Fin m → S)).card := Finset.card_image_le
      _ = Fintype.card (Fin m → S) := Finset.card_univ
      _ = S.card ^ m := by rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  calc (tupleSet φ M S).ncard ≤ (allS : Set (Fin m → M.carrier)).ncard :=
        Set.ncard_le_ncard hSub allS.finite_toSet
    _ = allS.card := Set.ncard_coe_finset allS
    _ ≤ S.card ^ m := hCard

/-- Growth function `g_φ(n, M) = max { |I(S, M)| | S ⊆ M, |S| ≤ n }` (`main.tex:1080-1084`). -/
@[expose]
noncomputable def chainGrowth {k m : ℕ} (φ : ChainMSOFormula k m 0) (n : ℕ)
    (M : CountableChain k) : ℕ :=
  sSup { r : ℕ | ∃ S : Finset M.carrier, S.card ≤ n ∧ (tupleSet φ M S).ncard = r }

theorem chainGrowth_bddAbove {k m : ℕ} (φ : ChainMSOFormula k m 0) (n : ℕ)
    (M : CountableChain k) :
    BddAbove { r : ℕ | ∃ S : Finset M.carrier, S.card ≤ n ∧
      (tupleSet φ M S).ncard = r } := by
  refine ⟨n ^ m, ?_⟩
  rintro r ⟨S, hCard, rfl⟩
  exact le_trans (tupleSet_ncard_le_pow φ M S) (Nat.pow_le_pow_left hCard m)

theorem tupleSet_ncard_le_chainGrowth {k m : ℕ} (φ : ChainMSOFormula k m 0) {n : ℕ}
    (M : CountableChain k) {S : Finset M.carrier} (hS : S.card ≤ n) :
    (tupleSet φ M S).ncard ≤ chainGrowth φ n M :=
  le_csSup (chainGrowth_bddAbove φ n M) ⟨S, hS, rfl⟩

theorem chainGrowth_le_of_forall {k m : ℕ} (φ : ChainMSOFormula k m 0) {n B : ℕ}
    (M : CountableChain k)
    (h : ∀ S : Finset M.carrier, S.card ≤ n → (tupleSet φ M S).ncard ≤ B) :
    chainGrowth φ n M ≤ B := by
  refine csSup_le ⟨(tupleSet φ M ∅).ncard, ∅, Nat.zero_le n, rfl⟩ ?_
  rintro r ⟨S, hS, rfl⟩
  exact h S hS

theorem chainGrowth_le_pow {k m : ℕ} (φ : ChainMSOFormula k m 0) (n : ℕ)
    (M : CountableChain k) :
    chainGrowth φ n M ≤ n ^ m :=
  chainGrowth_le_of_forall φ M fun S hS =>
    le_trans (tupleSet_ncard_le_pow φ M S) (Nat.pow_le_pow_left hS m)

/-- Class growth function `g_φ(n, C) = max_{M ∈ C} g_φ(n, M)` (`main.tex:1086-1089`). -/
@[expose]
noncomputable def classGrowth {k m : ℕ} (φ : ChainMSOFormula k m 0) (n : ℕ)
    (C : Set (CountableChain k)) : ℕ :=
  sSup { r : ℕ | ∃ M ∈ C, chainGrowth φ n M = r }

theorem classGrowth_bddAbove {k m : ℕ} (φ : ChainMSOFormula k m 0) (n : ℕ)
    (C : Set (CountableChain k)) :
    BddAbove { r : ℕ | ∃ M ∈ C, chainGrowth φ n M = r } := by
  refine ⟨n ^ m, ?_⟩
  rintro r ⟨M, _, rfl⟩
  exact chainGrowth_le_pow φ n M

theorem chainGrowth_le_classGrowth {k m : ℕ} (φ : ChainMSOFormula k m 0) (n : ℕ)
    {C : Set (CountableChain k)} {M : CountableChain k} (hM : M ∈ C) :
    chainGrowth φ n M ≤ classGrowth φ n C :=
  le_csSup (classGrowth_bddAbove φ n C) ⟨M, hM, rfl⟩

theorem classGrowth_le_of_forall {k m : ℕ} (φ : ChainMSOFormula k m 0) {n B : ℕ}
    (C : Set (CountableChain k)) (h : ∀ M ∈ C, chainGrowth φ n M ≤ B) :
    classGrowth φ n C ≤ B := by
  by_cases hNe : C.Nonempty
  · obtain ⟨M₀, hM₀⟩ := hNe
    refine csSup_le ⟨chainGrowth φ n M₀, M₀, hM₀, rfl⟩ ?_
    rintro r ⟨M, hM, rfl⟩
    exact h M hM
  · have hEmpty : { r : ℕ | ∃ M ∈ C, chainGrowth φ n M = r } = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨M, hM, _⟩; exact hNe ⟨M, hM⟩
    change sSup { r : ℕ | ∃ M ∈ C, chainGrowth φ n M = r } ≤ B
    rw [hEmpty, csSup_empty]
    exact Nat.zero_le B

theorem classGrowth_le_pow {k m : ℕ} (φ : ChainMSOFormula k m 0) (n : ℕ)
    (C : Set (CountableChain k)) : classGrowth φ n C ≤ n ^ m :=
  classGrowth_le_of_forall φ C fun M _ => chainGrowth_le_pow φ n M

/-- Asymptotic equivalence `f(n) = Θ(g(n))` on `ℕ → ℕ`: there exist positive constants
`c₁, c₂` and a threshold `n₀` such that `g(n) ≤ c₁ * f(n)` and `f(n) ≤ c₂ * g(n)` for
all `n ≥ n₀`. -/
@[expose]
def IsTheta (f g : ℕ → ℕ) : Prop :=
  ∃ (c₁ c₂ n₀ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧
    ∀ n : ℕ, n₀ ≤ n → g n ≤ c₁ * f n ∧ f n ≤ c₂ * g n

/-- Reduction of `g_φ(n, chainClassOf ψ)` to `g_{φ ∧ ψ}(n, Set.univ)`
(`main.tex:1116-1120`). -/
theorem classGrowth_classOf_eq {k m : ℕ} (ψ : ChainMSOSentence k)
    (φ : ChainMSOFormula k m 0) (n : ℕ) :
    classGrowth φ n (chainClassOf ψ) =
      classGrowth (φ.and (ChainMSOFormula.reindex Fin.elim0 Fin.elim0 ψ)) n Set.univ := by
  let φ' := φ.and (ChainMSOFormula.reindex Fin.elim0 Fin.elim0 ψ)
  have hTupleEq : ∀ (M : CountableChain k) (S : Finset M.carrier),
      M ∈ chainClassOf ψ → tupleSet φ' M S = tupleSet φ M S := by
    intro M S hM
    ext a
    simp only [tupleSet, Set.mem_ofPred_eq, φ', ChainMSOFormula.realize_and, realize_sentReindex,
      hM, and_true]
  have hTupleEmpty : ∀ (M : CountableChain k) (S : Finset M.carrier),
      M ∉ chainClassOf ψ → tupleSet φ' M S = ∅ := by
    intro M S hM
    ext a
    constructor
    · rintro ⟨_, hAnd⟩
      exact hM ((realize_sentReindex ψ a).mp (ChainMSOFormula.realize_and.mp hAnd).2)
    · intro h; exact h.elim
  have hCGEq : ∀ (M : CountableChain k), M ∈ chainClassOf ψ →
      chainGrowth φ n M = chainGrowth φ' n M := by
    intro M hM
    simp only [chainGrowth]
    congr 1; ext r; simp only [Set.mem_ofPred_eq]
    exact exists_congr fun S => and_congr Iff.rfl (by rw [hTupleEq M S hM])
  apply le_antisymm
  · apply classGrowth_le_of_forall
    intro M hM
    rw [hCGEq M hM]
    exact chainGrowth_le_classGrowth φ' n (Set.mem_univ M)
  · apply classGrowth_le_of_forall
    intro M _
    by_cases hM : M ∈ chainClassOf ψ
    · rw [← hCGEq M hM]
      exact chainGrowth_le_classGrowth φ n hM
    · have hZero : chainGrowth φ' n M = 0 := by
        apply Nat.eq_zero_of_le_zero
        apply chainGrowth_le_of_forall
        intro S _
        rw [hTupleEmpty M S hM, Set.ncard_empty]
      rw [hZero]
      exact Nat.zero_le _

/-! ### Upper Bound: `g_φ(n) = O(n^d)` (`main.tex:1127-1144`) -/

/-- Upper bound: any `d`-dimensional coordinate reparameterization `G` of `φ` over `C` with
preimage bound `B` gives `g_φ(n, C) ≤ B * n^d` for all `n`. -/
theorem classGrowth_upper_of_coordReparam {k m d : ℕ} {C : Set (CountableChain k)}
    {φ : ChainMSOFormula k m 0} {G : ChainMSOFormula k (m + d) 0}
    (hG : IsCoordReparameterization C φ d G) :
    ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ, classGrowth φ n C ≤ B * n ^ d := by
  classical
  obtain ⟨B₀, hB₀⟩ := hG.1.bounded_preimage
  refine ⟨max 1 B₀, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 B₀), fun n => ?_⟩
  apply classGrowth_le_of_forall
  intro M hM
  apply chainGrowth_le_of_forall
  intro S hS
  let BS : Finset (Fin d → M.carrier) :=
    (Finset.univ : Finset (Fin d → S)).image (fun f j => (f j).1)
  have hBSCard : BS.card ≤ n ^ d := by
    calc BS.card ≤ (Finset.univ : Finset (Fin d → S)).card := Finset.card_image_le
      _ = Fintype.card (Fin d → S) := Finset.card_univ
      _ = S.card ^ d := by rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      _ ≤ n ^ d := Nat.pow_le_pow_left hS d
  have hFinPre : ∀ b : Fin d → M.carrier,
      { a : Fin m → M.carrier | G.Realize M.toChain (Fin.append a b) Fin.elim0 }.Finite :=
    fun b => Set.finite_of_encard_le_coe (hB₀ M hM b)
  let U : Finset (Fin m → M.carrier) := BS.biUnion fun b => (hFinPre b).toFinset
  have hSub : tupleSet φ M S ⊆ (U : Set (Fin m → M.carrier)) := by
    intro a ha
    obtain ⟨b, hb⟩ := (hG.1.same_domain M hM a).mp ha.2
    have hbMem : b ∈ BS := by
      rw [Finset.mem_image]
      have hbS : ∀ j : Fin d, b j ∈ S := fun j => by
        obtain ⟨i, hi⟩ := hG.2 M hM a b hb j
        rw [hi]; exact ha.1 i
      exact ⟨fun j => ⟨b j, hbS j⟩, Finset.mem_univ _, rfl⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨b, hbMem, (hFinPre b).mem_toFinset.mpr hb⟩
  have hEachLe : ∀ b ∈ BS, ((hFinPre b).toFinset).card ≤ B₀ := by
    intro b _
    have hE : (((hFinPre b).toFinset).card : ℕ∞) ≤ B₀ := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
      exact hB₀ M hM b
    exact Nat.cast_le.mp hE
  calc (tupleSet φ M S).ncard
      ≤ (U : Set (Fin m → M.carrier)).ncard := Set.ncard_le_ncard hSub U.finite_toSet
    _ = U.card := Set.ncard_coe_finset U
    _ ≤ ∑ b ∈ BS, ((hFinPre b).toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ BS, B₀ := Finset.sum_le_sum hEachLe
    _ = BS.card * B₀ := by simp
    _ = B₀ * BS.card := Nat.mul_comm _ _
    _ ≤ max 1 B₀ * n ^ d := Nat.mul_le_mul (le_max_right 1 B₀) hBSCard

/-! ### Lower Bound Buffer-Expansion Machinery (`main.tex:1147-1300`) -/

/-- Segment offsets `0, n₀, n₀+n₁, n₀+n₁+n₂, n₀+n₁+n₂+n₃` for a 5-way split of
`Fin C`. -/
private def seg5Off (ns : Fin 5 → ℕ) (s : Fin 5) : ℕ :=
  if s = 0 then 0
  else if s = 1 then ns 0
  else if s = 2 then ns 0 + ns 1
  else if s = 3 then ns 0 + ns 1 + ns 2
  else ns 0 + ns 1 + ns 2 + ns 3

private theorem seg5Off_add_lt {ns : Fin 5 → ℕ} {C : ℕ}
    (hSum : ns 0 + ns 1 + ns 2 + ns 3 + ns 4 = C) (s : Fin 5) (c : Fin (ns s)) :
    seg5Off ns s + c.1 < C := by
  rcases s with ⟨v, hv⟩
  match v with
  | 0 => change 0 + c.1 < C; have : c.1 < ns 0 := c.2; omega
  | 1 => change ns 0 + c.1 < C; have : c.1 < ns 1 := c.2; omega
  | 2 => change ns 0 + ns 1 + c.1 < C; have : c.1 < ns 2 := c.2; omega
  | 3 => change ns 0 + ns 1 + ns 2 + c.1 < C; have : c.1 < ns 3 := c.2; omega
  | 4 => change ns 0 + ns 1 + ns 2 + ns 3 + c.1 < C; have : c.1 < ns 4 := c.2; omega
  | _ + 5 => omega

private theorem seg5Off_lt_of_lt {ns : Fin 5 → ℕ} {s₁ s₂ : Fin 5} (hs : s₁ < s₂)
    (c₁ : Fin (ns s₁)) (c₂ : Fin (ns s₂)) :
    seg5Off ns s₁ + c₁.1 < seg5Off ns s₂ + c₂.1 := by
  rcases s₁ with ⟨v₁, hv₁⟩
  rcases s₂ with ⟨v₂, hv₂⟩
  have hlt : v₁ < v₂ := hs
  match v₁, v₂ with
  | 0, 1 => change 0 + c₁.1 < ns 0 + c₂.1; have : c₁.1 < ns 0 := c₁.2; omega
  | 0, 2 => change 0 + c₁.1 < ns 0 + ns 1 + c₂.1; have : c₁.1 < ns 0 := c₁.2; omega
  | 0, 3 => change 0 + c₁.1 < ns 0 + ns 1 + ns 2 + c₂.1; have : c₁.1 < ns 0 := c₁.2; omega
  | 0, 4 =>
    change 0 + c₁.1 < ns 0 + ns 1 + ns 2 + ns 3 + c₂.1
    have : c₁.1 < ns 0 := c₁.2; omega
  | 1, 2 => change ns 0 + c₁.1 < ns 0 + ns 1 + c₂.1; have : c₁.1 < ns 1 := c₁.2; omega
  | 1, 3 =>
    change ns 0 + c₁.1 < ns 0 + ns 1 + ns 2 + c₂.1
    have : c₁.1 < ns 1 := c₁.2; omega
  | 1, 4 =>
    change ns 0 + c₁.1 < ns 0 + ns 1 + ns 2 + ns 3 + c₂.1
    have : c₁.1 < ns 1 := c₁.2; omega
  | 2, 3 =>
    change ns 0 + ns 1 + c₁.1 < ns 0 + ns 1 + ns 2 + c₂.1
    have : c₁.1 < ns 2 := c₁.2; omega
  | 2, 4 =>
    change ns 0 + ns 1 + c₁.1 < ns 0 + ns 1 + ns 2 + ns 3 + c₂.1
    have : c₁.1 < ns 2 := c₁.2; omega
  | 3, 4 =>
    change ns 0 + ns 1 + ns 2 + c₁.1 < ns 0 + ns 1 + ns 2 + ns 3 + c₂.1
    have : c₁.1 < ns 3 := c₁.2; omega
  | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | _ + 5, _ | _, _ + 5 => omega

/-- Index type for the `(6d + 1)`-piece refinement of `blockChain L U C` splitting each odd
block `(U i)^C` into 5 segments indexed by `Fin 5`. -/
private inductive SplitIdx (d : ℕ) : Type
  | even (j : Fin (d + 1))
  | odd (i : Fin d) (s : Fin 5)
  deriving DecidableEq

private def splitIdxRank {d : ℕ} : SplitIdx d → Fin (6 * d + 1)
  | .even j => ⟨6 * j.1, by omega⟩
  | .odd i s => ⟨6 * i.1 + 1 + s.1, by have := s.2; omega⟩

private def splitIdxOfFin {d : ℕ} (x : Fin (6 * d + 1)) : SplitIdx d :=
  if h0 : x.1 % 6 = 0 then .even ⟨x.1 / 6, by omega⟩
  else .odd ⟨x.1 / 6, by omega⟩ ⟨x.1 % 6 - 1, by omega⟩

private theorem splitIdxOfFin_rank {d : ℕ} (b : SplitIdx d) :
    splitIdxOfFin (splitIdxRank b) = b := by
  cases b with
  | even j =>
    dsimp only [splitIdxRank, splitIdxOfFin]
    have h0 : 6 * j.1 % 6 = 0 := by omega
    simp only [h0, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only; omega
  | odd i s =>
    dsimp only [splitIdxRank, splitIdxOfFin]
    have hs := s.2
    have h0 : (6 * i.1 + 1 + s.1) % 6 ≠ 0 := by omega
    simp only [h0, ↓reduceDIte]
    congr 1 <;> (apply Fin.ext; dsimp only; omega)

private theorem splitIdxRank_ofFin {d : ℕ} (x : Fin (6 * d + 1)) :
    splitIdxRank (splitIdxOfFin x) = x := by
  dsimp only [splitIdxOfFin]
  by_cases h0 : x.1 % 6 = 0
  · simp only [h0, ↓reduceDIte, splitIdxRank]
    apply Fin.ext; dsimp only; omega
  · simp only [h0, ↓reduceDIte, splitIdxRank]
    apply Fin.ext; dsimp only; omega

private theorem splitIdxRank_injective {d : ℕ} : Function.Injective (@splitIdxRank d) :=
  Function.LeftInverse.injective splitIdxOfFin_rank

private noncomputable local instance instLinearOrderSplitIdx {d : ℕ} : LinearOrder (SplitIdx d) :=
  LinearOrder.lift' splitIdxRank splitIdxRank_injective

private noncomputable def splitIdxOrderIso (d : ℕ) : SplitIdx d ≃o Fin (6 * d + 1) where
  toFun := splitIdxRank
  invFun := splitIdxOfFin
  left_inv := splitIdxOfFin_rank
  right_inv := splitIdxRank_ofFin
  map_rel_iff' := Iff.rfl

private theorem splitIdx_lt_iff {d : ℕ} (a b : SplitIdx d) :
    a < b ↔ (splitIdxRank a).1 < (splitIdxRank b).1 :=
  Iff.rfl

/-- Reindexing a `Chain.sigmaSum` along an `OrderIso` yields an isomorphic chain. -/
private noncomputable def sigmaSumOrderIsoEquiv {k : ℕ} {ι₁ ι₂ : Type}
    [LinearOrder ι₁] [LinearOrder ι₂] (e : ι₁ ≃o ι₂) (F : ι₂ → Chain.{0} k) :
    ChainEquiv (Chain.sigmaSum (F ∘ e)) (Chain.sigmaSum F) :=
  chainEquivOfStrictMonoSurj
    (fun x => sigmaPt F (e (ofLex x).1) (ofLex x).2)
    (by
      intro x y hxy
      obtain ⟨⟨i₁, a₁⟩, rfl⟩ := toLex.surjective x
      obtain ⟨⟨i₂, a₂⟩, rfl⟩ := toLex.surjective y
      change toLex (⟨e i₁, a₁⟩ : Σ j, (F j).carrier) < toLex ⟨e i₂, a₂⟩
      rcases sigmaLex_toLex_lt_iff.mp hxy with hlt | ⟨rfl, ha⟩
      · exact sigmaLex_toLex_lt_iff.mpr (Or.inl (e.strictMono hlt))
      · exact sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, ha⟩))
    (by
      intro y
      obtain ⟨⟨j, a⟩, rfl⟩ := toLex.surjective y
      refine ⟨sigmaPt (F ∘ e) (e.symm j)
        (congrArg (fun u => (F u).carrier) (e.apply_symm_apply j).symm ▸ a), ?_⟩
      change toLex (⟨e (e.symm j),
        congrArg (fun u => (F u).carrier) (e.apply_symm_apply j).symm ▸ a⟩ :
        Σ u, (F u).carrier) = toLex ⟨j, a⟩
      apply toLex.injective.eq_iff.mp
      exact Sigma.ext (e.apply_symm_apply j) (by
        have hHelp : ∀ {u v : ι₂} (h : u = v) (z : (F v).carrier),
            HEq (congrArg (fun w => (F w).carrier) h.symm ▸ z) z := by
          intro u v h z; subst h; rfl
        exact hHelp (e.apply_symm_apply j) a))
    (by
      intro p x
      obtain ⟨⟨i, a⟩, rfl⟩ := toLex.surjective x
      rfl)

/-- Finite generalized-sum congruence lifted from `Fin (6 * d + 1)` to `SplitIdx d`. -/
private theorem chainType_sigmaSum_splitIdx_congr {k d r t : ℕ}
    (F G : SplitIdx d → Chain.{0} k) (blk : Fin t → SplitIdx d)
    (pF : ∀ s : Fin t, (F (blk s)).carrier)
    (pG : ∀ s : Fin t, (G (blk s)).carrier)
    (hPiece : ∀ (i : SplitIdx d) {m' : ℕ} (f : Fin m' → Fin t)
      (_ : Function.Injective f) (hf : ∀ j : Fin m', blk (f j) = i),
      chainType r (F i) (fun j => hf j ▸ pF (f j)) Fin.elim0 =
      chainType r (G i) (fun j => hf j ▸ pG (f j)) Fin.elim0) :
    chainType r (Chain.sigmaSum F) (fun s => sigmaPt F (blk s) (pF s)) Fin.elim0 =
    chainType r (Chain.sigmaSum G) (fun s => sigmaPt G (blk s) (pG s)) Fin.elim0 := by
  let e := (splitIdxOrderIso d).symm
  let F' : Fin (6 * d + 1) → Chain.{0} k := F ∘ e
  let G' : Fin (6 * d + 1) → Chain.{0} k := G ∘ e
  let blk' : Fin t → Fin (6 * d + 1) := fun s => splitIdxOrderIso d (blk s)
  have hBlkEq : ∀ s : Fin t, e (blk' s) = blk s := fun s =>
    (splitIdxOrderIso d).symm_apply_apply (blk s)
  let pF' : ∀ s : Fin t, (F' (blk' s)).carrier := fun s =>
    congrArg (fun u => (F u).carrier) (hBlkEq s).symm ▸ pF s
  let pG' : ∀ s : Fin t, (G' (blk' s)).carrier := fun s =>
    congrArg (fun u => (G u).carrier) (hBlkEq s).symm ▸ pG s
  have hEqFin :
      chainType r (Chain.sigmaSum F') (fun s => sigmaPt F' (blk' s) (pF' s)) Fin.elim0 =
      chainType r (Chain.sigmaSum G') (fun s => sigmaPt G' (blk' s) (pG' s)) Fin.elim0 := by
    apply chainType_sigmaSum_fin_congr (r := r) F' G' blk' pF' pG'
    intro idx m' f hfInj hfIdx
    have hfSplit : ∀ j : Fin m', blk (f j) = e idx := fun j => by
      rw [← hBlkEq (f j), hfIdx j]
    have hCastEq : ∀ (H : SplitIdx d → Chain.{0} k) (pH : ∀ s : Fin t, (H (blk s)).carrier)
        (j : Fin m'),
        (hfIdx j ▸ (congrArg (fun u => (H u).carrier) (hBlkEq (f j)).symm ▸ pH (f j)) :
          (H (e idx)).carrier) = (hfSplit j ▸ pH (f j)) := by
      intro H pH j
      have hGen : ∀ {u v : SplitIdx d} (h1 : u = v) (h2 : v = u) (z : (H v).carrier),
          (congrArg (fun w => (H w).carrier) h1 ▸
            (congrArg (fun w => (H w).carrier) h2 ▸ z)) = z := by
        intro u v h1 h2 z; subst h1; rfl
      have hIdxE : e (blk' (f j)) = e idx := congrArg e (hfIdx j)
      have hStep : (hfIdx j ▸
          (congrArg (fun u => (H u).carrier) (hBlkEq (f j)).symm ▸ pH (f j)) :
          (H (e idx)).carrier) =
          congrArg (fun u => (H u).carrier) hIdxE ▸
            (congrArg (fun u => (H u).carrier) (hBlkEq (f j)).symm ▸ pH (f j)) := by
        cases hfIdx j; rfl
      rw [hStep]
      have hComp : ∀ {a b c : SplitIdx d} (hab : b = a) (hbc : b = c) (hac : a = c)
          (z : (H a).carrier),
          (congrArg (fun u => (H u).carrier) hbc ▸
            (congrArg (fun u => (H u).carrier) hab.symm ▸ z)) =
          (hac ▸ z) := by
        intro a b c hab hbc hac z; subst hab; subst hbc; rfl
      exact hComp (hBlkEq (f j)) hIdxE (hfSplit j) (pH (f j))
    have h1 : (fun j : Fin m' => (hfIdx j ▸ pF' (f j) : (F (e idx)).carrier)) =
        (fun j : Fin m' => (hfSplit j ▸ pF (f j) : (F (e idx)).carrier)) :=
      funext (hCastEq F pF)
    have h2 : (fun j : Fin m' => (hfIdx j ▸ pG' (f j) : (G (e idx)).carrier)) =
        (fun j : Fin m' => (hfSplit j ▸ pG (f j) : (G (e idx)).carrier)) :=
      funext (hCastEq G pG)
    change chainType r (F (e idx)) (fun j : Fin m' => (hfIdx j ▸ pF' (f j) : (F (e idx)).carrier))
        Fin.elim0 =
      chainType r (G (e idx)) (fun j : Fin m' => (hfIdx j ▸ pG' (f j) : (G (e idx)).carrier))
        Fin.elim0
    rw [h1, h2]
    exact hPiece (e idx) f hfInj hfSplit
  have hLift : ∀ (H : SplitIdx d → Chain.{0} k) (pH : ∀ s : Fin t, (H (blk s)).carrier),
      chainType r (Chain.sigmaSum H) (fun s => sigmaPt H (blk s) (pH s)) Fin.elim0 =
      chainType r (Chain.sigmaSum (H ∘ e))
        (fun s => sigmaPt (H ∘ e) (blk' s)
          (congrArg (fun u => (H u).carrier) (hBlkEq s).symm ▸ pH s)) Fin.elim0 := by
    intro H pH
    let iso := sigmaSumOrderIsoEquiv e H
    have hPt : (fun s => sigmaPt H (blk s) (pH s)) =
        iso.toOrderIso ∘ (fun s => sigmaPt (H ∘ e) (blk' s)
          (congrArg (fun u => (H u).carrier) (hBlkEq s).symm ▸ pH s)) := by
      funext s
      change sigmaPt H (blk s) (pH s) =
        sigmaPt H (e (blk' s)) (congrArg (fun u => (H u).carrier) (hBlkEq s).symm ▸ pH s)
      apply toLex.injective.eq_iff.mp
      exact Sigma.ext (hBlkEq s).symm (by
        have hH : ∀ {u v : SplitIdx d} (h : u = v) (z : (H v).carrier),
            HEq z (congrArg (fun w => (H w).carrier) h.symm ▸ z) := by
          intro u v h z; subst h; rfl
        exact hH (hBlkEq s) (pH s))
    have hV : (Fin.elim0 : Fin 0 → Set (Chain.sigmaSum H).carrier) =
        fun j => iso.toOrderIso '' (Fin.elim0 j) := by funext j; exact j.elim0
    rw [hPt, hV]
    exact chainType_congr iso r _ _
  rw [hLift F pF, hLift G pG]
  exact hEqFin

/-- The `(6d + 1)` chain pieces indexed by `SplitIdx d` with zero dependent casts. -/
private def splitPiece {k d : ℕ} (L : Fin (d + 1) → CountableChain k)
    (U : Fin d → CountableChain k) (ns : Fin d → Fin 5 → ℕ) : SplitIdx d → Chain.{0} k
  | .even j => (L j).toChain
  | .odd i s => (U i).toChain.finPow (ns i s)

/-- Map from `Chain.sigmaSum (splitPiece L U ns)` to `blockChain L U C` with zero casts. -/
private def blockSplitMap {k d C : ℕ}
    (L : Fin (d + 1) → CountableChain k) (U : Fin d → CountableChain k)
    (ns : Fin d → Fin 5 → ℕ)
    (hSum : ∀ i : Fin d, ns i 0 + ns i 1 + ns i 2 + ns i 3 + ns i 4 = C)
    (x : (Chain.sigmaSum (splitPiece L U ns)).carrier) : (blockChain L U C).carrier :=
  match (ofLex x).1, (ofLex x).2 with
  | .even j, a =>
      toLex (⟨BlockIdx.even j, a⟩ : Σ b : BlockIdx d, (blockPiece L U C b).toChain.carrier)
  | .odd i s, p =>
      let c : Fin C := ⟨seg5Off (ns i) s + (ofLex p).1.1, seg5Off_add_lt (hSum i) s (ofLex p).1⟩
      toLex (⟨BlockIdx.odd i, finPowPt (U i).toChain c (ofLex p).2⟩ :
        Σ b : BlockIdx d, (blockPiece L U C b).toChain.carrier)

/-- Explicit `ChainEquiv` identifying `Chain.sigmaSum (splitPiece L U ns)` with
`blockChain L U C`. -/
private noncomputable def blockSplitEquiv {k d C : ℕ}
    (L : Fin (d + 1) → CountableChain k) (U : Fin d → CountableChain k)
    (ns : Fin d → Fin 5 → ℕ)
    (hSum : ∀ i : Fin d, ns i 0 + ns i 1 + ns i 2 + ns i 3 + ns i 4 = C) :
    ChainEquiv (Chain.sigmaSum (splitPiece L U ns)) (blockChain L U C).toChain :=
  chainEquivOfStrictMonoSurj (blockSplitMap L U ns hSum)
    (by
      intro x y hxy
      obtain ⟨⟨b₁, a₁⟩, rfl⟩ := toLex.surjective x
      obtain ⟨⟨b₂, a₂⟩, rfl⟩ := toLex.surjective y
      rcases sigmaLex_toLex_lt_iff.mp hxy with hlt | ⟨rfl, ha⟩
      · cases b₁ with
        | even j₁ =>
          cases b₂ with
          | even j₂ =>
            have hj : j₁.1 < j₂.1 := by
              rw [splitIdx_lt_iff] at hlt; dsimp only [splitIdxRank] at hlt; omega
            exact sigmaLex_toLex_lt_iff.mpr (Or.inl (by rw [blockIdx_even_lt_even]; exact hj))
          | odd i₂ s₂ =>
            have hle : j₁.1 ≤ i₂.1 := by
              rw [splitIdx_lt_iff] at hlt; dsimp only [splitIdxRank] at hlt; omega
            exact sigmaLex_toLex_lt_iff.mpr (Or.inl (by rw [blockIdx_even_lt_odd]; exact hle))
        | odd i₁ s₁ =>
          cases b₂ with
          | even j₂ =>
            have hlt' : i₁.1 < j₂.1 := by
              rw [splitIdx_lt_iff] at hlt; dsimp only [splitIdxRank] at hlt; have := s₁.2; omega
            exact sigmaLex_toLex_lt_iff.mpr (Or.inl (by rw [blockIdx_odd_lt_even]; exact hlt'))
          | odd i₂ s₂ =>
            rw [splitIdx_lt_iff] at hlt; dsimp only [splitIdxRank] at hlt
            by_cases hi : i₁ < i₂
            · exact sigmaLex_toLex_lt_iff.mpr (Or.inl (by rw [blockIdx_odd_lt_odd]; exact hi))
            · have hiEq : i₁ = i₂ := Fin.ext (by have := s₁.2; have := s₂.2; omega)
              subst hiEq
              have hsLt : s₁ < s₂ := Fin.mk_lt_mk.mpr (by omega)
              refine sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, ?_⟩)
              exact sigmaLex_toLex_lt_iff.mpr (Or.inl (Fin.mk_lt_mk.mpr
                (seg5Off_lt_of_lt hsLt (ofLex a₁).1 (ofLex a₂).1)))
      · cases b₁ with
        | even j => exact sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, ha⟩)
        | odd i s =>
          refine sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, ?_⟩)
          rcases sigmaLex_const_lt_iff.mp ha with hc | ⟨hc, hu⟩
          · exact sigmaLex_toLex_lt_iff.mpr (Or.inl (Fin.mk_lt_mk.mpr
              (Nat.add_lt_add_left hc _)))
          · have hEqC : (⟨seg5Off (ns i) s + (ofLex a₁).1.1,
                seg5Off_add_lt (hSum i) s (ofLex a₁).1⟩ : Fin C) =
                ⟨seg5Off (ns i) s + (ofLex a₂).1.1,
                seg5Off_add_lt (hSum i) s (ofLex a₂).1⟩ :=
              Fin.ext (congrArg (seg5Off (ns i) s + ·) (congrArg Fin.val hc))
            exact sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨hEqC, by
              have hCast : ∀ {c₁ c₂ : Fin C} (h : c₁ = c₂) {u v : (U i).carrier},
                  u < v → cast (congrArg (fun _ : Fin C => (U i).carrier) h) u < v := by
                intro c₁ c₂ h u v huv; subst h; exact huv
              exact hCast hEqC hu⟩))
    (by
      intro y
      obtain ⟨⟨b, a⟩, rfl⟩ := toLex.surjective y
      cases b with
      | even j => exact ⟨sigmaPt (splitPiece L U ns) (.even j) a, rfl⟩
      | odd i =>
        obtain ⟨⟨c, u⟩, rfl⟩ := toLex.surjective a
        have hS := hSum i
        have ⟨s, off, hoff⟩ : ∃ (s : Fin 5) (off : Fin (ns i s)),
            seg5Off (ns i) s + off.1 = c.1 := by
          by_cases h0 : c.1 < ns i 0
          · exact ⟨0, ⟨c.1, h0⟩, by simp only [seg5Off, ↓reduceIte]; omega⟩
          · by_cases h1 : c.1 < ns i 0 + ns i 1
            · exact ⟨1, ⟨c.1 - ns i 0, by omega⟩,
                by simp only [seg5Off, Fin.reduceEq, ↓reduceIte]; omega⟩
            · by_cases h2 : c.1 < ns i 0 + ns i 1 + ns i 2
              · exact ⟨2, ⟨c.1 - (ns i 0 + ns i 1), by omega⟩,
                  by simp only [seg5Off, Fin.reduceEq, ↓reduceIte]; omega⟩
              · by_cases h3 : c.1 < ns i 0 + ns i 1 + ns i 2 + ns i 3
                · exact ⟨3, ⟨c.1 - (ns i 0 + ns i 1 + ns i 2), by omega⟩,
                    by simp only [seg5Off, Fin.reduceEq, ↓reduceIte]; omega⟩
                · exact ⟨4, ⟨c.1 - (ns i 0 + ns i 1 + ns i 2 + ns i 3),
                    by have := c.2; omega⟩,
                    by simp only [seg5Off, Fin.reduceEq, ↓reduceIte]; omega⟩
        refine ⟨sigmaPt (splitPiece L U ns) (.odd i s) (finPowPt (U i).toChain off u), ?_⟩
        change toLex (⟨BlockIdx.odd i,
            toLex (⟨⟨seg5Off (ns i) s + off.1, seg5Off_add_lt (hSum i) s off⟩, u⟩ :
              Σ _ : Fin C, (U i).carrier)⟩ :
            Σ b : BlockIdx d, (blockPiece L U C b).toChain.carrier) =
          toLex ⟨BlockIdx.odd i, toLex ⟨c, u⟩⟩
        apply toLex.injective.eq_iff.mp
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply toLex.injective.eq_iff.mp
        exact Sigma.ext (Fin.ext hoff) HEq.rfl)
    (by
      intro p x
      obtain ⟨⟨b, a⟩, rfl⟩ := toLex.surjective x
      cases b <;> rfl)

/-- Extract the copy index `Fin C` of a point `x` in `blockChain L U C` if `x` lies in
`BlockIdx.odd i`, and `none` otherwise. -/
private def oddCopyIdx {k d C : ℕ} {L : Fin (d + 1) → CountableChain k}
    {U : Fin d → CountableChain k} (i : Fin d) (x : (blockChain L U C).carrier) :
    Option (Fin C) :=
  match (ofLex x).1, (ofLex x).2 with
  | .even _, _ => none
  | .odd i', p => if i' = i then some (ofLex p).1 else none

private theorem oddCopyIdx_blockSplitMap_odd {k d C : ℕ}
    {L : Fin (d + 1) → CountableChain k} {U : Fin d → CountableChain k}
    {ns : Fin d → Fin 5 → ℕ}
    (hSum : ∀ i : Fin d, ns i 0 + ns i 1 + ns i 2 + ns i 3 + ns i 4 = C)
    (i : Fin d) (s : Fin 5) (p : ((U i).toChain.finPow (ns i s)).carrier) :
    oddCopyIdx i (blockSplitMap L U ns hSum (sigmaPt (splitPiece L U ns) (.odd i s) p)) =
      some ⟨seg5Off (ns i) s + (ofLex p).1.1, seg5Off_add_lt (hSum i) s (ofLex p).1⟩ := by
  change (if i = i then
    some (⟨seg5Off (ns i) s + (ofLex p).1.1, seg5Off_add_lt (hSum i) s (ofLex p).1⟩ : Fin C)
    else none) = _
  simp only [↓reduceIte]

private theorem oddCopyIdx_blockPt_eq {k d C : ℕ}
    {L : Fin (d + 1) → CountableChain k} {U : Fin d → CountableChain k}
    {u₀ : ∀ i : Fin d, (U i).carrier} {i j : Fin d} {c : Fin C} {c' : Fin C}
    (h : oddCopyIdx i (blockPt L U u₀ C j c) = some c') : c' = c := by
  change (if j = i then some c else none) = some c' at h
  by_cases hij : j = i
  · simp only [hij, ↓reduceIte] at h; exact (Option.some.inj h).symm
  · simp only [hij, ↓reduceIte] at h; cases h

/-- Segment lengths for buffer expansion: `expand = false` gives `B`, and `expand = true`
expands empty buffers `lBuf i` to `1 + ρ i` and `rBuf i` to `1 + (N - ρ i)`, giving `B + N`. -/
private def bufSegLen {d B N : ℕ} (lBuf rBuf : Fin d → Fin B) (ρ : Fin d → Fin N)
    (expand : Bool) (i : Fin d) (s : Fin 5) : ℕ :=
  if s = 0 then (lBuf i).1
  else if s = 1 then if expand then 1 + (ρ i).1 else 1
  else if s = 2 then (rBuf i).1 - (lBuf i).1 - 1
  else if s = 3 then if expand then 1 + (N - (ρ i).1) else 1
  else B - (rBuf i).1 - 1

private theorem bufSegLen_sum_false {d B N : ℕ} (lBuf rBuf : Fin d → Fin B)
    (ρ : Fin d → Fin N)
    (hLR : ∀ i, (lBuf i).1 + 1 < (rBuf i).1) (i : Fin d) :
    bufSegLen lBuf rBuf ρ false i 0 + bufSegLen lBuf rBuf ρ false i 1 +
      bufSegLen lBuf rBuf ρ false i 2 + bufSegLen lBuf rBuf ρ false i 3 +
      bufSegLen lBuf rBuf ρ false i 4 = B := by
  have := hLR i; have := (rBuf i).2
  simp only [bufSegLen, Fin.reduceEq, ↓reduceIte, Bool.false_eq_true]; omega

private theorem bufSegLen_sum_true {d B N : ℕ} (lBuf rBuf : Fin d → Fin B)
    (ρ : Fin d → Fin N)
    (hLR : ∀ i, (lBuf i).1 + 1 < (rBuf i).1) (i : Fin d) :
    bufSegLen lBuf rBuf ρ true i 0 + bufSegLen lBuf rBuf ρ true i 1 +
      bufSegLen lBuf rBuf ρ true i 2 + bufSegLen lBuf rBuf ρ true i 3 +
      bufSegLen lBuf rBuf ρ true i 4 = B + N := by
  have := hLR i; have := (rBuf i).2; have := (ρ i).2
  simp only [bufSegLen, Fin.reduceEq, ↓reduceIte]; omega

private theorem bufSegLen_eq_of_nonBuf {d B N : ℕ} (lBuf rBuf : Fin d → Fin B)
    (ρ : Fin d → Fin N) (i : Fin d) (s : Fin 5) (h1 : s.1 ≠ 1) (h3 : s.1 ≠ 3) :
    bufSegLen lBuf rBuf ρ false i s = bufSegLen lBuf rBuf ρ true i s := by
  fin_cases s <;> first | exact absurd rfl h1 | exact absurd rfl h3 | rfl

/-- Given `a₁ : Fin m → M₁.carrier` in `blockChain L U (2m + 3)`, each block `i` has an empty
left buffer copy `< m + 1` and an empty right buffer copy `> m + 1`. -/
private theorem exists_empty_bufs {k m d : ℕ} {L : Fin (d + 1) → CountableChain k}
    {U : Fin d → CountableChain k}
    (a₁ : Fin m → (blockChain L U (2 * m + 3)).carrier) :
    ∃ (lBuf rBuf : Fin d → Fin (2 * m + 3)),
      (∀ i, (lBuf i).1 < m + 1) ∧
      (∀ i, m + 1 < (rBuf i).1) ∧
      (∀ i s, oddCopyIdx i (a₁ s) ≠ some (lBuf i)) ∧
      (∀ i s, oddCopyIdx i (a₁ s) ≠ some (rBuf i)) := by
  have hL : ∀ i : Fin d, ∃ c : Fin (2 * m + 3), c.1 < m + 1 ∧
      ∀ s : Fin m, oddCopyIdx i (a₁ s) ≠ some c := by
    intro i
    by_contra hAll
    push Not at hAll
    have hEx : ∀ t : Fin (m + 1), ∃ s : Fin m,
        oddCopyIdx i (a₁ s) = some ⟨t.1, by omega⟩ :=
      fun t => hAll ⟨t.1, by omega⟩ t.2
    choose g hg using hEx
    have hgInj : Function.Injective g := fun t₁ t₂ hEq => by
      have h1 := hg t₁; rw [hEq, hg t₂] at h1
      have hVal := congrArg Fin.val (Option.some.inj h1).symm
      exact Fin.ext hVal
    have hle := Fintype.card_le_of_injective g hgInj
    simp only [Fintype.card_fin] at hle; omega
  have hR : ∀ i : Fin d, ∃ c : Fin (2 * m + 3), m + 1 < c.1 ∧
      ∀ s : Fin m, oddCopyIdx i (a₁ s) ≠ some c := by
    intro i
    by_contra hAll
    push Not at hAll
    have hEx : ∀ t : Fin (m + 1), ∃ s : Fin m,
        oddCopyIdx i (a₁ s) = some ⟨m + 2 + t.1, by have := t.2; omega⟩ :=
      fun t => hAll ⟨m + 2 + t.1, by have := t.2; omega⟩ (by dsimp only; omega)
    choose g hg using hEx
    have hgInj : Function.Injective g := fun t₁ t₂ hEq => by
      have h1 := hg t₁; rw [hEq, hg t₂] at h1
      have hVal := congrArg Fin.val (Option.some.inj h1).symm
      exact Fin.ext (by dsimp only at hVal; omega)
    have hle := Fintype.card_le_of_injective g hgInj
    simp only [Fintype.card_fin] at hle; omega
  choose lBuf hlLt hlEmpty using hL
  choose rBuf hrGt hrEmpty using hR
  exact ⟨lBuf, rBuf, hlLt, hrGt, hlEmpty, hrEmpty⟩

/-- Small finite set of copies in `blockChain L U C'` corresponding to a single element
`x ∈ blockChain L U B`. -/
private def elemSetOf {k d B C' : ℕ} {L : Fin (d + 1) → CountableChain k}
    {U : Fin d → CountableChain k} (x : (blockChain L U B).carrier) :
    Finset (blockChain L U C').carrier :=
  match (ofLex x).1, (ofLex x).2 with
  | .even j, l =>
      ({(toLex (⟨BlockIdx.even j, l⟩ :
        Σ b : BlockIdx d, (blockPiece L U C' b).toChain.carrier) :
        (blockChain L U C').carrier)} : Finset (blockChain L U C').carrier)
  | .odd i, p =>
      (Finset.univ : Finset (Fin C')).image fun c' =>
        (toLex (⟨BlockIdx.odd i, finPowPt (U i).toChain c' (ofLex p).2⟩ :
          Σ b : BlockIdx d, (blockPiece L U C' b).toChain.carrier) :
          (blockChain L U C').carrier)

private theorem elemSetOf_card_le {k d B C' : ℕ} {L : Fin (d + 1) → CountableChain k}
    {U : Fin d → CountableChain k} (hC' : 1 ≤ C') (x : (blockChain L U B).carrier) :
    (elemSetOf (C' := C') x).card ≤ C' := by
  dsimp only [elemSetOf]
  split
  · exact le_trans (le_of_eq (Finset.card_singleton _)) hC'
  · exact le_trans Finset.card_image_le (by simp)

/-- Transporting `(a₁, b₁ ∘ π.symm)` from `blockChain L U B` to `blockChain L U (B + N)`
along any shift vector `ρ : Fin d → Fin N`, keeping the `a`-coordinates inside `S_N` and
shifting the `b`-coordinates by `ρ`. -/
private theorem transport_shift_tuple {k m d r N : ℕ}
    {L : Fin (d + 1) → CountableChain k} {U : Fin d → CountableChain k}
    {u₀ : ∀ i : Fin d, (U i).carrier}
    {G : ChainMSOFormula k (m + d) 0} (hGqr : G.qr ≤ r)
    (hUIdemR : ∀ i : Fin d,
      addSentType (chainSentType r (U i).toChain) (chainSentType r (U i).toChain) =
        chainSentType r (U i).toChain)
    {π : Equiv.Perm (Fin d)}
    {a₁ : Fin m → (blockChain L U (2 * m + 3)).carrier}
    (ha₁G : G.Realize (blockChain L U (2 * m + 3)).toChain
      (Fin.append a₁
        ((fun i => blockPt L U u₀ (2 * m + 3) i ⟨m + 1, by omega⟩) ∘ π.symm))
      Fin.elim0)
    {lBuf rBuf : Fin d → Fin (2 * m + 3)}
    (hlLt : ∀ i, (lBuf i).1 < m + 1) (hrGt : ∀ i, m + 1 < (rBuf i).1)
    (hlEmpty : ∀ i s, oddCopyIdx i (a₁ s) ≠ some (lBuf i))
    (hrEmpty : ∀ i s, oddCopyIdx i (a₁ s) ≠ some (rBuf i))
    (ρ : Fin d → Fin N) :
    ∃ aρ : Fin m → (blockChain L U (2 * m + 3 + N)).carrier,
      (∀ s : Fin m, aρ s ∈ elemSetOf (C' := 2 * m + 3 + N) (a₁ s)) ∧
      G.Realize (blockChain L U (2 * m + 3 + N)).toChain
        (Fin.append aρ ((fun i : Fin d =>
          blockPt L U u₀ (2 * m + 3 + N) i
            ⟨m + 1 + (ρ i).1, by have := (ρ i).2; omega⟩) ∘ π.symm))
        Fin.elim0 := by
  let B := 2 * m + 3
  let M₁ := blockChain L U B
  let M_N := blockChain L U (B + N)
  let midCopy : Fin B := ⟨m + 1, by omega⟩
  let b₁ : Fin d → M₁.carrier := fun i => blockPt L U u₀ B i midCopy
  have hLR : ∀ i : Fin d, (lBuf i).1 + 1 < (rBuf i).1 := fun i => by
    have := hlLt i; have := hrGt i; omega
  let ns₁ := bufSegLen lBuf rBuf ρ false
  let ns₂ := bufSegLen lBuf rBuf ρ true
  let F₁ := splitPiece L U ns₁
  let F₂ := splitPiece L U ns₂
  let hSum₁ := bufSegLen_sum_false lBuf rBuf ρ hLR
  let hSum₂ := bufSegLen_sum_true lBuf rBuf ρ hLR
  let e₁ : ChainEquiv (Chain.sigmaSum F₁) M₁.toChain := blockSplitEquiv L U ns₁ hSum₁
  let e₂ : ChainEquiv (Chain.sigmaSum F₂) M_N.toChain := blockSplitEquiv L U ns₂ hSum₂
  let v₁ : Fin (m + d) → M₁.carrier := Fin.append a₁ (b₁ ∘ π.symm)
  let pre₁ : Fin (m + d) → (Chain.sigmaSum F₁).carrier :=
    fun t => e₁.toOrderIso.symm (v₁ t)
  let blk : Fin (m + d) → SplitIdx d := fun t => (ofLex (pre₁ t)).1
  let p₁ : ∀ t : Fin (m + d), (F₁ (blk t)).carrier := fun t => (ofLex (pre₁ t)).2
  have hNonBuf : ∀ (t : Fin (m + d)) (i : Fin d) (s : Fin 5),
      blk t = .odd i s → s.1 ≠ 1 ∧ s.1 ≠ 3 := by
    intro t i s hBlk
    have hvEq : blockSplitMap L U ns₁ hSum₁ (pre₁ t) = v₁ t :=
      e₁.toOrderIso.apply_symm_apply (v₁ t)
    have hPre : pre₁ t = sigmaPt F₁ (.odd i s) (hBlk ▸ p₁ t) := by
      have hSigma : ∀ {u v : SplitIdx d} (h : u = v) (a : (F₁ u).carrier),
          toLex (⟨u, a⟩ : Σ w, (F₁ w).carrier) = sigmaPt F₁ v (h ▸ a) := by
        intro u v h a; subst h; rfl
      exact (toLex_ofLex (pre₁ t)).symm.trans (hSigma hBlk (p₁ t))
    rw [hPre] at hvEq
    constructor
    · intro hs1
      have hsEq : s = 1 := Fin.ext hs1
      subst hsEq
      let q : ((U i).toChain.finPow (ns₁ i 1)).carrier :=
        (hBlk ▸ p₁ t : (F₁ (.odd i 1)).carrier)
      have hIdx := oddCopyIdx_blockSplitMap_odd (L := L) (U := U) hSum₁ i 1 q
      rw [hvEq] at hIdx
      have hLt1 : (ofLex q).1.1 < 1 := (ofLex q).1.2
      have hCopy : (⟨seg5Off (ns₁ i) 1 + (ofLex q).1.1,
          seg5Off_add_lt (hSum₁ i) 1 (ofLex q).1⟩ : Fin B) = lBuf i := by
        apply Fin.ext
        change (lBuf i).1 + (ofLex q).1.1 = (lBuf i).1
        omega
      have hIdx' : oddCopyIdx i (v₁ t) = some (lBuf i) := hIdx.trans (congrArg some hCopy)
      revert hIdx'
      refine Fin.addCases (fun s' hIdx' => ?_) (fun j hIdx' => ?_) t
      · dsimp only [v₁] at hIdx'; rw [Fin.append_left] at hIdx'; exact hlEmpty i s' hIdx'
      · dsimp only [v₁] at hIdx'; rw [Fin.append_right] at hIdx'
        have hEq := oddCopyIdx_blockPt_eq hIdx'
        have hVal := congrArg Fin.val hEq
        have := hlLt i; dsimp only [midCopy] at hVal; omega
    · intro hs3
      have hsEq : s = 3 := Fin.ext hs3
      subst hsEq
      let q : ((U i).toChain.finPow (ns₁ i 3)).carrier :=
        (hBlk ▸ p₁ t : (F₁ (.odd i 3)).carrier)
      have hIdx := oddCopyIdx_blockSplitMap_odd (L := L) (U := U) hSum₁ i 3 q
      rw [hvEq] at hIdx
      have hLt1 : (ofLex q).1.1 < 1 := (ofLex q).1.2
      have hCopy : (⟨seg5Off (ns₁ i) 3 + (ofLex q).1.1,
          seg5Off_add_lt (hSum₁ i) 3 (ofLex q).1⟩ : Fin B) = rBuf i := by
        apply Fin.ext
        change (lBuf i).1 + 1 + ((rBuf i).1 - (lBuf i).1 - 1) + (ofLex q).1.1 = (rBuf i).1
        have := hLR i; omega
      have hIdx' : oddCopyIdx i (v₁ t) = some (rBuf i) := hIdx.trans (congrArg some hCopy)
      revert hIdx'
      refine Fin.addCases (fun s' hIdx' => ?_) (fun j hIdx' => ?_) t
      · dsimp only [v₁] at hIdx'; rw [Fin.append_left] at hIdx'; exact hrEmpty i s' hIdx'
      · dsimp only [v₁] at hIdx'; rw [Fin.append_right] at hIdx'
        have hEq := oddCopyIdx_blockPt_eq hIdx'
        have hVal := congrArg Fin.val hEq
        have := hrGt i; dsimp only [midCopy] at hVal; omega
  have hFEq : ∀ t : Fin (m + d), F₁ (blk t) = F₂ (blk t) := fun t => by
    cases hB : blk t with
    | even j => rfl
    | odd i s =>
      have ⟨h1, h3⟩ := hNonBuf t i s hB
      exact congrArg (U i).toChain.finPow (bufSegLen_eq_of_nonBuf lBuf rBuf ρ i s h1 h3)
  let p₂ : ∀ t : Fin (m + d), (F₂ (blk t)).carrier :=
    fun t => congrArg Chain.carrier (hFEq t) ▸ p₁ t
  let v₂ : Fin (m + d) → M_N.carrier := fun t => e₂.toOrderIso (sigmaPt F₂ (blk t) (p₂ t))
  have hTyEq : chainType G.qr M₁.toChain v₁ Fin.elim0 =
    chainType G.qr M_N.toChain v₂ Fin.elim0 := by
    have hv1Eq : e₁.toOrderIso ∘ (fun t => sigmaPt F₁ (blk t) (p₁ t)) = v₁ := by
      funext t
      rw [Function.comp_apply]
      have hPre : sigmaPt F₁ (blk t) (p₁ t) = pre₁ t := toLex_ofLex (pre₁ t)
      rw [hPre]
      exact e₁.toOrderIso.apply_symm_apply (v₁ t)
    have hV1 : (Fin.elim0 : Fin 0 → Set M₁.carrier) =
        fun j => e₁.toOrderIso '' (Fin.elim0 j) := by
      funext j; exact j.elim0
    have hV2 : (Fin.elim0 : Fin 0 → Set M_N.carrier) =
        fun j => e₂.toOrderIso '' (Fin.elim0 j) := by
      funext j; exact j.elim0
    rw [← hv1Eq, hV1, chainType_congr e₁ G.qr]
    change chainType G.qr (Chain.sigmaSum F₁)
        (fun t => sigmaPt F₁ (blk t) (p₁ t)) Fin.elim0 =
      chainType G.qr M_N.toChain
        (e₂.toOrderIso ∘ (fun t => sigmaPt F₂ (blk t) (p₂ t))) Fin.elim0
    rw [hV2, chainType_congr e₂ G.qr]
    apply chainType_sigmaSum_splitIdx_congr (r := G.qr) F₁ F₂ blk p₁ p₂
    intro b m' fIdx _ hfIdx
    cases b with
    | even j =>
      have hFunEq : (fun j' => (hfIdx j' ▸ p₁ (fIdx j') : (F₁ (.even j)).carrier)) =
          (fun j' => (hfIdx j' ▸ p₂ (fIdx j') : (F₂ (.even j)).carrier)) := by
        funext j'
        have hSub : ∀ {b₀ : SplitIdx d} (ht : b₀ = .even j) (hF12 : F₁ b₀ = F₂ b₀)
            (x : (F₁ b₀).carrier),
            (ht ▸ x : (F₁ (.even j)).carrier) =
              (ht ▸ (congrArg Chain.carrier hF12 ▸ x) : (F₂ (.even j)).carrier) := by
          intro b₀ ht hF12 x; subst ht; rfl
        exact hSub (hfIdx j') (hFEq (fIdx j')) (p₁ (fIdx j'))
      change chainType G.qr (L j).toChain
          (fun j' => (hfIdx j' ▸ p₁ (fIdx j') : (F₁ (.even j)).carrier)) Fin.elim0 =
        chainType G.qr (L j).toChain
          (fun j' => (hfIdx j' ▸ p₂ (fIdx j') : (F₂ (.even j)).carrier)) Fin.elim0
      rw [hFunEq]
    | odd i s =>
      by_cases hBuf : s.1 = 1 ∨ s.1 = 3
      · have hm0 : m' = 0 := by
          cases m' with
          | zero => rfl
          | succ _ =>
            rcases hBuf with hs1 | hs3
            · exact ((hNonBuf (fIdx 0) i s (hfIdx 0)).1 hs1).elim
            · exact ((hNonBuf (fIdx 0) i s (hfIdx 0)).2 hs3).elim
        subst hm0
        have hSentR : chainSentType r (F₁ (.odd i s)) = chainSentType r (F₂ (.odd i s)) := by
          rcases hBuf with hs1 | hs3
          · have hs : s = 1 := Fin.ext hs1
            subst hs
            change chainSentType r ((U i).toChain.finPow 1) =
              chainSentType r ((U i).toChain.finPow (1 + (ρ i).1))
            rw [finPow_sentType_of_idempotent (U i).toChain (hUIdemR i) (le_refl 1),
              finPow_sentType_of_idempotent (U i).toChain (hUIdemR i) (by omega)]
          · have hs : s = 3 := Fin.ext hs3
            subst hs
            change chainSentType r ((U i).toChain.finPow 1) =
              chainSentType r ((U i).toChain.finPow (1 + (N - (ρ i).1)))
            rw [finPow_sentType_of_idempotent (U i).toChain (hUIdemR i) (le_refl 1),
              finPow_sentType_of_idempotent (U i).toChain (hUIdemR i) (by omega)]
        have hSent : chainSentType G.qr (F₁ (.odd i s)) =
            chainSentType G.qr (F₂ (.odd i s)) := by
          have hProj := congrArg (fun t => t.projLe hGqr) hSentR
          change (chainType r (F₁ (.odd i s)) Fin.elim0 Fin.elim0).projLe hGqr =
            (chainType r (F₂ (.odd i s)) Fin.elim0 Fin.elim0).projLe hGqr at hProj
          rwa [chainType_projLe, chainType_projLe] at hProj
        have hA : chainType G.qr (F₁ (.odd i s))
          (fun j : Fin 0 => hfIdx j ▸ p₁ (fIdx j)) Fin.elim0 =
            chainSentType G.qr (F₁ (.odd i s)) := by congr 1; funext j; exact j.elim0
        have hB : chainType G.qr (F₂ (.odd i s))
          (fun j : Fin 0 => hfIdx j ▸ p₂ (fIdx j)) Fin.elim0 =
            chainSentType G.qr (F₂ (.odd i s)) := by congr 1; funext j; exact j.elim0
        rw [hA, hB, hSent]
      · push Not at hBuf
        have hEqCh : F₁ (.odd i s) = F₂ (.odd i s) :=
          congrArg (U i).toChain.finPow (bufSegLen_eq_of_nonBuf lBuf rBuf ρ i s hBuf.1 hBuf.2)
        have hHelp : ∀ {A₁ A₂ : Chain.{0} k} (hAB : A₁ = A₂)
            (u : Fin m' → A₁.carrier) (v : Fin m' → A₂.carrier),
            (∀ j, congrArg Chain.carrier hAB ▸ u j = v j) →
            chainType G.qr A₁ u Fin.elim0 = chainType G.qr A₂ v Fin.elim0 := by
          intro A₁ A₂ hAB u v huv; subst hAB; congr 1; funext j; exact huv j
        apply hHelp hEqCh
        intro j'
        have hSub : ∀ {b₀ : SplitIdx d} (ht : b₀ = .odd i s)
            (hF12 : F₁ b₀ = F₂ b₀) (hIdx12 : F₁ (.odd i s) = F₂ (.odd i s))
            (x : (F₁ b₀).carrier),
            congrArg Chain.carrier hIdx12 ▸ (ht ▸ x : (F₁ (.odd i s)).carrier) =
              (ht ▸ (congrArg Chain.carrier hF12 ▸ x) : (F₂ (.odd i s)).carrier) := by
          intro b₀ ht hF12 hIdx12 x; subst ht; rfl
        exact hSub (hfIdx j') (hFEq (fIdx j')) hEqCh (p₁ (fIdx j'))
  let aρ : Fin m → M_N.carrier := fun s => v₂ (Fin.castAdd d s)
  have hv₂Right : ∀ j : Fin d,
      v₂ (Fin.natAdd m j) =
        blockPt L U u₀ (B + N) (π.symm j)
          ⟨m + 1 + (ρ (π.symm j)).1, by have := (ρ (π.symm j)).2; omega⟩ := by
    intro j
    let i := π.symm j
    have hOff : m + 1 - ((lBuf i).1 + 1) < ns₁ i 2 := by
      simp only [ns₁, bufSegLen, Fin.reduceEq, ↓reduceIte]
      have := hlLt i; have := hrGt i; omega
    let off2 : Fin (ns₁ i 2) := ⟨m + 1 - ((lBuf i).1 + 1), hOff⟩
    let pt1 : (Chain.sigmaSum F₁).carrier :=
      sigmaPt F₁ (.odd i 2) (finPowPt (U i).toChain off2 (u₀ i))
    have he1Pt : e₁.toOrderIso pt1 = v₁ (Fin.natAdd m j) := by
      have hV : v₁ (Fin.natAdd m j) = blockPt L U u₀ B i midCopy := Fin.append_right _ _ j
      rw [hV]
      exact congrArg (blockPt L U u₀ B i) (Fin.ext (by
        change (lBuf i).1 + 1 + (m + 1 - ((lBuf i).1 + 1)) = m + 1
        have := hlLt i; omega))
    have hPreEq : pre₁ (Fin.natAdd m j) = pt1 := by
      apply e₁.toOrderIso.injective
      rw [e₁.toOrderIso.apply_symm_apply, he1Pt]
    have hPt2 : sigmaPt F₂ (blk (Fin.natAdd m j)) (p₂ (Fin.natAdd m j)) =
        sigmaPt F₂ (.odd i 2) (finPowPt (U i).toChain off2 (u₀ i)) := by
      have hAux : ∀ (x : (Chain.sigmaSum F₁).carrier) (hx : x = pt1)
          (hFE : F₁ (ofLex x).1 = F₂ (ofLex x).1),
          sigmaPt F₂ (ofLex x).1 (congrArg Chain.carrier hFE ▸ (ofLex x).2) =
            sigmaPt F₂ (.odd i 2) (finPowPt (U i).toChain off2 (u₀ i)) := by
        intro x hx hFE; subst hx; rfl
      exact hAux (pre₁ (Fin.natAdd m j)) hPreEq (hFEq (Fin.natAdd m j))
    dsimp only [v₂]
    rw [hPt2]
    exact congrArg (blockPt L U u₀ (B + N) i) (Fin.ext (by
      change (lBuf i).1 + (1 + (ρ i).1) + (m + 1 - ((lBuf i).1 + 1)) = m + 1 + (ρ i).1
      have := hlLt i; omega))
  have haρMem : ∀ s : Fin m, aρ s ∈ elemSetOf (C' := B + N) (a₁ s) := by
    intro s
    let t := Fin.castAdd d s
    have hv1t : blockSplitMap L U ns₁ hSum₁ (pre₁ t) = a₁ s :=
      (e₁.toOrderIso.apply_symm_apply (v₁ t)).trans (Fin.append_left a₁ (b₁ ∘ π.symm) s)
    have hAux : ∀ (x : (Chain.sigmaSum F₁).carrier) (hFE : F₁ (ofLex x).1 = F₂ (ofLex x).1)
        (hNS : ∀ i s', (ofLex x).1 = .odd i s' → ns₁ i s' = ns₂ i s'),
        blockSplitMap L U ns₂ hSum₂
            (sigmaPt F₂ (ofLex x).1 (congrArg Chain.carrier hFE ▸ (ofLex x).2)) ∈
          elemSetOf (C' := B + N) (blockSplitMap L U ns₁ hSum₁ x) := by
      intro x hFE hNS
      obtain ⟨⟨b, a⟩, rfl⟩ := toLex.surjective x
      cases b with
      | even j =>
        exact Finset.mem_singleton_self _
      | odd i s' =>
        have hEqN : ns₁ i s' = ns₂ i s' := hNS i s' rfl
        have hInner : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂)
            (p : ((U i).toChain.finPow n₁).carrier),
            (ofLex (congrArg (fun n => ((U i).toChain.finPow n).carrier) hn ▸ p)).2 =
              (ofLex p).2 := by
          intro n₁ n₂ hn p; subst hn; rfl
        have hU2 : (ofLex (congrArg Chain.carrier hFE ▸ a)).2 = (ofLex a).2 :=
          hInner hEqN a
        exact Finset.mem_image.mpr
          ⟨⟨seg5Off (ns₂ i) s' + (ofLex (congrArg Chain.carrier hFE ▸ a)).1.1,
            seg5Off_add_lt (hSum₂ i) s' _⟩, Finset.mem_univ _, by
              change toLex (⟨BlockIdx.odd i, finPowPt (U i).toChain _ (ofLex a).2⟩ :
                  Σ b : BlockIdx d, (blockPiece L U (B + N) b).toChain.carrier) =
                toLex (⟨BlockIdx.odd i,
                  finPowPt (U i).toChain _ (ofLex (congrArg Chain.carrier hFE ▸ a)).2⟩ :
                  Σ b : BlockIdx d, (blockPiece L U (B + N) b).toChain.carrier)
              rw [hU2]; rfl⟩
    have hRes := hAux (pre₁ t) (hFEq t) (fun i s' hB =>
      bufSegLen_eq_of_nonBuf lBuf rBuf ρ i s' (hNonBuf t i s' hB).1 (hNonBuf t i s' hB).2)
    rw [hv1t] at hRes
    exact hRes
  have hv₂Eq : v₂ = Fin.append aρ ((fun i : Fin d =>
      blockPt L U u₀ (B + N) i
        ⟨m + 1 + (ρ i).1, by have := (ρ i).2; omega⟩) ∘ π.symm) := by
    funext t
    refine Fin.addCases ?_ ?_ t
    · intro s; rw [Fin.append_left]
    · intro j; rw [Fin.append_right]; exact hv₂Right j
  refine ⟨aρ, haρMem, ?_⟩
  rw [← hv₂Eq]
  exact (realize_iff_of_chainType_eq hTyEq (le_refl _)).mp ha₁G

/-- Core lower-bound construction for `d = d' + 1 ≥ 1`: given a minimal functional
reparameterization `G` of `φ` of dimension `d = d' + 1` over `Set.univ`, there exists a constant
`K ≥ 1` such that for every `N ≥ 1`, there is a countable chain `M_N` and a finite subset `S_N`
of size `≤ K * N` with at least `N^d` satisfying tuples of `φ` in `S_N^m`. -/
private theorem lower_bound_family {k m d' : ℕ}
    {φ : ChainMSOFormula k m 0} {G : ChainMSOFormula k (m + (d' + 1)) 0}
    (hMin : IsMinimalReparameterization Set.univ φ (d' + 1) G) :
    ∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ (M : CountableChain k) (S : Finset M.carrier),
        S.card ≤ K * N ∧ N ^ (d' + 1) ≤ (tupleSet φ M S).ncard := by
  classical
  let d := d' + 1
  obtain ⟨π, τ, hτ0, hτs, hPump, hImp⟩ := exists_allPumpable_disjunct_of_minimal hMin
  let ψ := projImageFormula G
  let q := max 2 (ψ.qr + 2)
  have hq2 : 2 ≤ q := le_max_left _ _
  let r := max q G.qr
  have hqr : q ≤ r := le_max_left _ _
  have hGqr : G.qr ≤ r := le_max_right _ _
  obtain ⟨L, U, u₀, hu₀, hL, hUIdemQ, hAbsL, hAbsR, hUIdemR⟩ :=
    exists_block_witnesses hq2 hqr τ hτ0 hτs hPump
  let B := 2 * m + 3
  let M₁ := blockChain L U B
  let b₁ : Fin d → M₁.carrier := fun i => blockPt L U u₀ B i ⟨m + 1, by omega⟩
  have hb₁Ord : (orderedTypeFormula τ).Realize M₁.toChain b₁ Fin.elim0 :=
    blockChain_realize_orderedTypeFormula τ L U u₀ hu₀ hL hUIdemQ hAbsL hAbsR
      (fun _ => ⟨m + 1, by omega⟩)
  have hb₁Proj : ψ.Realize M₁.toChain (b₁ ∘ π.symm) Fin.elim0 := hImp M₁ b₁ hb₁Ord
  obtain ⟨a₁, ha₁G⟩ := (realize_projImageFormula G (b₁ ∘ π.symm)).mp hb₁Proj
  obtain ⟨lBuf, rBuf, hlLt, hrGt, hlEmpty, hrEmpty⟩ := exists_empty_bufs a₁
  refine ⟨max 1 (m * (B + 1)), lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), fun N hN => ?_⟩
  let M_N := blockChain L U (B + N)
  let S_N : Finset M_N.carrier :=
    (Finset.univ : Finset (Fin m)).biUnion fun s => elemSetOf (C' := B + N) (a₁ s)
  have hSNCard : S_N.card ≤ max 1 (m * (B + 1)) * N := by
    calc S_N.card
        ≤ ∑ s : Fin m, (elemSetOf (C' := B + N) (a₁ s)).card := Finset.card_biUnion_le
      _ ≤ ∑ _s : Fin m, (B + N) := Finset.sum_le_sum fun s _ => elemSetOf_card_le (by omega) _
      _ = m * (B + N) := by simp
      _ ≤ m * ((B + 1) * N) := Nat.mul_le_mul_left m (by nlinarith)
      _ = (m * (B + 1)) * N := (Nat.mul_assoc m (B + 1) N).symm
      _ ≤ max 1 (m * (B + 1)) * N := Nat.mul_le_mul_right N (le_max_right _ _)
  have hTr : ∀ ρ : Fin d → Fin N,
      ∃ aρ : Fin m → M_N.carrier,
        (∀ s : Fin m, aρ s ∈ S_N) ∧
        G.Realize M_N.toChain
          (Fin.append aρ ((fun i : Fin d =>
            blockPt L U u₀ (B + N) i
              ⟨m + 1 + (ρ i).1, by have := (ρ i).2; omega⟩) ∘ π.symm))
          Fin.elim0 := by
    intro ρ
    obtain ⟨aρ, haMem, haG⟩ :=
      transport_shift_tuple hGqr hUIdemR ha₁G hlLt hrGt hlEmpty hrEmpty ρ
    exact ⟨aρ, fun s => Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, haMem s⟩, haG⟩
  choose aOf haMem haG using hTr
  have haInj : Function.Injective aOf := by
    intro ρ₁ ρ₂ hEq
    have h1 := haG ρ₁
    have h2 := haG ρ₂
    rw [hEq] at h1
    have hFun := hMin.1.functional M_N trivial (aOf ρ₂) _ _ h1 h2
    funext i
    have hAt := congrFun hFun (π i)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at hAt
    have hC := ((blockPt_eq_iff L U u₀).mp hAt).2
    have hVal : m + 1 + (ρ₁ i).1 = m + 1 + (ρ₂ i).1 := congrArg Fin.val hC
    exact Fin.ext (by omega)
  have haInTuple : ∀ ρ : Fin d → Fin N, aOf ρ ∈ tupleSet φ M_N S_N := fun ρ =>
    ⟨haMem ρ, (hMin.1.same_domain M_N trivial (aOf ρ)).mpr ⟨_, haG ρ⟩⟩
  refine ⟨M_N, S_N, hSNCard, ?_⟩
  let T : Finset (Fin m → M_N.carrier) := Finset.univ.image aOf
  have hSub : (T : Set (Fin m → M_N.carrier)) ⊆ tupleSet φ M_N S_N := by
    intro a ha
    obtain ⟨ρ, _, rfl⟩ := Finset.mem_image.mp ha
    exact haInTuple ρ
  calc N ^ (d' + 1) = Fintype.card (Fin d → Fin N) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    _ = T.card := by rw [Finset.card_image_of_injective _ haInj, Finset.card_univ]
    _ = (T : Set (Fin m → M_N.carrier)).ncard := (Set.ncard_coe_finset T).symm
    _ ≤ (tupleSet φ M_N S_N).ncard := Set.ncard_le_ncard hSub (tupleSet_finite φ M_N S_N)

/-! ### Theorem 5.1 (`th:growth`) and Case-1 Counterexample -/

/-- Computable polynomial growth degree of `φ` over `chainClassOf ψ` (`th:growth`). -/
def computeGrowthDegree {k m : ℕ} (ψ : ChainMSOSentence k) (φ : ChainMSOFormula k m 0) : ℕ :=
  (computeMinimalReparam ψ φ).1

/-- Theorem 5.1 (`th:growth`): for every MSO-definable class `C = chainClassOf ψ` of countable
`k`-chains and every MSO formula `φ(x_1, ..., x_m)` that is satisfiable over `C`, the growth
function satisfies `g_φ(n, C) = Θ(n^d)` where `d = computeGrowthDegree ψ φ` equals
`minReparamDim C φ`. -/
theorem th_growth {k m : ℕ} (ψ : ChainMSOSentence k) (φ : ChainMSOFormula k m 0)
    (hSat : ∃ (M : CountableChain k) (_ : M ∈ chainClassOf ψ) (a : Fin m → M.carrier),
      φ.Realize M.toChain a Fin.elim0) :
    let d := computeGrowthDegree ψ φ
    d = minReparamDim (chainClassOf ψ) φ ∧
    IsTheta (fun n => classGrowth φ n (chainClassOf ψ)) (fun n => n ^ d) := by
  let φ' := φ.and (ChainMSOFormula.reindex Fin.elim0 Fin.elim0 ψ)
  obtain ⟨hCoord, hMin, hDimEq⟩ := computeMinimalReparam_spec ψ φ
  refine ⟨hDimEq.symm, ?_⟩
  obtain ⟨B, hBPos, hUpper⟩ := classGrowth_upper_of_coordReparam hCoord
  obtain ⟨hCoordU, hMinU⟩ := computeMinimalReparamUniv_spec m φ'
  have hDimU : (computeMinimalReparamUniv m φ').1 = computeGrowthDegree ψ φ := by
    apply le_antisymm
    · exact hMinU.2 _ _ ((isBoundedPreimageReparam_classOf_iff ψ φ _).mp
        hCoord.1.toIsBoundedPreimageReparam)
    · exact hMin.2 _ _
        (isCoordReparam_of_univ_and_sent ψ φ _ hCoordU).1.toIsBoundedPreimageReparam
  cases hd : computeGrowthDegree ψ φ with
  | zero =>
    obtain ⟨M₀, hM₀, a₀, ha₀⟩ := hSat
    let S₀ : Finset M₀.carrier := Finset.univ.image a₀
    have hS₀Card : S₀.card ≤ m := le_trans Finset.card_image_le (by simp)
    have hAtLeast1 : ∀ n, m ≤ n → 1 ≤ classGrowth φ n (chainClassOf ψ) := by
      intro n hn
      have hMem : a₀ ∈ tupleSet φ M₀ S₀ :=
        ⟨fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, ha₀⟩
      have hPos : 1 ≤ (tupleSet φ M₀ S₀).ncard :=
        Set.ncard_pos (tupleSet_finite φ M₀ S₀) |>.mpr ⟨a₀, hMem⟩
      exact le_trans hPos (le_trans (tupleSet_ncard_le_chainGrowth φ M₀ (le_trans hS₀Card hn))
        (chainGrowth_le_classGrowth φ n hM₀))
    refine ⟨1, B, m, Nat.zero_lt_one, hBPos, fun n hn => ?_⟩
    dsimp only
    rw [pow_zero]
    have hU := hUpper n
    change classGrowth φ n (chainClassOf ψ) ≤ B * n ^ computeGrowthDegree ψ φ at hU
    rw [hd, pow_zero] at hU
    exact ⟨by simpa using hAtLeast1 n hn, hU⟩
  | succ d' =>
    have hEqU : (computeMinimalReparamUniv m φ').1 = d' + 1 := hDimU.trans hd
    have hMinU' : ∃ G' : ChainMSOFormula k (m + (d' + 1)) 0,
        IsMinimalReparameterization Set.univ φ' (d' + 1) G' := by
      generalize hR : computeMinimalReparamUniv m φ' = res at hMinU hEqU
      rcases res with ⟨d0, G0⟩
      dsimp only at hEqU
      subst hEqU
      exact ⟨G0, hMinU⟩
    obtain ⟨G', hMinG'⟩ := hMinU'
    obtain ⟨K, hKPos, hFam⟩ := lower_bound_family hMinG'
    let c₁ := (2 * K) ^ (d' + 1)
    have hc₁Pos : 0 < c₁ := Nat.pow_pos (by omega)
    refine ⟨c₁, B, K, hc₁Pos, hBPos, fun n hn => ?_⟩
    dsimp only
    refine ⟨?_, ?_⟩
    · let N := n / K
      have hNPos : 1 ≤ N := Nat.div_pos hn hKPos
      obtain ⟨M, S, hSCard, hTupleGe⟩ := hFam N hNPos
      have hSLeN : S.card ≤ n := le_trans hSCard (Nat.mul_div_le n K)
      have hGrowthGe : N ^ (d' + 1) ≤ classGrowth φ n (chainClassOf ψ) := by
        rw [classGrowth_classOf_eq]
        exact le_trans hTupleGe (le_trans (tupleSet_ncard_le_chainGrowth φ' M hSLeN)
          (chainGrowth_le_classGrowth φ' n (Set.mem_univ M)))
      have hNBound : n ≤ 2 * K * N := by
        have hRem : K * N + n % K = n := Nat.div_add_mod n K
        have hModLt : n % K < K := Nat.mod_lt n hKPos
        have hKLe : K ≤ K * N := Nat.le_mul_of_pos_right K hNPos
        have h2KN : 2 * K * N = K * N + K * N := by rw [two_mul, add_mul]
        omega
      calc n ^ (d' + 1) ≤ (2 * K * N) ^ (d' + 1) := Nat.pow_le_pow_left hNBound (d' + 1)
        _ = c₁ * N ^ (d' + 1) := Nat.mul_pow (2 * K) N (d' + 1)
        _ ≤ c₁ * classGrowth φ n (chainClassOf ψ) := Nat.mul_le_mul_left c₁ hGrowthGe
    · have hU := hUpper n
      change classGrowth φ n (chainClassOf ψ) ≤ B * n ^ computeGrowthDegree ψ φ at hU
      rwa [hd] at hU

/-- Case-1 counterexample to the literal statement of Theorem 5.1 (`th:growth`,
`main.tex:1094-1102`) without the satisfiability hypothesis: for `φ = ⊥` over all countable
`0`-chains (`ψ = ⊤`), `g_φ(n, C) = 0` for all `n`, so `g_φ(n, C)` is not `Θ(n^d)` for any
`d ∈ ℕ`. -/
theorem th_growth_unsat_counterexample :
    let ψ : ChainMSOSentence 0 := ChainMSOFormula.top
    let φ : ChainMSOFormula 0 1 0 := ChainMSOFormula.falsum
    (∀ n : ℕ, classGrowth φ n (chainClassOf ψ) = 0) ∧
    (∀ d : ℕ, ¬ IsTheta (fun n => classGrowth φ n (chainClassOf ψ)) (fun n => n ^ d)) := by
  intro ψ φ
  have hZero : ∀ n : ℕ, classGrowth φ n (chainClassOf ψ) = 0 := by
    intro n
    apply Nat.eq_zero_of_le_zero
    apply classGrowth_le_of_forall
    intro M _
    apply chainGrowth_le_of_forall
    intro S _
    have hE : tupleSet φ M S = ∅ := by
      ext a; simp [tupleSet, φ]
    rw [hE, Set.ncard_empty]
  refine ⟨hZero, fun d hTheta => ?_⟩
  obtain ⟨c₁, _, n₀, _, _, hBound⟩ := hTheta
  have hGe := (hBound (max 1 n₀) (le_max_right 1 n₀)).1
  dsimp only at hGe
  rw [hZero, mul_zero] at hGe
  have hPos : 0 < (max 1 n₀) ^ d :=
    Nat.pow_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 n₀))
  omega

end Papers.arxiv_2605_18248

end
