module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amatya Sharma, Santhoshini Velusamy,
   "Characterizing Streaming Decidability of CSPs via Non-Redundancy", arXiv:2604.21922,
   https://arxiv.org/abs/2604.21922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2604_21922.Defs
public import Papers.arxiv_2604_21922.LowerBound
public import Papers.arxiv_2604_21922.PositiveBoolean
public import Papers.arxiv_2604_21922.UpperBound

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples Over Larger Domains and Non-Vacuity Witnesses

This module formalizes Section 4.3 (`main.tex:763-813`) of `arXiv:2604.21922`, showing that the
non-redundancy lower bound and symmetry of `ℰ` fail for positive CSPs over domains of size
`q > 2`:

1. **Section 4.3.1 (`main.tex:768-791`) — Non-singleton counterexample over `[3]`**:
   for every arity `r ≥ 2`, the language `Γ_r = {R_r, U_1, U_2}` over `ZMod 3` (with `U_1, U_2`
   padded to arity `r` per `main.tex:386`) is non constant-satisfiable, admits a deterministic
   `2 n`-bit (`O(n)`) single-pass streaming satisfiability algorithm, has
   `C(n, r) ≤ posNrd Γ_r n ≤ 3 n^r` (`Θ(n^r)`), and has non-symmetric `ℰ` at `n = 2`.
2. **Section 4.3.2 (`main.tex:792-813`) — Singleton binary counterexample over `[4]`**:
   the singleton language `Γ = {T}` over `ZMod 4` where
   `T = {(0,3), (3,0), (1,2), (2,1), (2,3), (3,2)}` is non constant-satisfiable, has positive
   satisfiability equivalent to graph bipartiteness / `2`-colorability, admits an explicit
   deterministic single-pass streaming algorithm in `1 + n * (1 + Nat.clog 2 n)` (`O(n log n)`)
   bits of space, has `⌊n / 2⌋ * ⌈n / 2⌉ ≤ posNrd {T} n ≤ n^2` (`Θ(n^2)`), and has non-symmetric
   `ℰ` at `n = 3`.
3. **Joint non-vacuity witnesses** for Theorems `thm:main` and `thm:main-bool-nolit` on concrete
   intended-domain languages (`2-SAT` and positive Boolean `2`-coloring).

## Main definitions

* `Papers.arxiv_2604_21922.counterLang3`, `Papers.arxiv_2604_21922.counter3StreamAlg`:
  Section 4.3.1 language and `2 n`-bit deterministic streaming algorithm.
* `Papers.arxiv_2604_21922.counterLang4`, `Papers.arxiv_2604_21922.bipartiteStreamAlg`:
  Section 4.3.2 singleton language and `O(n log n)`-bit deterministic streaming bipartiteness
  algorithm.

## Main results

* `Papers.arxiv_2604_21922.counter3_linear_streaming`,
  `Papers.arxiv_2604_21922.choose_le_posNrd_counterLang3`,
  `Papers.arxiv_2604_21922.counterLang3_posImplies_not_symm`: Section 4.3.1 counterexample.
* `Papers.arxiv_2604_21922.posSatisfiable_counterLang4_iff_twoColorable`,
  `Papers.arxiv_2604_21922.counter4_nlogn_streaming`,
  `Papers.arxiv_2604_21922.half_mul_le_posNrd_counterLang4`,
  `Papers.arxiv_2604_21922.counterLang4_posImplies_not_symm`: Section 4.3.2 counterexample.
-/

public section

namespace Papers.arxiv_2604_21922

open Cslib.Streaming Finset

/-! ### Section 4.3.1: Non-singleton counterexample over `[3]` (`main.tex:768-791`) -/

/-- The `r`-ary relation `[3]^r \ {0^r}` (`main.tex:771, 790`). -/
def relR3 (r : ℕ) : Relation 3 r :=
  univ.erase (fun _ => 0)

/-- Unary relation `{1}` padded to arity `r` (`main.tex:386, 771, 790`). -/
def relU1 (r : ℕ) (hr : 0 < r) : Relation 3 r :=
  univ.filter fun v => v ⟨0, hr⟩ = 1

/-- Unary relation `{2}` padded to arity `r` (`main.tex:386, 771, 790`). -/
def relU2 (r : ℕ) (hr : 0 < r) : Relation 3 r :=
  univ.filter fun v => v ⟨0, hr⟩ = 2

/-- The non-singleton counterexample language `Γ_r = {R_r, U_1, U_2}` over `[3]` (`main.tex:771,
790`). -/
def counterLang3 (r : ℕ) (hr : 0 < r) : Language 3 r :=
  {relR3 r, relU1 r hr, relU2 r hr}

theorem counterLang3_nonempty {r : ℕ} (hr : 0 < r) :
    ∀ R ∈ counterLang3 r hr, R.Nonempty := by
  intro R hR
  simp only [counterLang3, mem_insert, mem_singleton] at hR
  rcases hR with rfl | rfl | rfl
  · refine ⟨fun _ => 1, mem_erase.2 ⟨?_, mem_univ _⟩⟩
    intro h
    have := congrFun h ⟨0, hr⟩
    exact (by decide : (1 : ZMod 3) ≠ 0) this
  · exact ⟨fun _ => 1, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  · exact ⟨fun _ => 2, mem_filter.2 ⟨mem_univ _, rfl⟩⟩

theorem counterLang3_nonConstantSatisfiable {r : ℕ} (hr : 0 < r) :
    (counterLang3 r hr).NonConstantSatisfiable := by
  rintro ⟨c, hc⟩
  have h1 := hc (relU1 r hr) (by simp [counterLang3])
  have h2 := hc (relU2 r hr) (by simp [counterLang3])
  simp only [relU1, relU2, mem_filter, mem_univ, true_and] at h1 h2
  rw [h1] at h2
  exact (by decide : (1 : ZMod 3) ≠ 2) h2

/-- Deterministic single-pass `2 n`-bit streaming algorithm deciding positive
`CSP(counterLang3 r hr)` satisfiability (`main.tex:775-777`). -/
def counter3StreamAlg (r : ℕ) (hr : 0 < r) (n : ℕ) :
    Algorithm ((Fin n → Bool) × (Fin n → Bool)) (PosConstraint (counterLang3 r hr) n) Bool where
  init := (fun _ => false, fun _ => false)
  update st c :=
    (fun i => st.1 i || decide (c.rel.1 = relU1 r hr ∧ c.scope ⟨0, hr⟩ = i),
     fun i => st.2 i || decide (c.rel.1 = relU2 r hr ∧ c.scope ⟨0, hr⟩ = i))
  output st := decide (∀ i : Fin n, !(st.1 i && st.2 i))

private theorem counter3StreamAlg_stateFrom {r : ℕ} (hr : 0 < r) (n : ℕ)
    (s : List (PosConstraint (counterLang3 r hr) n))
    (st : (Fin n → Bool) × (Fin n → Bool)) :
    let st' := (counter3StreamAlg r hr n).stateFrom st s
    (∀ i, st'.1 i = true ↔
        st.1 i = true ∨ ∃ c ∈ s, c.rel.1 = relU1 r hr ∧ c.scope ⟨0, hr⟩ = i) ∧
    (∀ i, st'.2 i = true ↔
        st.2 i = true ∨ ∃ c ∈ s, c.rel.1 = relU2 r hr ∧ c.scope ⟨0, hr⟩ = i) := by
  induction s generalizing st with
  | nil => simp [Algorithm.stateFrom]
  | cons c rest ih =>
    simp only [Algorithm.stateFrom_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih ((counter3StreamAlg r hr n).update st c)
    constructor <;> intro i
    · rw [h1 i]
      simp only [counter3StreamAlg, Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ((h | h) | ⟨d, hd, hrel, hsc⟩)
        · exact Or.inl h
        · exact Or.inr ⟨c, Or.inl rfl, h⟩
        · exact Or.inr ⟨d, Or.inr hd, hrel, hsc⟩
      · rintro (h | ⟨d, rfl | hd, hrel, hsc⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨hrel, hsc⟩)
        · exact Or.inr ⟨d, hd, hrel, hsc⟩
    · rw [h2 i]
      simp only [counter3StreamAlg, Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ((h | h) | ⟨d, hd, hrel, hsc⟩)
        · exact Or.inl h
        · exact Or.inr ⟨c, Or.inl rfl, h⟩
        · exact Or.inr ⟨d, Or.inr hd, hrel, hsc⟩
      · rintro (h | ⟨d, rfl | hd, hrel, hsc⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨hrel, hsc⟩)
        · exact Or.inr ⟨d, hd, hrel, hsc⟩

/-- **Linear streaming satisfiability (`main.tex:775-777, 790`)**: `counter3StreamAlg r hr n`
decides positive `CSP(counterLang3 r hr)` satisfiability deterministically in `2 * n` bits. -/
theorem counter3_linear_streaming {r : ℕ} (hr : 0 < r) (n : ℕ) :
    (∀ s : List (PosConstraint (counterLang3 r hr) n),
      posStreamSatRel (counterLang3 r hr) n s ((counter3StreamAlg r hr n).run s)) ∧
    (∀ L : ℕ, (counter3StreamAlg r hr n).SpaceLE L (2 * n)) := by
  constructor
  · intro s
    set st := (counter3StreamAlg r hr n).state s
    have hst := counter3StreamAlg_stateFrom hr n s (counter3StreamAlg r hr n).init
    have h1 : ∀ i, st.1 i = true ↔ ∃ c ∈ s, c.rel.1 = relU1 r hr ∧ c.scope ⟨0, hr⟩ = i := by
      intro i
      simpa [st, Algorithm.state, counter3StreamAlg] using hst.1 i
    have h2 : ∀ i, st.2 i = true ↔ ∃ c ∈ s, c.rel.1 = relU2 r hr ∧ c.scope ⟨0, hr⟩ = i := by
      intro i
      simpa [st, Algorithm.state, counter3StreamAlg] using hst.2 i
    change decide (∀ i : Fin n, !(st.1 i && st.2 i)) = decide (PosSatisfiable s.toFinset)
    rw [decide_eq_decide]
    constructor
    · intro hno
      let a : Fin n → ZMod 3 := fun i => if st.1 i then 1 else 2
      refine ⟨a, fun c hc => ?_⟩
      have hcmem : c ∈ s := List.mem_toFinset.1 hc
      have hrel := c.rel.2
      simp only [counterLang3, mem_insert, mem_singleton] at hrel
      rcases hrel with hR | hU1 | hU2
      · simp only [satisfiesPosConstraint_iff, hR, relR3, mem_erase, mem_univ, and_true]
        intro hzero
        have h0 := congrFun hzero ⟨0, hr⟩
        dsimp only [a] at h0
        split_ifs at h0
        · exact (by decide : (1 : ZMod 3) ≠ 0) h0
        · exact (by decide : (2 : ZMod 3) ≠ 0) h0
      · have hs1 : st.1 (c.scope ⟨0, hr⟩) = true := (h1 _).2 ⟨c, hcmem, hU1, rfl⟩
        simp only [satisfiesPosConstraint_iff, hU1, relU1, mem_filter, mem_univ, true_and, a, hs1,
          ↓reduceIte]
      · have hs2 : st.2 (c.scope ⟨0, hr⟩) = true := (h2 _).2 ⟨c, hcmem, hU2, rfl⟩
        have hns1 : st.1 (c.scope ⟨0, hr⟩) = false := by
          have hi := hno (c.scope ⟨0, hr⟩)
          rw [hs2, Bool.and_true] at hi
          cases hb : st.1 (c.scope ⟨0, hr⟩)
          · rfl
          · rw [hb] at hi; exact absurd hi (by decide)
        simp only [satisfiesPosConstraint_iff, hU2, relU2, mem_filter, mem_univ, true_and, a, hns1,
          Bool.false_eq_true, ↓reduceIte]
    · rintro ⟨a, ha⟩ i
      cases hb1 : st.1 i <;> cases hb2 : st.2 i
      · rfl
      · rfl
      · rfl
      · exfalso
        obtain ⟨c1, hc1, hrel1, hsc1⟩ := (h1 i).1 hb1
        obtain ⟨c2, hc2, hrel2, hsc2⟩ := (h2 i).1 hb2
        have ha1 := ha c1 (List.mem_toFinset.2 hc1)
        have ha2 := ha c2 (List.mem_toFinset.2 hc2)
        simp only [satisfiesPosConstraint_iff, hrel1, relU1, mem_filter, mem_univ, true_and, hsc1]
          at ha1
        simp only [satisfiesPosConstraint_iff, hrel2, relU2, mem_filter, mem_univ, true_and, hsc2]
          at ha2
        rw [ha1] at ha2
        exact (by decide : (1 : ZMod 3) ≠ 2) ha2
  · intro L
    refine Algorithm.spaceLE_of_card_le ?_
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ← pow_add, two_mul, le_refl]

/-- **`Θ(n^r)` non-redundancy lower bound (`main.tex:779-783, 790`)**:
`Nat.choose n r ≤ posNrd (counterLang3 r hr) n`. -/
theorem choose_le_posNrd_counterLang3 {r : ℕ} (hr : 0 < r) (n : ℕ) :
    Nat.choose n r ≤ posNrd (counterLang3 r hr) n := by
  classical
  let mkScope : (S : Finset (Fin n)) → S.card = r → Fin r → Fin n := fun S hS =>
    fun j => (S.orderEmbOfFin hS) j
  let toCons : {S : Finset (Fin n) // S.card = r} → PosConstraint (counterLang3 r hr) n := fun S =>
    ⟨⟨relR3 r, by simp [counterLang3]⟩, mkScope S.1 S.2⟩
  have hrange (S : {S : Finset (Fin n) // S.card = r}) :
      univ.image (mkScope S.1 S.2) = S.1 := by
    ext x
    simp only [mem_image, mem_univ, true_and, mkScope]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ Finset.orderEmbOfFin_mem S.1 S.2 j,
      fun hx => by
        obtain ⟨j, hj⟩ := (S.1.orderIsoOfFin S.2).surjective ⟨x, hx⟩
        exact ⟨j, congrArg Subtype.val hj⟩⟩
  have hinj : Function.Injective toCons := by
    intro S₁ S₂ h
    have hsc : mkScope S₁.1 S₁.2 = mkScope S₂.1 S₂.2 := congrArg PosConstraint.scope h
    apply Subtype.ext
    rw [← hrange S₁, ← hrange S₂, hsc]
  let I : Finset (PosConstraint (counterLang3 r hr) n) := univ.image toCons
  have hcard : I.card = Nat.choose n r := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_subtype]
    have hpow : (univ.filter fun S : Finset (Fin n) => S.card = r) = powersetCard r univ := by
      ext S; simp [mem_powersetCard]
    rw [hpow, card_powersetCard, card_univ, Fintype.card_fin]
  have hnr : PosNonRedundant I := by
    rw [posNonRedundant_iff_forall_exists_witness]
    intro c hc
    obtain ⟨S, -, rfl⟩ := mem_image.1 hc
    let a : Fin n → ZMod 3 := fun x => if x ∈ S.1 then 0 else 1
    refine ⟨a, ?_, ?_⟩
    · intro d hd
      obtain ⟨hdne, hdmem⟩ := mem_erase.1 hd
      obtain ⟨T, -, rfl⟩ := mem_image.1 hdmem
      have hTS : T ≠ S := fun h => hdne (congrArg toCons h)
      have hnot_sub : ¬ T.1 ⊆ S.1 := fun hsub =>
        hTS (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [S.2, T.2])))
      obtain ⟨x, hxT, hxS⟩ := Finset.not_subset.1 hnot_sub
      have hx_img : x ∈ univ.image (mkScope T.1 T.2) := by rwa [hrange T]
      obtain ⟨j, -, hj⟩ := mem_image.1 hx_img
      simp only [satisfiesPosConstraint_iff, toCons, relR3, mem_erase, mem_univ, and_true]
      intro hzero
      have hj0 := congrFun hzero j
      simp only [hj, a, hxS, ↓reduceIte] at hj0
      exact (by decide : (1 : ZMod 3) ≠ 0) hj0
    · simp only [satisfiesPosConstraint_iff, toCons, relR3, mem_erase, mem_univ, and_true, not_not]
      funext j
      have hjS : mkScope S.1 S.2 j ∈ S.1 := Finset.orderEmbOfFin_mem S.1 S.2 j
      simp [a, hjS]
  exact hcard ▸ card_le_posNrd hnr

/-- Upper bound `posNrd (counterLang3 r hr) n ≤ 3 * n ^ r` (`main.tex:782, 790`). -/
theorem posNrd_counterLang3_le {r : ℕ} (hr : 0 < r) (n : ℕ) :
    posNrd (counterLang3 r hr) n ≤ 3 * n ^ r := by
  have hcard : (counterLang3 r hr).card ≤ 3 := by
    calc (counterLang3 r hr).card ≤ ({relU1 r hr, relU2 r hr} : Language 3 r).card + 1 :=
          card_insert_le _ _
      _ ≤ ({relU2 r hr} : Language 3 r).card + 1 + 1 := Nat.add_le_add_right (card_insert_le _ _) 1
      _ = 3 := by simp
  exact (posNrd_le_card _ n).trans (Nat.mul_le_mul_right (n ^ r) hcard)

/-- **Non-symmetry of `ℰ` for `counterLang3 r hr` (`main.tex:785-787`)**: at `n = 2`,
`a = (0, 1)` and `b = (2, 1)` satisfy `(a, b) ∈ ℰ` but `(b, a) ∉ ℰ`. -/
theorem counterLang3_posImplies_not_symm {r : ℕ} (hr : 0 < r) :
    let a : Fin 2 → ZMod 3 := ![0, 1]
    let b : Fin 2 → ZMod 3 := ![2, 1]
    posImplies (counterLang3 r hr) 2 a b ∧ ¬ posImplies (counterLang3 r hr) 2 b a := by
  intro a b
  constructor
  · rw [posImplies_iff_forall_constraint]
    intro c hac
    have hrel := c.rel.2
    simp only [counterLang3, mem_insert, mem_singleton] at hrel
    rcases hrel with hR | hU1 | hU2
    · simp only [satisfiesPosConstraint_iff, hR, relR3, mem_erase, mem_univ, and_true] at hac ⊢
      intro hbz
      have h0 := congrFun hbz ⟨0, hr⟩
      generalize hsc : c.scope ⟨0, hr⟩ = idx at h0
      fin_cases idx
      · simp only [b] at h0
        exact (by decide : (2 : ZMod 3) ≠ 0) h0
      · simp [b] at h0
    · simp only [satisfiesPosConstraint_iff, hU1, relU1, mem_filter, mem_univ, true_and] at hac ⊢
      generalize hsc : c.scope ⟨0, hr⟩ = idx at hac ⊢
      fin_cases idx
      · simp [a] at hac
      · simp [b]
    · simp only [satisfiesPosConstraint_iff, hU2, relU2, mem_filter, mem_univ, true_and] at hac ⊢
      generalize hsc : c.scope ⟨0, hr⟩ = idx at hac ⊢
      fin_cases idx
      · simp only [a] at hac
        exact absurd hac (by decide : (0 : ZMod 3) ≠ 2)
      · simp only [a] at hac
        exact absurd hac (by decide : (1 : ZMod 3) ≠ 2)
  · intro hba
    let c : PosConstraint (counterLang3 r hr) 2 :=
      ⟨⟨relU2 r hr, by simp [counterLang3]⟩, fun _ => 0⟩
    have hbc : satisfiesPosConstraint b c := by
      simp [satisfiesPosConstraint_iff, c, relU2, b]
    have hac : satisfiesPosConstraint a c := (posImplies_iff_forall_constraint.1 hba) c hbc
    simp only [satisfiesPosConstraint_iff, c, relU2, mem_filter, mem_univ, true_and, a,
      Matrix.cons_val_zero] at hac
    exact absurd hac (by decide : (0 : ZMod 3) ≠ 2)

/-! ### Section 4.3.2: Singleton binary counterexample over `[4]` (`main.tex:792-813`) -/

/-- The binary relation `T = {(0,3), (3,0), (1,2), (2,1), (2,3), (3,2)} ⊆ [4]^2`
(`main.tex:795-797`). -/
def relT4 : Relation 4 2 :=
  univ.filter fun v =>
    (v 0 = 2 ∨ v 0 = 3 ∨ v 1 = 2 ∨ v 1 = 3) ∧ (v 0).val % 2 ≠ (v 1).val % 2

/-- The singleton binary counterexample language `Γ = {T}` over `[4]` (`main.tex:797`). -/
def counterLang4 : Language 4 2 :=
  {relT4}

theorem counterLang4_card : counterLang4.card = 1 :=
  card_singleton relT4

theorem counterLang4_nonempty : ∀ R ∈ counterLang4, R.Nonempty := by
  intro R hR
  have hEq : R = relT4 := mem_singleton.1 hR
  subst hEq
  exact ⟨![2, 3], by decide⟩

theorem counterLang4_nonConstantSatisfiable : counterLang4.NonConstantSatisfiable := by
  rintro ⟨c, hc⟩
  have h := hc relT4 (mem_singleton_self _)
  simp [relT4] at h

private theorem mem_relT4_iff (v : Fin 2 → ZMod 4) :
    v ∈ relT4 ↔ (v 0 = 2 ∨ v 0 = 3 ∨ v 1 = 2 ∨ v 1 = 3) ∧ (v 0).val % 2 ≠ (v 1).val % 2 := by
  simp [relT4]

private theorem pair_mem_relT4_03 : (![(0 : ZMod 4), 3]) ∈ relT4 := by decide
private theorem pair_mem_relT4_21 : (![(2 : ZMod 4), 1]) ∈ relT4 := by decide
private theorem pair_mem_relT4_23 : (![(2 : ZMod 4), 3]) ∈ relT4 := by decide
private theorem pair_mem_relT4_32 : (![(3 : ZMod 4), 2]) ∈ relT4 := by decide
private theorem pair_notMem_relT4_01 : (![(0 : ZMod 4), 1]) ∉ relT4 := by decide

private theorem fin2_eq_vec {α : Type*} (f : Fin 2 → α) : f = ![f 0, f 1] := by
  funext j
  fin_cases j <;> rfl

/-- **Equivalence with graph `2`-colorability / bipartiteness (`main.tex:801`)**: a positive
`CSP({T})` instance `I` is satisfiable iff the underlying edge set admits a proper `2`-coloring. -/
theorem posSatisfiable_counterLang4_iff_twoColorable {n : ℕ}
    (I : Finset (PosConstraint counterLang4 n)) :
    PosSatisfiable I ↔ ∃ col : Fin n → Bool, ∀ e ∈ I, col (e.scope 0) ≠ col (e.scope 1) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i => decide ((a i).val % 2 = 1), fun e he => ?_⟩
    have hsat := ha e he
    have hrel : e.rel.1 = relT4 := mem_singleton.1 e.rel.2
    simp only [satisfiesPosConstraint_iff, hrel, mem_relT4_iff] at hsat
    have hne := hsat.2
    have hm0 : (a (e.scope 0)).val % 2 = 0 ∨ (a (e.scope 0)).val % 2 = 1 :=
      Nat.mod_two_eq_zero_or_one _
    have hm1 : (a (e.scope 1)).val % 2 = 0 ∨ (a (e.scope 1)).val % 2 = 1 :=
      Nat.mod_two_eq_zero_or_one _
    rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1 <;> simp_all
  · rintro ⟨col, hcol⟩
    refine ⟨fun i => if col i then 3 else 2, fun e he => ?_⟩
    have hrel : e.rel.1 = relT4 := mem_singleton.1 e.rel.2
    have hne := hcol e he
    simp only [satisfiesPosConstraint_iff, hrel]
    rw [fin2_eq_vec (fun j => if col (e.scope j) then (3 : ZMod 4) else 2)]
    cases hc0 : col (e.scope 0) <;> cases hc1 : col (e.scope 1)
    · exact absurd (hc0.trans hc1.symm) hne
    · simpa only [Bool.false_eq_true, ↓reduceIte] using pair_mem_relT4_23
    · simpa only [Bool.false_eq_true, ↓reduceIte] using pair_mem_relT4_32
    · exact absurd (hc0.trans hc1.symm) hne

/-- Bridge to Mathlib's `SimpleGraph.IsBipartite` for loopless positive `CSP({T})` instances
(`main.tex:801`). -/
theorem posSatisfiable_counterLang4_iff_isBipartite {n : ℕ}
    (I : Finset (PosConstraint counterLang4 n))
    (hloopless : ∀ e ∈ I, e.scope 0 ≠ e.scope 1) :
    let G : SimpleGraph (Fin n) :=
      { Adj := fun u v => ∃ e ∈ I,
          (e.scope 0 = u ∧ e.scope 1 = v) ∨ (e.scope 0 = v ∧ e.scope 1 = u)
        symm := ⟨fun _ _ ⟨e, he, h⟩ => ⟨e, he, h.symm⟩⟩
        loopless := ⟨fun u ⟨e, he, h⟩ => by
          rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · exact hloopless e he (h0.trans h1.symm)
          · exact hloopless e he (h0.trans h1.symm)⟩ }
    PosSatisfiable I ↔ G.IsBipartite := by
  intro G
  rw [posSatisfiable_counterLang4_iff_twoColorable]
  constructor
  · rintro ⟨col, hcol⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => if col v then (1 : Fin 2) else 0) ?_⟩
    rintro u v ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have h := hcol e he
      cases hc0 : col (e.scope 0) <;> cases hc1 : col (e.scope 1) <;> simp_all
    · have h := hcol e he
      cases hc0 : col (e.scope 0) <;> cases hc1 : col (e.scope 1) <;> simp_all
  · rintro ⟨c⟩
    refine ⟨fun v => decide (c v = 1), fun e he => ?_⟩
    have hadj : G.Adj (e.scope 0) (e.scope 1) := ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
    have hne : c (e.scope 0) ≠ c (e.scope 1) := c.valid hadj
    generalize h0 : c (e.scope 0) = x0 at hne ⊢
    generalize h1 : c (e.scope 1) = x1 at hne ⊢
    fin_cases x0 <;> fin_cases x1 <;> simp_all

/-! #### Explicit deterministic `O(n log n)`-space single-pass streaming bipartiteness algorithm -/

/-- State of the single-pass streaming bipartiteness algorithm: an odd-cycle flag `bad` and for
each vertex its current component representative and `2`-coloring parity. -/
abbrev BipState (n : ℕ) : Type :=
  Bool × (Fin n → Fin n × Bool)

/-- Deterministic single-pass streaming algorithm for positive `CSP({T})` satisfiability
(bipartiteness) maintaining component representatives and parities (`main.tex:801`). -/
def bipartiteStreamAlg (n : ℕ) :
    Algorithm (BipState n) (PosConstraint counterLang4 n) Bool where
  init := (false, fun v => (v, false))
  update st e :=
    let u := e.scope 0
    let v := e.scope 1
    let ru := (st.2 u).1
    let pu := (st.2 u).2
    let rv := (st.2 v).1
    let pv := (st.2 v).2
    if st.1 then st
    else if ru = rv then (decide (pu = pv), st.2)
    else (false, fun w =>
      if (st.2 w).1 = rv then (ru, xor (st.2 w).2 (decide (pu = pv))) else st.2 w)
  output st := !st.1

private theorem bool_parity_merge :
    ∀ (cx cy cu cv fx fy pu pv : Bool),
      (cx == cu) = (fx == pu) → (cy == cv) = (fy == pv) → cu ≠ cv →
      (cx == cy) = (fx == xor fy (decide (pu = pv))) := by
  decide

private theorem bool_parity_merge_symm :
    ∀ (cx cy cu cv fx fy pu pv : Bool),
      (cx == cv) = (fx == pv) → (cy == cu) = (fy == pu) → cu ≠ cv →
      (cx == cy) = (xor fx (decide (pu = pv)) == fy) := by
  decide

private theorem bool_xor_ne_self :
    ∀ (pu pv : Bool), pu ≠ xor pv (decide (pu = pv)) := by
  decide

private theorem bool_xor_ne_of_ne :
    ∀ (a b fl : Bool), a ≠ b → xor a fl ≠ xor b fl := by
  decide

private theorem bool_beq_xor :
    ∀ (a b fl : Bool), (xor a fl == xor b fl) = (a == b) := by
  decide

private def BipInv {n : ℕ} (seen : Finset (PosConstraint counterLang4 n)) (st : BipState n) :
    Prop :=
  (st.1 = true → ¬ ∃ col : Fin n → Bool, ∀ e ∈ seen, col (e.scope 0) ≠ col (e.scope 1)) ∧
  (st.1 = false →
    (∀ e ∈ seen, (st.2 (e.scope 0)).1 = (st.2 (e.scope 1)).1) ∧
    (∀ e ∈ seen, (st.2 (e.scope 0)).2 ≠ (st.2 (e.scope 1)).2) ∧
    (∀ x y : Fin n, (st.2 x).1 = (st.2 y).1 →
      ∀ col : Fin n → Bool, (∀ e ∈ seen, col (e.scope 0) ≠ col (e.scope 1)) →
        (col x == col y) = ((st.2 x).2 == (st.2 y).2)))

private theorem bipInv_init (n : ℕ) :
    BipInv (∅ : Finset (PosConstraint counterLang4 n)) (bipartiteStreamAlg n).init := by
  refine ⟨fun h => absurd h Bool.false_ne_true, fun _ => ?_⟩
  refine ⟨fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _), ?_⟩
  intro x y hxy col _
  have hxeq : x = y := hxy
  subst hxeq
  simp [bipartiteStreamAlg]

private theorem bipInv_step {n : ℕ} {seen : Finset (PosConstraint counterLang4 n)}
    {st : BipState n} (hinv : BipInv seen st) (e : PosConstraint counterLang4 n) :
    BipInv (insert e seen) ((bipartiteStreamAlg n).update st e) := by
  rcases st with ⟨bad, f⟩
  set u := e.scope 0
  set v := e.scope 1
  set ru := (f u).1
  set pu := (f u).2
  set rv := (f v).1
  set pv := (f v).2
  by_cases hbad : bad = true
  · have hupd : (bipartiteStreamAlg n).update (bad, f) e = (true, f) := by
      dsimp only [bipartiteStreamAlg]
      rw [hbad]
      rfl
    rw [hupd]
    refine ⟨fun _ ⟨col, hcol⟩ => hinv.1 hbad ⟨col, fun d hd => hcol d (mem_insert_of_mem hd)⟩,
      fun h => Bool.noConfusion h⟩
  · have hbadf : bad = false := Bool.eq_false_iff.2 hbad
    obtain ⟨hcomp, hcolf, hforce⟩ := hinv.2 hbadf
    by_cases hrep : ru = rv
    · have hupd : (bipartiteStreamAlg n).update (bad, f) e = (decide (pu = pv), f) := by
        dsimp only [bipartiteStreamAlg]
        change (if bad = true then (bad, f)
          else if ru = rv then (decide (pu = pv), f) else _) = _
        rw [ite_eq_right hbad, ite_eq_left hrep]
      rw [hupd]
      by_cases hp : pu = pv
      · refine ⟨fun _ ⟨col, hcol⟩ => ?_, fun h => by
          have : decide (pu = pv) = true := decide_eq_true hp
          exact Bool.noConfusion (this.symm.trans h)⟩
        have hseen : ∀ d ∈ seen, col (d.scope 0) ≠ col (d.scope 1) :=
          fun d hd => hcol d (mem_insert_of_mem hd)
        have hfuv := hforce u v hrep col hseen
        have huv : col u ≠ col v := hcol e (mem_insert_self _ _)
        have h1 : (col u == col v) = false := beq_eq_false_iff_ne.2 huv
        have h2 : ((f u).2 == (f v).2) = true := beq_iff_eq.2 hp
        rw [h1, h2] at hfuv
        exact Bool.noConfusion hfuv
      · refine ⟨fun h => by
          have : decide (pu = pv) = false := decide_eq_false hp
          exact Bool.noConfusion (this.symm.trans h), fun _ => ⟨?_, ?_, ?_⟩⟩
        · intro d hd
          rcases mem_insert.1 hd with rfl | hd'
          · exact hrep
          · exact hcomp d hd'
        · intro d hd
          rcases mem_insert.1 hd with rfl | hd'
          · exact hp
          · exact hcolf d hd'
        · intro x y hxy col hcol
          exact hforce x y hxy col (fun d hd => hcol d (mem_insert_of_mem hd))
    · let flip : Bool := decide (pu = pv)
      let f' : Fin n → Fin n × Bool := fun w =>
        if (f w).1 = rv then (ru, xor (f w).2 flip) else f w
      have hupd : (bipartiteStreamAlg n).update (bad, f) e = (false, f') := by
        dsimp only [bipartiteStreamAlg]
        change (if bad = true then (bad, f)
          else if ru = rv then (decide (pu = pv), f) else (false, f')) = _
        rw [ite_eq_right hbad, ite_eq_right hrep]
      rw [hupd]
      refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨?_, ?_, ?_⟩⟩
      · intro d hd
        rcases mem_insert.1 hd with rfl | hd'
        · change (f' u).1 = (f' v).1
          dsimp only [f']
          rw [ite_eq_right hrep, ite_eq_left rfl]
        · have heq := hcomp d hd'
          dsimp only [f']
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd (heq.symm.trans h1) h2
          · exact absurd (heq.trans h2) h1
          · exact heq
      · intro d hd
        rcases mem_insert.1 hd with rfl | hd'
        · change (f' u).2 ≠ (f' v).2
          dsimp only [f']
          rw [ite_eq_right hrep, ite_eq_left rfl]
          exact bool_xor_ne_self pu pv
        · have heq := hcomp d hd'
          have hne := hcolf d hd'
          dsimp only [f']
          split_ifs with h1 h2 h2
          · exact bool_xor_ne_of_ne _ _ flip hne
          · exact absurd (heq.symm.trans h1) h2
          · exact absurd (heq.trans h2) h1
          · exact hne
      · intro x y hxy col hcol
        have hseen : ∀ d ∈ seen, col (d.scope 0) ≠ col (d.scope 1) :=
          fun d hd => hcol d (mem_insert_of_mem hd)
        have huv : col u ≠ col v := hcol e (mem_insert_self _ _)
        change (f' x).1 = (f' y).1 at hxy
        change (col x == col y) = ((f' x).2 == (f' y).2)
        dsimp only [f'] at hxy ⊢
        by_cases hx : (f x).1 = rv <;> by_cases hy : (f y).1 = rv
        · rw [ite_eq_left hx, ite_eq_left hy]
          rw [bool_beq_xor]
          exact hforce x y (hx.trans hy.symm) col hseen
        · rw [ite_eq_left hx, ite_eq_right hy] at hxy ⊢
          have h1 := hforce x v hx col hseen
          have h2 := hforce y u hxy.symm col hseen
          exact bool_parity_merge_symm (col x) (col y) (col u) (col v) (f x).2 (f y).2 pu pv
            h1 h2 huv
        · rw [ite_eq_right hx, ite_eq_left hy] at hxy ⊢
          have h1 := hforce x u hxy col hseen
          have h2 := hforce y v hy col hseen
          exact bool_parity_merge (col x) (col y) (col u) (col v) (f x).2 (f y).2 pu pv
            h1 h2 huv
        · rw [ite_eq_right hx, ite_eq_right hy] at hxy ⊢
          exact hforce x y hxy col hseen

private theorem bipInv_foldl {n : ℕ} (s : List (PosConstraint counterLang4 n))
    (seen : Finset (PosConstraint counterLang4 n)) (st : BipState n) (hinv : BipInv seen st) :
    BipInv (seen ∪ s.toFinset) ((bipartiteStreamAlg n).stateFrom st s) := by
  induction s generalizing seen st with
  | nil => simpa using hinv
  | cons e rest ih =>
    simp only [Algorithm.stateFrom_cons, List.toFinset_cons]
    have hstep := bipInv_step hinv e
    have hres := ih (insert e seen) _ hstep
    have hunion : insert e seen ∪ rest.toFinset = seen ∪ insert e rest.toFinset := by
      ext x; simp
    rwa [hunion] at hres

/-- **`O(n log n)`-space deterministic streaming satisfiability for `counterLang4`
(`main.tex:801`)**: `bipartiteStreamAlg n` decides positive `CSP({T})` satisfiability
deterministically in `1 + n * (1 + Nat.clog 2 n)` bits of space (bounded by
`(4 / Real.log 2) * n * Real.log n` for `n ≥ 2`). -/
theorem counter4_nlogn_streaming :
    (∀ n : ℕ, ∀ s : List (PosConstraint counterLang4 n),
      posStreamSatRel counterLang4 n s ((bipartiteStreamAlg n).run s)) ∧
    (∀ n L : ℕ, (bipartiteStreamAlg n).SpaceLE L (1 + n * (1 + Nat.clog 2 n))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ((1 + n * (1 + Nat.clog 2 n) : ℕ) : ℝ) ≤ C * (n : ℝ) * Real.log n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n s
    set st := (bipartiteStreamAlg n).state s
    have hinv : BipInv s.toFinset st := by
      dsimp only [st, Algorithm.state]
      simpa only [empty_union] using bipInv_foldl s ∅ (bipartiteStreamAlg n).init (bipInv_init n)
    change (!st.1) = decide (PosSatisfiable s.toFinset)
    rw [Bool.eq_iff_iff, decide_eq_true_eq, posSatisfiable_counterLang4_iff_twoColorable]
    cases hbad : st.1
    · simp only [Bool.not_false, true_iff]
      exact ⟨fun v => (st.2 v).2, (hinv.2 hbad).2.1⟩
    · simp only [Bool.not_true, Bool.false_eq_true, false_iff]
      exact hinv.1 hbad
  · intro n L
    refine Algorithm.spaceLE_of_card_le ?_
    have hn : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
    calc Fintype.card (BipState n)
        = 2 * (n * 2) ^ n := by
          simp [BipState, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      _ ≤ 2 * (2 ^ Nat.clog 2 n * 2) ^ n :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.mul_le_mul_right 2 hn) n)
      _ = 2 ^ (1 + n * (1 + Nat.clog 2 n)) := by
          rw [mul_comm (2 ^ Nat.clog 2 n) 2, ← pow_succ', ← pow_mul, mul_comm (Nat.clog 2 n + 1) n,
            add_comm (Nat.clog 2 n) 1, pow_add, pow_one]
  · refine ⟨4 / Real.log 2, div_pos (by norm_num) (Real.log_pos (by norm_num)), fun n hn => ?_⟩
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_ge : Real.log 2 ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hone_le : (1 : ℝ) ≤ Real.log n / Real.log 2 := (one_le_div hlog2_pos).2 hlog_ge
    have hclog := nat_clog_two_le_two_mul_log_div hn
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : (1 : ℝ) ≤ (n : ℝ) * (Real.log n / Real.log 2) := by nlinarith
    have h2 : (n : ℝ) * (1 + (Nat.clog 2 n : ℝ)) ≤
        (n : ℝ) * (3 * (Real.log n / Real.log 2)) := by
      refine mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    push_cast
    calc (1 : ℝ) + (n : ℝ) * (1 + (Nat.clog 2 n : ℝ))
        ≤ (n : ℝ) * (Real.log n / Real.log 2) + (n : ℝ) * (3 * (Real.log n / Real.log 2)) :=
          add_le_add h1 h2
      _ = 4 / Real.log 2 * (n : ℝ) * Real.log n := by ring

/-- **Quadratic non-redundancy for `counterLang4` (`main.tex:804-808`)**:
`(n / 2) * ((n + 1) / 2) ≤ posNrd counterLang4 n ≤ n ^ 2`. -/
theorem half_mul_le_posNrd_counterLang4 (n : ℕ) :
    (n / 2) * ((n + 1) / 2) ≤ posNrd counterLang4 n := by
  let L : Finset (Fin n) := univ.filter fun i => i.1 < n / 2
  let R : Finset (Fin n) := univ.filter fun j => n / 2 ≤ j.1
  let toEdge : Fin n × Fin n → PosConstraint counterLang4 n := fun p =>
    ⟨⟨relT4, mem_singleton_self _⟩, ![p.1, p.2]⟩
  have hinj : Function.Injective toEdge := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have hs : (![i₁, j₁] : Fin 2 → Fin n) = ![i₂, j₂] := congrArg PosConstraint.scope h
    exact Prod.ext (congrFun hs 0) (congrFun hs 1)
  let I : Finset (PosConstraint counterLang4 n) := (L ×ˢ R).image toEdge
  have hLcard : L.card = n / 2 := by
    let e : Fin (n / 2) ↪ Fin n := Fin.castLEEmb (Nat.div_le_self n 2)
    have hL : L = univ.map e := by
      ext i
      simp only [L, mem_filter, mem_univ, true_and, mem_map, e, Fin.castLEEmb_apply]
      exact ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
    rw [hL, card_map, card_univ, Fintype.card_fin]
  have hRcard : R.card = (n + 1) / 2 := by
    have hsum : L.card + R.card = n := by
      simpa [L, R, not_lt] using card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun i => i.1 < n / 2)
    omega
  have hIcard : I.card = (n / 2) * ((n + 1) / 2) := by
    rw [card_image_of_injective _ hinj, card_product, hLcard, hRcard]
  have hnr : PosNonRedundant I := by
    rw [posNonRedundant_iff_forall_exists_witness]
    intro c hc
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.1 hc
    obtain ⟨hiL, hjR⟩ := mem_product.1 hij
    have hi_lt : i.1 < n / 2 := (mem_filter.1 hiL).2
    have hj_ge : n / 2 ≤ j.1 := (mem_filter.1 hjR).2
    let a : Fin n → ZMod 4 := fun x =>
      if x = i then 0
      else if x = j then 1
      else if x.1 < n / 2 then 2
      else 3
    refine ⟨a, ?_, ?_⟩
    · intro d hd
      obtain ⟨hdne, hdmem⟩ := mem_erase.1 hd
      obtain ⟨⟨i', j'⟩, hij', rfl⟩ := mem_image.1 hdmem
      obtain ⟨hi'L, hj'R⟩ := mem_product.1 hij'
      have hi'_lt : i'.1 < n / 2 := (mem_filter.1 hi'L).2
      have hj'_ge : n / 2 ≤ j'.1 := (mem_filter.1 hj'R).2
      have hij_ne : (i', j') ≠ (i, j) := fun h => hdne (congrArg toEdge h)
      have hi'j : i' ≠ j := fun h => by subst h; omega
      have hj'i : j' ≠ i := fun h => by subst h; omega
      have hnotlt : ¬ j'.1 < n / 2 := by omega
      change (fun t : Fin 2 => a (![i', j'] t)) ∈ relT4
      rw [fin2_eq_vec (fun t : Fin 2 => a (![i', j'] t))]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      by_cases hi' : i' = i
      · have hj' : j' ≠ j := fun h => hij_ne (Prod.ext hi' h)
        have ha1 : a i' = 0 := by simp [a, hi']
        have ha2 : a j' = 3 := by simp [a, hj'i, hj', hnotlt]
        rw [ha1, ha2]
        exact pair_mem_relT4_03
      · by_cases hj' : j' = j
        · have hij : j ≠ i := fun h => by subst h; omega
          have ha1 : a i' = 2 := by simp [a, hi', hi'j, hi'_lt]
          have ha2 : a j' = 1 := by simp [a, hj', hij]
          rw [ha1, ha2]
          exact pair_mem_relT4_21
        · have ha1 : a i' = 2 := by simp [a, hi', hi'j, hi'_lt]
          have ha2 : a j' = 3 := by simp [a, hj'i, hj', hnotlt]
          rw [ha1, ha2]
          exact pair_mem_relT4_23
    · have hij_ne : j ≠ i := fun h => by subst h; omega
      change (fun t : Fin 2 => a (![i, j] t)) ∉ relT4
      rw [fin2_eq_vec (fun t : Fin 2 => a (![i, j] t))]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have ha1 : a i = 0 := by simp [a]
      have ha2 : a j = 1 := by simp [a, hij_ne]
      rw [ha1, ha2]
      exact pair_notMem_relT4_01
  exact hIcard ▸ card_le_posNrd hnr

theorem posNrd_counterLang4_le (n : ℕ) : posNrd counterLang4 n ≤ n ^ 2 := by
  simpa [counterLang4_card] using posNrd_le_card counterLang4 n

private theorem counter4_ab_step :
    ∀ (x y : Fin 3),
      (![(![(0 : ZMod 4), 1, 3] x), (![(0 : ZMod 4), 1, 3] y)] ∈ relT4) →
      (![(![(2 : ZMod 4), 1, 3] x), (![(2 : ZMod 4), 1, 3] y)] ∈ relT4) := by
  decide

/-- **Non-symmetry of `ℰ` for `counterLang4` (`main.tex:809-811`)**: at `n = 3`,
`a = (0, 1, 3)` and `b = (2, 1, 3)` satisfy `(a, b) ∈ ℰ` but `(b, a) ∉ ℰ`. -/
theorem counterLang4_posImplies_not_symm :
    let a : Fin 3 → ZMod 4 := ![0, 1, 3]
    let b : Fin 3 → ZMod 4 := ![2, 1, 3]
    posImplies counterLang4 3 a b ∧ ¬ posImplies counterLang4 3 b a := by
  intro a b
  constructor
  · rw [posImplies_iff_forall_constraint]
    intro c hac
    have hrel : c.rel.1 = relT4 := mem_singleton.1 c.rel.2
    simp only [satisfiesPosConstraint_iff, hrel] at hac ⊢
    rw [fin2_eq_vec (fun j => a (c.scope j))] at hac
    rw [fin2_eq_vec (fun j => b (c.scope j))]
    exact counter4_ab_step (c.scope 0) (c.scope 1) hac
  · intro hba
    let c : PosConstraint counterLang4 3 := ⟨⟨relT4, mem_singleton_self _⟩, ![0, 1]⟩
    have hbc : satisfiesPosConstraint b c := by
      change (fun j : Fin 2 => b (![0, 1] j)) ∈ relT4
      rw [fin2_eq_vec (fun j : Fin 2 => b (![0, 1] j))]
      exact pair_mem_relT4_21
    have hac : satisfiesPosConstraint a c := (posImplies_iff_forall_constraint.1 hba) c hbc
    change (fun j : Fin 2 => a (![0, 1] j)) ∈ relT4 at hac
    rw [fin2_eq_vec (fun j : Fin 2 => a (![0, 1] j))] at hac
    exact pair_notMem_relT4_01 hac

/-! ### Joint non-vacuity witnesses on concrete intended-domain CSPs -/

/-- Positive Boolean `2`-coloring (graph bipartiteness) language `{≠}` over `ZMod 2`. -/
def boolTwoColorLang : Language 2 2 :=
  {univ.filter fun v : Fin 2 → ZMod 2 => v 0 ≠ v 1}

/-- Joint non-vacuity witness for **Theorem `thm:main`** (`main_theorem`) on `2-SAT`. -/
theorem main_theorem_nonvacuous :
    (kSATLang 2).NonTrivial ∧ 1 ≤ nrd (kSATLang 2) 2 := by
  refine ⟨kSATLang_nonTrivial (by norm_num), ?_⟩
  have h := choose_two_le_nrd_twoSAT 2
  simpa using h

/-- Joint non-vacuity witness for **Theorem `thm:main-bool-nolit`** (`main_pos_boolean_theorem`)
on positive Boolean `2`-coloring (`{≠}`). -/
theorem main_pos_boolean_theorem_nonvacuous :
    (∀ R ∈ boolTwoColorLang, R.Nonempty) ∧
      boolTwoColorLang.NonConstantSatisfiable ∧
      1 ≤ posNrd boolTwoColorLang 2 := by
  have hne : ∀ R ∈ boolTwoColorLang, R.Nonempty := by
    intro R hR
    have hEq : R = univ.filter fun v : Fin 2 → ZMod 2 => v 0 ≠ v 1 := mem_singleton.1 hR
    subst hEq
    exact ⟨![0, 1], by decide⟩
  have hnc : boolTwoColorLang.NonConstantSatisfiable := by
    rintro ⟨c, hc⟩
    have h := hc _ (mem_singleton_self _)
    simp at h
  have hnt := Language.nonTrivial_of_nonConstantSatisfiable hne hnc
  refine ⟨hne, hnc, ?_⟩
  have h := div_le_posNrd_of_nonTrivial hnt 2
  simpa using h

end Papers.arxiv_2604_21922
