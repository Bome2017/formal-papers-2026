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

public import Papers.arxiv_2605_18248.CountableSat
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Pumpability, Finite Triangle Ramsey, and Dimension Reduction

This module formalizes Section 4.1 (Lemmas 4.2 and 4.4, Definition of pumpable pair, and Remark
4.5) of Alexander Rabinovich, "Decidability of MSO Reparameterization over Countable Chains"
(`arXiv:2605.18248`).

## Main definitions

- `Papers.arxiv_2605_18248.triangleRamsey`: computable finite multicolor triangle Ramsey bound.
- `Papers.arxiv_2605_18248.IsPumpablePair`, `isPumpablePairB`: semantic definition and
  computable decision procedure for pumpable pairs of rank-`q` sentence types.
- `Papers.arxiv_2605_18248.pumpRank`, `pumpBound`: computable rank and threshold constants for
  Lemma 4.2 (`lem:pump-eq`).
- `Papers.arxiv_2605_18248.elimCoordFormula`: the `m`-dimensional coordinate-projection
  formula eliminating variable `x_i` from an `(m + 1)`-ary formula (`lem:decrease-dimension`).

## Main results

- `Papers.arxiv_2605_18248.exists_mono_triangle`: finite multicolor triangle Ramsey theorem.
- `Papers.arxiv_2605_18248.isPumpablePairB_iff`: decidability of pumpability over countable
  chains.
- `Papers.arxiv_2605_18248.lem_pump_eq`: Lemma 4.2 (`lem:pump-eq`) characterizing arbitrarily
  many realizations of a unary formula `φ(x)` over countable chains.
- `Papers.arxiv_2605_18248.decrease_dimension`: Lemma 4.4 (`lem:decrease-dimension`) and
  Remark 4.5 (`IsCoordReparameterization`).
- `Papers.arxiv_2605_18248.lem_pump_eq_literal_counterexample`,
  `lem_decrease_dimension_literal_counterexample`: public counterexamples documenting the two
  Case-1 source notes for `lem:pump-eq` and `lem:decrease-dimension`.

## References

- A. Rabinovich, *Decidability of MSO Reparameterization over Countable Chains*,
  arXiv:2605.18248 (2026).
-/

public section

namespace Papers.arxiv_2605_18248

/-! ### Finite Multicolor Triangle Ramsey Theorem -/

/-- Computable upper bound for the `H`-color Ramsey number `R(3, ..., 3)`. -/
def triangleRamsey : ℕ → ℕ
  | 0 => 2
  | H + 1 => (H + 1) * triangleRamsey H + 2

/-- Every `H`-coloring of pairs `i < j` in `Fin (triangleRamsey H)` has a monochromatic triangle. -/
theorem exists_mono_triangle_fin :
    ∀ (H : ℕ) (c : Fin (triangleRamsey H) → Fin (triangleRamsey H) → Fin H),
      ∃ i j k : Fin (triangleRamsey H), i < j ∧ j < k ∧ c i j = c j k ∧ c j k = c i k
  | 0, c => (c ⟨0, by decide⟩ ⟨1, by decide⟩).elim0
  | H + 1, c => by
      classical
      let N := triangleRamsey (H + 1)
      let R := triangleRamsey H
      let zero : Fin N := ⟨0, by simp [N, triangleRamsey]⟩
      let rest : Finset (Fin N) := Finset.univ.erase zero
      have hRestCard : (H + 1) * R < rest.card := by
        have hCard : rest.card = N - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        rw [hCard]
        change (H + 1) * R < (H + 1) * R + 2 - 1
        omega
      have hFiber : ∃ col₀ : Fin (H + 1), R < (rest.filter fun j => c zero j = col₀).card := by
        by_contra hAll
        push Not at hAll
        have hSum : rest.card =
            ∑ col : Fin (H + 1), (rest.filter fun j => c zero j = col).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext j; simp
          · intro a _ b _ hab
            rw [Function.onFun, Finset.disjoint_left]
            intro x hxa hxb
            exact hab ((Finset.mem_filter.mp hxa).2.symm.trans (Finset.mem_filter.mp hxb).2)
        have hLe : rest.card ≤ ∑ _ : Fin (H + 1), R := by
          rw [hSum]; exact Finset.sum_le_sum fun col _ => hAll col
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_id] at hLe
        omega
      obtain ⟨col₀, hFibCard⟩ := hFiber
      let S : Finset (Fin N) := rest.filter fun j => c zero j = col₀
      by_cases hTri : ∃ j ∈ S, ∃ k ∈ S, j < k ∧ c j k = col₀
      · obtain ⟨j, hjS, k, hkS, hjk, hcjk⟩ := hTri
        have hj0 : zero < j := by
          have hjne : j ≠ zero := (Finset.mem_erase.mp (Finset.mem_filter.mp hjS).1).1
          exact lt_of_le_of_ne (Nat.zero_le j.1) (Ne.symm hjne)
        have hcj : c zero j = col₀ := (Finset.mem_filter.mp hjS).2
        have hck : c zero k = col₀ := (Finset.mem_filter.mp hkS).2
        exact ⟨zero, j, k, hj0, hjk, hcj.trans hcjk.symm, hcjk.trans hck.symm⟩
      · push Not at hTri
        let emb : Fin S.card ↪o Fin N := S.orderEmbOfFin rfl
        have hRle : R ≤ S.card := le_of_lt hFibCard
        let f : Fin R → Fin N := fun u => emb ⟨u.1, lt_of_lt_of_le u.2 hRle⟩
        have hfMono : StrictMono f := fun u v huv => emb.strictMono huv
        have hfMem : ∀ u : Fin R, f u ∈ S := fun u => S.orderEmbOfFin_mem rfl _
        have hHpos : 0 < H := by
          by_contra h0
          have hHeq : H = 0 := by omega
          have h01 : (⟨0, by subst hHeq; simp [R, triangleRamsey]⟩ : Fin R) <
              ⟨1, by subst hHeq; simp [R, triangleRamsey]⟩ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
          have hNe := hTri (f ⟨0, by subst hHeq; simp [R, triangleRamsey]⟩) (hfMem _)
            (f ⟨1, by subst hHeq; simp [R, triangleRamsey]⟩) (hfMem _) (hfMono h01)
          have hAllEq : ∀ x : Fin (H + 1), x = col₀ := fun x => Fin.ext (by omega)
          exact hNe (hAllEq _)
        let dropCol : Fin (H + 1) → Fin H := fun a =>
          if hlt : a.1 < col₀.1 then ⟨a.1, by omega⟩
          else if hgt : col₀.1 < a.1 then ⟨a.1 - 1, by omega⟩
          else ⟨0, hHpos⟩
        have hDropInj : ∀ a b : Fin (H + 1),
            a ≠ col₀ → b ≠ col₀ → dropCol a = dropCol b → a = b := by
          intro a b ha hb hEq
          have ha' : a.1 ≠ col₀.1 := fun h => ha (Fin.ext h)
          have hb' : b.1 ≠ col₀.1 := fun h => hb (Fin.ext h)
          have hVal := congrArg Fin.val hEq
          dsimp only [dropCol] at hVal
          by_cases h1 : a.1 < col₀.1 <;> by_cases h2 : b.1 < col₀.1
          · simp only [h1, h2, ↓reduceDIte] at hVal; exact Fin.ext hVal
          · have h2' : col₀.1 < b.1 := by omega
            simp only [h1, h2, h2', ↓reduceDIte] at hVal; omega
          · have h1' : col₀.1 < a.1 := by omega
            simp only [h1, h1', h2, ↓reduceDIte] at hVal; omega
          · have h1' : col₀.1 < a.1 := by omega
            have h2' : col₀.1 < b.1 := by omega
            simp only [h1, h1', h2, h2', ↓reduceDIte] at hVal
            exact Fin.ext (by omega)
        obtain ⟨u, v, w, huv, hvw, h1, h2⟩ :=
          exists_mono_triangle_fin H (fun x y => dropCol (c (f x) (f y)))
        have hNe1 : c (f u) (f v) ≠ col₀ := hTri _ (hfMem u) _ (hfMem v) (hfMono huv)
        have hNe2 : c (f v) (f w) ≠ col₀ := hTri _ (hfMem v) _ (hfMem w) (hfMono hvw)
        have hNe3 : c (f u) (f w) ≠ col₀ := hTri _ (hfMem u) _ (hfMem w) (hfMono (lt_trans huv hvw))
        exact ⟨f u, f v, f w, hfMono huv, hfMono hvw,
          hDropInj _ _ hNe1 hNe2 h1, hDropInj _ _ hNe2 hNe3 h2⟩

/-- Finite multicolor triangle Ramsey theorem for any finite color type `α`. -/
theorem exists_mono_triangle {α : Type*} [Fintype α] {N : ℕ}
    (hN : triangleRamsey (Fintype.card α) ≤ N) (c : Fin N → Fin N → α) :
    ∃ i j k : Fin N, i < j ∧ j < k ∧ c i j = c j k ∧ c j k = c i k := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let incl : Fin (triangleRamsey (Fintype.card α)) → Fin N := fun u => ⟨u.1, lt_of_lt_of_le u.2 hN⟩
  obtain ⟨u, v, w, huv, hvw, h1, h2⟩ :=
    exists_mono_triangle_fin (Fintype.card α) (fun x y => e (c (incl x) (incl y)))
  exact ⟨incl u, incl v, incl w, huv, hvw, e.injective h1, e.injective h2⟩

/-! ### Cardinality Helpers -/

private theorem exists_finset_card_eq_of_le_encard {α : Type*} {S : Set α} :
    ∀ {N : ℕ}, (N : ℕ∞) ≤ S.encard → ∃ T : Finset α, (T : Set α) ⊆ S ∧ T.card = N
  | 0, _ => ⟨∅, by simp, rfl⟩
  | N + 1, h => by
      classical
      have hLe : (N : ℕ∞) ≤ S.encard := le_trans (by exact_mod_cast Nat.le_succ N) h
      obtain ⟨T, hTsub, hTcard⟩ := exists_finset_card_eq_of_le_encard hLe
      have hDiffNe : (S \ (T : Set α)).Nonempty := by
        by_contra hEmp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hEmp
        have hCardLe : S.encard ≤ (N : ℕ∞) := by
          calc S.encard ≤ (T : Set α).encard := Set.encard_le_encard hEmp
            _ = (T.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard T
            _ = (N : ℕ∞) := by rw [hTcard]
        have hBad : ((N + 1 : ℕ) : ℕ∞) ≤ (N : ℕ∞) := le_trans h hCardLe
        have hNat : N + 1 ≤ N := by exact_mod_cast hBad
        omega
      obtain ⟨x, hxS, hxT⟩ := hDiffNe
      refine ⟨insert x T, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyT
        · exact hxS
        · exact hTsub hyT
      · rw [Finset.card_insert_of_notMem hxT, hTcard]

private theorem exists_strictMono_of_le_encard {α : Type*} [LinearOrder α] {S : Set α} {N : ℕ}
    (h : (N : ℕ∞) ≤ S.encard) : ∃ a : Fin N → α, StrictMono a ∧ ∀ i, a i ∈ S := by
  obtain ⟨T, hTsub, hTcard⟩ := exists_finset_card_eq_of_le_encard h
  let emb : Fin N ↪o α := T.orderEmbOfFin hTcard
  exact ⟨emb, emb.strictMono, fun i => hTsub (T.orderEmbOfFin_mem hTcard i)⟩

private theorem le_encard_of_inj {α : Type*} {S : Set α} {N : ℕ} (a : Fin N → α)
    (hInj : Function.Injective a) (hMem : ∀ i, a i ∈ S) : (N : ℕ∞) ≤ S.encard := by
  classical
  let T : Finset α := Finset.univ.image a
  have hSub : (T : Set α) ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact hMem i
  have hCard : T.card = N := by
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
  calc (N : ℕ∞) = (T.card : ℕ∞) := by rw [hCard]
    _ = (T : Set α).encard := (Set.encard_coe_eq_coe_finsetCard T).symm
    _ ≤ S.encard := Set.encard_le_encard hSub

/-! ### Minimum Preservation and Pumpable Pairs -/

/-- If `I` is nonempty, `U` has a minimum element, and `type^q(I + U) = type^q(U)` with `q ≥ 2`,
then `I` also has a minimum element (`main.tex:784-787`). -/
theorem exists_min_of_sum_hasMin {k q : ℕ} (hq : 2 ≤ q) (I U : Chain.{0} k)
    (hIne : Nonempty I.carrier) (hUmin : ∃ u : U.carrier, ∀ x : U.carrier, ¬ x < u)
    (hEq : addSentType (chainSentType q I) (chainSentType q U) = chainSentType q U) :
    ∃ a : I.carrier, ∀ b : I.carrier, ¬ b < a := by
  have hSumMin : (chainSentType q (I.sum U)).hasMin hq = true := by
    rw [chainSentType_sum, hEq]
    exact (MSOType.hasMin_chainSentType hq U).mpr hUmin
  obtain ⟨m, hm⟩ := (MSOType.hasMin_chainSentType hq (I.sum U)).mp hSumMin
  obtain ⟨a₀ | u₀, rfl⟩ := toLex.surjective m
  · refine ⟨a₀, fun b hba => hm (Sum.inlₗ b) (Sum.Lex.inl_lt_inl_iff.mpr hba)⟩
  · obtain ⟨a⟩ := hIne
    exact (hm (Sum.inlₗ a) (Sum.Lex.inl_lt_inr a u₀)).elim

/-- A pair `(τ_b, τ_e)` of rank-`q` sentence types is pumpable if there exists a nonempty countable
chain `I` whose `q`-type `τ` is idempotent (`τ + τ = τ`) and satisfies `τ_b + τ = τ_b` and
`τ + τ_e = τ_e` (Definition `Pumpable pair of types`, `main.tex:796-801`). -/
@[expose]
def IsPumpablePair {k q : ℕ} (τ_b τ_e : MSOType k q 0 0) : Prop :=
  ∃ I : CountableChain k, Nonempty I.carrier ∧
    addSentType (chainSentType q I.toChain) (chainSentType q I.toChain) =
      chainSentType q I.toChain ∧
    addSentType τ_b (chainSentType q I.toChain) = τ_b ∧
    addSentType (chainSentType q I.toChain) τ_e = τ_e

theorem isPumpablePair_iff {k q : ℕ} {τ_b τ_e : MSOType k q 0 0} :
    IsPumpablePair τ_b τ_e ↔
      ∃ I : CountableChain k, Nonempty I.carrier ∧
        addSentType (chainSentType q I.toChain) (chainSentType q I.toChain) =
          chainSentType q I.toChain ∧
        addSentType τ_b (chainSentType q I.toChain) = τ_b ∧
        addSentType (chainSentType q I.toChain) τ_e = τ_e := Iff.rfl

/-- Computable decision procedure for pumpability of a pair of rank-`q` (`q ≥ 1`) types over
countable chains. -/
def isPumpablePairB {k q : ℕ} (hq : 1 ≤ q) (τ_b τ_e : MSOType k q 0 0) : Bool :=
  decide (∃ τ ∈ nonemptyCountableTypes k q hq,
    addSentType τ τ = τ ∧ addSentType τ_b τ = τ_b ∧ addSentType τ τ_e = τ_e)

/-- Correctness of `isPumpablePairB`. -/
theorem isPumpablePairB_iff {k q : ℕ} (hq : 1 ≤ q) (τ_b τ_e : MSOType k q 0 0) :
    isPumpablePairB hq τ_b τ_e = true ↔ IsPumpablePair τ_b τ_e := by
  simp only [isPumpablePairB, decide_eq_true_eq, mem_nonemptyCountableTypes_iff, IsPumpablePair]
  constructor
  · rintro ⟨τ, ⟨I, hIne, rfl⟩, hId, hL, hR⟩
    exact ⟨I, hIne, hId, hL, hR⟩
  · rintro ⟨I, hIne, hId, hL, hR⟩
    exact ⟨chainSentType q I.toChain, ⟨I, hIne, rfl⟩, hId, hL, hR⟩

/-! ### Interval Concatenation Helpers for Subchains -/

private theorem restrict_split_sum_sentType {k q : ℕ} (M : Chain.{0} k) (J : Set M.carrier)
    (P : M.carrier → Prop) (hDown : ∀ x y : M.carrier, x ≤ y → P y → P x) :
    chainSentType q (M.restrict J) =
      addSentType (chainSentType q (M.restrict { x ∈ J | P x }))
        (chainSentType q (M.restrict { x ∈ J | ¬ P x })) := by
  let AL := M.restrict { x ∈ J | P x }
  let AR := M.restrict { x ∈ J | ¬ P x }
  let g : (AL.sum AR).carrier → (M.restrict J).carrier := fun x =>
    match ofLex x with
    | Sum.inl a => ⟨a.1, a.2.1⟩
    | Sum.inr b => ⟨b.1, b.2.1⟩
  have hMono : StrictMono g := by
    intro x y hxy
    obtain ⟨a | a, rfl⟩ := toLex.surjective x <;> obtain ⟨b | b, rfl⟩ := toLex.surjective y
    · exact Subtype.mk_lt_mk.mpr (Subtype.mk_lt_mk.mp (Sum.Lex.inl_lt_inl_iff.mp hxy))
    · exact Subtype.mk_lt_mk.mpr (lt_of_not_ge fun hle => b.2.2 (hDown b.1 a.1 hle a.2.2))
    · exact absurd hxy (not_lt_of_ge (Sum.Lex.inl_le_inr b a))
    · exact Subtype.mk_lt_mk.mpr (Subtype.mk_lt_mk.mp (Sum.Lex.inr_lt_inr_iff.mp hxy))
  have hSurj : Function.Surjective g := by
    intro ⟨x, hxJ⟩
    by_cases hPx : P x
    · exact ⟨Sum.inlₗ ⟨x, hxJ, hPx⟩, rfl⟩
    · exact ⟨Sum.inrₗ ⟨x, hxJ, hPx⟩, rfl⟩
  have hPred : ∀ p x, (M.restrict J).pred p (g x) ↔ (AL.sum AR).pred p x := by
    intro p x; obtain ⟨a | a, rfl⟩ := toLex.surjective x <;> rfl
  let e : ChainEquiv (AL.sum AR) (M.restrict J) :=
    chainEquivOfStrictMonoSurj g hMono hSurj hPred
  exact (chainSentType_congr e q).trans (chainSentType_sum q AL AR)

private theorem restrict_eq_sentType {k q : ℕ} (M : Chain.{0} k) {I J : Set M.carrier}
    (h : I = J) : chainSentType q (M.restrict I) = chainSentType q (M.restrict J) := by
  subst h; rfl

private theorem chainSentType_interval_add {k q : ℕ} (M : Chain.{0} k) {a b c : M.carrier}
    (hab : a < b) (hbc : b < c) :
    chainSentType q (M.restrict { z | a ≤ z ∧ z < c }) =
      addSentType (chainSentType q (M.restrict { z | a ≤ z ∧ z < b }))
        (chainSentType q (M.restrict { z | b ≤ z ∧ z < c })) := by
  have h := restrict_split_sum_sentType (q := q) M { z | a ≤ z ∧ z < c } (fun z => z < b)
    (fun _ _ hxy hy => lt_of_le_of_lt hxy hy)
  refine h.trans (congrArg₂ addSentType (restrict_eq_sentType M ?_) (restrict_eq_sentType M ?_))
  · ext z; constructor
    · rintro ⟨⟨ha, _⟩, hb⟩; exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩; exact ⟨⟨ha, lt_trans hb hbc⟩, hb⟩
  · ext z; constructor
    · rintro ⟨⟨_, hc⟩, hb⟩; exact ⟨not_lt.mp hb, hc⟩
    · rintro ⟨hb, hc⟩; exact ⟨⟨le_trans (le_of_lt hab) hb, hc⟩, not_lt.mpr hb⟩

private theorem chainSentType_Iio_add {k q : ℕ} (M : Chain.{0} k) {a b : M.carrier} (hab : a < b) :
    chainSentType q (M.restrict { z | z < b }) =
      addSentType (chainSentType q (M.restrict { z | z < a }))
        (chainSentType q (M.restrict { z | a ≤ z ∧ z < b })) := by
  have h := restrict_split_sum_sentType (q := q) M { z | z < b } (fun z => z < a)
    (fun _ _ hxy hy => lt_of_le_of_lt hxy hy)
  refine h.trans (congrArg₂ addSentType (restrict_eq_sentType M ?_) (restrict_eq_sentType M ?_))
  · ext z; exact ⟨fun hz => hz.2, fun hz => ⟨lt_trans hz hab, hz⟩⟩
  · ext z; exact ⟨fun hz => ⟨not_lt.mp hz.2, hz.1⟩, fun hz => ⟨hz.2, not_lt.mpr hz.1⟩⟩

private theorem chainSentType_Ici_add {k q : ℕ} (M : Chain.{0} k) {a b : M.carrier} (hab : a < b) :
    chainSentType q (M.restrict { z | a ≤ z }) =
      addSentType (chainSentType q (M.restrict { z | a ≤ z ∧ z < b }))
        (chainSentType q (M.restrict { z | b ≤ z })) := by
  have h := restrict_split_sum_sentType (q := q) M { z | a ≤ z } (fun z => z < b)
    (fun _ _ hxy hy => lt_of_le_of_lt hxy hy)
  refine h.trans (congrArg₂ addSentType (restrict_eq_sentType M ?_) (restrict_eq_sentType M ?_))
  · ext z; rfl
  · ext z; exact ⟨fun hz => not_lt.mp hz.2, fun hz => ⟨le_trans (le_of_lt hab) hz, not_lt.mpr hz⟩⟩

private theorem chainSentType_sum_finPow_left {k q : ℕ} (L I : Chain.{0} k)
    (h : addSentType (chainSentType q L) (chainSentType q I) = chainSentType q L) :
    ∀ n : ℕ, chainSentType q (L.sum (I.finPow n)) = chainSentType q L
  | 0 => by
      let e : ChainEquiv (L.sum (I.finPow 0)) L :=
        { toOrderIso :=
            { toFun := fun x => match ofLex x with
                | Sum.inl a => a
                | Sum.inr p => (ofLex p).1.elim0
              invFun := Sum.inlₗ
              left_inv := fun x => by
                obtain ⟨a | p, rfl⟩ := toLex.surjective x
                · rfl
                · exact (ofLex p).1.elim0
              right_inv := fun _ => rfl
              map_rel_iff' := fun {x y} => by
                obtain ⟨a | p, rfl⟩ := toLex.surjective x
                · obtain ⟨b | q', rfl⟩ := toLex.surjective y
                  · exact Sum.Lex.inl_le_inl_iff.symm
                  · exact (ofLex q').1.elim0
                · exact (ofLex p).1.elim0 }
          map_pred := fun _ x => by
            obtain ⟨a | p, rfl⟩ := toLex.surjective x
            · exact Iff.rfl
            · exact (ofLex p).1.elim0 }
      exact (chainSentType_congr e q).symm
  | n + 1 => by
      have h1 : chainSentType q (L.sum (I.finPow (n + 1))) =
          addSentType (chainSentType q (L.sum (I.finPow n))) (chainSentType q I) := by
        rw [chainSentType_sum, chainSentType_finPow, finPowType_succ]
        rw [← chainSentType_finPow (r := q) I n]
        have hAssoc := chainType_add_assoc (r := q) L (I.finPow n) I
          Fin.elim0 Fin.elim0 Fin.elim0
        exact hAssoc.symm.trans
          (congrArg₂ addSentType (chainSentType_sum q L (I.finPow n)).symm rfl)
      rw [h1, chainSentType_sum_finPow_left L I h n, h]

private theorem chainSentType_finPow_sum_right {k q : ℕ} (I U : Chain.{0} k)
    (h : addSentType (chainSentType q I) (chainSentType q U) = chainSentType q U) :
    ∀ n : ℕ, chainSentType q ((I.finPow n).sum U) = chainSentType q U
  | 0 => by
      let e : ChainEquiv ((I.finPow 0).sum U) U :=
        { toOrderIso :=
            { toFun := fun x => match ofLex x with
                | Sum.inl p => (ofLex p).1.elim0
                | Sum.inr b => b
              invFun := Sum.inrₗ
              left_inv := fun x => by
                obtain ⟨p | b, rfl⟩ := toLex.surjective x
                · exact (ofLex p).1.elim0
                · rfl
              right_inv := fun _ => rfl
              map_rel_iff' := fun {x y} => by
                obtain ⟨p | a, rfl⟩ := toLex.surjective x
                · exact (ofLex p).1.elim0
                · obtain ⟨q' | b, rfl⟩ := toLex.surjective y
                  · exact (ofLex q').1.elim0
                  · exact Sum.Lex.inr_le_inr_iff.symm }
          map_pred := fun _ x => by
            obtain ⟨p | a, rfl⟩ := toLex.surjective x
            · exact (ofLex p).1.elim0
            · exact Iff.rfl }
      exact (chainSentType_congr e q).symm
  | n + 1 => by
      have hSplit : chainSentType q (I.finPow (n + 1)) =
          addSentType (chainSentType q I) (chainSentType q (I.finPow n)) := by
        rw [chainSentType_finPow, chainSentType_finPow]
        have hAdd := finPowType_add_realized (r := q) I Fin.elim0 1 n
        have hOne := finPowType_one_realized (r := q) I Fin.elim0
        rw [Nat.add_comm 1 n] at hAdd
        exact hAdd.trans (congrArg (fun x => addSentType x _) hOne)
      rw [chainSentType_sum, hSplit]
      have hAssoc := chainType_add_assoc (r := q) I (I.finPow n) U
        Fin.elim0 Fin.elim0 Fin.elim0
      have hA : addSentType (addSentType (chainSentType q I) (chainSentType q (I.finPow n)))
          (chainSentType q U) =
          addSentType (chainSentType q I)
            (addSentType (chainSentType q (I.finPow n)) (chainSentType q U)) := hAssoc
      rw [hA, ← chainSentType_sum q (I.finPow n) U, chainSentType_finPow_sum_right I U h n, h]

/-! ### Lemma 4.2 (`lem:pump-eq`) -/

/-- Quantifier rank `q := qr(φ) + 2` used in Lemma 4.2 (`lem:pump-eq`). -/
@[expose]
def pumpRank {k : ℕ} (φ : ChainMSOFormula k 1 0) : ℕ :=
  φ.qr + 2

/-- Computable threshold `B` used in Lemma 4.2 (`lem:pump-eq`). -/
def pumpBound {k : ℕ} (φ : ChainMSOFormula k 1 0) : ℕ :=
  let H := (MSOType.allList k (pumpRank φ) 0 0).length
  H * H * triangleRamsey H + 1

/-- Helper: splitting `L + I^N + U` at the minimum element `a₀` of copy `j : Fin N` of `I`. -/
private theorem split_L_finPow_U {k q N : ℕ} (L I U : Chain.{0} k) (a₀ : I.carrier)
    (ha₀ : ∀ b : I.carrier, ¬ b < a₀) (j : Fin N) :
    let M := L.sum ((I.finPow N).sum U)
    let x : M.carrier := Sum.inrₗ (Sum.inlₗ (toLex ⟨j, a₀⟩))
    chainSentType q (M.restrict { z | z < x }) = chainSentType q (L.sum (I.finPow j.1)) ∧
    chainSentType q (M.restrict { z | x ≤ z }) = chainSentType q ((I.finPow (N - j.1)).sum U) := by
  intro M x
  constructor
  · let g : (L.sum (I.finPow j.1)).carrier → (M.restrict { z | z < x }).carrier := fun p =>
      match ofLex p with
      | Sum.inl l => ⟨Sum.inlₗ l, Sum.Lex.inl_lt_inr l _⟩
      | Sum.inr c =>
          ⟨Sum.inrₗ (Sum.inlₗ (toLex ⟨⟨(ofLex c).1.1, lt_trans (ofLex c).1.2 j.2⟩, (ofLex c).2⟩)),
            Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inl_iff.mpr
              (sigmaLex_const_lt_iff.mpr (Or.inl (Fin.mk_lt_mk.mpr (ofLex c).1.2))))⟩
    have hMono : StrictMono g := by
      intro p₁ p₂ hp
      obtain ⟨l₁ | c₁, rfl⟩ := toLex.surjective p₁ <;>
        obtain ⟨l₂ | c₂, rfl⟩ := toLex.surjective p₂
      · exact Subtype.mk_lt_mk.mpr (Sum.Lex.inl_lt_inl_iff.mpr (Sum.Lex.inl_lt_inl_iff.mp hp))
      · exact Subtype.mk_lt_mk.mpr (Sum.Lex.inl_lt_inr l₁ _)
      · exact absurd hp (not_lt_of_ge (Sum.Lex.inl_le_inr l₂ c₁))
      · obtain ⟨⟨i₁, b₁⟩, rfl⟩ := toLex.surjective c₁
        obtain ⟨⟨i₂, b₂⟩, rfl⟩ := toLex.surjective c₂
        apply Subtype.mk_lt_mk.mpr
        apply Sum.Lex.inr_lt_inr_iff.mpr
        apply Sum.Lex.inl_lt_inl_iff.mpr
        apply sigmaLex_const_lt_iff.mpr
        rcases sigmaLex_const_lt_iff.mp (Sum.Lex.inr_lt_inr_iff.mp hp) with hlt | ⟨heq, hlt⟩
        · exact Or.inl (Fin.mk_lt_mk.mpr hlt)
        · have hEqVal : i₁.1 = i₂.1 := congrArg Fin.val heq
          exact Or.inr ⟨Fin.ext hEqVal, hlt⟩
    have hSurj : Function.Surjective g := by
      intro ⟨z, hz⟩
      obtain ⟨l | r, rfl⟩ := toLex.surjective z
      · exact ⟨Sum.inlₗ l, rfl⟩
      · obtain ⟨c | u, rfl⟩ := toLex.surjective r
        · obtain ⟨⟨i, b⟩, rfl⟩ := toLex.surjective c
          have hlt := sigmaLex_const_lt_iff.mp
            (Sum.Lex.inl_lt_inl_iff.mp (Sum.Lex.inr_lt_inr_iff.mp hz))
          rcases hlt with hij | ⟨_, hba⟩
          · exact ⟨Sum.inrₗ (toLex ⟨⟨i.1, hij⟩, b⟩), Subtype.ext rfl⟩
          · exact (ha₀ b hba).elim
        · exact absurd (Sum.Lex.inr_lt_inr_iff.mp hz) (not_lt_of_ge (Sum.Lex.inl_le_inr _ u))
    have hPred : ∀ p z, (M.restrict { z | z < x }).pred p (g z) ↔
        (L.sum (I.finPow j.1)).pred p z := by
      intro p z; obtain ⟨l | c, rfl⟩ := toLex.surjective z <;> rfl
    exact chainSentType_congr (chainEquivOfStrictMonoSurj g hMono hSurj hPred) q
  · let g : ((I.finPow (N - j.1)).sum U).carrier → (M.restrict { z | x ≤ z }).carrier := fun p =>
      match ofLex p with
      | Sum.inl c =>
          let i : Fin (N - j.1) := (ofLex c).1
          let b : I.carrier := (ofLex c).2
          ⟨Sum.inrₗ (Sum.inlₗ (toLex ⟨⟨j.1 + i.1, by omega⟩, b⟩)), by
            have hLe : toLex (⟨j, a₀⟩ : Σ _ : Fin N, I.carrier) ≤
                toLex (⟨⟨j.1 + i.1, by omega⟩, b⟩ : Σ _ : Fin N, I.carrier) := by
              by_cases h0 : i.1 = 0
              · have hEq : (⟨j.1 + i.1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
                rw [le_iff_lt_or_eq]
                rcases eq_or_lt_of_le (not_lt.mp (ha₀ b)) with hba | hba
                · right; apply toLex.injective; exact Sigma.ext hEq.symm (heq_of_eq hba)
                · left; exact sigmaLex_const_lt_iff.mpr (Or.inr ⟨hEq.symm, hba⟩)
              · exact le_of_lt (sigmaLex_const_lt_iff.mpr
                  (Or.inl (Fin.mk_lt_mk.mpr (by omega))))
            exact Sum.Lex.inr_le_inr_iff.mpr (Sum.Lex.inl_le_inl_iff.mpr hLe)⟩
      | Sum.inr u =>
          ⟨Sum.inrₗ (Sum.inrₗ u), Sum.Lex.inr_le_inr_iff.mpr (Sum.Lex.inl_le_inr _ u)⟩
    have hMono : StrictMono g := by
      intro p₁ p₂ hp
      obtain ⟨c₁ | u₁, rfl⟩ := toLex.surjective p₁ <;>
        obtain ⟨c₂ | u₂, rfl⟩ := toLex.surjective p₂
      · obtain ⟨⟨i₁, b₁⟩, rfl⟩ := toLex.surjective c₁
        obtain ⟨⟨i₂, b₂⟩, rfl⟩ := toLex.surjective c₂
        apply Subtype.mk_lt_mk.mpr
        change Sum.inrₗ (Sum.inlₗ (toLex (⟨⟨j.1 + i₁.1, _⟩, b₁⟩ : Σ _ : Fin N, I.carrier))) <
          Sum.inrₗ (Sum.inlₗ (toLex (⟨⟨j.1 + i₂.1, _⟩, b₂⟩ : Σ _ : Fin N, I.carrier)))
        apply Sum.Lex.inr_lt_inr_iff.mpr
        apply Sum.Lex.inl_lt_inl_iff.mpr
        apply sigmaLex_const_lt_iff.mpr
        rcases sigmaLex_const_lt_iff.mp (Sum.Lex.inl_lt_inl_iff.mp hp) with hlt | ⟨heq, hlt⟩
        · have hltVal : i₁.1 < i₂.1 := hlt
          exact Or.inl (Fin.mk_lt_mk.mpr (by omega))
        · have hEqVal : i₁.1 = i₂.1 := congrArg Fin.val heq
          exact Or.inr ⟨Fin.ext (by simp [hEqVal]), hlt⟩
      · exact Subtype.mk_lt_mk.mpr (Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inr _ u₂))
      · exact absurd hp (not_lt_of_ge (Sum.Lex.inl_le_inr c₂ u₁))
      · exact Subtype.mk_lt_mk.mpr (Sum.Lex.inr_lt_inr_iff.mpr
          (Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inr_lt_inr_iff.mp hp)))
    have hSurj : Function.Surjective g := by
      intro ⟨z, hz⟩
      have hz' : x ≤ z := hz
      obtain ⟨l | r, rfl⟩ := toLex.surjective z
      · exact absurd hz' (not_le.mpr (Sum.Lex.inl_lt_inr l _))
      · obtain ⟨c | u, rfl⟩ := toLex.surjective r
        · obtain ⟨⟨i, b⟩, rfl⟩ := toLex.surjective c
          have hle : j.1 ≤ i.1 := by
            by_contra hlt
            have hij : i < j := Fin.mk_lt_mk.mpr (not_le.mp hlt)
            exact absurd hz' (not_le.mpr (Sum.Lex.inr_lt_inr_iff.mpr
              (Sum.Lex.inl_lt_inl_iff.mpr (sigmaLex_const_lt_iff.mpr (Or.inl hij)))))
          refine ⟨Sum.inlₗ (toLex ⟨⟨i.1 - j.1, by omega⟩, b⟩), Subtype.ext ?_⟩
          dsimp only [g, ofLex_toLex]
          apply toLex.injective; apply congrArg Sum.inr; apply toLex.injective
          apply congrArg Sum.inl; apply toLex.injective
          exact Sigma.ext (Fin.ext (by change j.1 + (i.1 - j.1) = i.1; omega)) HEq.rfl
        · exact ⟨Sum.inrₗ u, rfl⟩
    have hPred : ∀ p z, (M.restrict { z | x ≤ z }).pred p (g z) ↔
        ((I.finPow (N - j.1)).sum U).pred p z := by
      intro p z; obtain ⟨c | u, rfl⟩ := toLex.surjective z <;> rfl
    exact chainSentType_congr (chainEquivOfStrictMonoSurj g hMono hSurj hPred) q

/-- Lemma 4.2 (`lem:pump-eq`): equivalence of (1) `∃^{≥ B} x, φ(x)` satisfiable over countable
chains, (2) `∀ N, ∃^{≥ N} x, φ(x)` satisfiable over countable chains, and (3) existence of a
countable `τ₁`, a minimum-having countable `τ₂`, and a nonempty countable idempotent `τ` pumping
`(τ₁, τ₂)` whose ordered interval-type formula implies `φ(x)`. -/
theorem lem_pump_eq {k : ℕ} (φ : ChainMSOFormula k 1 0) :
    let q := pumpRank φ
    let B := pumpBound φ
    ((∃ M : CountableChain k,
        (B : ℕ∞) ≤ { x : M.carrier | φ.Realize M.toChain (Fin.snoc Fin.elim0 x) Fin.elim0 }.encard)
      ↔
      (∀ N : ℕ, ∃ M : CountableChain k,
        (N : ℕ∞) ≤ { x : M.carrier | φ.Realize M.toChain (Fin.snoc Fin.elim0 x) Fin.elim0 }.encard))
    ∧
    ((∀ N : ℕ, ∃ M : CountableChain k,
        (N : ℕ∞) ≤ { x : M.carrier | φ.Realize M.toChain (Fin.snoc Fin.elim0 x) Fin.elim0 }.encard)
      ↔
      ∃ (τ₁ τ₂ : MSOType k q 0 0),
        τ₁ ∈ countableTypes k q ∧
        τ₂ ∈ hasMinCountableTypes k q (by simp [q, pumpRank]) ∧
        IsPumpablePair τ₁ τ₂ ∧
        ∀ (M : Chain.{0} k) (x : M.carrier),
          (orderedTypeFormula (Fin.snoc (Fin.snoc Fin.elim0 τ₁) τ₂)).Realize
            M (Fin.snoc Fin.elim0 x) Fin.elim0 →
          φ.Realize M (Fin.snoc Fin.elim0 x) Fin.elim0) := by
  intro q B
  have h13 :
      (∃ M : CountableChain k,
        (B : ℕ∞) ≤
          { x : M.carrier | φ.Realize M.toChain (Fin.snoc Fin.elim0 x) Fin.elim0 }.encard) →
      ∃ (τ₁ τ₂ : MSOType k q 0 0),
        τ₁ ∈ countableTypes k q ∧
        τ₂ ∈ hasMinCountableTypes k q (by simp [q, pumpRank]) ∧
        IsPumpablePair τ₁ τ₂ ∧
        ∀ (M : Chain.{0} k) (x : M.carrier),
          (orderedTypeFormula (Fin.snoc (Fin.snoc Fin.elim0 τ₁) τ₂)).Realize
            M (Fin.snoc Fin.elim0 x) Fin.elim0 →
          φ.Realize M (Fin.snoc Fin.elim0 x) Fin.elim0 := by
    classical
    rintro ⟨M, hMcard⟩
    obtain ⟨a, haMono, haReal⟩ := exists_strictMono_of_le_encard hMcard
    let H := (MSOType.allList k q 0 0).length
    let R := triangleRamsey H
    let pairOf : Fin B → MSOType k q 0 0 × MSOType k q 0 0 := fun i =>
      (chainSentType q (M.toChain.restrict { z | z < a i }),
       chainSentType q (M.toChain.restrict { z | a i ≤ z }))
    have hHcard : Fintype.card (MSOType k q 0 0) ≤ H := by
      have h := card_le_allList_length (Finset.univ : Finset (MSOType k q 0 0))
      simpa using h
    have hFib : ∃ p : MSOType k q 0 0 × MSOType k q 0 0,
        R ≤ (Finset.univ.filter fun i : Fin B => pairOf i = p).card := by
      by_contra hAll
      push Not at hAll
      have hSum : (Finset.univ : Finset (Fin B)).card =
          ∑ p : MSOType k q 0 0 × MSOType k q 0 0,
            (Finset.univ.filter fun i : Fin B => pairOf i = p).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext i; simp
        · intro p₁ _ p₂ _ hp
          rw [Function.onFun, Finset.disjoint_left]
          intro i hi₁ hi₂
          exact hp ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
      rw [Finset.card_univ, Fintype.card_fin] at hSum
      have hLe : B ≤ ∑ _ : MSOType k q 0 0 × MSOType k q 0 0, R := by
        rw [hSum]
        exact Finset.sum_le_sum fun p _ => le_of_lt (hAll p)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
        Nat.cast_id] at hLe
      have hMul : Fintype.card (MSOType k q 0 0) * Fintype.card (MSOType k q 0 0) * R ≤
          H * H * R := Nat.mul_le_mul_right R (Nat.mul_le_mul hHcard hHcard)
      have hB : B = H * H * R + 1 := rfl
      omega
    obtain ⟨⟨τ₁, τ₂⟩, hFibCard⟩ := hFib
    let S : Finset (Fin B) := Finset.univ.filter fun i => pairOf i = (τ₁, τ₂)
    let emb : Fin S.card ↪o Fin B := S.orderEmbOfFin rfl
    let b : Fin R → M.carrier := fun j => a (emb ⟨j.1, lt_of_lt_of_le j.2 hFibCard⟩)
    have hbMono : StrictMono b := fun i j hij => haMono (emb.strictMono hij)
    have hbPair : ∀ j : Fin R,
        chainSentType q (M.toChain.restrict { z | z < b j }) = τ₁ ∧
        chainSentType q (M.toChain.restrict { z | b j ≤ z }) = τ₂ := by
      intro j
      have hMem := (Finset.mem_filter.mp
        (S.orderEmbOfFin_mem rfl ⟨j.1, lt_of_lt_of_le j.2 hFibCard⟩)).2
      exact ⟨congrArg Prod.fst hMem, congrArg Prod.snd hMem⟩
    have hbReal : ∀ j : Fin R, φ.Realize M.toChain (Fin.snoc Fin.elim0 (b j)) Fin.elim0 :=
      fun j => haReal _
    have hRmono : triangleRamsey (Fintype.card (MSOType k q 0 0)) ≤ R := by
      have hMono : ∀ n m : ℕ, n ≤ m → triangleRamsey n ≤ triangleRamsey m := by
        intro n m hnm
        induction hnm with
        | refl => exact le_refl _
        | @step m' _ ih =>
          calc triangleRamsey n ≤ triangleRamsey m' := ih
            _ ≤ (m' + 1) * triangleRamsey m' + 2 := by
              have : 1 * triangleRamsey m' ≤ (m' + 1) * triangleRamsey m' :=
                Nat.mul_le_mul_right _ (Nat.succ_pos m')
              omega
      exact hMono _ _ hHcard
    obtain ⟨i, j, l, hij, hjl, hEq1, hEq2⟩ := exists_mono_triangle hRmono
      (fun u v : Fin R => chainSentType q (M.toChain.restrict { z | b u ≤ z ∧ z < b v }))
    let I : CountableChain k := M.restrict { z | b i ≤ z ∧ z < b j }
    have hIne : Nonempty I.carrier := ⟨⟨b i, le_refl _, hbMono hij⟩⟩
    have hIdem : addSentType (chainSentType q I.toChain) (chainSentType q I.toChain) =
        chainSentType q I.toChain := by
      have hAdd := chainSentType_interval_add (q := q) M.toChain (hbMono hij) (hbMono hjl)
      rw [← hEq2, ← hEq1] at hAdd
      exact hAdd.symm
    have hLeft : addSentType τ₁ (chainSentType q I.toChain) = τ₁ := by
      have hAdd := chainSentType_Iio_add (q := q) M.toChain (hbMono hij)
      rw [(hbPair i).1, (hbPair j).1] at hAdd
      exact hAdd.symm
    have hRight : addSentType (chainSentType q I.toChain) τ₂ = τ₂ := by
      have hAdd := chainSentType_Ici_add (q := q) M.toChain (hbMono hij)
      rw [(hbPair i).2, (hbPair j).2] at hAdd
      exact hAdd.symm
    have h0R : 0 < R := by
      cases H <;> (dsimp only [R, triangleRamsey]; omega)
    let j0 : Fin R := ⟨0, h0R⟩
    refine ⟨τ₁, τ₂, ?_, ?_, ⟨I, hIne, hIdem, hLeft, hRight⟩, ?_⟩
    · exact (mem_countableTypes_iff τ₁).mpr ⟨M.restrict { z | z < b j0 }, (hbPair j0).1⟩
    · refine (mem_hasMinCountableTypes_iff _ τ₂).mpr
        ⟨M.restrict { z | b j0 ≤ z }, ?_, (hbPair j0).2⟩
      exact ⟨⟨b j0, le_refl _⟩, fun y hy => not_lt.mpr y.2 hy⟩
    · intro M' x hOrd
      obtain ⟨_, hInt⟩ := (realize_orderedTypeFormula _ _).mp hOrd
      have hEqInt : (fun idx : Fin 2 =>
            chainSentType q (intervalSubchain M' (Fin.snoc Fin.elim0 x) idx)) =
          (fun idx : Fin 2 =>
            chainSentType q (intervalSubchain M.toChain (Fin.snoc Fin.elim0 (b j0)) idx)) := by
        funext idx
        fin_cases idx
        · exact (hInt 0).trans (hbPair j0).1.symm
        · exact (hInt 1).trans (hbPair j0).2.symm
      have hComb1 := combineIntervalTypes_chainSentType (q := φ.qr) (r := q) (le_refl _)
        M' (Fin.snoc Fin.elim0 x)
        (fun a b hab => by fin_cases a; fin_cases b; exact (lt_irrefl _ hab).elim)
      have hComb2 := combineIntervalTypes_chainSentType (q := φ.qr) (r := q) (le_refl _)
        M.toChain (Fin.snoc Fin.elim0 (b j0))
        (fun a b hab => by fin_cases a; fin_cases b; exact (lt_irrefl _ hab).elim)
      rw [hEqInt, hComb2] at hComb1
      have hTypeEq : chainType φ.qr M' (Fin.snoc Fin.elim0 x) Fin.elim0 =
          chainType φ.qr M.toChain (Fin.snoc Fin.elim0 (b j0)) Fin.elim0 :=
        Option.some.inj hComb1.symm
      rw [realize_iff_evalFormula φ (le_refl _), hTypeEq, ← realize_iff_evalFormula φ (le_refl _)]
      exact hbReal j0
  have h32 :
      (∃ (τ₁ τ₂ : MSOType k q 0 0),
        τ₁ ∈ countableTypes k q ∧
        τ₂ ∈ hasMinCountableTypes k q (by simp [q, pumpRank]) ∧
        IsPumpablePair τ₁ τ₂ ∧
        ∀ (M : Chain.{0} k) (x : M.carrier),
          (orderedTypeFormula (Fin.snoc (Fin.snoc Fin.elim0 τ₁) τ₂)).Realize
            M (Fin.snoc Fin.elim0 x) Fin.elim0 →
          φ.Realize M (Fin.snoc Fin.elim0 x) Fin.elim0) →
      ∀ N : ℕ, ∃ M : CountableChain k,
        (N : ℕ∞) ≤
          { x : M.carrier | φ.Realize M.toChain (Fin.snoc Fin.elim0 x) Fin.elim0 }.encard := by
    rintro ⟨τ₁, τ₂, hτ₁, hτ₂, ⟨I, hIne, _, hLeft, hRight⟩, hImp⟩ N
    obtain ⟨L, rfl⟩ := (mem_countableTypes_iff τ₁).mp hτ₁
    obtain ⟨U, hUmin, rfl⟩ := (mem_hasMinCountableTypes_iff _ τ₂).mp hτ₂
    obtain ⟨a₀, ha₀⟩ := exists_min_of_sum_hasMin (by simp [q, pumpRank]) I.toChain U.toChain
      hIne hUmin hRight
    let MN : CountableChain k := L.sum ((I.finPow N).sum U)
    refine ⟨MN, ?_⟩
    let xs : Fin N → MN.carrier := fun j => Sum.inrₗ (Sum.inlₗ (toLex ⟨j, a₀⟩))
    have hInj : Function.Injective xs := by
      intro j₁ j₂ hEq
      have h1 := Sum.inr.inj (toLex.injective hEq)
      have h2 := Sum.inl.inj (toLex.injective h1)
      exact congrArg Sigma.fst (toLex.injective h2)
    refine le_encard_of_inj xs hInj fun j => ?_
    apply hImp MN.toChain (xs j)
    rw [realize_orderedTypeFormula]
    refine ⟨fun a b hab => by fin_cases a; fin_cases b; exact (lt_irrefl _ hab).elim, fun idx => ?_⟩
    obtain ⟨hLsplit, hRsplit⟩ := split_L_finPow_U (q := q) L.toChain I.toChain U.toChain a₀ ha₀ j
    fin_cases idx
    · exact hLsplit.trans (chainSentType_sum_finPow_left L.toChain I.toChain hLeft j.1)
    · exact hRsplit.trans (chainSentType_finPow_sum_right I.toChain U.toChain hRight (N - j.1))
  exact ⟨⟨fun h1 => h32 (h13 h1), fun h2 => h2 B⟩, ⟨fun h2 => h13 (h2 B), h32⟩⟩

/-! ### Counterexample to Literal Lemma 4.2 (`main.tex:736-750`) Without Has-Min on `τ₂` -/

/-- The countable chain `(ℚ, <)` with 0 unary predicates. -/
@[expose]
def ratChain : CountableChain 0 where
  carrier := ℚ
  linearOrder := inferInstance
  pred := Fin.elim0
  countable := countable_rat

theorem ratChain_sum_equiv :
    Nonempty (ChainEquiv (ratChain.toChain.sum ratChain.toChain) ratChain.toChain) := by
  have _ : Countable ℚ := countable_rat
  have _ : Countable (ℚ ⊕ₗ ℚ) :=
    Function.Injective.countable (f := @ofLex (ℚ ⊕ ℚ)) fun _ _ h => ofLex.injective h
  have hc1 : IsDenselyColored (fun _ : ℚ ⊕ₗ ℚ => (0 : Fin 1)) := by
    rw [isDenselyColored_iff]
    refine ⟨⟨Sum.inlₗ 0⟩, ⟨fun x => ?_⟩, ⟨fun x => ?_⟩, fun j a b hab => ?_⟩
    · obtain ⟨q | q, rfl⟩ := toLex.surjective x
      · exact ⟨Sum.inlₗ (q - 1), Sum.Lex.inl_lt_inl_iff.mpr (by linarith)⟩
      · exact ⟨Sum.inlₗ 0, Sum.Lex.inl_lt_inr 0 q⟩
    · obtain ⟨q | q, rfl⟩ := toLex.surjective x
      · exact ⟨Sum.inrₗ 0, Sum.Lex.inl_lt_inr q 0⟩
      · exact ⟨Sum.inrₗ (q + 1), Sum.Lex.inr_lt_inr_iff.mpr (by linarith)⟩
    · have hj : j = 0 := Fin.ext (by omega)
      subst hj
      obtain ⟨a₁ | a₂, rfl⟩ := toLex.surjective a <;>
        obtain ⟨b₁ | b₂, rfl⟩ := toLex.surjective b
      · have hlt := Sum.Lex.inl_lt_inl_iff.mp hab
        exact ⟨Sum.inlₗ ((a₁ + b₁) / 2), Sum.Lex.inl_lt_inl_iff.mpr (by linarith),
          Sum.Lex.inl_lt_inl_iff.mpr (by linarith), rfl⟩
      · exact ⟨Sum.inlₗ (a₁ + 1), Sum.Lex.inl_lt_inl_iff.mpr (by linarith),
          Sum.Lex.inl_lt_inr _ b₂, rfl⟩
      · exact absurd hab (not_lt_of_ge (Sum.Lex.inl_le_inr b₁ a₂))
      · have hlt := Sum.Lex.inr_lt_inr_iff.mp hab
        exact ⟨Sum.inrₗ ((a₂ + b₂) / 2), Sum.Lex.inr_lt_inr_iff.mpr (by linarith),
          Sum.Lex.inr_lt_inr_iff.mpr (by linarith), rfl⟩
  have hc2 : IsDenselyColored (fun _ : ℚ => (0 : Fin 1)) := by
    rw [isDenselyColored_iff]
    refine ⟨⟨0⟩, ⟨fun q => ⟨q - 1, by linarith⟩⟩, ⟨fun q => ⟨q + 1, by linarith⟩⟩,
      fun j a b hab => ⟨(a + b) / 2, by linarith, by linarith, Fin.ext (by omega)⟩⟩
  obtain ⟨e, _⟩ := cantor_back_and_forth hc1 hc2
  exact ⟨{ toOrderIso := e, map_pred := fun p => p.elim0 }⟩

/-- Public counterexample to literal `(3) → (2)` in Lemma 4.2 (`main.tex:736-750`) when `τ₂` is not
required to have a minimum element: for `φ(x) := ⊥` and `τ = τ₁ = τ₂ = type^q(ℚ)` (`q = qr(φ) + 2`),
`τ` is a nonempty countable idempotent type with `τ₁ + τ = τ₁`, `τ + τ₂ = τ₂`, and
`type^q(-∞, x) = τ₁ ∧ type^q([x, ∞)) = τ₂` vacuously implies `⊥`, yet `⊥` has no realizations. -/
theorem lem_pump_eq_literal_counterexample :
    let φ : ChainMSOFormula 0 1 0 := ChainMSOFormula.falsum
    let q := pumpRank φ
    let τ := chainSentType q ratChain.toChain
    τ ∈ nonemptyCountableTypes 0 q (by simp [q, pumpRank]) ∧
    addSentType τ τ = τ ∧
    (∀ (M : Chain.{0} 0) (x : M.carrier),
      (orderedTypeFormula (Fin.snoc (Fin.snoc Fin.elim0 τ) τ)).Realize
        M (Fin.snoc Fin.elim0 x) Fin.elim0 →
      φ.Realize M (Fin.snoc Fin.elim0 x) Fin.elim0) ∧
    ¬ ∃ (M : CountableChain 0),
      (1 : ℕ∞) ≤
        { x : M.carrier | φ.Realize M.toChain (Fin.snoc Fin.elim0 x) Fin.elim0 }.encard := by
  intro φ q τ
  have hIdem : addSentType τ τ = τ := by
    obtain ⟨e⟩ := ratChain_sum_equiv
    exact (chainSentType_sum q ratChain.toChain ratChain.toChain).symm.trans
      (chainSentType_congr e q).symm
  refine ⟨(mem_nonemptyCountableTypes_iff _ τ).mpr ⟨ratChain, ⟨(0 : ℚ)⟩, rfl⟩, hIdem, ?_, ?_⟩
  · intro M x hOrd
    obtain ⟨_, hInt⟩ := (realize_orderedTypeFormula _ _).mp hOrd
    have hR := hInt 1
    have hMinM : (chainSentType q (intervalSubchain M (Fin.snoc Fin.elim0 x) 1)).hasMin
        (by simp [q, pumpRank]) = true := by
      refine (MSOType.hasMin_chainSentType _ _).mpr ⟨⟨x, le_refl x⟩, fun y hy => ?_⟩
      exact not_lt.mpr y.2 hy
    have hEq1 : Fin.snoc (α := fun _ => MSOType 0 q 0 0)
        (Fin.snoc (α := fun _ => MSOType 0 q 0 0) Fin.elim0 τ) τ 1 = τ :=
      Fin.snoc_last (α := fun _ => MSOType 0 q 0 0) τ _
    rw [hR, hEq1] at hMinM
    obtain ⟨a, ha⟩ :=
      (MSOType.hasMin_chainSentType (by simp [q, pumpRank]) ratChain.toChain).mp hMinM
    let aQ : ℚ := a
    have ha' : ∀ b : ℚ, ¬ b < aQ := ha
    exact ha' (aQ - 1) (by linarith)
  · rintro ⟨M, hCard⟩
    obtain ⟨x, hx⟩ := exists_strictMono_of_le_encard hCard
    exact hx.2 0

/-! ### Lemma 4.4 (`lem:decrease-dimension`) and Remark 4.5 -/

/-- Computable formula `G_i(x_0, ..., x_m, y_0, ..., y_{m-1})` eliminating coordinate `x_i` from
`φ(x_0, ..., x_m)` by setting `y_j = x_{i.succAbove j}` (`lem:decrease-dimension`, corrected
indexing `y_j = x_j` for `j < i` and `y_j = x_{j+1}` for `j ≥ i`). -/
def elimCoordFormula {k m : ℕ} (φ : ChainMSOFormula k (m + 1) 0) (i : Fin (m + 1)) :
    ChainMSOFormula k ((m + 1) + m) 0 :=
  (ChainMSOFormula.reindex (fun a : Fin (m + 1) => Fin.castAdd m a) Fin.elim0 φ).and
    (ChainMSOFormula.bigAnd ((List.finRange m).map fun j =>
      ChainMSOFormula.eq (Fin.natAdd (m + 1) j) (Fin.castAdd m (i.succAbove j))))

theorem realize_elimCoordFormula {k m : ℕ} (φ : ChainMSOFormula k (m + 1) 0) (i : Fin (m + 1))
    (M : Chain.{0} k) (a : Fin (m + 1) → M.carrier) (b : Fin m → M.carrier) :
    (elimCoordFormula φ i).Realize M (Fin.append a b) Fin.elim0 ↔
      φ.Realize M a Fin.elim0 ∧ ∀ j : Fin m, b j = a (i.succAbove j) := by
  simp only [elimCoordFormula, ChainMSOFormula.realize_and, ChainMSOFormula.realize_reindex,
    ChainMSOFormula.realize_bigAnd, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, ChainMSOFormula.realize_eq,
    Fin.append_right, Fin.append_left]
  have h1 : (Fin.append a b ∘ Fin.castAdd m) = a := by funext t; simp
  have h2 : (Fin.elim0 : Fin 0 → Set M.carrier) ∘ Fin.elim0 = Fin.elim0 := by
    funext t; exact t.elim0
  rw [h1, h2]

private theorem intervalSet_castSucc_split {k q m : ℕ} (M : Chain.{0} k)
    (a₁ a₂ : Fin (m + 1) → M.carrier) (i : Fin (m + 1))
    (ha₁ : StrictMono a₁)
    (hAgree : ∀ j : Fin m, a₁ (i.succAbove j) = a₂ (i.succAbove j))
    (hlt : a₁ i < a₂ i) :
    chainSentType q (intervalSubchain M a₂ i.castSucc) =
      addSentType (chainSentType q (intervalSubchain M a₁ i.castSucc))
        (chainSentType q (M.restrict { z | a₁ i ≤ z ∧ z < a₂ i })) := by
  have hEqPrev : ∀ (h0 : i.1 ≠ 0),
      a₁ ⟨i.1 - 1, by omega⟩ = a₂ ⟨i.1 - 1, by omega⟩ := by
    intro h0
    let j : Fin m := ⟨i.1 - 1, by omega⟩
    have hSA : i.succAbove j = ⟨i.1 - 1, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.succAbove, j]
      split_ifs with h
      · rfl
      · exfalso; apply h; exact Fin.mk_lt_mk.mpr (by change i.1 - 1 < i.1; omega)
    rw [← hSA]
    exact hAgree j
  have hSplit := restrict_split_sum_sentType (q := q) M (intervalSet M a₂ i.castSucc)
    (fun z => z < a₁ i) (fun _ _ hxy hy => lt_of_le_of_lt hxy hy)
  refine hSplit.trans
    (congrArg₂ addSentType (restrict_eq_sentType M ?_) (restrict_eq_sentType M ?_))
  · ext z
    by_cases h0 : i.1 = 0
    · have hi0 : i = 0 := Fin.ext h0
      rw [hi0, Fin.castSucc_zero, Set.mem_ofPred_eq, mem_intervalSet_zero]
      exact ⟨fun hz => hz.2, fun hz => ⟨lt_trans hz (hi0 ▸ hlt), hz⟩⟩
    · have h0' : i.castSucc.1 ≠ 0 := h0
      have hlast' : i.castSucc.1 ≠ m + 1 := by simp; omega
      rw [Set.mem_ofPred_eq, mem_intervalSet_mid h0' hlast', mem_intervalSet_mid h0' hlast']
      have hPrev := hEqPrev h0
      have hiEq : (⟨i.castSucc.1, by omega⟩ : Fin (m + 1)) = i := Fin.ext rfl
      have hPrevEq : (⟨i.castSucc.1 - 1, by omega⟩ : Fin (m + 1)) = ⟨i.1 - 1, by omega⟩ := rfl
      rw [hiEq, hPrevEq, ← hPrev]
      exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, lt_trans hz.2 hlt⟩, hz.2⟩⟩
  · ext z
    by_cases h0 : i.1 = 0
    · have hi0 : i = 0 := Fin.ext h0
      rw [hi0, Fin.castSucc_zero, Set.mem_ofPred_eq, mem_intervalSet_zero, not_lt]
      exact ⟨fun hz => ⟨hz.2, hz.1⟩, fun hz => ⟨hz.2, hz.1⟩⟩
    · have h0' : i.castSucc.1 ≠ 0 := h0
      have hlast' : i.castSucc.1 ≠ m + 1 := by simp; omega
      rw [Set.mem_ofPred_eq, mem_intervalSet_mid h0' hlast', not_lt]
      have hPrev := hEqPrev h0
      have hiEq : (⟨i.castSucc.1, by omega⟩ : Fin (m + 1)) = i := Fin.ext rfl
      have hPrevEq : (⟨i.castSucc.1 - 1, by omega⟩ : Fin (m + 1)) = ⟨i.1 - 1, by omega⟩ := rfl
      rw [hiEq, hPrevEq, ← hPrev]
      have hPrevLt : a₁ ⟨i.1 - 1, by omega⟩ < a₁ i := ha₁ (Fin.mk_lt_mk.mpr (by omega))
      exact ⟨fun hz => ⟨hz.2, hz.1.2⟩,
        fun hz => ⟨⟨le_trans (le_of_lt hPrevLt) hz.1, hz.2⟩, hz.1⟩⟩

private theorem intervalSet_succ_split {k q m : ℕ} (M : Chain.{0} k)
    (a₁ a₂ : Fin (m + 1) → M.carrier) (i : Fin (m + 1))
    (ha₂ : StrictMono a₂)
    (hAgree : ∀ j : Fin m, a₁ (i.succAbove j) = a₂ (i.succAbove j))
    (hlt : a₁ i < a₂ i) :
    chainSentType q (intervalSubchain M a₁ i.succ) =
      addSentType (chainSentType q (M.restrict { z | a₁ i ≤ z ∧ z < a₂ i }))
        (chainSentType q (intervalSubchain M a₂ i.succ)) := by
  have hEqNext : ∀ (hlast : i.1 ≠ m),
      a₁ ⟨i.1 + 1, by omega⟩ = a₂ ⟨i.1 + 1, by omega⟩ := by
    intro hlast
    let j : Fin m := ⟨i.1, by omega⟩
    have hSA : i.succAbove j = ⟨i.1 + 1, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.succAbove, j]
      split_ifs with h
      · exfalso; exact not_lt.mpr (le_refl i.1) (Fin.mk_lt_mk.mp h)
      · rfl
    rw [← hSA]
    exact hAgree j
  have hSplit := restrict_split_sum_sentType (q := q) M (intervalSet M a₁ i.succ)
    (fun z => z < a₂ i) (fun _ _ hxy hy => lt_of_le_of_lt hxy hy)
  refine hSplit.trans
    (congrArg₂ addSentType (restrict_eq_sentType M ?_) (restrict_eq_sentType M ?_))
  · ext z
    by_cases hlast : i.1 = m
    · have hiLast : i = Fin.last m := Fin.ext hlast
      rw [hiLast, Fin.succ_last, Set.mem_ofPred_eq, mem_intervalSet_last]
      exact ⟨fun hz => hz, fun hz => hz⟩
    · have h0' : i.succ.1 ≠ 0 := by simp
      have hlast' : i.succ.1 ≠ m + 1 := by simp; omega
      rw [Set.mem_ofPred_eq, mem_intervalSet_mid h0' hlast']
      have hNext := hEqNext hlast
      have hiEq : (⟨i.succ.1 - 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by simp)
      have hNextEq : (⟨i.succ.1, by omega⟩ : Fin (m + 1)) = ⟨i.1 + 1, by omega⟩ := Fin.ext rfl
      rw [hiEq, hNextEq, hNext]
      have hNextGt : a₂ i < a₂ ⟨i.1 + 1, by omega⟩ := ha₂ (Fin.mk_lt_mk.mpr (by omega))
      exact ⟨fun hz => ⟨hz.1.1, hz.2⟩,
        fun hz => ⟨⟨hz.1, lt_trans hz.2 hNextGt⟩, hz.2⟩⟩
  · ext z
    by_cases hlast : i.1 = m
    · have hiLast : i = Fin.last m := Fin.ext hlast
      rw [hiLast, Fin.succ_last, Set.mem_ofPred_eq, mem_intervalSet_last, mem_intervalSet_last,
        not_lt]
      exact ⟨fun hz => hz.2, fun hz => ⟨le_trans (le_of_lt (hiLast ▸ hlt)) hz, hz⟩⟩
    · have h0' : i.succ.1 ≠ 0 := by simp
      have hlast' : i.succ.1 ≠ m + 1 := by simp; omega
      rw [Set.mem_ofPred_eq, mem_intervalSet_mid h0' hlast', mem_intervalSet_mid h0' hlast', not_lt]
      have hNext := hEqNext hlast
      have hiEq : (⟨i.succ.1 - 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by simp)
      have hNextEq : (⟨i.succ.1, by omega⟩ : Fin (m + 1)) = ⟨i.1 + 1, by omega⟩ := Fin.ext rfl
      rw [hiEq, hNextEq, hNext]
      exact ⟨fun hz => ⟨hz.2, hz.1.2⟩,
        fun hz => ⟨⟨le_trans (le_of_lt hlt) hz.1, hz.2⟩, hz.1⟩⟩

/-- Lemma 4.4 (`lem:decrease-dimension`) & Remark 4.5: if the adjacent pair
`(τ i.castSucc, τ i.succ)` surrounding variable `x_i` in `orderedTypeFormula τ` is not pumpable,
then `elimCoordFormula (orderedTypeFormula τ) i` is an `m`-dimensional functional coordinate
reparameterization of `orderedTypeFormula τ` over all countable chains. -/
theorem decrease_dimension {k q m : ℕ} (τ : Fin (m + 2) → MSOType k q 0 0) (i : Fin (m + 1))
    (hNotPump : ¬ IsPumpablePair (τ i.castSucc) (τ i.succ)) :
    IsCoordReparameterization Set.univ (orderedTypeFormula τ) m
      (elimCoordFormula (orderedTypeFormula τ) i) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro M _ a
    simp only [realize_elimCoordFormula]
    constructor
    · intro hφ
      exact ⟨fun j => a (i.succAbove j), hφ, fun _ => rfl⟩
    · rintro ⟨_, hφ, _⟩
      exact hφ
  · refine ⟨triangleRamsey (Fintype.card (MSOType k q 0 0)), fun M _ b => ?_⟩
    by_contra hGt
    have hLe : ((triangleRamsey (Fintype.card (MSOType k q 0 0)) : ℕ) : ℕ∞) ≤
        { a : Fin (m + 1) → M.carrier |
          (elimCoordFormula (orderedTypeFormula τ) i).Realize M.toChain (Fin.append a b)
            Fin.elim0 }.encard := le_of_not_ge hGt
    obtain ⟨T, hTsub, hTcard⟩ := exists_finset_card_eq_of_le_encard hLe
    let R := triangleRamsey (Fintype.card (MSOType k q 0 0))
    have hInjI : Set.InjOn (fun a : Fin (m + 1) → M.carrier => a i) (T : Set _) := by
      intro a₁ ha₁ a₂ ha₂ hEq
      have h1 := (realize_elimCoordFormula _ _ _ _ _).mp (hTsub ha₁)
      have h2 := (realize_elimCoordFormula _ _ _ _ _).mp (hTsub ha₂)
      funext idx
      by_cases hidx : idx = i
      · subst hidx; exact hEq
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hidx
        exact (h1.2 j).symm.trans (h2.2 j)
    let S : Finset M.carrier := T.image fun a => a i
    have hScard : S.card = R := by
      rw [Finset.card_image_of_injOn hInjI, hTcard]
    let c : Fin R → M.carrier := S.orderEmbOfFin hScard
    have hcMono : StrictMono c := (S.orderEmbOfFin hScard).strictMono
    have hcEx : ∀ t : Fin R, ∃ a ∈ T, a i = c t := fun t =>
      Finset.mem_image.mp (S.orderEmbOfFin_mem hScard t)
    choose aSeq haSeqT haSeqI using hcEx
    have haProp : ∀ t : Fin R, StrictMono (aSeq t) ∧
        (∀ idx : Fin (m + 2), chainSentType q (intervalSubchain M.toChain (aSeq t) idx) = τ idx) ∧
        (∀ j : Fin m, b j = aSeq t (i.succAbove j)) := by
      intro t
      have h := (realize_elimCoordFormula _ _ _ _ _).mp (hTsub (haSeqT t))
      have hOrd := (realize_orderedTypeFormula τ (aSeq t)).mp h.1
      exact ⟨hOrd.1, hOrd.2, h.2⟩
    obtain ⟨u, v, w, huv, hvw, hEq1, hEq2⟩ := exists_mono_triangle (le_refl R)
      (fun r₁ r₂ : Fin R => chainSentType q (M.toChain.restrict { z | c r₁ ≤ z ∧ z < c r₂ }))
    let I : CountableChain k := M.restrict { z | c u ≤ z ∧ z < c v }
    have hIne : Nonempty I.carrier := ⟨⟨c u, le_refl _, hcMono huv⟩⟩
    have hIdem : addSentType (chainSentType q I.toChain) (chainSentType q I.toChain) =
        chainSentType q I.toChain := by
      have hAdd := chainSentType_interval_add (q := q) M.toChain (hcMono huv) (hcMono hvw)
      rw [← hEq2, ← hEq1] at hAdd
      exact hAdd.symm
    have hAgree : ∀ j : Fin m, aSeq u (i.succAbove j) = aSeq v (i.succAbove j) := fun j =>
      ((haProp u).2.2 j).symm.trans ((haProp v).2.2 j)
    have hLeft : addSentType (τ i.castSucc) (chainSentType q I.toChain) = τ i.castSucc := by
      have hAdd := intervalSet_castSucc_split (q := q) M.toChain (aSeq u) (aSeq v) i
        (haProp u).1 hAgree (by rw [haSeqI u, haSeqI v]; exact hcMono huv)
      rw [(haProp u).2.1 i.castSucc, (haProp v).2.1 i.castSucc, haSeqI u, haSeqI v] at hAdd
      exact hAdd.symm
    have hRight : addSentType (chainSentType q I.toChain) (τ i.succ) = τ i.succ := by
      have hAdd := intervalSet_succ_split (q := q) M.toChain (aSeq u) (aSeq v) i
        (haProp v).1 hAgree (by rw [haSeqI u, haSeqI v]; exact hcMono huv)
      rw [(haProp u).2.1 i.succ, (haProp v).2.1 i.succ, haSeqI u, haSeqI v] at hAdd
      exact hAdd.symm
    exact hNotPump ⟨I, hIne, hIdem, hLeft, hRight⟩
  · intro M _ a b₁ b₂ h₁ h₂
    have hb₁ := ((realize_elimCoordFormula _ _ _ _ _).mp h₁).2
    have hb₂ := ((realize_elimCoordFormula _ _ _ _ _).mp h₂).2
    funext j
    exact (hb₁ j).trans (hb₂ j).symm
  · intro M _ a b h j
    exact ⟨i.succAbove j, ((realize_elimCoordFormula _ _ _ _ _).mp h).2 j⟩

/-! ### Counterexample to Literal Misindexed Formula in Lemma 4.4 (`main.tex:833`) -/

private theorem not_isPumpable_empty_left {k q : ℕ} (hq : 1 ≤ q) (τ : MSOType k q 0 0) :
    ¬ IsPumpablePair (emptyType k q 0) τ := by
  rintro ⟨I, ⟨a⟩, _, hLeft, _⟩
  have hEmp : (emptyType k q 0).isNonempty hq = false := by
    rw [← chainSentType_empty (k := k) q]
    cases h : (chainSentType q (Chain.empty k)).isNonempty hq
    · rfl
    · obtain ⟨e⟩ := (MSOType.isNonempty_chainSentType hq (Chain.empty k)).mp h
      exact e.elim
  have hSum : (addSentType (emptyType k q 0) (chainSentType q I.toChain)).isNonempty hq = true := by
    rw [← chainSentType_empty (k := k) q, ← chainSentType_sum]
    exact (MSOType.isNonempty_chainSentType hq _).mpr ⟨Sum.inrₗ a⟩
  rw [hLeft, hEmp] at hSum
  cases hSum

private theorem not_isPumpable_singleton_left {k q : ℕ} (hq : 2 ≤ q) (lab : Fin k → Bool)
    (τ : MSOType k q 0 0) : ¬ IsPumpablePair (singletonType q lab) τ := by
  rintro ⟨I, ⟨a⟩, _, hLeft, _⟩
  let hasTwo : ChainMSOSentence k :=
    ChainMSOFormula.ex (ChainMSOFormula.ex (ChainMSOFormula.lt (0 : Fin 2) 1))
  have hqr : hasTwo.qr ≤ q := by
    simp only [hasTwo, ChainMSOFormula.qr_ex, ChainMSOFormula.qr_lt]; omega
  have hSumTwo : hasTwo.Realize ((singletonChain lab).sum I.toChain) Fin.elim0 Fin.elim0 := by
    refine ⟨Sum.inlₗ (), Sum.inrₗ a, ?_⟩
    rw [ChainMSOFormula.realize_lt]
    exact Sum.Lex.inl_lt_inr () a
  have hEval := (realize_iff_evalFormula hasTwo hqr _ Fin.elim0 Fin.elim0).mp hSumTwo
  change MSOType.evalFormula hasTwo hqr
      (chainSentType q ((singletonChain lab).sum I.toChain)) = true at hEval
  rw [chainSentType_sum, chainSentType_singletonChain, hLeft,
    ← chainSentType_singletonChain] at hEval
  obtain ⟨u, v, huv⟩ := (realize_iff_evalFormula hasTwo hqr _ Fin.elim0 Fin.elim0).mpr hEval
  rw [ChainMSOFormula.realize_lt] at huv
  cases u; cases v
  exact lt_irrefl () huv

/-- Public counterexample to the literal misindexed formula `G_i` at `main.tex:831-834` for `k = 2`
variables and `i = 1` (1-indexed): both conjunctions `⋀_{j < 1} y_j = x_j` and
`⋀_{j > 1} y_j = x_{j-1}` over `j ∈ {1}` are empty, leaving `y_1` unconstrained and violating
functionality on the 2-element chain even though both adjacent pairs `(τ_0, τ_1)` and `(τ_1, τ_2)`
are non-pumpable. -/
theorem lem_decrease_dimension_literal_counterexample :
    let τ : Fin 3 → MSOType 0 2 0 0 :=
      Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 (emptyType 0 2 0))
        (singletonType 2 Fin.elim0)) (singletonType 2 Fin.elim0)
    let φ : ChainMSOFormula 0 2 0 := orderedTypeFormula τ
    let G_lit : ChainMSOFormula 0 (2 + 1) 0 :=
      ChainMSOFormula.reindex (fun a : Fin 2 => Fin.castAdd 1 a) Fin.elim0 φ
    ¬ IsPumpablePair (τ 0) (τ 1) ∧
    ¬ IsPumpablePair (τ 1) (τ 2) ∧
    ¬ IsReparameterization Set.univ φ 1 G_lit := by
  intro τ φ G_lit
  refine ⟨not_isPumpable_empty_left (by decide) (τ 1),
    not_isPumpable_singleton_left (by decide) Fin.elim0 (τ 2), ?_⟩
  intro hRep
  let M : CountableChain 0 := (CountableChain.singleton Fin.elim0).finPow 2
  let x0 : M.carrier := toLex ⟨0, ()⟩
  let x1 : M.carrier := toLex ⟨1, ()⟩
  let a : Fin 2 → M.carrier := Fin.snoc (Fin.snoc Fin.elim0 x0) x1
  have ha0 : a 0 = x0 := rfl
  have ha1 : a 1 = x1 := rfl
  have hx01lt : x0 < x1 := sigmaLex_const_lt_iff.mpr (Or.inl (by decide))
  have hφa : φ.Realize M.toChain a Fin.elim0 := by
    rw [realize_orderedTypeFormula]
    refine ⟨fun u v huv => ?_, fun idx => ?_⟩
    · fin_cases u <;> fin_cases v
      · exact (lt_irrefl _ huv).elim
      · exact hx01lt
      · exact (by omega : ¬ (1 : ℕ) < 0) huv |>.elim
      · exact (lt_irrefl _ huv).elim
    · fin_cases idx
      · apply chainSentType_of_isEmpty
        refine ⟨fun ⟨z, hz⟩ => ?_⟩
        obtain ⟨⟨i, u⟩, rfl⟩ := toLex.surjective z
        cases u
        have hlt : toLex (⟨i, ()⟩ : Σ _ : Fin 2, Unit) < x0 := hz
        rcases sigmaLex_const_lt_iff.mp hlt with hi | ⟨_, hUnit⟩
        · fin_cases i
          · exact lt_irrefl _ hi
          · exact absurd hi (by decide)
        · exact lt_irrefl () hUnit
      · have hEq := chainSentType_of_unique (k := 0) (r := 2)
          (M := intervalSubchain M.toChain a 1)
          (a := ⟨x0, by
            change x0 ∈ intervalSet M.toChain a (0 : Fin 1).succ.castSucc
            rw [mem_intervalSet_succ_castSucc]
            exact ⟨le_of_eq ha0.symm, ha1.symm ▸ hx01lt⟩⟩)
          (fun ⟨z, hz⟩ => by
            apply Subtype.ext
            have hz' : z ∈ intervalSet M.toChain a (0 : Fin 1).succ.castSucc := hz
            rw [mem_intervalSet_succ_castSucc] at hz'
            obtain ⟨⟨i, u⟩, rfl⟩ := toLex.surjective z
            cases u
            fin_cases i
            · rfl
            · exact (lt_irrefl x1 (ha1 ▸ hz'.2)).elim)
        refine hEq.trans (congrArg (singletonType 2) (funext fun p => p.elim0))
      · have hEq := chainSentType_of_unique (k := 0) (r := 2)
          (M := intervalSubchain M.toChain a 2)
          (a := ⟨x1, by
            change x1 ∈ intervalSet M.toChain a (Fin.last 2)
            rw [mem_intervalSet_last]
            exact le_of_eq ha1.symm⟩)
          (fun ⟨z, hz⟩ => by
            apply Subtype.ext
            have hz' : z ∈ intervalSet M.toChain a (Fin.last 2) := hz
            rw [mem_intervalSet_last] at hz'
            obtain ⟨⟨i, u⟩, rfl⟩ := toLex.surjective z
            cases u
            fin_cases i
            · exact (not_le.mpr (ha1.symm ▸ hx01lt) hz').elim
            · rfl)
        refine hEq.trans (congrArg (singletonType 2) (funext fun p => p.elim0))
  have hG : ∀ b : Fin 1 → M.carrier, G_lit.Realize M.toChain (Fin.append a b) Fin.elim0 := by
    intro b
    rw [ChainMSOFormula.realize_reindex]
    have h1 : Fin.append a b ∘ Fin.castAdd 1 = a := by funext t; simp
    have h2 : (Fin.elim0 : Fin 0 → Set M.carrier) ∘ Fin.elim0 = Fin.elim0 := by
      funext t; exact t.elim0
    rw [h1, h2]
    exact hφa
  have hEqB := hRep.functional M (Set.mem_univ M) a (fun _ => x0) (fun _ => x1)
    (hG (fun _ => x0)) (hG (fun _ => x1))
  have hx01 : x0 = x1 := congrFun hEqB 0
  have h01 : (0 : Fin 2) = 1 := congrArg Sigma.fst (toLex.injective hx01)
  cases h01

end Papers.arxiv_2605_18248

end
