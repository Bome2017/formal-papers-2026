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

public import Papers.arxiv_2605_18248.Pumpability
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Dimension Lower Bound for All-Pumpable Type Sequences

This module formalizes Lemma 4.6 (`lem:no-decrement`) of Alexander Rabinovich, "Decidability of
MSO Reparameterization over Countable Chains" (`arXiv:2605.18248`), together with reusable
generalized-sum congruence with first-order parameters and the block-chain construction used
again in Section 5 (`GrowthRate.lean`).

## Main definitions

- `Papers.arxiv_2605_18248.BlockIdx`: ordered alternating index type for
  `L_0 + U_0^C + L_1 + ... + U_{m-1}^C + L_m`.
- `Papers.arxiv_2605_18248.blockPiece`, `blockChain`, `blockPt`: the countable block chain
  and distinguished minimum points in each `U_i` copy.

## Main results

- `Papers.arxiv_2605_18248.chainType_sigmaSum_fin_congr`: finite generalized sum congruence
  with first-order parameters.
- `Papers.arxiv_2605_18248.exists_idempotent_lift`: lifts a countable `q`-idempotent chain
  to a countable `r`-idempotent chain (`q ≤ r`) preserving minimum elements and `q`-type.
- `Papers.arxiv_2605_18248.blockChain_realize_orderedTypeFormula`: realization of
  `orderedTypeFormula τ` at any tuple of copy-minimum points in `blockChain L U C`.
- `Papers.arxiv_2605_18248.lem_no_decrement`: all three parts of Lemma 4.6 (`lem:no-decrement`)
  for countable-satisfiable sequences with minimum-having `τ_1, ..., τ_m` and all adjacent pairs
  pumpable.
- `Papers.arxiv_2605_18248.lem_no_decrement_literal_counterexample`: Case-1 counterexample
  showing all three parts fail without the minimum-element / satisfiability hypotheses.

## References

- A. Rabinovich, *Decidability of MSO Reparameterization over Countable Chains*,
  arXiv:2605.18248 (2026).
-/

public section

namespace Papers.arxiv_2605_18248

/-! ### Finite Generalized Sum Congruence with First-Order Parameters -/

private theorem encard_ge_of_inj_fintype {α β : Type*} [Fintype α]
    (f : α → β) (hf : Function.Injective f) (S : Set β) (hS : ∀ a, f a ∈ S) :
    (Fintype.card α : ℕ∞) ≤ S.encard := by
  classical
  let T : Finset β := Finset.univ.image f
  have hSub : (T : Set β) ⊆ S := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, _, rfl⟩
    exact hS a
  have hCard : T.card = Fintype.card α := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  calc (Fintype.card α : ℕ∞) = (T.card : ℕ∞) := by rw [hCard]
    _ = (T : Set β).encard := (Set.encard_coe_eq_coe_finsetCard T).symm
    _ ≤ S.encard := Set.encard_le_encard hSub

theorem finPow_sentType_of_idempotent {k r : ℕ} (M : Chain.{0} k)
    (hIdem : addSentType (chainSentType r M) (chainSentType r M) = chainSentType r M) :
    ∀ {p : ℕ}, 1 ≤ p → chainSentType r (M.finPow p) = chainSentType r M
  | 0, hp => by omega
  | 1, _ => by
      rw [chainSentType_finPow]
      exact finPowType_one_realized M Fin.elim0
  | p + 2, _ => by
      have hp1 : 1 ≤ p + 1 := Nat.succ_le_succ (Nat.zero_le p)
      have ih := finPow_sentType_of_idempotent M hIdem hp1
      rw [chainSentType_finPow, finPowType_succ]
      change addSentType (finPowType (chainSentType r M) (p + 1)) (chainSentType r M) = _
      rw [← chainSentType_finPow, ih, hIdem]

/-- Lifting a countable `q`-idempotent chain to a countable `r`-idempotent chain (`q ≤ r`) while
preserving its `q`-type and any minimum element. -/
theorem exists_idempotent_lift {k q r : ℕ} (_hqr : q ≤ r) (I : CountableChain k)
    (hIdemQ : addSentType (chainSentType q I.toChain) (chainSentType q I.toChain) =
      chainSentType q I.toChain)
    (u₀ : I.carrier) (hu₀ : ∀ z : I.carrier, ¬ z < u₀) :
    ∃ (U : CountableChain k) (v₀ : U.carrier),
      (∀ z : U.carrier, ¬ z < v₀) ∧
      chainSentType q U.toChain = chainSentType q I.toChain ∧
      addSentType (chainSentType r U.toChain) (chainSentType r U.toChain) =
        chainSentType r U.toChain := by
  obtain ⟨p, hp, hIdemR⟩ := exists_idempotent_finPowType (r := r) I.toChain Fin.elim0
  let U : CountableChain k := I.finPow p
  let v₀ : U.carrier := toLex (⟨⟨0, hp⟩, u₀⟩ : Σ _ : Fin p, I.carrier)
  refine ⟨U, v₀, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨⟨c, x⟩, rfl⟩ := toLex.surjective z
    rcases sigmaLex_const_lt_iff.mp hz with hc | ⟨_, hx⟩
    · exact Nat.not_lt_zero c.1 hc
    · exact hu₀ x hx
  · exact finPow_sentType_of_idempotent I.toChain hIdemQ hp
  · change addSentType (chainSentType r (I.toChain.finPow p))
      (chainSentType r (I.toChain.finPow p)) = chainSentType r (I.toChain.finPow p)
    rw [chainSentType_finPow]
    exact hIdemR

/-- Canonical point `(i, a)` inside the generalized sum chain `Chain.sigmaSum F`. -/
@[expose]
def sigmaPt {k : ℕ} {ι : Type} [LinearOrder ι] (F : ι → Chain.{0} k) (i : ι)
    (a : (F i).carrier) : (Chain.sigmaSum F).carrier :=
  toLex (⟨i, a⟩ : Σ j, (F j).carrier)

/-- Canonical point `(c, a)` inside the finite power chain `U.finPow C`. -/
@[expose]
def finPowPt {k C : ℕ} (U : Chain.{0} k) (c : Fin C) (a : U.carrier) :
    (U.finPow C).carrier :=
  toLex (⟨c, a⟩ : Σ _ : Fin C, U.carrier)

private def castCarrier {k : ℕ} {ι : Type*} (H : ι → Chain.{0} k) {i j : ι} (h : i = j)
    (a : (H i).carrier) : (H j).carrier := h ▸ a

private theorem sigmaPt_castCarrier {k : ℕ} {ι : Type} [LinearOrder ι] (H : ι → Chain.{0} k)
    {i j : ι} (h : i = j) (a : (H i).carrier) :
    sigmaPt H j (castCarrier H h a) = sigmaPt H i a := by
  subst h; rfl

private theorem castCarrier_trans {k : ℕ} {ι : Type*} (H : ι → Chain.{0} k) {i₁ i₂ i₃ : ι}
    (h₁ : i₁ = i₂) (h₂ : i₂ = i₃) (a : (H i₁).carrier) :
    castCarrier H h₂ (castCarrier H h₁ a) = castCarrier H (h₁.trans h₂) a := by
  subst h₁; subst h₂; rfl

private def chainEquivOfEq {k : ℕ} {A B : Chain.{0} k} (h : A = B) : ChainEquiv A B := by
  subst h
  exact ⟨OrderIso.refl _, fun _ _ => Iff.rfl⟩

private theorem chainEquivOfEq_apply {k : ℕ} {A B : Chain.{0} k} (h : A = B) (x : A.carrier) :
    (chainEquivOfEq h).toOrderIso x = h ▸ x := by
  subst h; rfl

private noncomputable def sigmaSumSnocEquiv {k M : ℕ} (F : Fin (M + 1) → Chain.{0} k) :
    ChainEquiv ((Chain.sigmaSum (fun j : Fin M => F j.castSucc)).sum (F (Fin.last M)))
      (Chain.sigmaSum F) :=
  chainEquivOfStrictMonoSurj
    (fun x => match ofLex x with
      | Sum.inl p => sigmaPt F (ofLex p).1.castSucc (ofLex p).2
      | Sum.inr a => sigmaPt F (Fin.last M) a)
    (by
      intro x y hxy
      obtain ⟨p | a, rfl⟩ := toLex.surjective x <;>
        obtain ⟨q | b, rfl⟩ := toLex.surjective y
      · obtain ⟨⟨i, a⟩, rfl⟩ := toLex.surjective p
        obtain ⟨⟨j, b⟩, rfl⟩ := toLex.surjective q
        rcases sigmaLex_toLex_lt_iff.mp (Sum.Lex.inl_lt_inl_iff.mp hxy) with hij | ⟨hij, hab⟩
        · exact sigmaLex_toLex_lt_iff.mpr (Or.inl (Fin.castSucc_lt_castSucc_iff.mpr hij))
        · subst hij; exact sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, hab⟩)
      · obtain ⟨⟨i, a⟩, rfl⟩ := toLex.surjective p
        exact sigmaLex_toLex_lt_iff.mpr (Or.inl (Fin.castSucc_lt_last i))
      · exact (not_lt.mpr (Sum.Lex.inl_le_inr q a) hxy).elim
      · exact sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, Sum.Lex.inr_lt_inr_iff.mp hxy⟩))
    (by
      intro y
      obtain ⟨⟨i, a⟩, rfl⟩ := toLex.surjective y
      refine Fin.lastCases ?_ ?_ i a
      · intro a; exact ⟨Sum.inrₗ a, rfl⟩
      · intro j a; exact ⟨Sum.inlₗ (sigmaPt (fun t : Fin M => F t.castSucc) j a), rfl⟩)
    (by
      intro p x
      obtain ⟨q | a, rfl⟩ := toLex.surjective x
      · obtain ⟨⟨j, b⟩, rfl⟩ := toLex.surjective q; exact Iff.rfl
      · exact Iff.rfl)

/-- Finite generalized sum congruence with first-order parameters: if two `Fin M`-indexed sums
have matching variable block assignments `blk : Fin t → Fin M` and, for every block `i : Fin M`
and injective enumeration of variables landing in block `i`, the corresponding tuples in `F i`
and `G i` have the same `r`-type, then `(Chain.sigmaSum F, vF)` and `(Chain.sigmaSum G, vG)`
have the same `r`-type. -/
theorem chainType_sigmaSum_fin_congr {k r : ℕ} :
    ∀ {M t : ℕ} (F G : Fin M → Chain.{0} k)
      (blk : Fin t → Fin M)
      (pF : ∀ s : Fin t, (F (blk s)).carrier)
      (pG : ∀ s : Fin t, (G (blk s)).carrier),
      (∀ (i : Fin M) {m : ℕ} (idx : Fin m → Fin t),
        Function.Injective idx →
        (hidx : ∀ j, blk (idx j) = i) →
        chainType r (F i) (fun j => (hidx j) ▸ pF (idx j)) Fin.elim0 =
          chainType r (G i) (fun j => (hidx j) ▸ pG (idx j)) Fin.elim0) →
      chainType r (Chain.sigmaSum F)
        (fun s => toLex (⟨blk s, pF s⟩ : Σ i, (F i).carrier)) Fin.elim0 =
      chainType r (Chain.sigmaSum G)
        (fun s => toLex (⟨blk s, pG s⟩ : Σ i, (G i).carrier)) Fin.elim0
  | 0, t, F, G, blk, pF, pG, _ => by
      have ht : t = 0 := by
        cases t with
        | zero => rfl
        | succ _ => exact (blk 0).elim0
      subst ht
      have hEF : IsEmpty (Chain.sigmaSum F).carrier := ⟨fun x => (ofLex x).1.elim0⟩
      have hEG : IsEmpty (Chain.sigmaSum G).carrier := ⟨fun x => (ofLex x).1.elim0⟩
      have h1 : chainType r (Chain.sigmaSum F)
          (fun s => toLex (⟨blk s, pF s⟩ : Σ i, (F i).carrier)) Fin.elim0 =
          chainSentType r (Chain.sigmaSum F) := by
        congr 1; funext s; exact s.elim0
      have h2 : chainType r (Chain.sigmaSum G)
          (fun s => toLex (⟨blk s, pG s⟩ : Σ i, (G i).carrier)) Fin.elim0 =
          chainSentType r (Chain.sigmaSum G) := by
        congr 1; funext s; exact s.elim0
      rw [h1, h2, chainSentType_of_isEmpty hEF, chainSentType_of_isEmpty hEG]
  | M + 1, t, F, G, blk, pF, pG, hBlk => by
      classical
      let SL := { s : Fin t // blk s ≠ Fin.last M }
      let SR := { s : Fin t // ¬ blk s ≠ Fin.last M }
      let tL := Fintype.card SL
      let tR := Fintype.card SR
      let eL : Fin tL ≃ SL := (Fintype.equivFin SL).symm
      let eR : Fin tR ≃ SR := (Fintype.equivFin SR).symm
      have hSR : ∀ j : Fin tR, blk (eR j).1 = Fin.last M := fun j => not_not.mp (eR j).2
      let eSum : Fin (tL + tR) ≃ Fin t :=
        finSumFinEquiv.symm.trans ((Equiv.sumCongr eL eR).trans
          (Equiv.sumCompl (fun s : Fin t => blk s ≠ Fin.last M)))
      let blkL : Fin tL → Fin M := fun j =>
        ⟨(blk (eL j).1).1, by
          have hlt := (blk (eL j).1).2
          have hne : (blk (eL j).1).1 ≠ M := fun h => (eL j).2 (Fin.ext h)
          omega⟩
      have hBlkLCast : ∀ j : Fin tL, blk (eL j).1 = (blkL j).castSucc := fun _ => Fin.ext rfl
      let pFL : ∀ j : Fin tL, (F (blkL j).castSucc).carrier :=
        fun j => castCarrier F (hBlkLCast j) (pF (eL j).1)
      let pGL : ∀ j : Fin tL, (G (blkL j).castSucc).carrier :=
        fun j => castCarrier G (hBlkLCast j) (pG (eL j).1)
      have hEqL :
          chainType r (Chain.sigmaSum (fun i : Fin M => F i.castSucc))
            (fun j => sigmaPt (fun i : Fin M => F i.castSucc) (blkL j) (pFL j)) Fin.elim0 =
          chainType r (Chain.sigmaSum (fun i : Fin M => G i.castSucc))
            (fun j => sigmaPt (fun i : Fin M => G i.castSucc) (blkL j) (pGL j)) Fin.elim0 := by
        apply chainType_sigmaSum_fin_congr (fun i : Fin M => F i.castSucc)
          (fun i : Fin M => G i.castSucc) blkL pFL pGL
        intro i m idx hidxInj hidx
        let idx' : Fin m → Fin t := fun a => (eL (idx a)).1
        have hidx'Inj : Function.Injective idx' :=
          Subtype.val_injective.comp (eL.injective.comp hidxInj)
        have hidx' : ∀ a, blk (idx' a) = i.castSucc := fun a =>
          (hBlkLCast (idx a)).trans (congrArg Fin.castSucc (hidx a))
        have hRes := hBlk i.castSucc idx' hidx'Inj hidx'
        have hCast : ∀ {H : Fin (M + 1) → Chain.{0} k} {a : Fin M} {x : Fin (M + 1)}
            (h1 : x = a.castSucc) (h2 : a = i) (v : (H x).carrier),
            (h2 ▸ (castCarrier H h1 v : ((fun j : Fin M => H j.castSucc) a).carrier) :
              (H i.castSucc).carrier) =
              (h1.trans (congrArg Fin.castSucc h2)) ▸ v := by
          intro H a x h1 h2 v; subst h1; subst h2; rfl
        have hCastF : (fun j => hidx j ▸ pFL (idx j)) =
            (fun j => hidx' j ▸ pF (idx' j)) :=
          funext fun a => hCast (hBlkLCast (idx a)) (hidx a) (pF (idx' a))
        have hCastG : (fun j => hidx j ▸ pGL (idx j)) =
            (fun j => hidx' j ▸ pG (idx' j)) :=
          funext fun a => hCast (hBlkLCast (idx a)) (hidx a) (pG (idx' a))
        rw [hCastF, hCastG]
        exact hRes
      have hEqR :
          chainType r (F (Fin.last M)) (fun j => (hSR j) ▸ pF (eR j).1) Fin.elim0 =
            chainType r (G (Fin.last M)) (fun j => (hSR j) ▸ pG (eR j).1) Fin.elim0 :=
        hBlk (Fin.last M) (fun j => (eR j).1) (Subtype.val_injective.comp eR.injective) hSR
      have hApp : ∀ (H : Fin (M + 1) → Chain.{0} k) (pH : ∀ s : Fin t, (H (blk s)).carrier),
          (sigmaSumSnocEquiv H).toOrderIso ∘
            Fin.append
              (Sum.inlₗ ∘ fun j : Fin tL =>
                sigmaPt (fun i : Fin M => H i.castSucc) (blkL j)
                  (castCarrier H (hBlkLCast j) (pH (eL j).1)))
              (Sum.inrₗ ∘ fun j : Fin tR => castCarrier H (hSR j) (pH (eR j).1)) =
            (fun s => sigmaPt H (blk s) (pH s)) ∘ eSum := by
        intro H pH
        funext a
        refine Fin.addCases ?_ ?_ a
        · intro j
          have he : eSum (Fin.castAdd tR j) = (eL j).1 := by
            simp only [eSum, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
              Equiv.sumCongr_apply, Sum.map_inl]
            rfl
          dsimp only [Function.comp_apply]
          rw [Fin.append_left, he]
          exact sigmaPt_castCarrier H (hBlkLCast j) (pH (eL j).1)
        · intro j
          have he : eSum (Fin.natAdd tL j) = (eR j).1 := by
            simp only [eSum, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
              Equiv.sumCongr_apply, Sum.map_inr]
            rfl
          dsimp only [Function.comp_apply]
          rw [Fin.append_right, he]
          exact sigmaPt_castCarrier H (hSR j) (pH (eR j).1)
      have hComb : ∀ (H : Fin (M + 1) → Chain.{0} k) (pH : ∀ s : Fin t, (H (blk s)).carrier),
          chainType r (Chain.sigmaSum H)
            ((fun s => sigmaPt H (blk s) (pH s)) ∘ eSum) Fin.elim0 =
          addType
            (chainType r (Chain.sigmaSum (fun i : Fin M => H i.castSucc))
              (fun j : Fin tL =>
                sigmaPt (fun i : Fin M => H i.castSucc) (blkL j)
                  (castCarrier H (hBlkLCast j) (pH (eL j).1)))
              Fin.elim0)
            (chainType r (H (Fin.last M))
              (fun j : Fin tR => castCarrier H (hSR j) (pH (eR j).1)) Fin.elim0) := by
        intro H pH
        rw [← hApp H pH]
        have hV : (Fin.elim0 : Fin 0 → Set (Chain.sigmaSum H).carrier) =
            fun j => (sigmaSumSnocEquiv H).toOrderIso ''
              ((fun j => Sum.inlₗ '' (Fin.elim0 j) ∪ Sum.inrₗ '' (Fin.elim0 j)) j) := by
          funext j; exact j.elim0
        rw [hV]
        exact (chainType_congr (sigmaSumSnocEquiv H) r _ _).trans
          (chainType_sum r (Chain.sigmaSum (fun i : Fin M => H i.castSucc)) (H (Fin.last M))
            _ _ Fin.elim0 Fin.elim0)
      have hPermEq :
          chainType r (Chain.sigmaSum F)
            ((fun s => sigmaPt F (blk s) (pF s)) ∘ eSum) Fin.elim0 =
          chainType r (Chain.sigmaSum G)
            ((fun s => sigmaPt G (blk s) (pG s)) ∘ eSum) Fin.elim0 := by
        rw [hComb F pF, hComb G pG, hEqL]
        exact congrArg (addType _) hEqR
      have h1 := chainType_permute r (Chain.sigmaSum F) eSum (Equiv.refl (Fin 0))
        ((fun s => sigmaPt F (blk s) (pF s)) ∘ eSum) Fin.elim0
      have h2 := chainType_permute r (Chain.sigmaSum G) eSum (Equiv.refl (Fin 0))
        ((fun s => sigmaPt G (blk s) (pG s)) ∘ eSum) Fin.elim0
      have hCompF : ((fun s => sigmaPt F (blk s) (pF s)) ∘ eSum) ∘ eSum.symm =
          fun s => sigmaPt F (blk s) (pF s) := by
        funext s; exact congrArg (fun x => sigmaPt F (blk x) (pF x)) (eSum.apply_symm_apply s)
      have hCompG : ((fun s => sigmaPt G (blk s) (pG s)) ∘ eSum) ∘ eSum.symm =
          fun s => sigmaPt G (blk s) (pG s) := by
        funext s; exact congrArg (fun x => sigmaPt G (blk x) (pG x)) (eSum.apply_symm_apply s)
      have hE0F : (Fin.elim0 : Fin 0 → Set (Chain.sigmaSum F).carrier) ∘ (Equiv.refl (Fin 0)).symm =
          Fin.elim0 := by funext j; exact j.elim0
      have hE0G : (Fin.elim0 : Fin 0 → Set (Chain.sigmaSum G).carrier) ∘ (Equiv.refl (Fin 0)).symm =
          Fin.elim0 := by funext j; exact j.elim0
      rw [hCompF, hE0F] at h1
      rw [hCompG, hE0G] at h2
      change chainType r (Chain.sigmaSum F) (fun s => sigmaPt F (blk s) (pF s)) Fin.elim0 =
        chainType r (Chain.sigmaSum G) (fun s => sigmaPt G (blk s) (pG s)) Fin.elim0
      rw [h1, h2, hPermEq]

/-! ### Block-Chain Construction `L_0 + U_0^C + L_1 + ... + U_{m-1}^C + L_m` -/

/-- Alternating ordered index type for the `2 * m + 1` blocks
`L_0, U_0^C, L_1, ..., U_{m-1}^C, L_m`. -/
inductive BlockIdx (m : ℕ) where
  | even : Fin (m + 1) → BlockIdx m
  | odd : Fin m → BlockIdx m
  deriving DecidableEq

/-- Order-preserving natural number encoding of `BlockIdx m`. -/
@[expose]
def BlockIdx.toNat {m : ℕ} : BlockIdx m → ℕ
  | .even j => 2 * j.1
  | .odd i => 2 * i.1 + 1

theorem BlockIdx.toNat_lt {m : ℕ} : ∀ b : BlockIdx m, b.toNat < 2 * m + 1
  | .even j => by simp only [toNat]; omega
  | .odd i => by simp only [toNat]; omega

theorem BlockIdx.toNat_injective (m : ℕ) : Function.Injective (BlockIdx.toNat (m := m)) := by
  intro a b h
  cases a <;> cases b <;> simp only [toNat] at h
  · exact congrArg BlockIdx.even (Fin.ext (by omega))
  · omega
  · omega
  · exact congrArg BlockIdx.odd (Fin.ext (by omega))

instance instLinearOrderBlockIdx (m : ℕ) : LinearOrder (BlockIdx m) :=
  LinearOrder.lift' BlockIdx.toNat (BlockIdx.toNat_injective m)

/-- Order isomorphism between `BlockIdx m` and `Fin (2 * m + 1)`. -/
@[expose]
def blockIdxOrderIso (m : ℕ) : BlockIdx m ≃o Fin (2 * m + 1) where
  toFun b := ⟨b.toNat, b.toNat_lt⟩
  invFun n :=
    if _ : n.1 % 2 = 0 then
      BlockIdx.even ⟨n.1 / 2, by omega⟩
    else
      BlockIdx.odd ⟨n.1 / 2, by omega⟩
  left_inv b := by
    cases b with
    | even j =>
      have hmod : (2 * j.1) % 2 = 0 := by omega
      simp only [BlockIdx.toNat, hmod, ↓reduceDIte]
      exact congrArg BlockIdx.even (Fin.ext (by dsimp only; omega))
    | odd i =>
      have hmod : (2 * i.1 + 1) % 2 ≠ 0 := by omega
      simp only [BlockIdx.toNat, hmod, ↓reduceDIte]
      exact congrArg BlockIdx.odd (Fin.ext (by dsimp only; omega))
  right_inv n := by
    by_cases h : n.1 % 2 = 0
    · simp only [h, ↓reduceDIte, BlockIdx.toNat]; exact Fin.ext (by dsimp only; omega)
    · simp only [h, ↓reduceDIte, BlockIdx.toNat]; exact Fin.ext (by dsimp only; omega)
  map_rel_iff' := Iff.rfl

instance instFintypeBlockIdx (m : ℕ) : Fintype (BlockIdx m) :=
  Fintype.ofEquiv (Fin (2 * m + 1)) (blockIdxOrderIso m).symm.toEquiv

@[simp]
theorem blockIdx_even_lt_odd {m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    BlockIdx.even j < BlockIdx.odd i ↔ j.1 ≤ i.1 := by
  change 2 * j.1 < 2 * i.1 + 1 ↔ j.1 ≤ i.1; omega

@[simp]
theorem blockIdx_odd_lt_even {m : ℕ} (i : Fin m) (j : Fin (m + 1)) :
    BlockIdx.odd i < BlockIdx.even j ↔ i.1 < j.1 := by
  change 2 * i.1 + 1 < 2 * j.1 ↔ i.1 < j.1; omega

@[simp]
theorem blockIdx_odd_lt_odd {m : ℕ} (i₁ i₂ : Fin m) :
    BlockIdx.odd i₁ < BlockIdx.odd i₂ ↔ i₁ < i₂ := by
  change 2 * i₁.1 + 1 < 2 * i₂.1 + 1 ↔ i₁.1 < i₂.1; omega

@[simp]
theorem blockIdx_even_lt_even {m : ℕ} (j₁ j₂ : Fin (m + 1)) :
    BlockIdx.even j₁ < BlockIdx.even j₂ ↔ j₁ < j₂ := by
  change 2 * j₁.1 < 2 * j₂.1 ↔ j₁.1 < j₂.1; omega

/-- The piece assigned to each `BlockIdx m` slot in `L_0 + U_0^C + L_1 + ... + U_{m-1}^C + L_m`. -/
@[expose]
def blockPiece {k m : ℕ} (L : Fin (m + 1) → CountableChain k)
    (U : Fin m → CountableChain k) (C : ℕ) : BlockIdx m → CountableChain k
  | .even j => L j
  | .odd i => (U i).finPow C

/-- The countable block chain `L_0 + U_0^C + L_1 + ... + U_{m-1}^C + L_m`. -/
@[expose]
def blockChain {k m : ℕ} (L : Fin (m + 1) → CountableChain k)
    (U : Fin m → CountableChain k) (C : ℕ) : CountableChain k where
  toChain := Chain.sigmaSum (fun idx : BlockIdx m => (blockPiece L U C idx).toChain)
  countable :=
    @Countable.of_equiv _ _
      (@instCountableSigma _ _ _ (fun idx => (blockPiece L U C idx).countable)) toLex

/-- The distinguished minimum point in copy `c : Fin C` of `U i` inside `blockChain L U C`. -/
@[expose]
def blockPt {k m : ℕ} (L : Fin (m + 1) → CountableChain k)
    (U : Fin m → CountableChain k) (u₀ : ∀ i : Fin m, (U i).carrier)
    (C : ℕ) (i : Fin m) (c : Fin C) : (blockChain L U C).carrier :=
  toLex (⟨BlockIdx.odd i, finPowPt (U i).toChain c (u₀ i)⟩ :
    Σ idx : BlockIdx m, (blockPiece L U C idx).toChain.carrier)

theorem blockPt_lt_of_lt {k m : ℕ} (L : Fin (m + 1) → CountableChain k)
    (U : Fin m → CountableChain k) (u₀ : ∀ i : Fin m, (U i).carrier)
    {C : ℕ} {i₁ i₂ : Fin m} (hi : i₁ < i₂) (c₁ c₂ : Fin C) :
    blockPt L U u₀ C i₁ c₁ < blockPt L U u₀ C i₂ c₂ :=
  sigmaLex_toLex_lt_iff.mpr (Or.inl (blockIdx_odd_lt_odd i₁ i₂ |>.mpr hi))

theorem blockPt_eq_iff {k m : ℕ} (L : Fin (m + 1) → CountableChain k)
    (U : Fin m → CountableChain k) (u₀ : ∀ i : Fin m, (U i).carrier) {C : ℕ}
    {i₁ i₂ : Fin m} {c₁ c₂ : Fin C} :
    blockPt L U u₀ C i₁ c₁ = blockPt L U u₀ C i₂ c₂ ↔ i₁ = i₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    have h1 := Sigma.mk.inj (toLex.injective h)
    have hi : i₁ = i₂ := BlockIdx.odd.inj h1.1
    subst hi
    have h2 := Sigma.mk.inj (toLex.injective (eq_of_heq h1.2))
    exact ⟨rfl, h2.1⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem blockPt_injective {k m : ℕ} (L : Fin (m + 1) → CountableChain k)
    (U : Fin m → CountableChain k) (u₀ : ∀ i : Fin m, (U i).carrier) (C : ℕ) :
    Function.Injective (fun p : Fin m × Fin C => blockPt L U u₀ C p.1 p.2) := by
  rintro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ h
  obtain ⟨rfl, rfl⟩ := (blockPt_eq_iff L U u₀).mp h
  rfl

/-- Splitting `U^C` at the minimum element of copy `c` gives `U^c` below and `U^(C - c)` above. -/
private noncomputable def finPowSplitBelowEquiv {k C : ℕ} (U : Chain.{0} k) (u₀ : U.carrier)
    (hu₀ : ∀ z : U.carrier, ¬ z < u₀) (c : Fin C) :
    ChainEquiv (U.finPow c.1)
      ((U.finPow C).restrict { z | z < finPowPt U c u₀ }) :=
  chainEquivOfStrictMonoSurj
    (fun x => ⟨finPowPt U ⟨(ofLex x).1.1, lt_trans (ofLex x).1.2 c.2⟩ (ofLex x).2,
      sigmaLex_const_lt_iff.mpr (Or.inl (Fin.mk_lt_mk.mpr (ofLex x).1.2))⟩)
    (by
      intro x y hxy
      obtain ⟨⟨d₁, a₁⟩, rfl⟩ := toLex.surjective x
      obtain ⟨⟨d₂, a₂⟩, rfl⟩ := toLex.surjective y
      apply Subtype.mk_lt_mk.mpr
      rcases sigmaLex_const_lt_iff.mp hxy with hd | ⟨hd, ha⟩
      · exact sigmaLex_const_lt_iff.mpr (Or.inl hd)
      · have hdeq : d₁.1 = d₂.1 := congrArg Fin.val hd
        exact sigmaLex_const_lt_iff.mpr (Or.inr
          ⟨Fin.ext (by dsimp only [finPowPt, ofLex_toLex]; exact hdeq), ha⟩))
    (by
      intro ⟨y, hy⟩
      obtain ⟨⟨d, a⟩, rfl⟩ := toLex.surjective y
      have hlt : d.1 < c.1 := by
        rcases sigmaLex_const_lt_iff.mp hy with h | ⟨_, h⟩
        · exact h
        · exact (hu₀ a h).elim
      exact ⟨finPowPt U ⟨d.1, hlt⟩ a, rfl⟩)
    (fun _ _ => Iff.rfl)

private noncomputable def finPowSplitAboveEquiv {k C : ℕ} (U : Chain.{0} k) (u₀ : U.carrier)
    (hu₀ : ∀ z : U.carrier, ¬ z < u₀) (c : Fin C) :
    ChainEquiv (U.finPow (C - c.1))
      ((U.finPow C).restrict { z | finPowPt U c u₀ ≤ z }) :=
  chainEquivOfStrictMonoSurj
    (fun x => ⟨finPowPt U ⟨c.1 + (ofLex x).1.1, by omega⟩ (ofLex x).2, by
      change finPowPt U c u₀ ≤ finPowPt U ⟨c.1 + (ofLex x).1.1, _⟩ (ofLex x).2
      rw [← not_lt]
      intro hlt
      rcases sigmaLex_const_lt_iff.mp hlt with h | ⟨_, h⟩
      · have : c.1 + (ofLex x).1.1 < c.1 := h; omega
      · exact hu₀ _ h⟩)
    (by
      intro x y hxy
      obtain ⟨⟨d₁, a₁⟩, rfl⟩ := toLex.surjective x
      obtain ⟨⟨d₂, a₂⟩, rfl⟩ := toLex.surjective y
      apply Subtype.mk_lt_mk.mpr
      rcases sigmaLex_const_lt_iff.mp hxy with hd | ⟨hd, ha⟩
      · have hlt : d₁.1 < d₂.1 := hd
        exact sigmaLex_toLex_lt_iff.mpr (Or.inl (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hlt c.1)))
      · have hd' : d₁ = d₂ := Fin.ext (congrArg Fin.val hd)
        subst hd'
        exact sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, ha⟩))
    (by
      intro ⟨y, hy⟩
      obtain ⟨⟨d, a⟩, rfl⟩ := toLex.surjective y
      have hge : c.1 ≤ d.1 := by
        by_contra hlt
        push Not at hlt
        have hltPt : finPowPt U d a < finPowPt U c u₀ :=
          sigmaLex_const_lt_iff.mpr (Or.inl (Fin.mk_lt_mk.mpr hlt))
        exact not_lt.mpr hy hltPt
      refine ⟨finPowPt U ⟨d.1 - c.1, by omega⟩ a, ?_⟩
      apply Subtype.ext
      apply toLex.injective.eq_iff.mp
      exact Sigma.ext (Fin.ext (Nat.add_sub_of_le hge)) (by rfl))
    (fun _ _ => Iff.rfl)

private theorem finPow_sentType_below {k r C : ℕ} (L U : Chain.{0} k) (u₀ : U.carrier)
    (hu₀ : ∀ z : U.carrier, ¬ z < u₀)
    (hIdem : addSentType (chainSentType r U) (chainSentType r U) = chainSentType r U)
    (hAbsorb : addSentType (chainSentType r L) (chainSentType r U) = chainSentType r L)
    (c : Fin C) :
    chainSentType r (L.sum ((U.finPow C).restrict { z | z < finPowPt U c u₀ })) =
      chainSentType r L := by
  rw [chainSentType_sum, chainSentType_congr (finPowSplitBelowEquiv U u₀ hu₀ c) r]
  by_cases hc : c.1 = 0
  · have hE : IsEmpty (U.finPow c.1).carrier := ⟨fun x => by have := (ofLex x).1.2; omega⟩
    have h0 : chainSentType r (U.finPow c.1) = chainSentType r (Chain.empty k) := by
      rw [chainSentType_of_isEmpty hE, chainSentType_empty]
    rw [h0, ← chainSentType_sum]
    exact (chainSentType_congr (Chain.sumEmptyEquiv L) r).symm
  · rw [finPow_sentType_of_idempotent U hIdem (by omega), hAbsorb]

private theorem finPow_sentType_above {k r C : ℕ} (U L : Chain.{0} k) (u₀ : U.carrier)
    (hu₀ : ∀ z : U.carrier, ¬ z < u₀)
    (hIdem : addSentType (chainSentType r U) (chainSentType r U) = chainSentType r U)
    (hAbsorb : addSentType (chainSentType r U) (chainSentType r L) = chainSentType r L)
    (c : Fin C) :
    chainSentType r (((U.finPow C).restrict { z | finPowPt U c u₀ ≤ z }).sum L) =
      chainSentType r L := by
  rw [chainSentType_sum, chainSentType_congr (finPowSplitAboveEquiv U u₀ hu₀ c) r,
    finPow_sentType_of_idempotent U hIdem (by omega), hAbsorb]

/-- Realization of `orderedTypeFormula τ` in `blockChain L U C` at any choice of copy-minimum
points `i ↦ blockPt L U u₀ C i (c i)`. -/
theorem blockChain_realize_orderedTypeFormula {k q m C : ℕ}
    (τ : Fin (m + 1) → MSOType k q 0 0)
    (L : Fin (m + 1) → CountableChain k)
    (U : Fin m → CountableChain k)
    (u₀ : ∀ i : Fin m, (U i).carrier)
    (hu₀ : ∀ i : Fin m, ∀ z : (U i).carrier, ¬ z < u₀ i)
    (hL : ∀ j : Fin (m + 1), chainSentType q (L j).toChain = τ j)
    (hUIdem : ∀ i : Fin m,
      addSentType (chainSentType q (U i).toChain) (chainSentType q (U i).toChain) =
        chainSentType q (U i).toChain)
    (hAbsorbL : ∀ i : Fin m,
      addSentType (τ i.castSucc) (chainSentType q (U i).toChain) = τ i.castSucc)
    (hAbsorbR : ∀ i : Fin m,
      addSentType (chainSentType q (U i).toChain) (τ i.succ) = τ i.succ)
    (c : Fin m → Fin C) :
    (orderedTypeFormula τ).Realize (blockChain L U C).toChain
      (fun i => blockPt L U u₀ C i (c i)) Fin.elim0 := by
  let M := blockChain L U C
  let a : Fin m → M.carrier := fun i => blockPt L U u₀ C i (c i)
  have haMono : StrictMono a := fun i₁ i₂ hi => blockPt_lt_of_lt L U u₀ hi (c i₁) (c i₂)
  rw [realize_orderedTypeFormula]
  refine ⟨haMono, fun idx => ?_⟩
  cases m with
  | zero =>
    have hidx : idx = 0 := Fin.ext (by omega)
    subst hidx
    let e : ChainEquiv (L 0).toChain (intervalSubchain M.toChain a 0) :=
      chainEquivOfStrictMonoSurj
        (fun x => ⟨toLex (⟨BlockIdx.even 0, x⟩ :
          Σ idx : BlockIdx 0, (blockPiece L U C idx).toChain.carrier), trivial⟩)
        (fun x₁ x₂ hx => Subtype.mk_lt_mk.mpr (sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, hx⟩)))
        (by
          intro ⟨y, _⟩
          obtain ⟨⟨b, x⟩, rfl⟩ := toLex.surjective y
          cases b with
          | even j =>
            have hj : j = 0 := Fin.ext (by omega)
            subst hj; exact ⟨x, rfl⟩
          | odd i => exact i.elim0)
        (fun _ _ => Iff.rfl)
    exact (chainSentType_congr e q).trans (hL 0)
  | succ m' =>
    by_cases h0 : idx.1 = 0
    · have hidx : idx = 0 := Fin.ext h0
      subst hidx
      let U0 := (U 0).toChain.finPow C
      let U0Below := U0.restrict { z | z < finPowPt (U 0).toChain (c 0) (u₀ 0) }
      let e : ChainEquiv ((L 0).toChain.sum U0Below) (intervalSubchain M.toChain a 0) :=
        chainEquivOfStrictMonoSurj
          (fun x => match ofLex x with
            | Sum.inl l =>
              ⟨toLex (⟨BlockIdx.even 0, l⟩ :
                Σ idx : BlockIdx (m' + 1), (blockPiece L U C idx).toChain.carrier),
                mem_intervalSet_zero.mpr (sigmaLex_toLex_lt_iff.mpr (Or.inl (by simp)))⟩
            | Sum.inr ⟨p, hp⟩ =>
              ⟨toLex (⟨BlockIdx.odd 0, p⟩ :
                Σ idx : BlockIdx (m' + 1), (blockPiece L U C idx).toChain.carrier),
                mem_intervalSet_zero.mpr (sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, hp⟩))⟩)
          (by
            intro x y hxy
            obtain ⟨l₁ | ⟨p₁, hp₁⟩, rfl⟩ := toLex.surjective x <;>
              obtain ⟨l₂ | ⟨p₂, hp₂⟩, rfl⟩ := toLex.surjective y
            · exact Subtype.mk_lt_mk.mpr (sigmaLex_toLex_lt_iff.mpr
                (Or.inr ⟨rfl, Sum.Lex.inl_lt_inl_iff.mp hxy⟩))
            · exact Subtype.mk_lt_mk.mpr (sigmaLex_toLex_lt_iff.mpr (Or.inl (by simp)))
            · exact (not_lt.mpr (Sum.Lex.inl_le_inr _ _) hxy).elim
            · have hp : p₁ < p₂ := Subtype.mk_lt_mk.mp (Sum.Lex.inr_lt_inr_iff.mp hxy)
              exact Subtype.mk_lt_mk.mpr (sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, hp⟩)))
          (by
            intro ⟨y, hy⟩
            obtain ⟨⟨b, x⟩, rfl⟩ := toLex.surjective y
            have hy' : toLex (⟨b, x⟩ : Σ idx : BlockIdx (m' + 1),
                (blockPiece L U C idx).toChain.carrier) < a 0 := mem_intervalSet_zero.mp hy
            cases b with
            | even j =>
              have hj : j = 0 := by
                by_contra hne
                have hjPos : 0 < j.1 := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
                exact lt_asymm hy' (sigmaLex_toLex_lt_iff.mpr (Or.inl (by
                  rw [blockIdx_odd_lt_even]; exact hjPos)))
              subst hj; exact ⟨Sum.inlₗ x, rfl⟩
            | odd i =>
              have hi : i = 0 := by
                by_contra hne
                have hiPos : 0 < i.1 := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
                exact lt_asymm hy' (sigmaLex_toLex_lt_iff.mpr (Or.inl (by
                  rw [blockIdx_odd_lt_odd]; exact Fin.mk_lt_mk.mpr hiPos)))
              subst hi
              rcases sigmaLex_toLex_lt_iff.mp hy' with hne | ⟨_, hx⟩
              · exact (lt_irrefl _ hne).elim
              · exact ⟨Sum.inrₗ ⟨x, hx⟩, rfl⟩)
          (by
            intro p x
            obtain ⟨l | ⟨q, hq⟩, rfl⟩ := toLex.surjective x <;> exact Iff.rfl)
      rw [chainSentType_congr e q]
      have hAbs : addSentType (chainSentType q (L 0).toChain) (chainSentType q (U 0).toChain) =
          chainSentType q (L 0).toChain := by rw [hL 0]; exact hAbsorbL 0
      exact (finPow_sentType_below (L 0).toChain (U 0).toChain (u₀ 0) (hu₀ 0)
        (hUIdem 0) hAbs (c 0)).trans (hL 0)
    · by_cases hlast : idx.1 = m' + 1
      · have hidx : idx = Fin.last (m' + 1) := Fin.ext hlast
        subst hidx
        let iL : Fin (m' + 1) := Fin.last m'
        let UL := (U iL).toChain.finPow C
        let ULAbove := UL.restrict { z | finPowPt (U iL).toChain (c iL) (u₀ iL) ≤ z }
        have hltOddEven : BlockIdx.odd iL < BlockIdx.even (Fin.last (m' + 1)) := by
          rw [blockIdx_odd_lt_even]; simp [iL]
        let e : ChainEquiv (ULAbove.sum (L (Fin.last (m' + 1))).toChain)
            (intervalSubchain M.toChain a (Fin.last (m' + 1))) :=
          chainEquivOfStrictMonoSurj
            (fun x => match ofLex x with
              | Sum.inl ⟨p, hp⟩ =>
                ⟨toLex (⟨BlockIdx.odd iL, p⟩ :
                  Σ idx : BlockIdx (m' + 1), (blockPiece L U C idx).toChain.carrier),
                  mem_intervalSet_last.mpr (by
                    have hp' : finPowPt (U iL).toChain (c iL) (u₀ iL) ≤ p := hp
                    rcases lt_or_eq_of_le hp' with hlt | heq
                    · exact le_of_lt (sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, hlt⟩))
                    · change blockPt L U u₀ C iL (c iL) ≤ _
                      rw [← heq]; exact le_refl _)⟩
              | Sum.inr l =>
                ⟨toLex (⟨BlockIdx.even (Fin.last (m' + 1)), l⟩ :
                  Σ idx : BlockIdx (m' + 1), (blockPiece L U C idx).toChain.carrier),
                  mem_intervalSet_last.mpr (le_of_lt (sigmaLex_toLex_lt_iff.mpr
                    (Or.inl hltOddEven)))⟩)
            (by
              intro x y hxy
              obtain ⟨⟨p₁, hp₁⟩ | l₁, rfl⟩ := toLex.surjective x <;>
                obtain ⟨⟨p₂, hp₂⟩ | l₂, rfl⟩ := toLex.surjective y
              · have hp : p₁ < p₂ := Subtype.mk_lt_mk.mp (Sum.Lex.inl_lt_inl_iff.mp hxy)
                exact Subtype.mk_lt_mk.mpr (sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, hp⟩))
              · exact Subtype.mk_lt_mk.mpr (sigmaLex_toLex_lt_iff.mpr (Or.inl hltOddEven))
              · exact (not_lt.mpr (Sum.Lex.inl_le_inr _ _) hxy).elim
              · exact Subtype.mk_lt_mk.mpr (sigmaLex_toLex_lt_iff.mpr
                  (Or.inr ⟨rfl, Sum.Lex.inr_lt_inr_iff.mp hxy⟩)))
            (by
              intro ⟨y, hy⟩
              obtain ⟨⟨b, x⟩, rfl⟩ := toLex.surjective y
              have hy' : a iL ≤ toLex (⟨b, x⟩ : Σ idx : BlockIdx (m' + 1),
                  (blockPiece L U C idx).toChain.carrier) := mem_intervalSet_last.mp hy
              cases b with
              | odd i =>
                have hi : i = iL := by
                  by_contra hne
                  have hlt : i.1 < m' := by
                    have hne' : i.1 ≠ m' := fun h => hne (Fin.ext h)
                    have := i.2; omega
                  exact not_lt.mpr hy' (sigmaLex_toLex_lt_iff.mpr (Or.inl (by
                    rw [blockIdx_odd_lt_odd]; exact Fin.mk_lt_mk.mpr hlt)))
                subst hi
                have hx : finPowPt (U iL).toChain (c iL) (u₀ iL) ≤ x := by
                  rcases lt_or_eq_of_le hy' with hlt | heq
                  · rcases sigmaLex_toLex_lt_iff.mp hlt with hne | ⟨_, hx⟩
                    · exact (lt_irrefl _ hne).elim
                    · exact le_of_lt hx
                  · exact le_of_eq (eq_of_heq (Sigma.mk.inj (toLex.injective heq)).2)
                exact ⟨Sum.inlₗ ⟨x, hx⟩, rfl⟩
              | even j =>
                have hj : j = Fin.last (m' + 1) := by
                  by_contra hne
                  have hle : j.1 ≤ m' := by
                    have hne' : j.1 ≠ m' + 1 := fun h => hne (Fin.ext h)
                    have := j.2; omega
                  exact not_lt.mpr hy' (sigmaLex_toLex_lt_iff.mpr (Or.inl (by
                    rw [blockIdx_even_lt_odd]; exact hle)))
                subst hj; exact ⟨Sum.inrₗ x, rfl⟩)
            (by
              intro p x
              obtain ⟨⟨q, hq⟩ | l, rfl⟩ := toLex.surjective x <;> exact Iff.rfl)
        rw [chainSentType_congr e q]
        have hAbs : addSentType (chainSentType q (U iL).toChain)
            (chainSentType q (L (Fin.last (m' + 1))).toChain) =
            chainSentType q (L (Fin.last (m' + 1))).toChain := by
          rw [hL (Fin.last (m' + 1))]
          have hSucc : iL.succ = Fin.last (m' + 1) := Fin.succ_last m'
          rw [← hSucc]; exact hAbsorbR iL
        exact (finPow_sentType_above (U iL).toChain (L (Fin.last (m' + 1))).toChain
          (u₀ iL) (hu₀ iL) (hUIdem iL) hAbs (c iL)).trans (hL (Fin.last (m' + 1)))
      · let i₁ : Fin (m' + 1) := ⟨idx.1 - 1, by omega⟩
        let i₂ : Fin (m' + 1) := ⟨idx.1, by omega⟩
        have hi1Succ : i₁.succ = idx := Fin.ext (by dsimp only [Fin.val_succ, i₁]; omega)
        have hi2Cast : i₂.castSucc = idx := Fin.ext rfl
        have hlt1E : BlockIdx.odd i₁ < BlockIdx.even idx := by
          rw [blockIdx_odd_lt_even]; dsimp only [i₁]; omega
        have hltE2 : BlockIdx.even idx < BlockIdx.odd i₂ := by
          rw [blockIdx_even_lt_odd]
        have hlt12 : BlockIdx.odd i₁ < BlockIdx.odd i₂ := lt_trans hlt1E hltE2
        let U1 := (U i₁).toChain.finPow C
        let U1Above := U1.restrict { z | finPowPt (U i₁).toChain (c i₁) (u₀ i₁) ≤ z }
        let U2 := (U i₂).toChain.finPow C
        let U2Below := U2.restrict { z | z < finPowPt (U i₂).toChain (c i₂) (u₀ i₂) }
        let e : ChainEquiv ((U1Above.sum (L idx).toChain).sum U2Below)
            (intervalSubchain M.toChain a idx) :=
          chainEquivOfStrictMonoSurj
            (fun x => match ofLex x with
              | Sum.inl xL => match ofLex xL with
                | Sum.inl ⟨p, hp⟩ =>
                  ⟨toLex (⟨BlockIdx.odd i₁, p⟩ :
                    Σ idx : BlockIdx (m' + 1), (blockPiece L U C idx).toChain.carrier),
                    (mem_intervalSet_mid h0 hlast).mpr ⟨by
                      have hp' : finPowPt (U i₁).toChain (c i₁) (u₀ i₁) ≤ p := hp
                      rcases lt_or_eq_of_le hp' with hlt | heq
                      · exact le_of_lt (sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, hlt⟩))
                      · change blockPt L U u₀ C i₁ (c i₁) ≤ _
                        rw [← heq]; exact le_refl _,
                      sigmaLex_toLex_lt_iff.mpr (Or.inl hlt12)⟩⟩
                | Sum.inr l =>
                  ⟨toLex (⟨BlockIdx.even idx, l⟩ :
                    Σ idx : BlockIdx (m' + 1), (blockPiece L U C idx).toChain.carrier),
                    (mem_intervalSet_mid h0 hlast).mpr
                      ⟨le_of_lt (sigmaLex_toLex_lt_iff.mpr (Or.inl hlt1E)),
                       sigmaLex_toLex_lt_iff.mpr (Or.inl hltE2)⟩⟩
              | Sum.inr ⟨p, hp⟩ =>
                ⟨toLex (⟨BlockIdx.odd i₂, p⟩ :
                  Σ idx : BlockIdx (m' + 1), (blockPiece L U C idx).toChain.carrier),
                  (mem_intervalSet_mid h0 hlast).mpr
                    ⟨le_of_lt (sigmaLex_toLex_lt_iff.mpr (Or.inl hlt12)),
                     sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, hp⟩)⟩⟩)
            (by
              intro x y hxy
              obtain ⟨xL | ⟨p₁, hp₁⟩, rfl⟩ := toLex.surjective x <;>
                obtain ⟨yL | ⟨p₂, hp₂⟩, rfl⟩ := toLex.surjective y
              · have hxy' := Sum.Lex.inl_lt_inl_iff.mp hxy
                obtain ⟨⟨q₁, hq₁⟩ | l₁, rfl⟩ := toLex.surjective xL <;>
                  obtain ⟨⟨q₂, hq₂⟩ | l₂, rfl⟩ := toLex.surjective yL
                · have hq : q₁ < q₂ := Subtype.mk_lt_mk.mp (Sum.Lex.inl_lt_inl_iff.mp hxy')
                  exact Subtype.mk_lt_mk.mpr (sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, hq⟩))
                · exact Subtype.mk_lt_mk.mpr (sigmaLex_toLex_lt_iff.mpr (Or.inl hlt1E))
                · exact (not_lt.mpr (Sum.Lex.inl_le_inr _ _) hxy').elim
                · exact Subtype.mk_lt_mk.mpr (sigmaLex_toLex_lt_iff.mpr
                    (Or.inr ⟨rfl, Sum.Lex.inr_lt_inr_iff.mp hxy'⟩))
              · obtain ⟨⟨q₁, hq₁⟩ | l₁, rfl⟩ := toLex.surjective xL
                · exact Subtype.mk_lt_mk.mpr (sigmaLex_toLex_lt_iff.mpr (Or.inl hlt12))
                · exact Subtype.mk_lt_mk.mpr (sigmaLex_toLex_lt_iff.mpr (Or.inl hltE2))
              · exact (not_lt.mpr (Sum.Lex.inl_le_inr _ _) hxy).elim
              · have hp : p₁ < p₂ := Subtype.mk_lt_mk.mp (Sum.Lex.inr_lt_inr_iff.mp hxy)
                exact Subtype.mk_lt_mk.mpr (sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, hp⟩)))
            (by
              intro ⟨y, hy⟩
              obtain ⟨⟨b, x⟩, rfl⟩ := toLex.surjective y
              have hy' : a i₁ ≤ toLex (⟨b, x⟩ : Σ idx : BlockIdx (m' + 1),
                  (blockPiece L U C idx).toChain.carrier) ∧
                toLex (⟨b, x⟩ : Σ idx : BlockIdx (m' + 1),
                  (blockPiece L U C idx).toChain.carrier) < a i₂ :=
                (mem_intervalSet_mid h0 hlast).mp hy
              cases b with
              | odd i =>
                by_cases hi1 : i = i₁
                · subst hi1
                  have hx : finPowPt (U i₁).toChain (c i₁) (u₀ i₁) ≤ x := by
                    rcases lt_or_eq_of_le hy'.1 with hlt | heq
                    · rcases sigmaLex_toLex_lt_iff.mp hlt with hne | ⟨_, hx⟩
                      · exact (lt_irrefl _ hne).elim
                      · exact le_of_lt hx
                    · exact le_of_eq (eq_of_heq (Sigma.mk.inj (toLex.injective heq)).2)
                  exact ⟨Sum.inlₗ (Sum.inlₗ ⟨x, hx⟩), rfl⟩
                · have hi2 : i = i₂ := by
                    by_contra hne2
                    by_cases hlt : i.1 < i₁.1
                    · exact not_lt.mpr hy'.1 (sigmaLex_toLex_lt_iff.mpr (Or.inl (by
                        rw [blockIdx_odd_lt_odd]; exact Fin.mk_lt_mk.mpr hlt)))
                    · have hgt : i₂.1 < i.1 := by
                        have h1 : i.1 ≠ i₁.1 := fun h => hi1 (Fin.ext h)
                        have h2 : i.1 ≠ i₂.1 := fun h => hne2 (Fin.ext h)
                        dsimp only [i₁, i₂] at hlt h1 h2 ⊢; omega
                      exact lt_asymm hy'.2 (sigmaLex_toLex_lt_iff.mpr (Or.inl (by
                        rw [blockIdx_odd_lt_odd]; exact Fin.mk_lt_mk.mpr hgt)))
                  subst hi2
                  rcases sigmaLex_toLex_lt_iff.mp hy'.2 with hne | ⟨_, hx⟩
                  · exact (lt_irrefl _ hne).elim
                  · exact ⟨Sum.inrₗ ⟨x, hx⟩, rfl⟩
              | even j =>
                have hj : j = idx := by
                  by_contra hne
                  by_cases hle : j.1 ≤ i₁.1
                  · exact not_lt.mpr hy'.1 (sigmaLex_toLex_lt_iff.mpr (Or.inl (by
                      rw [blockIdx_even_lt_odd]; exact hle)))
                  · have hgt : i₂.1 < j.1 := by
                      have hne' : j.1 ≠ idx.1 := fun h => hne (Fin.ext h)
                      dsimp only [i₁, i₂] at hle ⊢; omega
                    exact lt_asymm hy'.2 (sigmaLex_toLex_lt_iff.mpr (Or.inl (by
                      rw [blockIdx_odd_lt_even]; exact hgt)))
                subst hj; exact ⟨Sum.inlₗ (Sum.inrₗ x), rfl⟩)
            (by
              intro p x
              obtain ⟨xL | ⟨q, hq⟩, rfl⟩ := toLex.surjective x
              · obtain ⟨⟨r, hr⟩ | l, rfl⟩ := toLex.surjective xL <;> exact Iff.rfl
              · exact Iff.rfl)
        rw [chainSentType_congr e q]
        have hLeft : chainSentType q (U1Above.sum (L idx).toChain) =
            chainSentType q (L idx).toChain := by
          have hAbsR : addSentType (chainSentType q (U i₁).toChain)
              (chainSentType q (L idx).toChain) = chainSentType q (L idx).toChain := by
            rw [hL idx, ← hi1Succ]; exact hAbsorbR i₁
          exact finPow_sentType_above (U i₁).toChain (L idx).toChain (u₀ i₁) (hu₀ i₁)
            (hUIdem i₁) hAbsR (c i₁)
        have hAbsL : addSentType (chainSentType q (L idx).toChain)
            (chainSentType q (U i₂).toChain) = chainSentType q (L idx).toChain := by
          rw [hL idx, ← hi2Cast]; exact hAbsorbL i₂
        rw [chainSentType_sum, hLeft, ← chainSentType_sum]
        exact (finPow_sentType_below (L idx).toChain (U i₂).toChain (u₀ i₂) (hu₀ i₂)
          (hUIdem i₂) hAbsL (c i₂)).trans (hL idx)

/-! ### Lemma 4.6 (`lem:no-decrement`) -/

private theorem finPow_pt_type_eq {k r q C : ℕ} (hqr : q + 2 ≤ r)
    (U : Chain.{0} k) (u₀ : U.carrier) (hu₀ : ∀ z : U.carrier, ¬ z < u₀)
    (hIdemR : addSentType (chainSentType r U) (chainSentType r U) = chainSentType r U)
    {c₁ c₂ : Fin C} (hc₁ : 1 ≤ c₁.1) (hc₂ : 1 ≤ c₂.1) :
    chainType q (U.finPow C) (Fin.snoc Fin.elim0 (finPowPt U c₁ u₀)) Fin.elim0 =
      chainType q (U.finPow C) (Fin.snoc Fin.elim0 (finPowPt U c₂ u₀)) Fin.elim0 := by
  have hInt : ∀ (c : Fin C), 1 ≤ c.1 →
      (fun idx : Fin 2 =>
        chainSentType r (intervalSubchain (U.finPow C)
          (Fin.snoc Fin.elim0 (finPowPt U c u₀)) idx)) = fun _ => chainSentType r U := by
    intro c hc
    funext idx
    fin_cases idx
    · change chainSentType r (intervalSubchain (U.finPow C)
        (Fin.snoc Fin.elim0 (finPowPt U c u₀)) 0) = chainSentType r U
      have hEqSub : intervalSubchain (U.finPow C) (Fin.snoc Fin.elim0 (finPowPt U c u₀)) 0 =
          (U.finPow C).restrict { z | z < finPowPt U c u₀ } := rfl
      rw [hEqSub, chainSentType_congr (finPowSplitBelowEquiv U u₀ hu₀ c) r]
      exact finPow_sentType_of_idempotent U hIdemR hc
    · change chainSentType r (intervalSubchain (U.finPow C)
        (Fin.snoc Fin.elim0 (finPowPt U c u₀)) (Fin.last 1)) = chainSentType r U
      have hEqSub : intervalSubchain (U.finPow C)
          (Fin.snoc Fin.elim0 (finPowPt U c u₀)) (Fin.last 1) =
          (U.finPow C).restrict { z | finPowPt U c u₀ ≤ z } := rfl
      rw [hEqSub, chainSentType_congr (finPowSplitAboveEquiv U u₀ hu₀ c) r]
      exact finPow_sentType_of_idempotent U hIdemR (by omega)
  have h1 := combineIntervalTypes_chainSentType (q := q) (r := r) hqr (U.finPow C)
    (Fin.snoc Fin.elim0 (finPowPt U c₁ u₀)) (fun i j hij => by omega)
  have h2 := combineIntervalTypes_chainSentType (q := q) (r := r) hqr (U.finPow C)
    (Fin.snoc Fin.elim0 (finPowPt U c₂ u₀)) (fun i j hij => by omega)
  rw [hInt c₁ hc₁] at h1
  rw [hInt c₂ hc₂] at h2
  exact Option.some.inj (h1.symm.trans h2)

/-- Moving a single interior coordinate `blockPt L U u₀ C i₀ c` inside an `r`-idempotent block
`U i₀` preserves the `q`-type (`q + 2 ≤ r`) relative to all tuples avoiding block `odd i₀`. -/
private theorem blockChain_move_odd_type {k m q r C t : ℕ} (hqr : q + 2 ≤ r)
    (L : Fin (m + 1) → CountableChain k)
    (U : Fin m → CountableChain k)
    (u₀ : ∀ i : Fin m, (U i).carrier)
    (hu₀ : ∀ i : Fin m, ∀ z : (U i).carrier, ¬ z < u₀ i)
    (i₀ : Fin m)
    (hIdemR : addSentType (chainSentType r (U i₀).toChain) (chainSentType r (U i₀).toChain) =
      chainSentType r (U i₀).toChain)
    (v : Fin t → (blockChain L U C).carrier)
    (hv : ∀ s : Fin t, (ofLex (v s)).1 ≠ BlockIdx.odd i₀)
    {c₁ c₂ : Fin C} (hc₁ : 1 ≤ c₁.1) (hc₂ : 1 ≤ c₂.1) :
    chainType q (blockChain L U C).toChain (Fin.snoc v (blockPt L U u₀ C i₀ c₁)) Fin.elim0 =
      chainType q (blockChain L U C).toChain (Fin.snoc v (blockPt L U u₀ C i₀ c₂)) Fin.elim0 := by
  let eIdx : Fin (2 * m + 1) ≃o BlockIdx m := (blockIdxOrderIso m).symm
  let F : Fin (2 * m + 1) → Chain.{0} k := fun j => (blockPiece L U C (eIdx j)).toChain
  let eChain : ChainEquiv (Chain.sigmaSum F) (blockChain L U C).toChain :=
    chainEquivOfStrictMonoSurj
      (fun x => toLex (⟨eIdx (ofLex x).1, (ofLex x).2⟩ :
        Σ b : BlockIdx m, (blockPiece L U C b).toChain.carrier))
      (by
        intro x y hxy
        obtain ⟨⟨j₁, a₁⟩, rfl⟩ := toLex.surjective x
        obtain ⟨⟨j₂, a₂⟩, rfl⟩ := toLex.surjective y
        rcases sigmaLex_toLex_lt_iff.mp hxy with hj | ⟨hj, ha⟩
        · exact sigmaLex_toLex_lt_iff.mpr (Or.inl (eIdx.lt_iff_lt.mpr hj))
        · subst hj; exact sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, ha⟩))
      (by
        intro y
        obtain ⟨⟨b, a⟩, rfl⟩ := toLex.surjective y
        have hEqB : eIdx (eIdx.symm b) = b := eIdx.apply_symm_apply b
        let a' : (F (eIdx.symm b)).carrier :=
          castCarrier (fun idx : BlockIdx m => (blockPiece L U C idx).toChain) hEqB.symm a
        refine ⟨sigmaPt F (eIdx.symm b) a', ?_⟩
        exact sigmaPt_castCarrier (fun idx : BlockIdx m => (blockPiece L U C idx).toChain)
          hEqB.symm a)
      (fun _ _ => Iff.rfl)
  let b₀ : Fin (2 * m + 1) := eIdx.symm (BlockIdx.odd i₀)
  have hb₀ : eIdx b₀ = BlockIdx.odd i₀ := eIdx.apply_symm_apply _
  let blk : Fin (t + 1) → Fin (2 * m + 1) :=
    Fin.snoc (fun s => eIdx.symm (ofLex (v s)).1) b₀
  have hblkLast : blk (Fin.last t) = b₀ := Fin.snoc_last _ _
  have hblkCast : ∀ j : Fin t, blk j.castSucc = eIdx.symm (ofLex (v j)).1 :=
    fun j => Fin.snoc_castSucc _ _ j
  have hLastEq : BlockIdx.odd i₀ = eIdx (blk (Fin.last t)) := by rw [hblkLast, hb₀]
  have hCastEq : ∀ j : Fin t, (ofLex (v j)).1 = eIdx (blk j.castSucc) := fun j => by
    rw [hblkCast j, eIdx.apply_symm_apply]
  let pOf (c : Fin C) : ∀ s : Fin (t + 1), (F (blk s)).carrier := fun s =>
    Fin.lastCases
      (motive := fun s => (F (blk s)).carrier)
      (castCarrier (fun idx : BlockIdx m => (blockPiece L U C idx).toChain) hLastEq
        (finPowPt (U i₀).toChain c (u₀ i₀)))
      (fun j =>
        castCarrier (fun idx : BlockIdx m => (blockPiece L U C idx).toChain) (hCastEq j)
          (ofLex (v j)).2)
      s
  have hMap : ∀ c : Fin C,
      eChain.toOrderIso ∘ (fun s => sigmaPt F (blk s) (pOf c s)) =
        Fin.snoc v (blockPt L U u₀ C i₀ c) := by
    intro c
    funext s
    refine Fin.lastCases ?_ ?_ s
    · rw [Function.comp_apply, Fin.snoc_last]
      change sigmaPt (fun idx : BlockIdx m => (blockPiece L U C idx).toChain)
        (eIdx (blk (Fin.last t))) (pOf c (Fin.last t)) = blockPt L U u₀ C i₀ c
      simp only [pOf, Fin.lastCases_last]
      exact sigmaPt_castCarrier (fun idx : BlockIdx m => (blockPiece L U C idx).toChain)
        hLastEq (finPowPt (U i₀).toChain c (u₀ i₀))
    · intro j
      rw [Function.comp_apply, Fin.snoc_castSucc]
      change sigmaPt (fun idx : BlockIdx m => (blockPiece L U C idx).toChain)
        (eIdx (blk j.castSucc)) (pOf c j.castSucc) = v j
      simp only [pOf, Fin.lastCases_castSucc]
      rw [sigmaPt_castCarrier (fun idx : BlockIdx m => (blockPiece L U C idx).toChain)
        (hCastEq j) (ofLex (v j)).2]
      exact toLex_ofLex (v j)
  have hV0 : (Fin.elim0 : Fin 0 → Set (blockChain L U C).carrier) =
      fun j => eChain.toOrderIso '' (Fin.elim0 j) := by funext j; exact j.elim0
  rw [← hMap c₁, ← hMap c₂, hV0, chainType_congr eChain q, chainType_congr eChain q]
  exact chainType_sigmaSum_fin_congr (r := q) F F blk (pOf c₁) (pOf c₂) (by
    intro i m' idx hidxInj hidx
    by_cases hi : i = b₀
    · subst hi
      have hAllLast : ∀ a : Fin m', idx a = Fin.last t := by
        intro a
        have hEq := hidx a
        refine Fin.lastCases (fun _ => rfl) (fun j hEq' => ?_) (idx a) hEq
        exfalso
        rw [hblkCast j] at hEq'
        exact hv j (eIdx.symm.injective hEq')
      cases m' with
      | zero => congr 1; funext a; exact a.elim0
      | succ m'' =>
        cases m'' with
        | zero =>
          have h0 : idx 0 = Fin.last t := hAllLast 0
          have hChainEq : (U i₀).toChain.finPow C = F b₀ := by
            change (blockPiece L U C (BlockIdx.odd i₀)).toChain =
              (blockPiece L U C (eIdx b₀)).toChain
            rw [hb₀]
          let eU : ChainEquiv ((U i₀).toChain.finPow C) (F b₀) := chainEquivOfEq hChainEq
          have hP : ∀ c : Fin C,
              (fun a : Fin 1 => hidx a ▸ pOf c (idx a)) =
                eU.toOrderIso ∘ Fin.snoc Fin.elim0 (finPowPt (U i₀).toChain c (u₀ i₀)) := by
            intro c
            funext a
            have ha : a = 0 := Fin.ext (by omega)
            subst ha
            have hidx_eq : idx 0 = Fin.last t := h0
            have hTransport : ∀ {s : Fin (t + 1)} (hs : s = Fin.last t) (hb : blk s = b₀),
                hb ▸ pOf c s =
                  (eU.toOrderIso (finPowPt (U i₀).toChain c (u₀ i₀))) := by
              intro s hs hb
              subst hs
              simp only [pOf, Fin.lastCases_last, eU, chainEquivOfEq_apply]
              have hSub : ∀ {y : Fin (2 * m + 1)} (hy : y = b₀)
                  (hE : BlockIdx.odd i₀ = eIdx y)
                  (x : (blockPiece L U C (BlockIdx.odd i₀)).toChain.carrier),
                  (hy ▸ (castCarrier (fun idx : BlockIdx m => (blockPiece L U C idx).toChain) hE x :
                    (F y).carrier) : (F b₀).carrier) = hChainEq ▸ x := by
                intro y hy hE x
                subst hy
                have hF : (blockPiece L U C (BlockIdx.odd i₀)).toChain =
                    (blockPiece L U C (eIdx b₀)).toChain := hChainEq
                change castCarrier (fun idx : BlockIdx m => (blockPiece L U C idx).toChain) hE x =
                  hF ▸ x
                generalize eIdx b₀ = b' at hE hF ⊢
                subst hE; rfl
              exact hSub hblkLast hLastEq _
            exact hTransport hidx_eq (hidx 0)
          have hVU : (Fin.elim0 : Fin 0 → Set (F b₀).carrier) =
              fun j => eU.toOrderIso '' (Fin.elim0 j) := by funext j; exact j.elim0
          rw [hP c₁, hP c₂, hVU, chainType_congr eU q, chainType_congr eU q]
          exact finPow_pt_type_eq hqr (U i₀).toChain (u₀ i₀) (hu₀ i₀) hIdemR hc₁ hc₂
        | succ m''' =>
          exact (Fin.zero_ne_one (hidxInj ((hAllLast 0).trans (hAllLast 1).symm))).elim
    · congr 1
      funext a
      have hNeLast : idx a ≠ Fin.last t := by
        intro hEq
        have := hidx a
        rw [hEq, hblkLast] at this
        exact hi this.symm
      have hlt : (idx a).1 < t := by
        have hne' : (idx a).1 ≠ t := fun h => hNeLast (Fin.ext h)
        have := (idx a).2; omega
      have hj : idx a = (⟨(idx a).1, hlt⟩ : Fin t).castSucc := Fin.ext rfl
      have hSame : ∀ {s : Fin (t + 1)} (j : Fin t) (hs : s = j.castSucc) (hb : blk s = i),
          hb ▸ pOf c₁ s = hb ▸ pOf c₂ s := by
        intro s j hs hb; subst hs; simp only [pOf, Fin.lastCases_castSucc]
      exact hSame ⟨(idx a).1, hlt⟩ hj (hidx a))

/-- Construct the countable block chains `L_0, ..., L_m` and `r`-idempotent `U_0, ..., U_{m-1}`
witnessing an all-pumpable sequence `(τ_0, ..., τ_m)` at any target rank `r ≥ q ≥ 2`. -/
theorem exists_block_witnesses {k q r m : ℕ} (hq : 2 ≤ q) (hqr : q ≤ r)
    (τ : Fin (m + 1) → MSOType k q 0 0)
    (hτ0 : τ 0 ∈ countableTypes k q)
    (hτsucc : ∀ i : Fin m, τ i.succ ∈ hasMinCountableTypes k q hq)
    (hPump : ∀ i : Fin m, IsPumpablePair (τ i.castSucc) (τ i.succ)) :
    ∃ (L : Fin (m + 1) → CountableChain k)
      (U : Fin m → CountableChain k)
      (u₀ : ∀ i : Fin m, (U i).carrier),
      (∀ i : Fin m, ∀ z : (U i).carrier, ¬ z < u₀ i) ∧
      (∀ j : Fin (m + 1), chainSentType q (L j).toChain = τ j) ∧
      (∀ i : Fin m,
        addSentType (chainSentType q (U i).toChain) (chainSentType q (U i).toChain) =
          chainSentType q (U i).toChain) ∧
      (∀ i : Fin m,
        addSentType (τ i.castSucc) (chainSentType q (U i).toChain) = τ i.castSucc) ∧
      (∀ i : Fin m,
        addSentType (chainSentType q (U i).toChain) (τ i.succ) = τ i.succ) ∧
      (∀ i : Fin m,
        addSentType (chainSentType r (U i).toChain) (chainSentType r (U i).toChain) =
          chainSentType r (U i).toChain) := by
  have hL_ex : ∀ j : Fin (m + 1), ∃ M : CountableChain k, chainSentType q M.toChain = τ j := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact (mem_countableTypes_iff (τ 0)).mp hτ0
    · obtain ⟨M, _, hM⟩ := (mem_hasMinCountableTypes_iff hq (τ i.succ)).mp (hτsucc i)
      exact ⟨M, hM⟩
  choose L hL using hL_ex
  have hU_ex : ∀ i : Fin m, ∃ (U : CountableChain k) (v₀ : U.carrier),
      (∀ z : U.carrier, ¬ z < v₀) ∧
      addSentType (chainSentType q U.toChain) (chainSentType q U.toChain) =
        chainSentType q U.toChain ∧
      addSentType (τ i.castSucc) (chainSentType q U.toChain) = τ i.castSucc ∧
      addSentType (chainSentType q U.toChain) (τ i.succ) = τ i.succ ∧
      addSentType (chainSentType r U.toChain) (chainSentType r U.toChain) =
        chainSentType r U.toChain := by
    intro i
    obtain ⟨I, hINe, hIdemQ, hAbsL, hAbsR⟩ := isPumpablePair_iff.mp (hPump i)
    obtain ⟨L', ⟨a', ha'⟩, hL'eq⟩ := (mem_hasMinCountableTypes_iff hq (τ i.succ)).mp (hτsucc i)
    have hAbsRL' : addSentType (chainSentType q I.toChain) (chainSentType q L'.toChain) =
        chainSentType q L'.toChain := by rw [hL'eq]; exact hAbsR
    obtain ⟨uI, huI⟩ := exists_min_of_sum_hasMin hq I.toChain L'.toChain hINe ⟨a', ha'⟩ hAbsRL'
    obtain ⟨U, v₀, hv₀, hUq, hUr⟩ := exists_idempotent_lift hqr I hIdemQ uI huI
    exact ⟨U, v₀, hv₀, by rw [hUq]; exact hIdemQ, by rw [hUq]; exact hAbsL,
      by rw [hUq]; exact hAbsR, hUr⟩
  choose U u₀ hu₀ hUIdemQ hAbsL hAbsR hUIdemR using hU_ex
  exact ⟨L, U, u₀, hu₀, hL, hUIdemQ, hAbsL, hAbsR, hUIdemR⟩

private def dropFinIdx {m : ℕ} (i₀ i : Fin (m + 1)) (h : i ≠ i₀) : Fin m :=
  if hlt : i.1 < i₀.1 then ⟨i.1, by omega⟩
  else ⟨i.1 - 1, by
    have hne : i.1 ≠ i₀.1 := fun he => h (Fin.ext he)
    have := i.2; omega⟩

private theorem succAbove_dropFinIdx {m : ℕ} (i₀ i : Fin (m + 1)) (h : i ≠ i₀) :
    i₀.succAbove (dropFinIdx i₀ i h) = i := by
  have hne : i.1 ≠ i₀.1 := fun he => h (Fin.ext he)
  apply Fin.ext
  simp only [dropFinIdx, Fin.succAbove]
  by_cases hlt : i.1 < i₀.1
  · have hlt' : i < i₀ := Fin.mk_lt_mk.mpr hlt
    simp [hlt, hlt']
  · have hgt : ¬ (⟨i.1 - 1, by have := i.2; omega⟩ : Fin m).castSucc < i₀ := by
      change ¬ i.1 - 1 < i₀.1; omega
    simp only [hlt, ↓reduceDIte, hgt, ↓reduceIte, Fin.val_succ]
    omega

private theorem dropFinIdx_succAbove {m : ℕ} (i₀ : Fin (m + 1)) (j : Fin m) :
    dropFinIdx i₀ (i₀.succAbove j) (i₀.succAbove_ne j) = j := by
  apply Fin.ext
  simp only [dropFinIdx, Fin.succAbove]
  by_cases hlt : j.castSucc < i₀
  · have hlt' : j.1 < i₀.1 := hlt
    simp [hlt, hlt']
  · have hgt : ¬ j.1 + 1 < i₀.1 := by
      have : i₀.1 ≤ j.1 := not_lt.mp hlt
      omega
    simp [hlt, hgt]

/-- Lemma 4.6 (`lem:no-decrement`): let `τ : Fin (m + 1) → MSOType k q 0 0` (`q ≥ 2`) be a
countable-satisfiable type sequence whose right-hand intervals `τ_1, ..., τ_m` have minimum
elements and whose adjacent pairs `(τ_i, τ_{i+1})` are all pumpable. Then:
1. For every `N : ℕ` and every proper subset `I ⊂ Fin m`, there is a countable chain `M` and at
   least `N` distinct `m`-tuples satisfying `orderedTypeFormula τ` that agree on all `i ∈ I`.
2. Every bounded-preimage reparameterization `G(x̄, ȳ)` of `orderedTypeFormula τ` over countable
   chains has dimension `l ≥ m`.
3. For every `N : ℕ`, there is a countable chain `M` and a finite subset `S ⊆ M` of cardinality
   `2 * N * m` such that `{ a ∈ S^m | M ⊨ orderedTypeFormula τ (a) }` has cardinality at least
   `(2 * N)^m`. -/
theorem lem_no_decrement {k q m : ℕ} (hq : 2 ≤ q)
    (τ : Fin (m + 1) → MSOType k q 0 0)
    (hτ0 : τ 0 ∈ countableTypes k q)
    (hτsucc : ∀ i : Fin m, τ i.succ ∈ hasMinCountableTypes k q hq)
    (hPump : ∀ i : Fin m, IsPumpablePair (τ i.castSucc) (τ i.succ)) :
    (∀ (N : ℕ) (I : Set (Fin m)), I ≠ Set.univ →
      ∃ (M : CountableChain k) (a₀ : Fin m → M.carrier),
        (N : ℕ∞) ≤ { a : Fin m → M.carrier |
          (orderedTypeFormula τ).Realize M.toChain a Fin.elim0 ∧
          ∀ i ∈ I, a i = a₀ i }.encard) ∧
    (∀ {l : ℕ} (G : ChainMSOFormula k (m + l) 0),
      IsBoundedPreimageReparam Set.univ (orderedTypeFormula τ) l G → m ≤ l) ∧
    (∀ (N : ℕ),
      ∃ (M : CountableChain k) (S : Finset M.carrier),
        S.card = 2 * N * m ∧
        ((2 * N) ^ m : ℕ∞) ≤
          { a : Fin m → M.carrier |
            (∀ i, a i ∈ S) ∧
            (orderedTypeFormula τ).Realize M.toChain a Fin.elim0 }.encard) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1)
    intro N I hI
    have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, i₀ ∉ I := by
      by_contra h; push Not at h; exact hI (Set.eq_univ_iff_forall.mpr h)
    obtain ⟨L, U, u₀, hu₀, hL, hUIdemQ, hAbsL, hAbsR, _⟩ :=
      exists_block_witnesses hq (le_refl q) τ hτ0 hτsucc hPump
    let C := max 1 N
    let M := blockChain L U C
    let c₀ : Fin m → Fin C := fun _ => ⟨0, by omega⟩
    let a₀ : Fin m → M.carrier := fun i => blockPt L U u₀ C i (c₀ i)
    refine ⟨M, a₀, ?_⟩
    let f : Fin N → (Fin m → M.carrier) := fun d i =>
      blockPt L U u₀ C i (if i = i₀ then ⟨d.1, by omega⟩ else c₀ i)
    have hfInj : Function.Injective f := by
      intro d₁ d₂ hEq
      have hAt := congrFun hEq i₀
      simp only [f, ↓reduceIte] at hAt
      have hC : (⟨d₁.1, by omega⟩ : Fin C) = ⟨d₂.1, by omega⟩ :=
        ((blockPt_eq_iff L U u₀).mp hAt).2
      have hVal : d₁.1 = d₂.1 := congrArg (Fin.val : Fin C → ℕ) hC
      exact Fin.ext hVal
    have hfMem : ∀ d : Fin N, f d ∈ { a : Fin m → M.carrier |
        (orderedTypeFormula τ).Realize M.toChain a Fin.elim0 ∧ ∀ i ∈ I, a i = a₀ i } := by
      intro d
      refine ⟨blockChain_realize_orderedTypeFormula τ L U u₀ hu₀ hL hUIdemQ hAbsL hAbsR _, ?_⟩
      intro i hi
      have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
      simp [f, a₀, hne]
    simpa only [Fintype.card_fin] using encard_ge_of_inj_fintype f hfInj _ hfMem
  · -- Part (2)
    intro l G hRep
    obtain ⟨N, hBound⟩ := hRep.bounded_preimage
    have hDom := hRep.same_domain
    by_contra hlt
    push Not at hlt
    let r := max q (G.qr + 2)
    have hqr : q ≤ r := le_max_left _ _
    have hGqr : G.qr + 2 ≤ r := le_max_right _ _
    obtain ⟨L, U, u₀, hu₀, hL, hUIdemQ, hAbsL, hAbsR, hUIdemR⟩ :=
      exists_block_witnesses hq hqr τ hτ0 hτsucc hPump
    let C := N + 2
    let M := blockChain L U C
    let a₀ : Fin m → M.carrier := fun i => blockPt L U u₀ C i ⟨1, by omega⟩
    have ha₀Sat : (orderedTypeFormula τ).Realize M.toChain a₀ Fin.elim0 :=
      blockChain_realize_orderedTypeFormula τ L U u₀ hu₀ hL hUIdemQ hAbsL hAbsR _
    obtain ⟨b, hbSat⟩ := (hDom M trivial a₀).mp ha₀Sat
    have hPigeon : ∃ i₀ : Fin m, ∀ j : Fin l, (ofLex (b j)).1 ≠ BlockIdx.odd i₀ := by
      by_contra hAll
      push Not at hAll
      choose g hg using hAll
      have hgInj : Function.Injective g := by
        intro i₁ i₂ hEq
        have h1 := hg i₁
        rw [hEq] at h1
        exact BlockIdx.odd.inj (h1.symm.trans (hg i₂))
      have hle := Fintype.card_le_of_injective g hgInj
      simp only [Fintype.card_fin] at hle
      omega
    obtain ⟨i₀, hi₀⟩ := hPigeon
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    subst hm'
    let v : Fin (m' + l) → M.carrier :=
      Fin.append (fun j : Fin m' => a₀ (i₀.succAbove j)) b
    have hvAvoid : ∀ s : Fin (m' + l), (ofLex (v s)).1 ≠ BlockIdx.odd i₀ := by
      intro s
      refine Fin.addCases ?_ ?_ s
      · intro j
        have hvj : v (Fin.castAdd l j) = a₀ (i₀.succAbove j) := Fin.append_left _ _ j
        rw [hvj]
        intro hEq
        exact i₀.succAbove_ne j (BlockIdx.odd.inj hEq)
      · intro j
        have hvj : v (Fin.natAdd m' j) = b j := Fin.append_right _ _ j
        rw [hvj]
        exact hi₀ j
    let ePerm : Fin (m' + l + 1) ≃ Fin ((m' + 1) + l) :=
      { toFun := fun s =>
          Fin.lastCases (Fin.castAdd l i₀)
            (Fin.addCases (fun j => Fin.castAdd l (i₀.succAbove j))
              (fun j => Fin.natAdd (m' + 1) j)) s
        invFun := fun t =>
          Fin.addCases
            (fun i =>
              if h : i = i₀ then Fin.last (m' + l)
              else (Fin.castAdd l (dropFinIdx i₀ i h)).castSucc)
            (fun j => (Fin.natAdd m' j).castSucc) t
        left_inv := fun s => by
          refine Fin.lastCases ?_ ?_ s
          · simp
          · intro u
            refine Fin.addCases ?_ ?_ u
            · intro j
              simp only [Fin.lastCases_castSucc, Fin.addCases_left, i₀.succAbove_ne j, ↓reduceDIte,
                dropFinIdx_succAbove]
            · intro j
              dsimp only
              rw [Fin.lastCases_castSucc, Fin.addCases_right, Fin.addCases_right]
        right_inv := fun t => by
          refine Fin.addCases ?_ ?_ t
          · intro i
            simp only [Fin.addCases_left]
            by_cases h : i = i₀
            · subst h; simp
            · simp only [h, ↓reduceDIte, Fin.lastCases_castSucc, Fin.addCases_left,
                succAbove_dropFinIdx]
          · intro j
            dsimp only
            rw [Fin.addCases_right, Fin.lastCases_castSucc, Fin.addCases_right] }
    have hPermTuple : ∀ c : Fin C,
        (Fin.snoc v (blockPt L U u₀ C i₀ c)) ∘ ePerm.symm =
          Fin.append (Function.update a₀ i₀ (blockPt L U u₀ C i₀ c)) b := by
      intro c
      funext t
      refine Fin.addCases ?_ ?_ t
      · intro i
        rw [Function.comp_apply, Fin.append_left]
        by_cases h : i = i₀
        · subst h; simp [ePerm]
        · simp only [ePerm, Equiv.coe_fn_symm_mk, Fin.addCases_left, h, ↓reduceDIte,
            Fin.snoc_castSucc, v, Fin.append_left, Function.update_of_ne h, succAbove_dropFinIdx]
      · intro j
        rw [Function.comp_apply, Fin.append_right]
        dsimp only [ePerm, Equiv.coe_fn_symm_mk]
        rw [Fin.addCases_right, Fin.snoc_castSucc]
        exact Fin.append_right _ _ j
    have hSatAll : ∀ d : Fin (N + 1),
        G.Realize M.toChain
          (Fin.append (Function.update a₀ i₀ (blockPt L U u₀ C i₀ ⟨d.1 + 1, by omega⟩)) b)
          Fin.elim0 := by
      intro d
      let c₁ : Fin C := ⟨1, by omega⟩
      let c₂ : Fin C := ⟨d.1 + 1, by omega⟩
      have hTy := blockChain_move_odd_type (q := G.qr) (r := r) hGqr L U u₀ hu₀ i₀
        (hUIdemR i₀) v hvAvoid (c₁ := c₁) (c₂ := c₂) (by simp [c₁]) (by simp [c₂])
      have hTyP : chainType G.qr M.toChain
            (Fin.append (Function.update a₀ i₀ (blockPt L U u₀ C i₀ c₁)) b) Fin.elim0 =
          chainType G.qr M.toChain
            (Fin.append (Function.update a₀ i₀ (blockPt L U u₀ C i₀ c₂)) b) Fin.elim0 := by
        rw [← hPermTuple c₁, ← hPermTuple c₂]
        have hE : (Fin.elim0 : Fin 0 → Set M.carrier) = Fin.elim0 ∘ (Equiv.refl (Fin 0)).symm := by
          funext j; exact j.elim0
        rw [hE, chainType_permute, chainType_permute, hTy]
      have hUpd1 : Function.update a₀ i₀ (blockPt L U u₀ C i₀ c₁) = a₀ :=
        Function.update_eq_self i₀ a₀
      rw [hUpd1] at hTyP
      exact (realize_iff_of_chainType_eq hTyP (le_refl _)).mp hbSat
    let f : Fin (N + 1) → (Fin (m' + 1) → M.carrier) :=
      fun d => Function.update a₀ i₀ (blockPt L U u₀ C i₀ ⟨d.1 + 1, by omega⟩)
    have hfInj : Function.Injective f := by
      intro d₁ d₂ hEq
      have hAt := congrFun hEq i₀
      simp only [f, Function.update_self] at hAt
      have hVal := congrArg Fin.val ((blockPt_eq_iff L U u₀).mp hAt).2
      exact Fin.ext (by simp at hVal; omega)
    have hLe : ((N + 1 : ℕ) : ℕ∞) ≤ (N : ℕ∞) := calc
      ((N + 1 : ℕ) : ℕ∞) ≤ { a | G.Realize M.toChain (Fin.append a b) Fin.elim0 }.encard := by
        simpa only [Fintype.card_fin] using encard_ge_of_inj_fintype f hfInj _ hSatAll
      _ ≤ (N : ℕ∞) := hBound M trivial b
    have hNat : N + 1 ≤ N := Nat.cast_le.mp hLe
    omega
  · -- Part (3)
    intro N
    obtain ⟨L, U, u₀, hu₀, hL, hUIdemQ, hAbsL, hAbsR, _⟩ :=
      exists_block_witnesses hq (le_refl q) τ hτ0 hτsucc hPump
    let C := 2 * N
    let M := blockChain L U C
    let S : Finset M.carrier :=
      (Finset.univ : Finset (Fin m × Fin C)).image (fun p => blockPt L U u₀ C p.1 p.2)
    have hScard : S.card = 2 * N * m := by
      rw [Finset.card_image_of_injective _ (blockPt_injective L U u₀ C),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_comm m (2 * N)
    refine ⟨M, S, hScard, ?_⟩
    let f : (Fin m → Fin C) → (Fin m → M.carrier) := fun c i => blockPt L U u₀ C i (c i)
    have hfInj : Function.Injective f := by
      intro c₁ c₂ hEq
      funext i
      exact ((blockPt_eq_iff L U u₀).mp (congrFun hEq i)).2
    have hfMem : ∀ c : Fin m → Fin C,
        f c ∈ { a : Fin m → M.carrier |
          (∀ i, a i ∈ S) ∧ (orderedTypeFormula τ).Realize M.toChain a Fin.elim0 } := by
      intro c
      refine ⟨fun i => Finset.mem_image.mpr ⟨(i, c i), Finset.mem_univ _, rfl⟩,
        blockChain_realize_orderedTypeFormula τ L U u₀ hu₀ hL hUIdemQ hAbsL hAbsR c⟩
    have hCard := encard_ge_of_inj_fintype f hfInj _ hfMem
    simpa only [Fintype.card_fun, Fintype.card_fin, C, Nat.cast_pow, Nat.cast_mul,
      Nat.cast_ofNat] using hCard

/-! ### Case-1 Counterexample for Literal Lemma 4.6 (`lem:no-decrement`) -/

/-- Case-1 counterexample to the literal statement of Lemma 4.6 (`lem:no-decrement`,
`main.tex:849-864`): for `k = 0`, `m = 1`, `q = 2`, and `τ_0 = τ_1 = type^2(ℚ)`, the unique
adjacent pair `(τ_0, τ_1)` is pumpable (witnessed by `ℚ + ℚ ≃ ℚ`), yet `orderedTypeFormula τ` is
unsatisfiable over all chains (since `[a_0, ∞)` has a minimum element whereas `ℚ` does not).
Consequently, all three conclusions of Lemma 4.6 fail simultaneously. -/
theorem lem_no_decrement_literal_counterexample :
    let τ : Fin 2 → MSOType 0 2 0 0 := fun _ => chainSentType 2 ratChain.toChain
    IsPumpablePair (τ 0) (τ 1) ∧
    (¬ ∃ (M : CountableChain 0) (a₀ : Fin 1 → M.carrier),
      (1 : ℕ∞) ≤ { a : Fin 1 → M.carrier |
        (orderedTypeFormula τ).Realize M.toChain a Fin.elim0 ∧
        ∀ i ∈ (∅ : Set (Fin 1)), a i = a₀ i }.encard) ∧
    IsCoordReparameterization Set.univ (orderedTypeFormula τ) 0
      (ChainMSOFormula.falsum : ChainMSOFormula 0 (1 + 0) 0) ∧
    (¬ ∃ (M : CountableChain 0) (S : Finset M.carrier),
      ((2 * 1) ^ 1 : ℕ∞) ≤
        { a : Fin 1 → M.carrier |
          (∀ i, a i ∈ S) ∧
          (orderedTypeFormula τ).Realize M.toChain a Fin.elim0 }.encard) := by
  intro τ
  have hIdem : addSentType (chainSentType 2 ratChain.toChain) (chainSentType 2 ratChain.toChain) =
      chainSentType 2 ratChain.toChain := by
    obtain ⟨e⟩ := ratChain_sum_equiv
    exact (chainSentType_sum 2 ratChain.toChain ratChain.toChain).symm.trans
      (chainSentType_congr e 2).symm
  have hPump : IsPumpablePair (τ 0) (τ 1) :=
    isPumpablePair_iff.mpr ⟨ratChain, ⟨(0 : ℚ)⟩, hIdem, hIdem, hIdem⟩
  have hUnsat : ∀ (M : Chain.{0} 0) (a : Fin 1 → M.carrier),
      ¬ (orderedTypeFormula τ).Realize M a Fin.elim0 := by
    intro M a hOrd
    obtain ⟨_, hInt⟩ := (realize_orderedTypeFormula τ a).mp hOrd
    have hR := hInt 1
    have hMinM : (chainSentType 2 (intervalSubchain M a 1)).hasMin (le_refl 2) = true := by
      refine (MSOType.hasMin_chainSentType (le_refl 2) _).mpr
        ⟨⟨a 0, (mem_intervalSet_last (m := 0)).mpr (le_refl _)⟩, fun y hy => ?_⟩
      exact not_lt.mpr ((mem_intervalSet_last (m := 0)).mp y.2) hy
    rw [hR] at hMinM
    obtain ⟨q₀, hq₀⟩ :=
      (MSOType.hasMin_chainSentType (le_refl 2) ratChain.toChain).mp hMinM
    let qQ : ℚ := q₀
    have hq' : ∀ b : ℚ, ¬ b < qQ := hq₀
    exact hq' (qQ - 1) (by linarith)
  refine ⟨hPump, ?_, ?_, ?_⟩
  · rintro ⟨M, a₀, hCard⟩
    have hEmpty : { a : Fin 1 → M.carrier |
        (orderedTypeFormula τ).Realize M.toChain a Fin.elim0 ∧
        ∀ i ∈ (∅ : Set (Fin 1)), a i = a₀ i } = ∅ := by
      ext a; simp [hUnsat M.toChain a]
    rw [hEmpty, Set.encard_empty] at hCard
    exact absurd hCard (by decide)
  · refine ⟨⟨⟨fun M _ a => by simp [hUnsat M.toChain a],
      ⟨0, fun M _ _ => by simp⟩⟩, fun M _ _ _ _ h => h.elim⟩,
      fun M _ _ _ h => h.elim⟩
  · rintro ⟨M, S, hCard⟩
    have hEmpty : { a : Fin 1 → M.carrier |
        (∀ i, a i ∈ S) ∧ (orderedTypeFormula τ).Realize M.toChain a Fin.elim0 } = ∅ := by
      ext a; simp [hUnsat M.toChain a]
    rw [hEmpty, Set.encard_empty] at hCard
    exact absurd hCard (by decide)

end Papers.arxiv_2605_18248

end
