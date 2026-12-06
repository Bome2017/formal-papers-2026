module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandrima Kayal, Rajat Mittal, Manaswi
   Paraashar, and Nitin Saurabh, "Hardness Condensation for Decision Tree Measures by Restrictions",
   arXiv:2602.00754v1, https://arxiv.org/abs/2602.00754v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Composition
public import CslibFrontier.Computability.QueryComplexity.Degree
public import CslibFrontier.Computability.QueryComplexity.OneSided
public import CslibFrontier.Foundations.BooleanAnalysis.Tribes
import Papers.arxiv_2602_00754.Measures
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cheat-Sheet Framework and Parameterized Tribes

This module formalizes the cheat-sheet framework, the parameterized Tribes function
`OR_k ∘ AND_{√k}`, and the unrestricted deterministic query complexity bounds from Section 4
(`sec:negative-II`) of arXiv:2602.00754v1 ("Hardness Condensation for Decision Tree Measures by
Restrictions").

## Main definitions

* `Papers.arxiv_2602_00754.cheatSheet`: general cheat-sheet transformation `f_CS`
  (`defi:cheat-sheet`).
* `Papers.arxiv_2602_00754.tribesParam`: the Tribes function `OR_{r²} ∘ AND_r` on `r³` bits
  (`defi:tribes`, where `k = r²` and `√k = r`).
* `Papers.arxiv_2602_00754.cheatSheetTribes`: the cheat-sheet version of `tribesParam r`
  (`eq:cheat-sheet-tribes`).

## Main results

* `Papers.arxiv_2602_00754.tribesParam_complexity`: `C₀(f) = r²`, `C₁(f) = r`, and `D(f) = r³`
  (`prop:tribes-complexity`).
* `Papers.arxiv_2602_00754.complexity_cheatSheet_ge`: general adversary lower bound
  `D(f_CS) ≥ 2^c` when `2^c ≤ D(f)` (`lem:D-cs-lb`).
* `Papers.arxiv_2602_00754.discardPair_depth_le` and `discardPair_preserves`: discarding one of
  two distinct cheat-sheet cells in `O(log k)` queries (`claim:discarding-cheatsheets`).
* `Papers.arxiv_2602_00754.complexity_cheatSheetTribes_le`:
  `D(f_CS) ≤ (t - 1)(b₁ + b₀ + 1) + c(r² b₀ + r²)` (`lem:D-cs-ub`).
-/

public section

open Finset Cslib Cslib.BitString Cslib.QueryComplexity

namespace Papers.arxiv_2602_00754

/-! ### Binary encoding and decoding of bitstrings -/

section BinaryEncoding

/-- Little-endian natural number encoded by a bitstring `v : BitString b`. -/
@[expose] def bitsToNat : {b : ℕ} → BitString b → ℕ
  | 0, _ => 0
  | _ + 1, v => (if v 0 then 1 else 0) + 2 * bitsToNat (fun i ↦ v i.succ)

/-- Little-endian `b`-bit binary encoding of a natural number `m`. -/
@[expose] def natToBits : (b : ℕ) → ℕ → BitString b
  | 0, _ => fun i ↦ Fin.elim0 i
  | b + 1, m => Fin.cons (decide (m % 2 = 1)) (natToBits b (m / 2))

/-- `bitsToNat v < 2 ^ b`. -/
theorem bitsToNat_lt {b : ℕ} (v : BitString b) : bitsToNat v < 2 ^ b := by
  induction b with
  | zero => simp [bitsToNat]
  | succ b ih =>
    simp only [bitsToNat, pow_succ]
    have := ih (fun i ↦ v i.succ)
    cases v 0 <;> simp <;> omega

/-- Decoding the `b`-bit encoding of `m < 2 ^ b` recovers `m`. -/
theorem bitsToNat_natToBits {b m : ℕ} (hm : m < 2 ^ b) : bitsToNat (natToBits b m) = m := by
  induction b generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    simp [bitsToNat]
    omega
  | succ b ih =>
    simp only [natToBits, bitsToNat, Fin.cons_zero, Fin.cons_succ]
    have hdiv : m / 2 < 2 ^ b := by
      rw [pow_succ] at hm
      omega
    rw [ih hdiv]
    by_cases hodd : m % 2 = 1
    · simp only [hodd, decide_true, ↓reduceIte]; omega
    · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- `bitsToNat` is injective on `BitString b`. -/
theorem bitsToNat_injective {b : ℕ} : Function.Injective (bitsToNat (b := b)) := by
  induction b with
  | zero =>
    intro u v _
    funext i; exact Fin.elim0 i
  | succ b ih =>
    intro u v h
    simp only [bitsToNat] at h
    have h0 : u 0 = v 0 := by
      cases hu : u 0 <;> cases hv : v 0 <;> simp only [hu, hv, Bool.false_eq_true, ↓reduceIte] at h
      · rfl
      · omega
      · omega
      · rfl
    have htail : (fun i : Fin b ↦ u i.succ) = (fun i : Fin b ↦ v i.succ) := by
      apply ih
      rw [h0] at h
      omega
    funext i
    refine Fin.cases h0 (fun j ↦ congrFun htail j) i

/-- Distinct `ℓ₁, ℓ₂ : Fin (2 ^ c)` differ at some bit position `i : Fin c`. -/
theorem exists_bit_ne_of_ne {c : ℕ} {ℓ₁ ℓ₂ : Fin (2 ^ c)} (hne : ℓ₁ ≠ ℓ₂) :
    ∃ i : Fin c, natToBits c ℓ₁.val i ≠ natToBits c ℓ₂.val i := by
  by_contra hall
  push Not at hall
  have hbits : natToBits c ℓ₁.val = natToBits c ℓ₂.val := funext hall
  have hval : ℓ₁.val = ℓ₂.val := by
    rw [← bitsToNat_natToBits ℓ₁.isLt, ← bitsToNat_natToBits ℓ₂.isLt, hbits]
  exact hne (Fin.ext hval)

end BinaryEncoding

/-! ### Decision-tree query combinators -/

section TreeHelpers

/-- Query `m` variables `idx 0, ..., idx (m - 1)` in sequence and return the resulting
`BitString m`. -/
def queryFin {ι : Type*} : (m : ℕ) → (Fin m → ι) → DecisionTree ι (BitString m)
  | 0, _ => .leaf (fun i ↦ Fin.elim0 i)
  | m + 1, idx =>
    .node (idx 0)
      ((queryFin m (fun i ↦ idx i.succ)).map fun v ↦ Fin.cons false v)
      ((queryFin m (fun i ↦ idx i.succ)).map fun v ↦ Fin.cons true v)

theorem eval_queryFin {ι : Type*} (m : ℕ) (idx : Fin m → ι) (X : ι → Bool) :
    (queryFin m idx).eval X = fun i ↦ X (idx i) := by
  induction m with
  | zero =>
    funext i; exact Fin.elim0 i
  | succ m ih =>
    simp only [queryFin, DecisionTree.eval_node, DecisionTree.eval_map, ih]
    cases hx : X (idx 0) <;> funext i <;> refine Fin.cases ?_ (fun j ↦ rfl) i <;> simp [hx]

theorem depth_queryFin {ι : Type*} (m : ℕ) (idx : Fin m → ι) :
    (queryFin m idx).depth = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [queryFin, DecisionTree.depth_node, DecisionTree.depth_map, ih, max_self]

/-- Depth of `t.bind k` is at most `t.depth + d` when every continuation has depth at most `d`. -/
theorem depth_bind_le {ι β γ : Type*} (t : DecisionTree ι β) (k : β → DecisionTree ι γ)
    {d : ℕ} (hk : ∀ b, (k b).depth ≤ d) :
    (t.bind k).depth ≤ t.depth + d := by
  induction t with
  | leaf b => simpa using hk b
  | node i l r ihl ihr =>
    simp only [DecisionTree.node_bind, DecisionTree.depth_node]
    omega

/-- Querying a single variable `u` reduces `D(f|_α)` by at most `1` on at least one branch `b`. -/
private theorem exists_assign_complexity_ge_sub_one {n : ℕ} (f : BooleanFunction n)
    (α : BitString.PartialAssignment (Fin n)) (u : Fin n) :
    ∃ b : Bool, DecisionTree.complexity f - 1 ≤ DecisionTree.complexity f ∧
      DecisionTree.complexity (f ∘ α.fill) - 1 ≤
        DecisionTree.complexity (f ∘ PartialAssignment.fill (Function.update α u (some b))) := by
  by_contra hall
  push Not at hall
  have h0 :
      DecisionTree.complexity (f ∘ PartialAssignment.fill (Function.update α u (some false))) <
      DecisionTree.complexity (f ∘ α.fill) - 1 := (hall false (Nat.sub_le _ _))
  have h1 : DecisionTree.complexity (f ∘ PartialAssignment.fill (Function.update α u (some true))) <
      DecisionTree.complexity (f ∘ α.fill) - 1 := (hall true (Nat.sub_le _ _))
  obtain ⟨t₀, ht₀, hd₀⟩ := DecisionTree.exists_computes_depth_eq_complexity
    (f ∘ PartialAssignment.fill (Function.update α u (some false)))
  obtain ⟨t₁, ht₁, hd₁⟩ := DecisionTree.exists_computes_depth_eq_complexity
    (f ∘ PartialAssignment.fill (Function.update α u (some true)))
  cases hαu : α u with
  | some b =>
    have heq : PartialAssignment.fill (Function.update α u (some b)) = α.fill := by
      funext x i
      by_cases hi : i = u
      · subst hi
        rw [PartialAssignment.fill_of_eq_some hαu,
          PartialAssignment.fill_of_eq_some (Function.update_self _ _ _)]
      · simp [PartialAssignment.fill, hi]
    have hlt := hall b (Nat.sub_le _ _)
    rw [heq] at hlt
    omega
  | none =>
    let t : DecisionTree (Fin n) Bool := .node u t₀ t₁
    have hcomp : t.Computes (f ∘ α.fill) := fun x ↦ by
      simp only [t, DecisionTree.eval_node, Function.comp_apply]
      cases hx : x u with
      | false =>
        simp only [Bool.cond_false]
        rw [ht₀ x]
        change f (PartialAssignment.fill (Function.update α u (some false)) x) = f (α.fill x)
        congr 1
        funext i
        by_cases hi : i = u
        · subst hi
          rw [PartialAssignment.fill_of_eq_none hαu, hx,
            PartialAssignment.fill_of_eq_some (Function.update_self _ _ _)]
        · simp [PartialAssignment.fill, hi]
      | true =>
        simp only [Bool.cond_true]
        rw [ht₁ x]
        change f (PartialAssignment.fill (Function.update α u (some true)) x) = f (α.fill x)
        congr 1
        funext i
        by_cases hi : i = u
        · subst hi
          rw [PartialAssignment.fill_of_eq_none hαu, hx,
            PartialAssignment.fill_of_eq_some (Function.update_self _ _ _)]
        · simp [PartialAssignment.fill, hi]
    have hle := DecisionTree.complexity_le_depth hcomp
    simp only [t, DecisionTree.depth_node] at hle
    omega

end TreeHelpers

/-! ### General cheat-sheet framework (`defi:cheat-sheet`) and lower bound (`lem:D-cs-lb`) -/

section GeneralCheatSheet

/-- Total number of variables of a cheat-sheet function with `c` copies of an `n`-bit function and
`2 ^ c` cheat-sheet cells of `c * m` bits each (`defi:cheat-sheet`). -/
abbrev csNumVars (n c m : ℕ) : ℕ :=
  c * n + 2 ^ c * (c * m)

/-- Coordinate index of bit `u` of the `i`-th input copy `x_i` in `f_CS`. -/
@[expose] def csAddrIdx {n c m : ℕ} (i : Fin c) (u : Fin n) : Fin (csNumVars n c m) :=
  finSumFinEquiv (Sum.inl (finProdFinEquiv (i, u)))

/-- Coordinate index of bit `u` of the `i`-th certificate slot in cheat-sheet cell `Y_ℓ`. -/
@[expose] def csCellIdx {n c m : ℕ} (ℓ : Fin (2 ^ c)) (i : Fin c) (u : Fin m) :
    Fin (csNumVars n c m) :=
  finSumFinEquiv (Sum.inr (finProdFinEquiv (ℓ, finProdFinEquiv (i, u))))

/-- `csAddrIdx` is injective. -/
private theorem csAddrIdx_injective {n c m : ℕ} :
    Function.Injective (fun p : Fin c × Fin n ↦ csAddrIdx (m := m) p.1 p.2) := by
  intro p₁ p₂ h
  exact finProdFinEquiv.injective (Sum.inl.inj (finSumFinEquiv.injective h))

/-- `csCellIdx` is injective. -/
theorem csCellIdx_injective {n c m : ℕ} :
    Function.Injective
      (fun p : Fin (2 ^ c) × Fin c × Fin m ↦ csCellIdx (n := n) p.1 p.2.1 p.2.2) := by
  intro p₁ p₂ h
  have h1 := finProdFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective h))
  have h2 := finProdFinEquiv.injective (Prod.mk.inj h1).2
  exact Prod.ext (Prod.mk.inj h1).1 h2

/-- Address coordinates and cell coordinates are disjoint. -/
private theorem csAddrIdx_ne_csCellIdx {n c m : ℕ} (i : Fin c) (u : Fin n)
    (ℓ : Fin (2 ^ c)) (j : Fin c) (v : Fin m) :
    csAddrIdx (m := m) i u ≠ csCellIdx (n := n) ℓ j v := by
  intro h
  have := finSumFinEquiv.injective h
  exact Sum.inl_ne_inr this

/-- The `i`-th input copy `x_i ∈ {0,1}^n` extracted from an input `X` to `f_CS`. -/
@[expose] def csAddr {n c m : ℕ} (X : BitString (csNumVars n c m)) (i : Fin c) : BitString n :=
  fun u ↦ X (csAddrIdx i u)

/-- The `i`-th `m`-bit certificate slot inside cheat-sheet cell `Y_ℓ`. -/
@[expose] def csSlot {n c m : ℕ} (X : BitString (csNumVars n c m)) (ℓ : Fin (2 ^ c)) (i : Fin c) :
    BitString m :=
  fun u ↦ X (csCellIdx ℓ i u)

/-- The cheat-sheet address `ℓ ∈ Fin (2 ^ c)` determined by `(f(x_0), ..., f(x_{c-1}))`. -/
@[expose] def csAddress {n c m : ℕ} (f : BooleanFunction n)
    (X : BitString (csNumVars n c m)) : Fin (2 ^ c) :=
  ⟨bitsToNat fun i ↦ f (csAddr X i), bitsToNat_lt _⟩

/-- Construct an input to `f_CS` from its address inputs `x` and cheat-sheet slots `y`. -/
private def mkCSInput {n c m : ℕ} (x : Fin c → BitString n)
    (y : Fin (2 ^ c) → Fin c → BitString m) : BitString (csNumVars n c m) :=
  fun idx ↦
    match finSumFinEquiv.symm idx with
    | Sum.inl p =>
      let q := finProdFinEquiv.symm p
      x q.1 q.2
    | Sum.inr p =>
      let q := finProdFinEquiv.symm p
      let r := finProdFinEquiv.symm q.2
      y q.1 r.1 r.2

private theorem csAddr_mkCSInput {n c m : ℕ} (x : Fin c → BitString n)
    (y : Fin (2 ^ c) → Fin c → BitString m) (i : Fin c) :
    csAddr (mkCSInput x y) i = x i := by
  funext u
  simp [csAddr, csAddrIdx, mkCSInput]

private theorem csSlot_mkCSInput {n c m : ℕ} (x : Fin c → BitString n)
    (y : Fin (2 ^ c) → Fin c → BitString m) (ℓ : Fin (2 ^ c)) (i : Fin c) :
    csSlot (mkCSInput x y) ℓ i = y ℓ i := by
  funext u
  simp [csSlot, csCellIdx, mkCSInput]

/-- **Definition `defi:cheat-sheet`** (Aaronson–Ben-David–Kothari 2016): the cheat-sheet version
`f_CS` of `f : {0,1}^n → {0,1}` with `t = 2^c` cells and certificate verifier `verify`.
`f_CS(X) = 1` iff the cell `Y_ℓ` indexed by `ℓ = (f(x_0), ..., f(x_{c-1}))` contains a valid
`f(x_i)`-certificate description for every `i ∈ Fin c`. -/
@[expose] def cheatSheet {n c m : ℕ} (f : BooleanFunction n)
    (verify : Bool → BitString n → BitString m → Bool) :
    BooleanFunction (csNumVars n c m) :=
  fun X ↦ decide (∀ i : Fin c,
    verify (f (csAddr X i)) (csAddr X i) (csSlot X (csAddress f X) i) = true)

/-- **Lemma `lem:D-cs-lb`**: If `c ≥ 1`, `2 ^ c ≤ D(f)`, and every input `x` admits both a valid
and an invalid certificate description under `verify`, then `D(f_CS) ≥ 2 ^ c`. -/
theorem complexity_cheatSheet_ge {n c m : ℕ} (hc : 1 ≤ c) (f : BooleanFunction n)
    (verify : Bool → BitString n → BitString m → Bool)
    (ht : 2 ^ c ≤ DecisionTree.complexity f)
    (hvalid : ∀ x : BitString n, ∃ w : BitString m, verify (f x) x w = true)
    (hinvalid : ∀ x : BitString n, ∃ w : BitString m, verify (f x) x w = false) :
    2 ^ c ≤ DecisionTree.complexity (cheatSheet (c := c) f verify) := by
  classical
  -- Adversary induction on a decision tree `T`.
  have hadv : ∀ (T : DecisionTree (Fin (csNumVars n c m)) Bool)
      (α : Fin c → BitString.PartialAssignment (Fin n))
      (β : Fin (2 ^ c) → Fin c → BitString.PartialAssignment (Fin m))
      (Q : Finset (Fin (2 ^ c))),
      (∀ ℓ ∉ Q, ∀ i u, β ℓ i u = none) →
      (∀ i : Fin c, T.depth < DecisionTree.complexity (f ∘ (α i).fill)) →
      T.depth + #Q < 2 ^ c →
      ∃ (X₀ X₁ : BitString (csNumVars n c m)),
        (∀ i u b, α i u = some b → csAddr X₀ i u = b ∧ csAddr X₁ i u = b) ∧
        (∀ ℓ i u b, β ℓ i u = some b → csSlot X₀ ℓ i u = b ∧ csSlot X₁ ℓ i u = b) ∧
        T.eval X₀ = T.eval X₁ ∧
        cheatSheet f verify X₀ = false ∧
        cheatSheet f verify X₁ = true := by
    intro T
    induction T with
    | leaf out =>
      intro α β Q hQ hD hcard
      simp only [DecisionTree.depth_leaf, zero_add] at hD hcard
      have hex_cell : ∃ ℓ₀ : Fin (2 ^ c), ℓ₀ ∉ Q := by
        by_contra h
        push Not at h
        have hsub : (univ : Finset (Fin (2 ^ c))) ⊆ Q := fun ℓ _ ↦ h ℓ
        have := card_le_card hsub
        rw [card_univ, Fintype.card_fin] at this
        omega
      obtain ⟨ℓ₀, hℓ₀⟩ := hex_cell
      -- Since `D(f ∘ (α i).fill) > 0`, `f ∘ (α i).fill` takes both values `false` and `true`.
      have hex_addr : ∀ i : Fin c, ∃ z : BitString n,
          f ((α i).fill z) = natToBits c ℓ₀.val i := fun i ↦ by
        have hnc : ¬ Function.IsConst (f ∘ (α i).fill) := by
          intro hconst
          have h0 := DecisionTree.complexity_eq_zero_iff.mpr hconst
          have := hD i
          omega
        by_contra hno
        push Not at hno
        apply hnc
        intro z₁ z₂
        have h1 : f ((α i).fill z₁) = !(natToBits c ℓ₀.val i) := by
          cases hf1 : f ((α i).fill z₁) <;> cases hb : natToBits c ℓ₀.val i <;>
            simp_all
        have h2 : f ((α i).fill z₂) = !(natToBits c ℓ₀.val i) := by
          cases hf2 : f ((α i).fill z₂) <;> cases hb : natToBits c ℓ₀.val i <;>
            simp_all
        exact h1.trans h2.symm
      choose z hz using hex_addr
      let x : Fin c → BitString n := fun i ↦ (α i).fill (z i)
      choose wYes hwYes using fun i : Fin c ↦ hvalid (x i)
      let i₀ : Fin c := ⟨0, hc⟩
      obtain ⟨wNo, hwNo⟩ := hinvalid (x i₀)
      let yYes : Fin (2 ^ c) → Fin c → BitString m := fun ℓ i ↦
        if ℓ = ℓ₀ then wYes i else (β ℓ i).fill (fun _ ↦ false)
      let yNo : Fin (2 ^ c) → Fin c → BitString m := fun ℓ i ↦
        if ℓ = ℓ₀ then (if i = i₀ then wNo else wYes i) else (β ℓ i).fill (fun _ ↦ false)
      let X₀ := mkCSInput x yNo
      let X₁ := mkCSInput x yYes
      have haddr_eq (X : BitString (csNumVars n c m)) (hX : ∀ i, csAddr X i = x i) :
          csAddress f X = ℓ₀ := by
        apply Fin.ext
        simp only [csAddress]
        have hbits : (fun i ↦ f (csAddr X i)) = natToBits c ℓ₀.val :=
          funext fun i ↦ by rw [hX i]; exact hz i
        rw [hbits, bitsToNat_natToBits ℓ₀.isLt]
      refine ⟨X₀, X₁, ?_, ?_, rfl, ?_, ?_⟩
      · intro i u b hαiu
        rw [csAddr_mkCSInput, csAddr_mkCSInput]
        exact ⟨PartialAssignment.fill_of_eq_some hαiu (z i),
          PartialAssignment.fill_of_eq_some hαiu (z i)⟩
      · intro ℓ i u b hβ
        have hne : ℓ ≠ ℓ₀ := fun heq ↦ by
          subst heq
          rw [hQ ℓ hℓ₀ i u] at hβ
          simp at hβ
        rw [csSlot_mkCSInput, csSlot_mkCSInput]
        simp only [yNo, yYes, hne, ↓reduceIte]
        exact ⟨PartialAssignment.fill_of_eq_some hβ _,
          PartialAssignment.fill_of_eq_some hβ _⟩
      · simp only [cheatSheet, decide_eq_false_iff_not, not_forall]
        refine ⟨i₀, ?_⟩
        rw [haddr_eq X₀ (csAddr_mkCSInput x yNo), csAddr_mkCSInput, csSlot_mkCSInput]
        simp [yNo, hwNo]
      · simp only [cheatSheet, decide_eq_true_eq]
        intro i
        rw [haddr_eq X₁ (csAddr_mkCSInput x yYes), csAddr_mkCSInput, csSlot_mkCSInput]
        simp [yYes, hwYes]
    | node idx t₀ t₁ ih₀ ih₁ =>
      intro α β Q hQ hD hcard
      simp only [DecisionTree.depth_node] at hD hcard
      -- Split on whether `idx` is an address query or a cheat-sheet cell query.
      cases hidx : finSumFinEquiv.symm idx with
      | inl p =>
        let q := finProdFinEquiv.symm p
        have hidx_eq : idx = csAddrIdx q.1 q.2 := by
          unfold csAddrIdx
          have hpq : finProdFinEquiv (q.1, q.2) = p := finProdFinEquiv.apply_symm_apply p
          rw [hpq, ← hidx, Equiv.apply_symm_apply]
        cases hcur : α q.1 q.2 with
        | some b =>
          have hD' : ∀ i : Fin c,
              (cond b t₁ t₀).depth < DecisionTree.complexity (f ∘ (α i).fill) := fun i ↦ by
            have := hD i
            cases b <;> simp <;> omega
          have hcard' : (cond b t₁ t₀).depth + #Q < 2 ^ c := by
            cases b <;> simp <;> omega
          have hrec : ∃ (X₀ X₁ : BitString (csNumVars n c m)),
              (∀ i u d, α i u = some d → csAddr X₀ i u = d ∧ csAddr X₁ i u = d) ∧
              (∀ ℓ i u d, β ℓ i u = some d → csSlot X₀ ℓ i u = d ∧ csSlot X₁ ℓ i u = d) ∧
              (cond b t₁ t₀).eval X₀ = (cond b t₁ t₀).eval X₁ ∧
              cheatSheet f verify X₀ = false ∧ cheatSheet f verify X₁ = true := by
            cases b
            · exact ih₀ α β Q hQ (by simpa using hD') (by simpa using hcard')
            · exact ih₁ α β Q hQ (by simpa using hD') (by simpa using hcard')
          obtain ⟨X₀, X₁, hαX, hβX, heval, h0, h1⟩ := hrec
          have hXidx : X₀ idx = b ∧ X₁ idx = b := by
            rw [hidx_eq]
            exact hαX q.1 q.2 b hcur
          refine ⟨X₀, X₁, hαX, hβX, ?_, h0, h1⟩
          simp only [DecisionTree.eval_node, hXidx.1, hXidx.2]
          cases b <;> exact heval
        | none =>
          obtain ⟨b, _, hDb⟩ := exists_assign_complexity_ge_sub_one f (α q.1) q.2
          let α' : Fin c → BitString.PartialAssignment (Fin n) :=
            Function.update α q.1 (Function.update (α q.1) q.2 (some b))
          have hD' : ∀ i : Fin c,
              (cond b t₁ t₀).depth < DecisionTree.complexity (f ∘ (α' i).fill) := fun i ↦ by
            have hd_sub : (cond b t₁ t₀).depth ≤ max t₀.depth t₁.depth := by
              cases b <;> simp
            by_cases hi : i = q.1
            · subst hi
              simp only [α', Function.update_self]
              have := hD q.1
              omega
            · simp only [α', Function.update_of_ne hi]
              have := hD i
              omega
          have hcard' : (cond b t₁ t₀).depth + #Q < 2 ^ c := by
            cases b <;> simp <;> omega
          have hrec : ∃ (X₀ X₁ : BitString (csNumVars n c m)),
              (∀ i u d, α' i u = some d → csAddr X₀ i u = d ∧ csAddr X₁ i u = d) ∧
              (∀ ℓ i u d, β ℓ i u = some d → csSlot X₀ ℓ i u = d ∧ csSlot X₁ ℓ i u = d) ∧
              (cond b t₁ t₀).eval X₀ = (cond b t₁ t₀).eval X₁ ∧
              cheatSheet f verify X₀ = false ∧ cheatSheet f verify X₁ = true := by
            cases b
            · exact ih₀ α' β Q hQ (by simpa using hD') (by simpa using hcard')
            · exact ih₁ α' β Q hQ (by simpa using hD') (by simpa using hcard')
          obtain ⟨X₀, X₁, hαX, hβX, heval, h0, h1⟩ := hrec
          have hXidx : X₀ idx = b ∧ X₁ idx = b := by
            rw [hidx_eq]
            have hmem : α' q.1 q.2 = some b := by simp [α']
            exact hαX q.1 q.2 b hmem
          refine ⟨X₀, X₁, ?_, hβX, ?_, h0, h1⟩
          · intro i u d hαiu
            by_cases hi : i = q.1
            · subst hi
              by_cases hu : u = q.2
              · subst hu
                rw [hcur] at hαiu
                simp at hαiu
              · exact hαX q.1 u d (by simp [α', Function.update_of_ne hu, hαiu])
            · exact hαX i u d (by simp [α', Function.update_of_ne hi, hαiu])
          · simp only [DecisionTree.eval_node, hXidx.1, hXidx.2]
            cases b <;> exact heval
      | inr p =>
        let q := finProdFinEquiv.symm p
        let r := finProdFinEquiv.symm q.2
        have hidx_eq : idx = csCellIdx q.1 r.1 r.2 := by
          unfold csCellIdx
          have hrq : finProdFinEquiv (r.1, r.2) = q.2 := finProdFinEquiv.apply_symm_apply q.2
          have hqp : finProdFinEquiv (q.1, q.2) = p := finProdFinEquiv.apply_symm_apply p
          rw [hrq, hqp, ← hidx, Equiv.apply_symm_apply]
        let b : Bool := (β q.1 r.1 r.2).getD false
        let β' : Fin (2 ^ c) → Fin c → BitString.PartialAssignment (Fin m) :=
          Function.update β q.1 (Function.update (β q.1) r.1
            (Function.update (β q.1 r.1) r.2 (some b)))
        let Q' : Finset (Fin (2 ^ c)) := insert q.1 Q
        have hQ' : ∀ ℓ ∉ Q', ∀ i u, β' ℓ i u = none := fun ℓ hℓ i u ↦ by
          have hne : ℓ ≠ q.1 := fun h ↦ hℓ (h ▸ mem_insert_self _ _)
          have hnotQ : ℓ ∉ Q := fun h ↦ hℓ (mem_insert_of_mem h)
          simp only [β', Function.update_of_ne hne]
          exact hQ ℓ hnotQ i u
        have hD' : ∀ i : Fin c,
            (cond b t₁ t₀).depth < DecisionTree.complexity (f ∘ (α i).fill) := fun i ↦ by
          have := hD i
          cases b <;> simp <;> omega
        have hcard' : (cond b t₁ t₀).depth + #Q' < 2 ^ c := by
          have hle : #Q' ≤ #Q + 1 := card_insert_le _ _
          cases b <;> simp <;> omega
        have hrec : ∃ (X₀ X₁ : BitString (csNumVars n c m)),
            (∀ i u d, α i u = some d → csAddr X₀ i u = d ∧ csAddr X₁ i u = d) ∧
            (∀ ℓ i u d, β' ℓ i u = some d → csSlot X₀ ℓ i u = d ∧ csSlot X₁ ℓ i u = d) ∧
            (cond b t₁ t₀).eval X₀ = (cond b t₁ t₀).eval X₁ ∧
            cheatSheet f verify X₀ = false ∧ cheatSheet f verify X₁ = true := by
          cases hb : b
          · exact ih₀ α β' Q' hQ' (by simpa [hb] using hD') (by simpa [hb] using hcard')
          · exact ih₁ α β' Q' hQ' (by simpa [hb] using hD') (by simpa [hb] using hcard')
        obtain ⟨X₀, X₁, hαX, hβX, heval, h0, h1⟩ := hrec
        have hXidx : X₀ idx = b ∧ X₁ idx = b := by
          rw [hidx_eq]
          have hmem : β' q.1 r.1 r.2 = some b := by simp [β']
          exact hβX q.1 r.1 r.2 b hmem
        refine ⟨X₀, X₁, hαX, ?_, ?_, h0, h1⟩
        · intro ℓ i u d hβd
          by_cases hℓ : ℓ = q.1
          · subst hℓ
            by_cases hi : i = r.1
            · subst hi
              by_cases hu : u = r.2
              · subst hu
                have hdb : d = b := by simp [b, hβd]
                subst hdb
                exact hβX q.1 r.1 r.2 b (by simp [β'])
              · exact hβX q.1 r.1 u d (by simp [β', Function.update_of_ne hu, hβd])
            · exact hβX q.1 i u d (by simp [β', Function.update_of_ne hi, hβd])
          · exact hβX ℓ i u d (by simp [β', Function.update_of_ne hℓ, hβd])
        · simp only [DecisionTree.eval_node, hXidx.1, hXidx.2]
          cases hb : b <;> simpa [hb] using heval
  by_contra hlt
  push Not at hlt
  obtain ⟨T, hT, hTd⟩ := DecisionTree.exists_computes_depth_eq_complexity (cheatSheet f verify)
  have hTlt : T.depth < 2 ^ c := hTd.trans_lt hlt
  let α₀ : Fin c → BitString.PartialAssignment (Fin n) := fun _ ↦ BitString.PartialAssignment.empty
  let β₀ : Fin (2 ^ c) → Fin c → BitString.PartialAssignment (Fin m) :=
    fun _ _ ↦ BitString.PartialAssignment.empty
  have hD₀ : ∀ i : Fin c, T.depth < DecisionTree.complexity (f ∘ (α₀ i).fill) := fun i ↦ by
    have heq : f ∘ (α₀ i).fill = f := funext fun x ↦ by simp [α₀]
    rw [heq]
    omega
  obtain ⟨X₀, X₁, _, _, heval, h0, h1⟩ :=
    hadv T α₀ β₀ ∅ (fun _ _ _ _ ↦ rfl) hD₀ (by simpa using hTlt)
  rw [hT X₀, hT X₁, h0, h1] at heval
  exact Bool.false_ne_true heval

/-- Counterexample showing why `1 ≤ c` is necessary in `complexity_cheatSheet_ge` (`lem:D-cs-lb`):
when `c = 0` (`t = 2^0 = 1 ≤ D(id₁) = 1`), `Fin 0` is empty so `cheatSheet (c := 0) f verify` is
identically `true` and has `D(f_CS) = 0 < 1 = 2^0`, even when `verify` admits both valid and
invalid descriptions on every input. -/
theorem complexity_cheatSheet_ge_counterexample_c_zero :
    ∃ (n m : ℕ) (f : BooleanFunction n) (verify : Bool → BitString n → BitString m → Bool),
      2 ^ 0 ≤ DecisionTree.complexity f ∧
      (∀ x : BitString n, ∃ w : BitString m, verify (f x) x w = true) ∧
      (∀ x : BitString n, ∃ w : BitString m, verify (f x) x w = false) ∧
      ¬ (2 ^ 0 ≤ DecisionTree.complexity (cheatSheet (c := 0) f verify)) := by
  let f : BooleanFunction 1 := fun x ↦ x 0
  let verify : Bool → BitString 1 → BitString 1 → Bool := fun b _ w ↦ w 0 == b
  have hD1 : 1 ≤ DecisionTree.complexity f := by
    by_contra h
    have h0 : DecisionTree.complexity f = 0 := by omega
    have hconst := DecisionTree.complexity_eq_zero_iff.mp h0
    have := hconst (fun _ ↦ false) (fun _ ↦ true)
    simp [f] at this
  have hcs0 : DecisionTree.complexity (cheatSheet (c := 0) f verify) = 0 := by
    refine DecisionTree.complexity_eq_zero_iff.mpr fun X Y ↦ ?_
    simp [cheatSheet]
  refine ⟨1, 1, f, verify, by simpa using hD1, ?_, ?_, ?_⟩
  · intro x; exact ⟨fun _ ↦ f x, by simp [verify]⟩
  · intro x; exact ⟨fun _ ↦ !(f x), by simp [verify]⟩
  · simp [hcs0]

end GeneralCheatSheet

/-! ### Parameterized Tribes function (`defi:tribes`, `prop:tribes-complexity`) -/

section TribesComplexity

/-- **Definition `defi:tribes`**: `OR_k ∘ AND_{√k}` parameterized by `r = √k` (so `k = r²` and
number of variables is `k^{1.5} = r³ = (r * r) * r`). -/
abbrev tribesParam (r : ℕ) : BooleanFunction ((r * r) * r) :=
  Cslib.BitString.tribes r (r * r)

/-- **Proposition `prop:tribes-complexity`**: For `r ≥ 1` (`k = r²`, `√k = r`), the Tribes
function `f = OR_{r²} ∘ AND_r` satisfies `C₀(f) = r²`, `C₁(f) = r`, and `D(f) = r³`. -/
theorem tribesParam_complexity {r : ℕ} (hr : 1 ≤ r) :
    certificateComplexityFor (tribesParam r) false = r ^ 2 ∧
      certificateComplexityFor (tribesParam r) true = r ∧
      DecisionTree.complexity (tribesParam r) = r ^ 3 := by
  have hr2 : 1 ≤ r * r := Nat.mul_le_mul hr hr
  have hr3 : 1 ≤ (r * r) * r := Nat.mul_le_mul hr2 hr
  -- 1. `C₀(f) = r²`.
  have hC0_le : certificateComplexityFor (tribesParam r) false ≤ r ^ 2 := by
    refine Finset.sup_le fun x hx ↦ ?_
    have hx0 : tribesParam r x = false := (mem_filter.mp hx).2
    have hex : ∀ j : Fin (r * r), ∃ u : Fin r, x (finProdFinEquiv (j, u)) = false := fun j ↦ by
      by_contra hall
      push Not at hall
      have ht : tribesParam r x = true :=
        tribes_eq_true_iff.mpr ⟨j, fun u ↦ Bool.eq_true_of_not_eq_false (hall u)⟩
      exact Bool.false_ne_true (hx0.symm.trans ht)
    choose u hu using hex
    let S : Finset (Fin ((r * r) * r)) := univ.image fun j : Fin (r * r) ↦ finProdFinEquiv (j, u j)
    have hcert : IsCertificate (tribesParam r) x S := fun y hy ↦ by
      rw [hx0]
      by_contra hyt
      obtain ⟨j, hj⟩ := tribes_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hyt)
      have h1 : y (finProdFinEquiv (j, u j)) = false :=
        (hy _ (mem_image.mpr ⟨j, mem_univ j, rfl⟩)).trans (hu j)
      exact Bool.false_ne_true (h1.symm.trans (hj (u j)))
    have hcard : #S ≤ r ^ 2 :=
      card_image_le.trans (by simp [sq])
    exact (certificateComplexityAt_le hcert).trans hcard
  have hC0_ge : r ^ 2 ≤ certificateComplexityFor (tribesParam r) false := by
    let x₀ : BitString ((r * r) * r) := fun _ ↦ false
    have hx₀ : tribesParam r x₀ = false := by
      by_contra h
      obtain ⟨j, hj⟩ := tribes_eq_true_iff.mp (Bool.eq_true_of_not_eq_false h)
      exact Bool.false_ne_true (hj ⟨0, hr⟩)
    obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq (tribesParam r) x₀
    have hhit : ∀ j : Fin (r * r), ∃ u : Fin r, finProdFinEquiv (j, u) ∈ S := fun j ↦ by
      by_contra hmiss
      push Not at hmiss
      let y : BitString ((r * r) * r) := fun p ↦
        decide ((finProdFinEquiv.symm p).1 = j)
      have hag : ∀ p ∈ S, y p = x₀ p := fun p hp ↦ by
        obtain ⟨⟨j', u'⟩, rfl⟩ := finProdFinEquiv.surjective p
        have hne : j' ≠ j := fun h ↦ hmiss u' (h ▸ hp)
        simp only [y, x₀, Equiv.symm_apply_apply, decide_eq_false_iff_not]
        exact hne
      have hyt : tribesParam r y = true :=
        tribes_eq_true_iff.mpr ⟨j, fun u ↦ by simp only [y, Equiv.symm_apply_apply, decide_true]⟩
      exact Bool.false_ne_true (hx₀.symm.trans ((hS y hag).symm.trans hyt))
    choose u hu using hhit
    have hsub : (univ.image fun j : Fin (r * r) ↦ finProdFinEquiv (j, u j)) ⊆ S := fun p hp ↦ by
      obtain ⟨j, -, rfl⟩ := mem_image.mp hp
      exact hu j
    have hinj : Function.Injective (fun j : Fin (r * r) ↦ finProdFinEquiv (j, u j)) :=
      fun j₁ j₂ h ↦ (Prod.mk.inj (finProdFinEquiv.injective h)).1
    have hle : r ^ 2 ≤ #S := by
      calc r ^ 2 = #(univ.image fun j : Fin (r * r) ↦ finProdFinEquiv (j, u j)) := by
              rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, sq]
        _ ≤ #S := card_le_card hsub
    exact (hle.trans hScard.le).trans (certificateComplexityAt_le_certificateComplexityFor hx₀)
  -- 2. `C₁(f) = r`.
  have hC1_le : certificateComplexityFor (tribesParam r) true ≤ r := by
    refine Finset.sup_le fun x hx ↦ ?_
    obtain ⟨j, hj⟩ := tribes_eq_true_iff.mp (mem_filter.mp hx).2
    let S : Finset (Fin ((r * r) * r)) := univ.image fun u : Fin r ↦ finProdFinEquiv (j, u)
    have hcert : IsCertificate (tribesParam r) x S := fun y hy ↦ by
      rw [(mem_filter.mp hx).2, tribes_eq_true_iff]
      exact ⟨j, fun u ↦ (hy _ (mem_image.mpr ⟨u, mem_univ u, rfl⟩)).trans (hj u)⟩
    exact (certificateComplexityAt_le hcert).trans (card_image_le.trans (by simp))
  have hC1_ge : r ≤ certificateComplexityFor (tribesParam r) true := by
    let j₀ : Fin (r * r) := ⟨0, hr2⟩
    let x₁ : BitString ((r * r) * r) := fun p ↦ decide ((finProdFinEquiv.symm p).1 = j₀)
    have hx₁ : tribesParam r x₁ = true :=
      tribes_eq_true_iff.mpr ⟨j₀, fun u ↦ by simp only [x₁, Equiv.symm_apply_apply, decide_true]⟩
    have hsens : ∀ u : Fin r, IsSensitiveCoord (tribesParam r) x₁ (finProdFinEquiv (j₀, u)) := by
      intro u
      change tribesParam r (Function.update x₁ (finProdFinEquiv (j₀, u))
        (!x₁ (finProdFinEquiv (j₀, u)))) ≠ tribesParam r x₁
      rw [hx₁]
      intro hflip
      obtain ⟨j, hj⟩ := tribes_eq_true_iff.mp hflip
      by_cases hjj : j = j₀
      · subst hjj
        have := hj u
        simp only [Function.update_self, x₁, Equiv.symm_apply_apply, decide_true,
          Bool.not_true] at this
        exact Bool.false_ne_true this
      · have := hj ⟨0, hr⟩
        have hne : finProdFinEquiv (j, ⟨0, hr⟩) ≠ finProdFinEquiv (j₀, u) := fun h ↦
          hjj (Prod.mk.inj (finProdFinEquiv.injective h)).1
        rw [Function.update_of_ne hne] at this
        simp only [x₁, Equiv.symm_apply_apply, decide_eq_true_eq] at this
        exact hjj this
    have hsub : (univ.image fun u : Fin r ↦ finProdFinEquiv (j₀, u)) ⊆
        sensitiveCoords (tribesParam r) x₁ := fun p hp ↦ by
      obtain ⟨u, -, rfl⟩ := mem_image.mp hp
      exact mem_sensitiveCoords.mpr (hsens u)
    have hinj : Function.Injective (fun u : Fin r ↦ finProdFinEquiv (j₀, u)) :=
      fun u₁ u₂ h ↦ (Prod.mk.inj (finProdFinEquiv.injective h)).2
    calc
      r = #(univ.image fun u : Fin r ↦ finProdFinEquiv (j₀, u)) := by
          rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      _ ≤ sensitivityAt (tribesParam r) x₁ := card_le_card hsub
      _ ≤ certificateComplexityAt (tribesParam r) x₁ :=
          (sensitivityAt_le_blockSensitivityAt _ _).trans
            (blockSensitivityAt_le_certificateComplexityAt _ _)
      _ ≤ certificateComplexityFor (tribesParam r) true :=
          certificateComplexityAt_le_certificateComplexityFor hx₁
  -- 3. `D(f) = r³` via full top Fourier coefficient of `tribes r (r * r)`.
  have hD_le : DecisionTree.complexity (tribesParam r) ≤ r ^ 3 := by
    calc DecisionTree.complexity (tribesParam r) ≤ Fintype.card (Fin ((r * r) * r)) :=
            DecisionTree.complexity_le_card _
      _ = r ^ 3 := by rw [Fintype.card_fin]; ring
  have hD_ge : r ^ 3 ≤ DecisionTree.complexity (tribesParam r) := by
    have huniv_ne : (univ : Finset (Fin ((r * r) * r))) ≠ ∅ := by
      rw [Finset.nonempty_iff_ne_empty.symm]
      exact ⟨⟨0, hr3⟩, mem_univ _⟩
    have hpart_ne : ∀ j : Fin (r * r),
        tribePart (univ : Finset (Fin ((r * r) * r))) j ≠ ∅ := fun j ↦ by
      rw [Finset.nonempty_iff_ne_empty.symm]
      exact ⟨⟨0, hr⟩, by simp [mem_tribePart]⟩
    have hk_eq : #{j : Fin (r * r) | tribePart (univ : Finset (Fin ((r * r) * r))) j ≠ ∅} =
        r * r := by
      have : (univ.filter fun j : Fin (r * r) ↦
          tribePart (univ : Finset (Fin ((r * r) * r))) j ≠ ∅) = univ :=
        filter_eq_self.mpr fun j _ ↦ hpart_ne j
      rw [this, card_univ, Fintype.card_fin]
    have hcoeff_ne : fourierCoeff (fun x ↦ signVal (tribesParam r x)) univ ≠ 0 := by
      rw [fourierCoeff_signVal_tribes_of_ne_empty huniv_ne, hk_eq, Nat.sub_self, pow_zero, mul_one]
      have h1 : (2 : ℝ) ≠ 0 := by norm_num
      have h2 : (-1 : ℝ) ^ (r * r + #(univ : Finset (Fin ((r * r) * r)))) ≠ 0 :=
        pow_ne_zero _ (by norm_num)
      have h3 : ((2 : ℝ)⁻¹) ^ ((r * r) * r) ≠ 0 := pow_ne_zero _ (by norm_num)
      exact mul_ne_zero (mul_ne_zero h1 h2) h3
    have hdeg_ge : r ^ 3 ≤ degree (tribesParam r) := by
      by_contra hlt
      push Not at hlt
      have hmem : (fun x ↦ signVal (tribesParam r x)) ∈
          lowDegree ℝ (Fin ((r * r) * r)) (degree (tribesParam r)) := by
        rw [degree_eq_totalDegree_signVal]
        exact mem_lowDegree_totalDegree (fun x ↦ signVal (tribesParam r x))
      have hcard_lt : degree (tribesParam r) < #(univ : Finset (Fin ((r * r) * r))) := by
        rw [card_univ, Fintype.card_fin]
        have : (r * r) * r = r ^ 3 := by ring
        omega
      exact hcoeff_ne (fourierCoeff_eq_zero_of_mem_lowDegree hmem hcard_lt)
    exact hdeg_ge.trans (DecisionTree.degree_le_complexity _)
  exact ⟨le_antisymm hC0_le hC0_ge, le_antisymm hC1_le hC1_ge, le_antisymm hD_le hD_ge⟩

end TribesComplexity

/-! ### Cheat-sheet version of Tribes (`eq:cheat-sheet-tribes`) -/

section CheatSheetTribes

/-- Number of Tribes copies `c = ⌊log₂(r³)⌋` so `t = 2^c` satisfies `r³/2 < t ≤ r³`. -/
@[expose] def csC (r : ℕ) : ℕ := Nat.log 2 (r ^ 3)

/-- Number of bits `b₀ = ⌈log₂(r³)⌉` to describe one variable of `tribesParam r`. -/
@[expose] def csB0 (r : ℕ) : ℕ := Nat.clog 2 (r ^ 3)

/-- Number of bits `b₁ = ⌈log₂(r²)⌉` to describe one tribe index of `tribesParam r`. -/
@[expose] def csB1 (r : ℕ) : ℕ := Nat.clog 2 (r ^ 2)

/-- Width `m = r² · b₀` of each certificate slot in `eq:cheat-sheet-tribes`. -/
abbrev csSlotWidth (r : ℕ) : ℕ := (r * r) * csB0 r

private theorem csC_ge_three {r : ℕ} (hr : 2 ≤ r) : 3 ≤ csC r := by
  unfold csC
  have h8 : 2 ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left hr 3
  exact Nat.le_log_of_pow_le (by norm_num) h8

private theorem two_pow_csC_le {r : ℕ} (hr : 2 ≤ r) : 2 ^ csC r ≤ r ^ 3 :=
  Nat.pow_log_le_self 2 (by positivity)

theorem lt_two_pow_csC_succ {r : ℕ} : r ^ 3 < 2 ^ (csC r + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) _

private theorem csB1_le_csB0 (r : ℕ) : csB1 r ≤ csB0 r := by
  refine Nat.clog_mono_right 2 ?_
  calc r ^ 2 = r ^ 2 * 1 := (mul_one _).symm
    _ ≤ r ^ 2 * r := by
        rcases Nat.eq_zero_or_pos r with rfl | hpos
        · simp
        · exact Nat.mul_le_mul_left _ hpos
    _ = r ^ 3 := by ring

theorem csB1_lt_csSlotWidth {r : ℕ} (hr : 2 ≤ r) : csB1 r < csSlotWidth r := by
  have hb0_pos : 1 ≤ csB0 r := by
    have hpow : r ^ 3 ≤ 2 ^ csB0 r := Nat.le_pow_clog (by norm_num) (r ^ 3)
    have h8 : 8 ≤ r ^ 3 := by
      have := Nat.pow_le_pow_left hr 3
      omega
    by_contra h0
    have heq : csB0 r = 0 := by omega
    rw [heq, pow_zero] at hpow
    omega
  have h1 : csB1 r ≤ csB0 r := csB1_le_csB0 r
  have h4 : 4 ≤ r * r := by nlinarith
  dsimp only [csSlotWidth]
  nlinarith

/-- Extract the `j`-th `csB0 r`-bit chunk from a certificate slot
`w : BitString (csSlotWidth r)`. -/
@[expose] def zeroChunk {r : ℕ} (w : BitString (csSlotWidth r)) (j : Fin (r * r)) :
    BitString (csB0 r) :=
  fun u ↦ w (finProdFinEquiv (j, u))

/-- Decode a `0`-certificate chunk for tribe `j`: returns `some u` iff `bitsToNat chunk` equals the
global variable index `(finProdFinEquiv (j, u)).val`. -/
@[expose] def decodeTribeZero {r : ℕ} (j : Fin (r * r)) (chunk : BitString (csB0 r)) :
    Option (Fin r) :=
  let idx := bitsToNat chunk
  if h : idx < (r * r) * r then
    let p := finProdFinEquiv.symm ⟨idx, h⟩
    if p.1 = j then some p.2 else none
  else none

/-- Extract the first `csB1 r` bits of a slot `w` (used for `1`-certificates). -/
@[expose] def oneHeader {r : ℕ} (hr : 2 ≤ r) (w : BitString (csSlotWidth r)) :
    BitString (csB1 r) :=
  fun u ↦ w ⟨u.val, lt_trans u.isLt (csB1_lt_csSlotWidth hr)⟩

/-- Certificate verifier for `tribesParam r` matching `eq:cheat-sheet-tribes`:
* `b = false` (`0`-certificate): each tribe `j ∈ Fin (r²)` has a `csB0 r`-bit chunk encoding a
  variable `(j, u)` of tribe `j` whose value in `x` is `false`.
* `b = true` (`1`-certificate): the first `csB1 r` bits encode a tribe `j < r²` all of whose bits
  in `x` are `true`, and the padding bit at index `csB1 r` is `false`. -/
@[expose] def verifyTribes (r : ℕ) (hr : 2 ≤ r) (b : Bool) (x : BitString ((r * r) * r))
    (w : BitString (csSlotWidth r)) : Bool :=
  match b with
  | false =>
    decide (∀ j : Fin (r * r),
      (match decodeTribeZero j (zeroChunk w j) with
      | some u => !x (finProdFinEquiv (j, u))
      | none => false) = true)
  | true =>
    let j := bitsToNat (oneHeader hr w)
    decide (∃ h : j < r * r,
      w ⟨csB1 r, csB1_lt_csSlotWidth hr⟩ = false ∧
      ∀ u : Fin r, x (finProdFinEquiv (⟨j, h⟩, u)) = true)

/-- **Equation `eq:cheat-sheet-tribes`**: the cheat-sheet version of `tribesParam r` on
`r³ · c + 2^c · c · r² · b₀` variables. -/
@[expose] def cheatSheetTribes (r : ℕ) (hr : 2 ≤ r) :
    BooleanFunction (csNumVars ((r * r) * r) (csC r) (csSlotWidth r)) :=
  cheatSheet (c := csC r) (tribesParam r) (verifyTribes r hr)

/-- Coordinate-wise evaluation of `zeroChunk (csSlot X ℓ i) j`. -/
theorem zeroChunk_csSlot_apply {r : ℕ}
    (X : BitString (csNumVars ((r * r) * r) (csC r) (csSlotWidth r)))
    (ℓ : Fin (2 ^ csC r)) (i : Fin (csC r)) (j : Fin (r * r)) (u : Fin (csB0 r)) :
    zeroChunk (csSlot X ℓ i) j u = X (csCellIdx ℓ i (finProdFinEquiv (j, u))) :=
  rfl

/-- Characterization of `cheatSheetTribes r hr X = true`. -/
theorem cheatSheetTribes_eq_true_iff {r : ℕ} (hr : 2 ≤ r)
    (X : BitString (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))) :
    cheatSheetTribes r hr X = true ↔
      ∀ i : Fin (csC r),
        verifyTribes r hr (tribesParam r (csAddr X i)) (csAddr X i)
          (csSlot X (csAddress (tribesParam r) X) i) = true := by
  simp only [cheatSheetTribes, cheatSheet, decide_eq_true_eq]

/-- Characterization of `verifyTribes r hr false x w = true`. -/
theorem verifyTribes_false_eq_true_iff {r : ℕ} (hr : 2 ≤ r)
    (x : BitString ((r * r) * r)) (w : BitString (csSlotWidth r)) :
    verifyTribes r hr false x w = true ↔
      ∀ j : Fin (r * r),
        ∃ u : Fin r, decodeTribeZero j (zeroChunk w j) = some u ∧
          x (finProdFinEquiv (j, u)) = false := by
  simp only [verifyTribes, decide_eq_true_eq]
  refine forall_congr' fun j ↦ ?_
  cases hdec : decodeTribeZero j (zeroChunk w j) with
  | none => simp
  | some u => simp

/-- Every valid `b`-certificate description under `verifyTribes` forces `tribesParam r x = b`. -/
theorem tribesParam_eq_of_verifyTribes {r : ℕ} (hr : 2 ≤ r) {b : Bool}
    {x : BitString ((r * r) * r)} {w : BitString (csSlotWidth r)}
    (hv : verifyTribes r hr b x w = true) :
    tribesParam r x = b := by
  cases b with
  | false =>
    simp only [verifyTribes, decide_eq_true_eq] at hv
    by_contra hne
    obtain ⟨j, hj⟩ := tribes_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hne)
    have hvj := hv j
    cases hdec : decodeTribeZero j (zeroChunk w j) with
    | none => simp [hdec] at hvj
    | some u =>
      simp only [hdec, Bool.not_eq_true'] at hvj
      exact Bool.false_ne_true (hvj.symm.trans (hj u))
  | true =>
    simp only [verifyTribes, decide_eq_true_eq] at hv
    obtain ⟨hj, _, hall⟩ := hv
    exact tribes_eq_true_iff.mpr ⟨⟨bitsToNat (oneHeader hr w), hj⟩, hall⟩

/-- Every input `x` to `tribesParam r` admits a valid `f(x)`-certificate description. -/
private theorem exists_valid_verifyTribes {r : ℕ} (hr : 2 ≤ r) (x : BitString ((r * r) * r)) :
    ∃ w : BitString (csSlotWidth r), verifyTribes r hr (tribesParam r x) x w = true := by
  cases hfx : tribesParam r x with
  | false =>
    have hex : ∀ j : Fin (r * r), ∃ u : Fin r, x (finProdFinEquiv (j, u)) = false := fun j ↦ by
      by_contra hall
      push Not at hall
      exact Bool.false_ne_true (hfx.symm.trans (tribes_eq_true_iff.mpr
        ⟨j, fun u ↦ Bool.eq_true_of_not_eq_false (hall u)⟩))
    choose u hu using hex
    let w : BitString (csSlotWidth r) := fun idx ↦
      let p := finProdFinEquiv.symm idx
      natToBits (csB0 r) (finProdFinEquiv (p.1, u p.1)).val p.2
    refine ⟨w, ?_⟩
    simp only [verifyTribes, decide_eq_true_eq]
    intro j
    have hchunk : zeroChunk w j = natToBits (csB0 r) (finProdFinEquiv (j, u j)).val := by
      funext k
      simp only [zeroChunk, w, Equiv.symm_apply_apply]
    have hlt2 : (finProdFinEquiv (j, u j)).val < 2 ^ csB0 r := by
      have h1 : (finProdFinEquiv (j, u j)).val < (r * r) * r := (finProdFinEquiv (j, u j)).isLt
      have h2 : r ^ 3 ≤ 2 ^ csB0 r := Nat.le_pow_clog (by norm_num) (r ^ 3)
      have h3 : (r * r) * r = r ^ 3 := by ring
      omega
    have hdec : decodeTribeZero j (zeroChunk w j) = some (u j) := by
      rw [hchunk, decodeTribeZero]
      have hbt : bitsToNat (natToBits (csB0 r) (finProdFinEquiv (j, u j)).val) =
          (finProdFinEquiv (j, u j)).val := bitsToNat_natToBits hlt2
      simp only [hbt, Fin.isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply, ↓reduceIte]
    rw [hdec]
    simp [hu j]
  | true =>
    obtain ⟨j, hj⟩ := tribes_eq_true_iff.mp hfx
    let w : BitString (csSlotWidth r) := fun idx ↦
      if h : idx.val < csB1 r then natToBits (csB1 r) j.val ⟨idx.val, h⟩ else false
    refine ⟨w, ?_⟩
    simp only [verifyTribes, decide_eq_true_eq]
    have hhead : oneHeader hr w = natToBits (csB1 r) j.val := by
      funext k
      simp [oneHeader, w, k.isLt]
    have hlt2 : j.val < 2 ^ csB1 r := by
      have h1 : j.val < r * r := j.isLt
      have h2 : r ^ 2 ≤ 2 ^ csB1 r := Nat.le_pow_clog (by norm_num) (r ^ 2)
      have h3 : r * r = r ^ 2 := by ring
      omega
    have hbt : bitsToNat (oneHeader hr w) = j.val := by
      rw [hhead, bitsToNat_natToBits hlt2]
    refine ⟨hbt ▸ j.isLt, ?_, ?_⟩
    · simp [w]
    · intro u
      have hfin : (⟨bitsToNat (oneHeader hr w), hbt ▸ j.isLt⟩ : Fin (r * r)) = j := Fin.ext hbt
      rw [hfin]
      exact hj u

/-- Every input `x` to `tribesParam r` admits an invalid certificate description. -/
private theorem exists_invalid_verifyTribes {r : ℕ} (hr : 2 ≤ r) (x : BitString ((r * r) * r)) :
    ∃ w : BitString (csSlotWidth r), verifyTribes r hr (tribesParam r x) x w = false := by
  cases hfx : tribesParam r x with
  | false =>
    -- Encode a variable of tribe `1` inside chunk `0`: always fails `p.1 = 0`!
    have hr2 : 2 ≤ r * r := by nlinarith
    let j₀ : Fin (r * r) := ⟨0, by omega⟩
    let j₁ : Fin (r * r) := ⟨1, by omega⟩
    let u₀ : Fin r := ⟨0, by omega⟩
    let badIdx : Fin ((r * r) * r) := finProdFinEquiv (j₁, u₀)
    let w : BitString (csSlotWidth r) := fun idx ↦
      let p := finProdFinEquiv.symm idx
      natToBits (csB0 r) badIdx.val p.2
    refine ⟨w, ?_⟩
    simp only [verifyTribes, decide_eq_false_iff_not, not_forall]
    refine ⟨j₀, ?_⟩
    have hchunk : zeroChunk w j₀ = natToBits (csB0 r) badIdx.val := by
      funext k; simp only [zeroChunk, w, Equiv.symm_apply_apply]
    have hlt2 : badIdx.val < 2 ^ csB0 r := by
      have h1 := badIdx.isLt
      have h2 : r ^ 3 ≤ 2 ^ csB0 r := Nat.le_pow_clog (by norm_num) (r ^ 3)
      have h3 : (r * r) * r = r ^ 3 := by ring
      omega
    have hdec : decodeTribeZero j₀ (zeroChunk w j₀) = none := by
      rw [hchunk, decodeTribeZero]
      have hbt : bitsToNat (natToBits (csB0 r) badIdx.val) = badIdx.val :=
        bitsToNat_natToBits hlt2
      have hne : j₁ ≠ j₀ := fun h ↦ by
        have := congrArg Fin.val h
        simp [j₁, j₀] at this
      simp only [hbt, badIdx, Fin.isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply, hne,
        ↓reduceIte]
    simp [hdec]
  | true =>
    -- Set the padding bit `csB1 r` to `true`: always fails `verifyTribes true`!
    let w : BitString (csSlotWidth r) := fun _ ↦ true
    refine ⟨w, ?_⟩
    simp [verifyTribes, w]

/-- Lower bound `D(cheatSheetTribes r) ≥ 2^(csC r)` (`lem:D-cs-lb` applied to `tribesParam r`). -/
theorem complexity_cheatSheetTribes_ge {r : ℕ} (hr : 2 ≤ r) :
    2 ^ csC r ≤ DecisionTree.complexity (cheatSheetTribes r hr) := by
  have hc : 1 ≤ csC r := le_trans (by norm_num) (csC_ge_three hr)
  have hD : DecisionTree.complexity (tribesParam r) = r ^ 3 :=
    (tribesParam_complexity (by omega)).2.2
  exact complexity_cheatSheet_ge hc (tribesParam r) (verifyTribes r hr)
    (hD ▸ two_pow_csC_le hr) (exists_valid_verifyTribes hr) (exists_invalid_verifyTribes hr)

/-! ### Discarding one of two cheat-sheet cells (`claim:discarding-cheatsheets`) -/

/-- Given two distinct cells `ℓ, p : Fin (2 ^ (csC r))` where `ℓ` claims `f(x_i) = 1` and `p`
claims `f(x_i) = 0`, query at most `csB1 r + csB0 r + 1` bits to discard at least one cell. -/
private def discardPairOrdered {r : ℕ} (hr : 2 ≤ r) (i : Fin (csC r))
    (ℓ p : Fin (2 ^ csC r)) :
    DecisionTree (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))) (Fin (2 ^ csC r)) :=
  (queryFin (csB1 r) fun u ↦ csCellIdx ℓ i ⟨u.val, lt_trans u.isLt (csB1_lt_csSlotWidth hr)⟩).bind
    fun v₁ ↦
      if hj : bitsToNat v₁ < r * r then
        let j : Fin (r * r) := ⟨bitsToNat v₁, hj⟩
        (queryFin (csB0 r) fun u ↦ csCellIdx p i (finProdFinEquiv (j, u))).bind fun v₀ ↦
          match decodeTribeZero j v₀ with
          | none => .leaf ℓ
          | some u => .node (csAddrIdx i (finProdFinEquiv (j, u))) (.leaf p) (.leaf ℓ)
      else
        .leaf p

private theorem depth_discardPairOrdered_le {r : ℕ} (hr : 2 ≤ r) (i : Fin (csC r))
    (ℓ p : Fin (2 ^ csC r)) :
    (discardPairOrdered hr i ℓ p).depth ≤ csB1 r + csB0 r + 1 := by
  unfold discardPairOrdered
  refine (depth_bind_le _ _ (d := csB0 r + 1) fun v₁ ↦ ?_).trans ?_
  · split_ifs with hj
    · refine (depth_bind_le _ _ (d := 1) fun v₀ ↦ ?_).trans ?_
      · cases decodeTribeZero ⟨bitsToNat v₁, hj⟩ v₀ <;> simp
      · rw [depth_queryFin]
    · simp
  · rw [depth_queryFin]; omega

private theorem eval_discardPairOrdered_mem {r : ℕ} (hr : 2 ≤ r) (i : Fin (csC r))
    (ℓ p : Fin (2 ^ csC r)) (X : BitString (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))) :
    (discardPairOrdered hr i ℓ p).eval X = ℓ ∨ (discardPairOrdered hr i ℓ p).eval X = p := by
  simp only [discardPairOrdered, DecisionTree.eval_bind, eval_queryFin]
  split_ifs with hj
  · simp only [DecisionTree.eval_bind, eval_queryFin]
    cases decodeTribeZero ⟨bitsToNat _, hj⟩ _ with
    | none => exact Or.inl rfl
    | some u =>
      simp only [DecisionTree.eval_node, DecisionTree.eval_leaf]
      cases X (csAddrIdx i (finProdFinEquiv (⟨bitsToNat _, hj⟩, u))) <;> simp
  · exact Or.inr rfl

private theorem eval_discardPairOrdered_eq_left {r : ℕ} (hr : 2 ≤ r) {i : Fin (csC r)}
    {ℓ p : Fin (2 ^ csC r)} {X : BitString (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))}
    (hℓ : verifyTribes r hr true (csAddr X i) (csSlot X ℓ i) = true) :
    (discardPairOrdered hr i ℓ p).eval X = ℓ := by
  simp only [verifyTribes, decide_eq_true_eq] at hℓ
  obtain ⟨hj, _, hall⟩ := hℓ
  simp only [discardPairOrdered, DecisionTree.eval_bind, eval_queryFin]
  have hv₁ : (fun u : Fin (csB1 r) ↦ X (csCellIdx ℓ i ⟨u.val, lt_trans u.isLt
      (csB1_lt_csSlotWidth hr)⟩)) = oneHeader hr (csSlot X ℓ i) := rfl
  simp only [hv₁, hj, ↓reduceDIte, DecisionTree.eval_bind, eval_queryFin]
  cases hdec : decodeTribeZero ⟨bitsToNat (oneHeader hr (csSlot X ℓ i)), hj⟩
      (fun u ↦
        X (csCellIdx p i (finProdFinEquiv (⟨bitsToNat (oneHeader hr (csSlot X ℓ i)), hj⟩, u))))
        with
  | none => rfl
  | some u =>
    simp only [DecisionTree.eval_node, DecisionTree.eval_leaf]
    have ht : X (csAddrIdx i (finProdFinEquiv (⟨bitsToNat (oneHeader hr (csSlot X ℓ i)), hj⟩, u))) =
        true := hall u
    simp [ht]

private theorem eval_discardPairOrdered_eq_right {r : ℕ} (hr : 2 ≤ r) {i : Fin (csC r)}
    {ℓ p : Fin (2 ^ csC r)} {X : BitString (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))}
    (hp : verifyTribes r hr false (csAddr X i) (csSlot X p i) = true) :
    (discardPairOrdered hr i ℓ p).eval X = p := by
  simp only [verifyTribes, decide_eq_true_eq] at hp
  simp only [discardPairOrdered, DecisionTree.eval_bind, eval_queryFin]
  split_ifs with hj
  · simp only [DecisionTree.eval_bind, eval_queryFin]
    let j : Fin (r * r) := ⟨bitsToNat _, hj⟩
    have hpj := hp j
    have hchunk : (fun u : Fin (csB0 r) ↦ X (csCellIdx p i (finProdFinEquiv (j, u)))) =
        zeroChunk (csSlot X p i) j := rfl
    rw [hchunk]
    cases hdec : decodeTribeZero j (zeroChunk (csSlot X p i) j) with
    | none => simp [hdec] at hpj
    | some u =>
      simp only [hdec, Bool.not_eq_true'] at hpj
      simp only [DecisionTree.eval_node, DecisionTree.eval_leaf]
      have hf : X (csAddrIdx i (finProdFinEquiv (j, u))) = false := hpj
      dsimp only [j] at hf
      simp [hf]
  · rfl

/-- **Claim `claim:discarding-cheatsheets`**: given any two distinct cheat-sheet cells `ℓ ≠ p`,
this decision tree makes at most `csB1 r + csB0 r + 1 = O(log k)` queries and returns one of
`{ℓ, p}`, never discarding a cell that is the true valid cheat-sheet cell of `X`. -/
noncomputable def discardPairTree {r : ℕ} (hr : 2 ≤ r) {ℓ p : Fin (2 ^ csC r)} (hne : ℓ ≠ p) :
    DecisionTree (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))) (Fin (2 ^ csC r)) :=
  let i := (exists_bit_ne_of_ne hne).choose
  if natToBits (csC r) ℓ.val i = true then
    discardPairOrdered hr i ℓ p
  else
    discardPairOrdered hr i p ℓ

/-- Depth bound for `claim:discarding-cheatsheets`: at most `csB1 r + csB0 r + 1` queries. -/
theorem discardPair_depth_le {r : ℕ} (hr : 2 ≤ r) {ℓ p : Fin (2 ^ csC r)} (hne : ℓ ≠ p) :
    (discardPairTree hr hne).depth ≤ csB1 r + csB0 r + 1 := by
  dsimp only [discardPairTree]
  split_ifs <;> exact depth_discardPairOrdered_le hr _ _ _

/-- Correctness of `claim:discarding-cheatsheets`: if `X` is a `1`-input of `cheatSheetTribes r`
whose true address `csAddress (tribesParam r) X` is one of `ℓ` or `p`, `discardPairTree` returns
that exact cell (discarding the other). -/
theorem discardPair_preserves {r : ℕ} (hr : 2 ≤ r) {ℓ p : Fin (2 ^ csC r)} (hne : ℓ ≠ p)
    {X : BitString (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))}
    (h1 : cheatSheetTribes r hr X = true)
    (hmem : csAddress (tribesParam r) X = ℓ ∨ csAddress (tribesParam r) X = p) :
    (discardPairTree hr hne).eval X = csAddress (tribesParam r) X := by
  set i := (exists_bit_ne_of_ne hne).choose
  have hdiff : natToBits (csC r) ℓ.val i ≠ natToBits (csC r) p.val i :=
    (exists_bit_ne_of_ne hne).choose_spec
  have haddr_bit : ∀ j : Fin (csC r),
      natToBits (csC r) (csAddress (tribesParam r) X).val j = tribesParam r (csAddr X j) := by
    have hbits : natToBits (csC r) (csAddress (tribesParam r) X).val =
        fun j ↦ tribesParam r (csAddr X j) := by
      apply bitsToNat_injective
      rw [bitsToNat_natToBits (csAddress (tribesParam r) X).isLt]
      rfl
    exact fun j ↦ congrFun hbits j
  have hv_all : ∀ j : Fin (csC r),
      verifyTribes r hr (tribesParam r (csAddr X j)) (csAddr X j)
        (csSlot X (csAddress (tribesParam r) X) j) = true := by
    simpa only [cheatSheetTribes, cheatSheet, decide_eq_true_eq] using h1
  dsimp only [discardPairTree]
  split_ifs with hℓi
  · have hpi : natToBits (csC r) p.val i = false := by
      cases hp : natToBits (csC r) p.val i with
      | false => rfl
      | true => exact absurd (hℓi.trans hp.symm) hdiff
    rcases hmem with hEq | hEq
    · rw [hEq]
      have hti : tribesParam r (csAddr X i) = true := by
        rw [← haddr_bit i, hEq, hℓi]
      have hvi := hv_all i
      rw [hti, hEq] at hvi
      exact eval_discardPairOrdered_eq_left hr hvi
    · rw [hEq]
      have hti : tribesParam r (csAddr X i) = false := by
        rw [← haddr_bit i, hEq, hpi]
      have hvi := hv_all i
      rw [hti, hEq] at hvi
      exact eval_discardPairOrdered_eq_right hr hvi
  · have hℓf : natToBits (csC r) ℓ.val i = false := Bool.eq_false_iff.mpr hℓi
    have hpi : natToBits (csC r) p.val i = true := by
      cases hp : natToBits (csC r) p.val i with
      | false => exact absurd (hℓf.trans hp.symm) hdiff
      | true => rfl
    rcases hmem with hEq | hEq
    · rw [hEq]
      have hti : tribesParam r (csAddr X i) = false := by
        rw [← haddr_bit i, hEq, hℓf]
      have hvi := hv_all i
      rw [hti, hEq] at hvi
      exact eval_discardPairOrdered_eq_right hr hvi
    · rw [hEq]
      have hti : tribesParam r (csAddr X i) = true := by
        rw [← haddr_bit i, hEq, hpi]
      have hvi := hv_all i
      rw [hti, hEq] at hvi
      exact eval_discardPairOrdered_eq_left hr hvi

/-- Tournament eliminating all but one cell from a nonempty list `ℓ :: L` using
`discardPairTree`. -/
noncomputable def tournamentTree {r : ℕ} (hr : 2 ≤ r) :
    Fin (2 ^ csC r) → List (Fin (2 ^ csC r)) →
      DecisionTree (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))) (Fin (2 ^ csC r))
  | ℓ, [] => .leaf ℓ
  | ℓ, p :: rest =>
    if h : ℓ = p then
      tournamentTree hr ℓ rest
    else
      (discardPairTree hr h).bind fun w ↦ tournamentTree hr w rest

theorem depth_tournamentTree_le {r : ℕ} (hr : 2 ≤ r) (ℓ : Fin (2 ^ csC r))
    (L : List (Fin (2 ^ csC r))) :
    (tournamentTree hr ℓ L).depth ≤ L.length * (csB1 r + csB0 r + 1) := by
  induction L generalizing ℓ with
  | nil => simp [tournamentTree]
  | cons p rest ih =>
    simp only [tournamentTree, List.length_cons]
    split_ifs with h
    · exact (ih ℓ).trans (by nlinarith)
    · refine (depth_bind_le _ _ (d := rest.length * (csB1 r + csB0 r + 1)) fun w ↦ ih w).trans ?_
      have h1 := discardPair_depth_le hr h
      nlinarith

theorem eval_tournamentTree_eq {r : ℕ} (hr : 2 ≤ r) (ℓ : Fin (2 ^ csC r))
    (L : List (Fin (2 ^ csC r)))
    {X : BitString (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))}
    (h1 : cheatSheetTribes r hr X = true)
    (hmem : csAddress (tribesParam r) X ∈ ℓ :: L) :
    (tournamentTree hr ℓ L).eval X = csAddress (tribesParam r) X := by
  induction L generalizing ℓ with
  | nil =>
    simp only [List.mem_singleton] at hmem
    simp [tournamentTree, hmem]
  | cons p rest ih =>
    simp only [tournamentTree]
    split_ifs with h
    · subst h
      apply ih ℓ
      simp only [List.mem_cons] at hmem ⊢
      rcases hmem with rfl | rfl | hr'
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr hr'
    · simp only [DecisionTree.eval_bind]
      apply ih
      simp only [List.mem_cons] at hmem ⊢
      rcases hmem with hEq | hEq | hr'
      · exact Or.inl (discardPair_preserves hr h h1 (Or.inl hEq)).symm
      · exact Or.inl (discardPair_preserves hr h h1 (Or.inr hEq)).symm
      · exact Or.inr hr'

/-- The winner returned by `tournamentTree hr ℓ L` always belongs to `ℓ :: L`. -/
theorem eval_tournamentTree_mem {r : ℕ} (hr : 2 ≤ r) (ℓ : Fin (2 ^ csC r))
    (L : List (Fin (2 ^ csC r)))
    (X : BitString (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))) :
    (tournamentTree hr ℓ L).eval X ∈ ℓ :: L := by
  induction L generalizing ℓ with
  | nil => simp [tournamentTree]
  | cons b bs ih =>
    simp only [tournamentTree]
    split_ifs with h
    · have := ih ℓ
      simp only [List.mem_cons] at this ⊢
      rcases this with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)
    · simp only [DecisionTree.eval_bind]
      have hwin : (discardPairTree hr h).eval X = ℓ ∨ (discardPairTree hr h).eval X = b := by
        dsimp only [discardPairTree]
        split_ifs
        · exact eval_discardPairOrdered_mem hr _ _ _ _
        · exact (eval_discardPairOrdered_mem hr _ _ _ _).symm
      have hrec := ih ((discardPairTree hr h).eval X)
      simp only [List.mem_cons] at hrec ⊢
      rcases hrec with h1 | h2
      · rcases hwin with hℓ | hb
        · exact Or.inl (h1.trans hℓ)
        · exact Or.inr (Or.inl (h1.trans hb))
      · exact Or.inr (Or.inr h2)

/-! ### Verifying a single slot or a single cheat-sheet cell (`lem:D-cs-ub`) -/

/-- Decision tree verifying that slot `(ℓ, i)` contains a valid `0`-certificate for `x_i`. -/
def verifySlot0Tree {r : ℕ} (_hr : 2 ≤ r) (ℓ : Fin (2 ^ csC r)) (i : Fin (csC r)) :
    DecisionTree (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))) Bool :=
  (queryFin (csSlotWidth r) fun u ↦ csCellIdx ℓ i u).bind fun w ↦
    if hall : ∀ j : Fin (r * r), (decodeTribeZero j (zeroChunk w j)).isSome then
      let uOf (j : Fin (r * r)) : Fin r := (decodeTribeZero j (zeroChunk w j)).get (hall j)
      (queryFin (r * r) fun j ↦ csAddrIdx i (finProdFinEquiv (j, uOf j))).map fun bits ↦
        decide (∀ j : Fin (r * r), bits j = false)
    else
      .leaf false

theorem depth_verifySlot0Tree_le {r : ℕ} (hr : 2 ≤ r) (ℓ : Fin (2 ^ csC r))
    (i : Fin (csC r)) :
    (verifySlot0Tree hr ℓ i).depth ≤ csSlotWidth r + r * r := by
  unfold verifySlot0Tree
  refine (depth_bind_le _ _ (d := r * r) fun w ↦ ?_).trans ?_
  · split_ifs
    · rw [DecisionTree.depth_map, depth_queryFin]
    · simp
  · rw [depth_queryFin]

theorem eval_verifySlot0Tree {r : ℕ} (hr : 2 ≤ r) (ℓ : Fin (2 ^ csC r))
    (i : Fin (csC r)) (X : BitString (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))) :
    (verifySlot0Tree hr ℓ i).eval X = verifyTribes r hr false (csAddr X i) (csSlot X ℓ i) := by
  simp only [verifySlot0Tree, DecisionTree.eval_bind, eval_queryFin]
  have hw : (fun u : Fin (csSlotWidth r) ↦ X (csCellIdx ℓ i u)) = csSlot X ℓ i := rfl
  simp only [hw]
  split_ifs with hall
  · simp only [DecisionTree.eval_map, eval_queryFin, verifyTribes]
    refine decide_eq_decide.mpr (forall_congr' fun j ↦ ?_)
    obtain ⟨u, hdec⟩ := Option.isSome_iff_exists.mp (hall j)
    simp only [hdec, Option.get_some, csAddr, Bool.not_eq_true']
  · simp only [DecisionTree.eval_leaf, verifyTribes]
    symm
    simp only [decide_eq_false_iff_not]
    intro hgood
    apply hall
    intro j
    have hj := hgood j
    cases hdec : decodeTribeZero j (zeroChunk (csSlot X ℓ i) j) with
    | none => simp [hdec] at hj
    | some u => simp

/-- Decision tree verifying that slot `(ℓ, i)` contains a valid `1`-certificate for `x_i`. -/
private def verifySlot1Tree {r : ℕ} (hr : 2 ≤ r) (ℓ : Fin (2 ^ csC r)) (i : Fin (csC r)) :
    DecisionTree (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))) Bool :=
  (queryFin (csB1 r + 1) fun u ↦
      csCellIdx ℓ i ⟨u.val, by
        have := csB1_lt_csSlotWidth hr
        have := u.isLt
        omega⟩).bind fun v ↦
    let head : BitString (csB1 r) := fun u ↦ v ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
    let pad : Bool := v ⟨csB1 r, Nat.lt_succ_self _⟩
    if h : bitsToNat head < r * r ∧ pad = false then
      (queryFin r fun u ↦ csAddrIdx i (finProdFinEquiv (⟨bitsToNat head, h.1⟩, u))).map fun bits ↦
        decide (∀ u : Fin r, bits u = true)
    else
      .leaf false

private theorem depth_verifySlot1Tree_le {r : ℕ} (hr : 2 ≤ r) (ℓ : Fin (2 ^ csC r))
    (i : Fin (csC r)) :
    (verifySlot1Tree hr ℓ i).depth ≤ csSlotWidth r + r * r := by
  unfold verifySlot1Tree
  have h1 : csB1 r + 1 ≤ csSlotWidth r := csB1_lt_csSlotWidth hr
  have h2 : r ≤ r * r := Nat.le_mul_self r
  refine (depth_bind_le _ _ (d := r * r) fun v ↦ ?_).trans ?_
  · dsimp only
    split_ifs
    · rw [DecisionTree.depth_map, depth_queryFin]; exact h2
    · simp
  · rw [depth_queryFin]; omega

private theorem eval_verifySlot1Tree {r : ℕ} (hr : 2 ≤ r) (ℓ : Fin (2 ^ csC r))
    (i : Fin (csC r)) (X : BitString (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))) :
    (verifySlot1Tree hr ℓ i).eval X = verifyTribes r hr true (csAddr X i) (csSlot X ℓ i) := by
  simp only [verifySlot1Tree, DecisionTree.eval_bind, eval_queryFin]
  have hhead : (fun u : Fin (csB1 r) ↦
      X (csCellIdx ℓ i ⟨u.val, by have := csB1_lt_csSlotWidth hr; have := u.isLt; omega⟩)) =
      oneHeader hr (csSlot X ℓ i) := rfl
  have hpad : X (csCellIdx ℓ i ⟨csB1 r, csB1_lt_csSlotWidth hr⟩) =
      csSlot X ℓ i ⟨csB1 r, csB1_lt_csSlotWidth hr⟩ := rfl
  split_ifs with h
  · simp only [DecisionTree.eval_map, eval_queryFin, verifyTribes]
    rw [hhead] at h
    refine decide_eq_decide.mpr ?_
    constructor
    · intro hall
      refine ⟨h.1, h.2, fun u ↦ ?_⟩
      simpa only [hhead, csAddr] using hall u
    · rintro ⟨_, _, hall⟩ u
      simpa only [hhead, csAddr] using hall u
  · simp only [DecisionTree.eval_leaf, verifyTribes]
    symm
    simp only [decide_eq_false_iff_not]
    rintro ⟨hj, hpf, _⟩
    exact h ⟨hhead.symm ▸ hj, hpad.symm ▸ hpf⟩

/-- Decision tree verifying all `c` slots of a candidate cheat-sheet cell `ℓ`. -/
def verifyCellTree {r : ℕ} (hr : 2 ≤ r) (ℓ : Fin (2 ^ csC r)) :
    DecisionTree (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))) Bool :=
  (DecisionTree.seqFin fun i : Fin (csC r) ↦
      if natToBits (csC r) ℓ.val i then verifySlot1Tree hr ℓ i else verifySlot0Tree hr ℓ i).map
    fun res ↦ decide (∀ i : Fin (csC r), res i = true)

theorem depth_verifyCellTree_le {r : ℕ} (hr : 2 ≤ r) (ℓ : Fin (2 ^ csC r)) :
    (verifyCellTree hr ℓ).depth ≤ csC r * (csSlotWidth r + r * r) := by
  unfold verifyCellTree
  rw [DecisionTree.depth_map]
  refine DecisionTree.depth_seqFin_le _ fun i ↦ ?_
  split_ifs
  · exact depth_verifySlot1Tree_le hr ℓ i
  · exact depth_verifySlot0Tree_le hr ℓ i

theorem eval_verifyCellTree {r : ℕ} (hr : 2 ≤ r) (ℓ : Fin (2 ^ csC r))
    (X : BitString (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))) :
    (verifyCellTree hr ℓ).eval X = true ↔
      csAddress (tribesParam r) X = ℓ ∧ cheatSheetTribes r hr X = true := by
  simp only [verifyCellTree, DecisionTree.eval_map, DecisionTree.eval_seqFin, decide_eq_true_eq]
  constructor
  · intro hall
    have hbit : ∀ i : Fin (csC r),
        tribesParam r (csAddr X i) = natToBits (csC r) ℓ.val i ∧
        verifyTribes r hr (natToBits (csC r) ℓ.val i) (csAddr X i) (csSlot X ℓ i) = true := by
      intro i
      have hi := hall i
      cases hb : natToBits (csC r) ℓ.val i with
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, eval_verifySlot0Tree] at hi
        exact ⟨tribesParam_eq_of_verifyTribes hr hi, hi⟩
      | true =>
        simp only [hb, ↓reduceIte, eval_verifySlot1Tree] at hi
        exact ⟨tribesParam_eq_of_verifyTribes hr hi, hi⟩
    have haddr : csAddress (tribesParam r) X = ℓ := by
      apply Fin.ext
      simp only [csAddress]
      have hfn : (fun i : Fin (csC r) ↦ tribesParam r (csAddr X i)) = natToBits (csC r) ℓ.val :=
        funext fun i ↦ (hbit i).1
      rw [hfn, bitsToNat_natToBits ℓ.isLt]
    refine ⟨haddr, ?_⟩
    simp only [cheatSheetTribes, cheatSheet, decide_eq_true_eq]
    intro i
    rw [haddr, (hbit i).1]
    exact (hbit i).2
  · rintro ⟨haddr, hcs⟩ i
    simp only [cheatSheetTribes, cheatSheet, decide_eq_true_eq] at hcs
    have hfn : natToBits (csC r) ℓ.val = fun j ↦ tribesParam r (csAddr X j) := by
      apply bitsToNat_injective
      rw [bitsToNat_natToBits ℓ.isLt]
      exact congrArg Fin.val haddr.symm
    have hbi : natToBits (csC r) ℓ.val i = tribesParam r (csAddr X i) := congrFun hfn i
    have hvi := hcs i
    rw [haddr] at hvi
    cases hb : natToBits (csC r) ℓ.val i with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, eval_verifySlot0Tree]
      rwa [← hbi, hb] at hvi
    | true =>
      simp only [↓reduceIte, eval_verifySlot1Tree]
      rwa [← hbi, hb] at hvi

/-- **Lemma `lem:D-cs-ub`**:
`D(f_CS) ≤ (2^c - 1)(b₁ + b₀ + 1) + c(r² b₀ + r²) = O(t log k + k log k log t)`. -/
theorem complexity_cheatSheetTribes_le {r : ℕ} (hr : 2 ≤ r) :
    DecisionTree.complexity (cheatSheetTribes r hr) ≤
      (2 ^ csC r - 1) * (csB1 r + csB0 r + 1) + csC r * (csSlotWidth r + r * r) := by
  classical
  have hpos : 0 < 2 ^ csC r := Nat.pos_of_ne_zero (by positivity)
  let ℓ₀ : Fin (2 ^ csC r) := ⟨0, hpos⟩
  let rest : List (Fin (2 ^ csC r)) := (List.finRange (2 ^ csC r)).tail
  have hcons : ℓ₀ :: rest = List.finRange (2 ^ csC r) := by
    cases h : List.finRange (2 ^ csC r) with
    | nil =>
      have := congrArg List.length h
      simp at this
    | cons a l =>
      have ha : a = ℓ₀ := by
        have hget : (List.finRange (2 ^ csC r))[0]'(by simp [hpos]) = a := by simp [h]
        simpa [ℓ₀] using hget.symm
      simp [rest, h, ha]
  let T : DecisionTree (Fin (csNumVars ((r * r) * r) (csC r) (csSlotWidth r))) Bool :=
    (tournamentTree hr ℓ₀ rest).bind fun ℓ ↦ verifyCellTree hr ℓ
  have hcomp : T.Computes (cheatSheetTribes r hr) := fun X ↦ by
    simp only [T, DecisionTree.eval_bind]
    cases hcs : cheatSheetTribes r hr X with
    | true =>
      have hmem : csAddress (tribesParam r) X ∈ ℓ₀ :: rest := by
        rw [hcons]; exact List.mem_finRange _
      rw [eval_tournamentTree_eq hr ℓ₀ rest hcs hmem]
      exact (eval_verifyCellTree hr _ X).mpr ⟨rfl, hcs⟩
    | false =>
      by_contra hne
      have ht := Bool.eq_true_of_not_eq_false hne
      have h2 := ((eval_verifyCellTree hr _ X).mp ht).2
      exact Bool.false_ne_true (hcs.symm.trans h2)
  have hlen : rest.length = 2 ^ csC r - 1 := by
    have := congrArg List.length hcons
    simp only [List.length_cons, List.length_finRange] at this
    omega
  have hdepth : T.depth ≤
      (2 ^ csC r - 1) * (csB1 r + csB0 r + 1) + csC r * (csSlotWidth r + r * r) := by
    refine (depth_bind_le _ _ (d := csC r * (csSlotWidth r + r * r))
      fun ℓ ↦ depth_verifyCellTree_le hr ℓ).trans ?_
    have h1 := depth_tournamentTree_le hr ℓ₀ rest
    rw [hlen] at h1
    omega
  exact (DecisionTree.complexity_le_depth hcomp).trans hdepth

/-! ### Restricted upper bound (`lem:D-cs-restricted-ub`, `thm:query-condensation`) -/

end CheatSheetTribes

end Papers.arxiv_2602_00754
