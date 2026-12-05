module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Heuristic Search for
   Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes", arXiv:2604.15307 (v1),
   https://arxiv.org/abs/2604.15307v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15307.BaseInvRank
public import Papers.arxiv_2604_15307.FloorSumParity

/-!
# Doubling-Tower Transpose Kernel Lifting for `(3, 12)` APM-LDPC Codes

Seed-kernel parity certificates and `Q \to 2 Q` kernel-lifting theorems propagating
`HasConstBlockKer` along a `2`-adic tower `Q_0 \to 2 Q_0 \to \cdots \to Q_0 \cdot 2^s = P` for
`(3, 12)` affine permutation matrix (APM) CSS codes, for Kenta Kasai, *Heuristic Search for
Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes* (`arXiv:2604.15307v1`), proved
under standard Lean axioms.

## Main declarations

* `checkSeed`, `seedCoeff`, `fastSeedCoeff`, `checkDoubleKills`, `checkDoublingTower`:
  decidable seed-kernel parity checks at moduli `q_s \in \{1, 2\}` and doubling-step elimination
  checks on the three nonzero zero-sum triples `(1,1,0)`, `(1,0,1)`, `(0,1,1)`.
* `hasConstBlockKer_of_tower`:
  propagates `HasConstBlockKer` from base quotient `Q_0` up to `P = Q_0 \cdot 2^s`.

## Source correspondence

* Section 7, Example 7.1 (`ub_en.tex` line 1421), Example 7.7 (`ub_en.tex` lines 1612--1617), and
  Table 1: exact parity-check matrix ranks `\mathrm{rank}(H_X) =`
  `\mathrm{rank}(H_Z) = 3 P - 2` across all `2`-adic lift sizes `P = Q_0 \cdot 2^s`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15307

open Matrix Finset

private lemma finProdFinEquiv_divNat {m n : ℕ} (p : Fin m × Fin n) :
    (finProdFinEquiv p).divNat = p.1 :=
  congrArg Prod.fst ((finProdFinEquiv_symm_apply (finProdFinEquiv p)).symm.trans
    (finProdFinEquiv.symm_apply_apply p))

private lemma finProdFinEquiv_modNat {m n : ℕ} (p : Fin m × Fin n) :
    (finProdFinEquiv p).modNat = p.2 :=
  congrArg Prod.snd ((finProdFinEquiv_symm_apply (finProdFinEquiv p)).symm.trans
    (finProdFinEquiv.symm_apply_apply p))

private lemma zmod2_add_eq_zero_iff : ∀ {a b : ZMod 2}, a + b = 0 ↔ a = b := by decide

/-! ### Doubling tower certificate definitions -/

/-- Decide whether bitmask `mask` encodes a codeword in `\mathrm{Ker}(H^{(q_s)})`. -/
@[expose] def checkSeed (qs : ℕ) (aF aFInv bF aG aGInv bG : Fin 6 → ℕ) (isZ : Bool)
    (mask : ℕ) : Bool :=
  decide (mask < 2 ^ (12 * qs)) &&
  (List.finRange 3).all fun i ↦ (List.finRange qs).all fun r ↦
    let par := (List.finRange 12).foldl (fun acc k ↦
      let p := (affEdgeParams qs aF aFInv bF aG aGInv bG isZ i k).1
      let t := affEval qs p.1 p.2 r.val
      xor acc (mask.testBit (k.val * qs + t))) false
    !par

/-- Half-lift parity coefficient `\alpha_i` (`Bool`) of a `q_s`-periodic seed `mask` at modulus
`Q \to 2 Q` (`i \in \mathrm{Fin}\,3`). -/
@[expose] def seedCoeff (Q qs : ℕ) (aF aFInv bF aG aGInv bG : Fin 6 → ℕ) (isZ : Bool)
    (mask : ℕ) (i : Fin 3) : Bool :=
  (List.finRange 12).foldl (fun acc1 k ↦
    (List.finRange Q).foldl (fun acc2 t ↦
      if mask.testBit (k.val * qs + t.val % qs) then
        let p := (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2
        xor acc2 (decide (Q ≤ affEval (2 * Q) p.1 p.2 t.val))
      else acc2) acc1) false

/-- Fast Euclidean parity evaluation of the half-lift coefficient `\alpha_i` (`Bool`) for a
`q_s`-periodic seed `mask` (`q_s \in \{1, 2\}`) at modulus `Q \to 2 Q`. -/
@[expose] def fastSeedCoeff (Q qs : ℕ) (aF aFInv bF aG aGInv bG : Fin 6 → ℕ) (isZ : Bool)
    (mask : ℕ) (i : Fin 3) : Bool :=
  (List.finRange 12).foldl (fun acc1 k ↦
    let p := (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2
    let bit :=
      if qs == 1 then
        if mask.testBit k.val then floorSumParity Q Q p.1 p.2 else false
      else
        let h := Q / 2
        let b0 := if mask.testBit (k.val * 2) then floorSumParity h Q (2 * p.1) p.2 else false
        let b1 := if mask.testBit (k.val * 2 + 1) then
          floorSumParity h Q (2 * p.1) (p.1 + p.2) else false
        xor b0 b1
    xor acc1 bit) false

/-- Decide whether the seed coefficients at modulus `Q` kill all three nonzero zero-sum triples
`(1,1,0), (1,0,1), (0,1,1)`. -/
@[expose] def checkDoubleKills (Q : ℕ) (aF aFInv bF aG aGInv bG : Fin 6 → ℕ) (isZ : Bool)
    (masks1 masks2 : List ℕ) : Bool :=
  let eqs1 := masks1.map fun m ↦
    (fastSeedCoeff Q 1 aF aFInv bF aG aGInv bG isZ m 0,
     fastSeedCoeff Q 1 aF aFInv bF aG aGInv bG isZ m 1,
     fastSeedCoeff Q 1 aF aFInv bF aG aGInv bG isZ m 2)
  let eqs2 := if Q % 2 = 0 then
    masks2.map fun m ↦
      (fastSeedCoeff Q 2 aF aFInv bF aG aGInv bG isZ m 0,
       fastSeedCoeff Q 2 aF aFInv bF aG aGInv bG isZ m 1,
       fastSeedCoeff Q 2 aF aFInv bF aG aGInv bG isZ m 2)
    else []
  let eqs := eqs1 ++ eqs2
  [(true, true, false), (true, false, true), (false, true, true)].all fun c ↦
    eqs.any fun α ↦
      xor (xor (c.1 && α.1) (c.2.1 && α.2.1)) (c.2.2 && α.2.2)

/-- Decidable check verifying seed kernels at `Q_s \in \{1, 2\}` and confirming that every
doubling step `Q_0 \cdot 2^t \to Q_0 \cdot 2^{t+1}` (`0 \le t < s`) kills all non-periodic
block-constant offsets. -/
@[expose] def checkDoublingTower (Q₀ s : ℕ) (aF aFInv bF aG aGInv bG : Fin 6 → ℕ) (isZ : Bool)
    (masks1 masks2 : List ℕ) : Bool :=
  (masks1.all (checkSeed 1 aF aFInv bF aG aGInv bG isZ)) &&
  (if s ≤ 1 && masks2.isEmpty then true
   else (decide (Q₀ % 2 = 0 ∨ 2 ≤ s)) &&
     masks2.all (checkSeed 2 aF aFInv bF aG aGInv bG isZ)) &&
  ((List.range s).all fun t ↦
    checkDoubleKills (Q₀ * 2 ^ t) aF aFInv bF aG aGInv bG isZ masks1 masks2)

/-! ### Arithmetic, XOR parity, and `Q → 2Q` kernel lifting -/

private lemma zmod_unit_mul_half {Q : ℕ} [NeZero Q] {a aInv : ℕ}
    (hinv : (a * aInv) % (2 * Q) = 1 % (2 * Q)) :
    (a : ZMod (2 * Q)) * (Q : ZMod (2 * Q)) = (Q : ZMod (2 * Q)) := by
  have hQ0 : 0 < Q := NeZero.pos Q
  have h1 : (a : ZMod (2 * Q)) * (aInv : ZMod (2 * Q)) = 1 := by
    rw [← Nat.cast_mul, ← ZMod.natCast_mod, hinv, ZMod.natCast_mod, Nat.cast_one]
  have hne : ((a : ZMod (2 * Q)) * (Q : ZMod (2 * Q))).val ≠ 0 := by
    intro hz
    have h0 : (a : ZMod (2 * Q)) * (Q : ZMod (2 * Q)) = 0 :=
      (ZMod.val_injective (2 * Q)) (by simpa using hz)
    have hq : (Q : ZMod (2 * Q)) = 0 := by
      calc (Q : ZMod (2 * Q)) = ((aInv : ZMod (2 * Q)) * a) * Q := by
            rw [mul_comm (aInv : ZMod (2 * Q)), h1, one_mul]
        _ = (aInv : ZMod (2 * Q)) * (a * Q) := by ring
        _ = 0 := by rw [h0, mul_zero]
    have hval := congrArg ZMod.val hq
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval
    omega
  have h2mul : (2 * ((a : ZMod (2 * Q)) * (Q : ZMod (2 * Q))).val) % (2 * Q) = 0 := by
    have h2z : (((2 : ℕ) : ZMod (2 * Q)) * ((a : ZMod (2 * Q)) * (Q : ZMod (2 * Q)))) = 0 := by
      calc (((2 : ℕ) : ZMod (2 * Q)) * ((a : ZMod (2 * Q)) * (Q : ZMod (2 * Q))))
          = (a : ZMod (2 * Q)) * ((2 * Q : ℕ) : ZMod (2 * Q)) := by push_cast; ring
        _ = 0 := by rw [ZMod.natCast_self, mul_zero]
    have hnat : ((2 * ((a : ZMod (2 * Q)) * (Q : ZMod (2 * Q))).val : ℕ) : ZMod (2 * Q)) = 0 := by
      simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using h2z
    have hvn := congrArg ZMod.val hnat
    rwa [ZMod.val_natCast, ZMod.val_zero] at hvn
  have hdvd : Q ∣ ((a : ZMod (2 * Q)) * (Q : ZMod (2 * Q))).val :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (Nat.dvd_of_mod_eq_zero h2mul)
  obtain ⟨k, hk⟩ := hdvd
  have hlt := ZMod.val_lt ((a : ZMod (2 * Q)) * (Q : ZMod (2 * Q)))
  have hk1 : k = 1 := by
    have hk0 : k ≠ 0 := fun h ↦ hne (by rw [hk, h, mul_zero])
    have hmul : Q * k < Q * 2 := by rw [← hk, mul_comm Q 2]; exact hlt
    have hk2 : k < 2 := Nat.lt_of_mul_lt_mul_left hmul
    omega
  apply ZMod.val_injective
  rw [hk, hk1, mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma affEval_add_half {Q : ℕ} [NeZero Q] {a aInv b : ℕ}
    (hinv : (a * aInv) % (2 * Q) = 1 % (2 * Q)) (t : Fin Q) :
    let r₁ := affEval (2 * Q) a b t.val
    let r₂ := affEval (2 * Q) a b (t.val + Q)
    (r₁ < Q ∧ r₂ = r₁ + Q) ∨ (Q ≤ r₁ ∧ r₁ = r₂ + Q) := by
  have hQ : 0 < Q := NeZero.pos Q
  have hmul := zmod_unit_mul_half hinv
  have hz : ((affEval (2 * Q) a b (t.val + Q) : ℕ) : ZMod (2 * Q)) =
      (affEval (2 * Q) a b t.val : ZMod (2 * Q)) + (Q : ZMod (2 * Q)) := by
    rw [affEval_def, affEval_def, ZMod.natCast_mod, ZMod.natCast_mod]
    push_cast
    rw [mul_add, hmul]
    ring
  have hval := congrArg ZMod.val hz
  have hr1lt : affEval (2 * Q) a b t.val < 2 * Q := Nat.mod_lt _ (by omega)
  have hr2lt : affEval (2 * Q) a b (t.val + Q) < 2 * Q := Nat.mod_lt _ (by omega)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr2lt, ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt hr1lt, Nat.mod_eq_of_lt (by omega : Q < 2 * Q)] at hval
  by_cases hlt : affEval (2 * Q) a b t.val < Q
  · left
    refine ⟨hlt, ?_⟩
    rw [hval, Nat.mod_eq_of_lt (by omega)]
  · right
    have hge : Q ≤ affEval (2 * Q) a b t.val := by omega
    refine ⟨hge, ?_⟩
    have heq : (affEval (2 * Q) a b t.val + Q) % (2 * Q) =
        affEval (2 * Q) a b t.val + Q - 2 * Q := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hval, heq]
    omega

private lemma affEdgeParams_inv {P : ℕ}
    (aF aFInv bF aG aGInv bG : Fin 6 → ℕ)
    (hinvF : ∀ u : Fin 6, (aF u * aFInv u) % P = 1 % P)
    (hinvG : ∀ u : Fin 6, (aG u * aGInv u) % P = 1 % P)
    (isZ : Bool) (i : Fin 3) (k : Fin 12) :
    (∃ a₁Inv, ((affEdgeParams P aF aFInv bF aG aGInv bG isZ i k).1.1 * a₁Inv) % P = 1 % P) ∧
    (∃ a₂Inv, ((affEdgeParams P aF aFInv bF aG aGInv bG isZ i k).2.1 * a₂Inv) % P = 1 % P) := by
  have hm : ∀ x y : ℕ, (x * y) % P = 1 % P → (x % P * y) % P = 1 % P := fun x y h ↦ by
    rwa [Nat.mod_mul_mod]
  have hm' : ∀ x y : ℕ, (x * y) % P = 1 % P → (y % P * x) % P = 1 % P := fun x y h ↦ by
    rwa [Nat.mod_mul_mod, mul_comm]
  rw [affEdgeParams_def]
  cases isZ
  · simp only [Bool.not_false, ↓reduceIte]
    by_cases hk : k.val < 6
    · simp only [hk, ↓reduceIte]
      exact ⟨⟨_, hm _ _ (hinvF _)⟩, ⟨_, hm' _ _ (hinvF _)⟩⟩
    · simp only [hk, ↓reduceIte]
      exact ⟨⟨_, hm _ _ (hinvG _)⟩, ⟨_, hm' _ _ (hinvG _)⟩⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hk : k.val < 6
    · simp only [hk, ↓reduceIte]
      exact ⟨⟨_, hm' _ _ (hinvG _)⟩, ⟨_, hm _ _ (hinvG _)⟩⟩
    · simp only [hk, ↓reduceIte]
      exact ⟨⟨_, hm' _ _ (hinvF _)⟩, ⟨_, hm _ _ (hinvF _)⟩⟩

private lemma zmod2_sum_xor {n : ℕ} (f : Fin n → Bool) :
    (∑ i : Fin n, if f i then (1 : ZMod 2) else 0) =
      if (List.finRange n).foldl (fun acc i ↦ xor acc (f i)) false then 1 else 0 := by
  have h1 : ∀ l : List (Fin n), ∀ init : Bool,
      (if l.foldl (fun acc i ↦ xor acc (f i)) init then (1 : ZMod 2) else 0) =
        (if init then 1 else 0) + (l.map fun i ↦ if f i then (1 : ZMod 2) else 0).sum := by
    intro l
    induction l with
    | nil => intro init; cases init <;> simp
    | cons a t ih =>
      intro init
      rw [List.foldl_cons, List.map_cons, List.sum_cons, ih (xor init (f a))]
      have hxor : (if xor init (f a) then (1 : ZMod 2) else 0) =
          (if init then 1 else 0) + (if f a then 1 else 0) := by
        cases init <;> cases f a <;> decide
      rw [hxor, add_assoc]
  have hs := h1 (List.finRange n) false
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hs
  rw [← List.sum_toFinset _ (List.nodup_finRange n),
    show (List.finRange n).toFinset = Finset.univ from by ext x; simp] at hs
  exact hs.symm

private lemma zmod2_double_xor {Q n : ℕ} (f : Fin n → Fin Q → Bool) :
    (∑ i : Fin n, ∑ t : Fin Q, if f i t then (1 : ZMod 2) else 0) =
      if (List.finRange n).foldl (fun acc1 i ↦
        (List.finRange Q).foldl (fun acc2 t ↦
          if f i t then xor acc2 true else acc2) acc1) false then 1 else 0 := by
  have hinner : ∀ l1 : List (Fin n), ∀ init : Bool,
      (if l1.foldl (fun acc1 i ↦ (List.finRange Q).foldl (fun acc2 t ↦
        if f i t then xor acc2 true else acc2) acc1) init then (1 : ZMod 2) else 0) =
      (if init then 1 else 0) +
        (l1.map fun i ↦ ∑ t : Fin Q, if f i t then (1 : ZMod 2) else 0).sum := by
    intro l1
    induction l1 with
    | nil => intro init; cases init <;> simp
    | cons a t ih =>
      intro init
      rw [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      have h2 : ∀ l2 : List (Fin Q), ∀ init2 : Bool,
          (if l2.foldl (fun acc2 x ↦ if f a x then xor acc2 true else acc2) init2
            then (1 : ZMod 2) else 0) =
          (if init2 then 1 else 0) + (l2.map fun x ↦ if f a x then (1 : ZMod 2) else 0).sum := by
        intro l2
        induction l2 with
        | nil => intro init2; cases init2 <;> simp
        | cons x xs ih2 =>
          intro init2
          rw [List.foldl_cons, List.map_cons, List.sum_cons]
          by_cases hfx : f a x = true
          · rw [ite_eq_left hfx, ih2 (xor init2 true), ite_eq_left hfx]
            have hx : (if xor init2 true then (1 : ZMod 2) else 0) =
                (if init2 then 1 else 0) + 1 := by cases init2 <;> decide
            rw [hx, add_assoc]
          · rw [ite_eq_right hfx, ih2 init2, ite_eq_right hfx, zero_add]
      rw [h2 (List.finRange Q) init, ← List.sum_toFinset _ (List.nodup_finRange Q),
        show (List.finRange Q).toFinset = Finset.univ from by ext x; simp,
        add_assoc]
  have hs := hinner (List.finRange n) false
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hs
  rw [← List.sum_toFinset _ (List.nodup_finRange n),
    show (List.finRange n).toFinset = Finset.univ from by ext x; simp] at hs
  exact hs.symm

private lemma le_affEval_two_mul_iff (Q a b t : ℕ) (hQ : 0 < Q) :
    Q ≤ affEval (2 * Q) a b t ↔ ((a * t + b) / Q) % 2 = 1 := by
  rw [affEval_def]
  set x := a * t + b
  have hdiv : x = Q * (x / Q) + x % Q := (Nat.div_add_mod x Q).symm
  have hmod_lt : x % Q < Q := Nat.mod_lt x hQ
  rcases Nat.mod_two_eq_zero_or_one (x / Q) with h0 | h1
  · have h2m : x / Q = 2 * (x / Q / 2) := by omega
    have hrem : x % (2 * Q) = x % Q := by
      conv_lhs =>
        rw [hdiv, h2m, show Q * (2 * (x / Q / 2)) + x % Q = (2 * Q) * (x / Q / 2) + x % Q by ring,
          Nat.mul_add_mod (2 * Q)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hrem, h0]
    omega
  · have h2m : x / Q = 2 * (x / Q / 2) + 1 := by omega
    have hrem : x % (2 * Q) = Q + x % Q := by
      conv_lhs =>
        rw [hdiv, h2m, show Q * (2 * (x / Q / 2) + 1) + x % Q =
          (2 * Q) * (x / Q / 2) + (Q + x % Q) by ring, Nat.mul_add_mod (2 * Q)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hrem, h1]
    omega

private lemma fastSeedCoeff_eq_seedCoeff {Q qs : ℕ} (hQ : 0 < Q)
    (hq : qs = 1 ∨ (qs = 2 ∧ Q % 2 = 0))
    (aF aFInv bF aG aGInv bG : Fin 6 → ℕ) (isZ : Bool) (mask : ℕ) (i : Fin 3) :
    fastSeedCoeff Q qs aF aFInv bF aG aGInv bG isZ mask i =
      seedCoeff Q qs aF aFInv bF aG aGInv bG isZ mask i := by
  have hbit_eq : ∀ b₁ b₂ : Bool,
      ((if b₁ then (1 : ZMod 2) else 0) = (if b₂ then (1 : ZMod 2) else 0)) → b₁ = b₂ := by
    decide
  apply hbit_eq
  have hfast :
      (if fastSeedCoeff Q qs aF aFInv bF aG aGInv bG isZ mask i then (1 : ZMod 2) else 0) =
      ∑ k : Fin 12,
        let p := (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2
        let bit :=
          if qs == 1 then
            if mask.testBit k.val then floorSumParity Q Q p.1 p.2 else false
          else
            let h := Q / 2
            let b0 := if mask.testBit (k.val * 2) then floorSumParity h Q (2 * p.1) p.2
              else false
            let b1 := if mask.testBit (k.val * 2 + 1) then
              floorSumParity h Q (2 * p.1) (p.1 + p.2) else false
            xor b0 b1
        if bit then (1 : ZMod 2) else 0 := by
    exact (zmod2_sum_xor _).symm
  have hseed :
      (if seedCoeff Q qs aF aFInv bF aG aGInv bG isZ mask i then (1 : ZMod 2) else 0) =
      ∑ k : Fin 12, ∑ t : Fin Q,
        if mask.testBit (k.val * qs + t.val % qs) &&
            decide (Q ≤ affEval (2 * Q)
              (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.1
              (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.2 t.val)
        then (1 : ZMod 2) else 0 := by
    rw [zmod2_double_xor]
    congr 1
    have hstep_b : (fun acc1 (k : Fin 12) ↦ (List.finRange Q).foldl (fun acc2 t ↦
        if mask.testBit (k.val * qs + t.val % qs) && decide (Q ≤ affEval (2 * Q)
          (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.1
          (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.2 t.val)
        then xor acc2 true else acc2) acc1) =
      fun acc1 k ↦ (List.finRange Q).foldl (fun acc2 t ↦
        if mask.testBit (k.val * qs + t.val % qs) then xor acc2 (decide (Q ≤ affEval (2 * Q)
          (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.1
          (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.2 t.val))
        else acc2) acc1 := by
      funext acc1 k
      congr 2; funext acc2 t
      cases mask.testBit (k.val * qs + t.val % qs) <;>
        cases decide (Q ≤ affEval (2 * Q)
          (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.1
          (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.2 t.val) <;> simp
    rw [seedCoeff, hstep_b]
  rw [hfast, hseed]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set p := (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2
  rcases hq with rfl | ⟨rfl, hQ2⟩
  · simp only [beq_self_eq_true, ↓reduceIte, mul_one, Nat.mod_one, add_zero]
    by_cases hm : mask.testBit k.val = true
    · simp only [hm, ↓reduceIte, Bool.true_and, floorSumParity_zmod2 Q Q p.1 p.2 hQ]
      refine Finset.sum_congr rfl fun t _ ↦ if_congr ?_ rfl rfl
      rw [decide_eq_true_eq, le_affEval_two_mul_iff Q p.1 p.2 t.val hQ]
    · simp [hm]
  · simp only [show ((2 : ℕ) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    set h := Q / 2
    have hQeq : Q = 2 * h := by omega
    have hxor : ∀ a b : Bool,
        (if xor a b then (1 : ZMod 2) else 0) =
          (if a then 1 else 0) + (if b then 1 else 0) := by
      intro a b; cases a <;> cases b <;> decide
    rw [hxor]
    have hb0 : (if (if mask.testBit (k.val * 2) then floorSumParity h Q (2 * p.1) p.2 else false)
        then (1 : ZMod 2) else 0) =
        ∑ s : Fin h, if mask.testBit (k.val * 2) &&
            decide (Q ≤ affEval (2 * Q) p.1 p.2 (2 * s.val))
          then (1 : ZMod 2) else 0 := by
      by_cases hm0 : mask.testBit (k.val * 2) = true
      · simp only [hm0, ↓reduceIte, Bool.true_and, floorSumParity_zmod2 h Q (2 * p.1) p.2 hQ]
        refine Finset.sum_congr rfl fun s _ ↦ if_congr ?_ rfl rfl
        rw [decide_eq_true_eq, le_affEval_two_mul_iff Q p.1 p.2 (2 * s.val) hQ,
          show 2 * p.1 * s.val + p.2 = p.1 * (2 * s.val) + p.2 by ring]
      · simp [hm0]
    have hb1 : (if (if mask.testBit (k.val * 2 + 1) then
          floorSumParity h Q (2 * p.1) (p.1 + p.2) else false) then (1 : ZMod 2) else 0) =
        ∑ s : Fin h, if mask.testBit (k.val * 2 + 1) &&
            decide (Q ≤ affEval (2 * Q) p.1 p.2 (2 * s.val + 1))
          then (1 : ZMod 2) else 0 := by
      by_cases hm1 : mask.testBit (k.val * 2 + 1) = true
      · simp only [hm1, ↓reduceIte, Bool.true_and,
          floorSumParity_zmod2 h Q (2 * p.1) (p.1 + p.2) hQ]
        refine Finset.sum_congr rfl fun s _ ↦ if_congr ?_ rfl rfl
        rw [decide_eq_true_eq, le_affEval_two_mul_iff Q p.1 p.2 (2 * s.val + 1) hQ,
          show 2 * p.1 * s.val + (p.1 + p.2) = p.1 * (2 * s.val + 1) + p.2 by ring]
      · simp [hm1]
    rw [hb0, hb1, ← Finset.sum_add_distrib]
    let e2 : Fin h × Fin 2 ≃ Fin Q :=
      { toFun := fun sr ↦ ⟨2 * sr.1.val + sr.2.val, by omega⟩
        invFun := fun t ↦ (⟨t.val / 2, by omega⟩, ⟨t.val % 2, Nat.mod_lt _ (by decide)⟩)
        left_inv := fun ⟨s, r⟩ ↦ Prod.ext (Fin.ext (by dsimp only; omega))
          (Fin.ext (by dsimp only; omega))
        right_inv := fun t ↦ Fin.ext (by dsimp only; omega) }
    rw [← e2.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fin.sum_univ_two]
    dsimp only [e2, Equiv.coe_fn_mk]
    simp only [Fin.val_zero, Fin.val_one, add_zero,
      show ∀ n : ℕ, (2 * n) % 2 = 0 from fun n ↦ by omega,
      show ∀ n : ℕ, (2 * n + 1) % 2 = 1 from fun n ↦ by omega]

private lemma hasConstBlockKer_double {Q : ℕ} [NeZero Q]
    (B2 : AffineAPMFamily 6 (2 * Q)) (BQ : AffineAPMFamily 6 Q)
    (aF aFInv bF aG aGInv bG : Fin 6 → ℕ)
    (hspec2 : ∀ u : Fin 6, (B2.aF (u.val : ZMod 6) : ZMod (2 * Q)) = (aF u : ZMod (2 * Q)) ∧
      B2.bF (u.val : ZMod 6) = (bF u : ZMod (2 * Q)) ∧
      (B2.aG (u.val : ZMod 6) : ZMod (2 * Q)) = (aG u : ZMod (2 * Q)) ∧
      B2.bG (u.val : ZMod 6) = (bG u : ZMod (2 * Q)))
    (hspecQ : ∀ u : Fin 6, (BQ.aF (u.val : ZMod 6) : ZMod Q) = (aF u : ZMod Q) ∧
      BQ.bF (u.val : ZMod 6) = (bF u : ZMod Q) ∧
      (BQ.aG (u.val : ZMod 6) : ZMod Q) = (aG u : ZMod Q) ∧
      BQ.bG (u.val : ZMod 6) = (bG u : ZMod Q))
    (hinvF2 : ∀ u : Fin 6, (aF u * aFInv u) % (2 * Q) = 1 % (2 * Q))
    (hinvG2 : ∀ u : Fin 6, (aG u * aGInv u) % (2 * Q) = 1 % (2 * Q))
    (hinvFQ : ∀ u : Fin 6, (aF u * aFInv u) % Q = 1 % Q)
    (hinvGQ : ∀ u : Fin 6, (aG u * aGInv u) % Q = 1 % Q)
    (isZ : Bool) (masks1 masks2 : List ℕ)
    (hKerQ : HasConstBlockKer (if isZ then
      (BQ.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
    else (BQ.toAPMFamily.toCSSDecomposition 3 (by decide)).HX))
    (hm1 : ∀ m ∈ masks1, checkSeed 1 aF aFInv bF aG aGInv bG isZ m = true)
    (hm2 : ∀ m ∈ masks2, checkSeed 2 aF aFInv bF aG aGInv bG isZ m = true)
    (hkills : checkDoubleKills Q aF aFInv bF aG aGInv bG isZ masks1 masks2 = true) :
    HasConstBlockKer (if isZ then
      (B2.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
    else (B2.toAPMFamily.toCSSDecomposition 3 (by decide)).HX) := by
  have hQ : 0 < Q := NeZero.pos Q
  let H2 := if isZ then (B2.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
    else (B2.toAPMFamily.toCSSDecomposition 3 (by decide)).HX
  let HQ := if isZ then (BQ.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
    else (BQ.toAPMFamily.toCSSDecomposition 3 (by decide)).HX
  rw [hasConstBlockKer_iff]
  intro v hv
  let vSum : Fin (3 * Q) → ZMod 2 := fun idx ↦
    v (activeRowEquiv 3 (2 * Q) (idx.divNat, ⟨idx.modNat.val, by omega⟩)) +
    v (activeRowEquiv 3 (2 * Q) (idx.divNat, ⟨idx.modNat.val + Q, by omega⟩))
  have hvSum_ker : HQᵀ *ᵥ vSum = 0 := by
    ext col
    obtain ⟨⟨k, t⟩, rfl⟩ := (finProdFinEquiv (m := 2 * 6) (n := Q)).surjective col
    rw [mulVec_transpose_aff6_apply BQ aF aFInv bF aG aGInv bG hspecQ hinvFQ hinvGQ isZ _ k t,
      Pi.zero_apply]
    have hlo := congrFun hv (finProdFinEquiv (k, ⟨t.val, by omega⟩))
    have hhi := congrFun hv (finProdFinEquiv (k, ⟨t.val + Q, by omega⟩))
    rw [mulVec_transpose_aff6_apply B2 aF aFInv bF aG aGInv bG hspec2 hinvF2 hinvG2 isZ _ k]
      at hlo hhi
    simp only [Pi.zero_apply] at hlo hhi
    have hsum0 := congrArg₂ (· + ·) hlo hhi
    rw [add_zero, ← Finset.sum_add_distrib] at hsum0
    rw [← hsum0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let p2 := (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2
    let pQ := (affEdgeParams Q aF aFInv bF aG aGInv bG isZ i k).2
    obtain ⟨a2Inv, ha2Inv⟩ := affEdgeParams_inv aF aFInv bF aG aGInv bG hinvF2 hinvG2 isZ i k |>.2
    have hhalf := affEval_add_half (b := p2.2) ha2Inv t
    have hmod := (affEdgeParams_mod_dvd (dvd_mul_left Q 2)
      aF aFInv bF aG aGInv bG isZ i k t.val).2
    rw [Nat.mod_eq_of_lt t.isLt] at hmod
    change vSum (activeRowEquiv 3 Q (i, ⟨affEval Q pQ.1 pQ.2 t.val, _⟩)) =
      v (activeRowEquiv 3 (2 * Q) (i, ⟨affEval (2 * Q) p2.1 p2.2 t.val, _⟩)) +
      v (activeRowEquiv 3 (2 * Q) (i, ⟨affEval (2 * Q) p2.1 p2.2 (t.val + Q), _⟩))
    simp only [vSum, activeRowEquiv_apply, finProdFinEquiv_divNat, finProdFinEquiv_modNat]
    dsimp only [p2, pQ] at hhalf hmod ⊢
    rcases hhalf with ⟨hlt, heq⟩ | ⟨hge, heq⟩
    · have hmq : affEval Q (affEdgeParams Q aF aFInv bF aG aGInv bG isZ i k).2.1
          (affEdgeParams Q aF aFInv bF aG aGInv bG isZ i k).2.2 t.val =
          affEval (2 * Q) (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.1
          (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.2 t.val := by
        rw [← hmod, Nat.mod_eq_of_lt hlt]
      exact congrArg₂ (· + ·)
        (congrArg v (congrArg finProdFinEquiv (Prod.ext rfl (Fin.ext hmq))))
        (congrArg v (congrArg finProdFinEquiv (Prod.ext rfl (Fin.ext (by
          dsimp only; rw [hmq, heq])))))
    · have hdiv1 : affEval (2 * Q) (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.1
          (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.2 t.val < 2 * Q :=
        Nat.mod_lt _ (by omega : 0 < 2 * Q)
      have hr2lt : affEval (2 * Q) (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.1
          (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.2 (t.val + Q) < Q := by omega
      have hmq : affEval Q (affEdgeParams Q aF aFInv bF aG aGInv bG isZ i k).2.1
          (affEdgeParams Q aF aFInv bF aG aGInv bG isZ i k).2.2 t.val =
          affEval (2 * Q) (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.1
          (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.2 (t.val + Q) := by
        rw [← hmod, heq, Nat.add_mod_right, Nat.mod_eq_of_lt hr2lt]
      rw [add_comm (v (finProdFinEquiv (i, _)))]
      exact congrArg₂ (· + ·)
        (congrArg v (congrArg finProdFinEquiv (Prod.ext rfl (Fin.ext (by
          dsimp only; rw [hmq, heq])))))
        (congrArg v (congrArg finProdFinEquiv (Prod.ext rfl (Fin.ext hmq))))
  obtain ⟨wSum, hwSum_zero, hwSum_eq⟩ := (hasConstBlockKer_iff _).mp hKerQ vSum hvSum_ker
  have hkill_seed : ∀ (qs : ℕ) [NeZero qs], qs ∣ Q → ∀ m,
      checkSeed qs aF aFInv bF aG aGInv bG isZ m = true →
      ∑ i : Fin 3, wSum i *
        (if seedCoeff Q qs aF aFInv bF aG aGInv bG isZ m i then 1 else 0) = 0 := by
    intro qs _ hqsdvd m hm
    let z : Fin (2 * 6 * (2 * Q)) → ZMod 2 := fun vtx ↦
      if vtx.modNat.val < Q ∧ m.testBit (vtx.divNat.val * qs + vtx.modNat.val % qs)
      then 1 else 0
    have hdot0 : dotProduct (H2 *ᵥ z) v = 0 := by
      rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, hv, dotProduct_zero]
    have hhalf_eq : ∀ (i : Fin 3) (r : Fin Q),
        (H2 *ᵥ z) (activeRowEquiv 3 (2 * Q) (i, ⟨r.val, by omega⟩)) =
          (H2 *ᵥ z) (activeRowEquiv 3 (2 * Q) (i, ⟨r.val + Q, by omega⟩)) := fun i r ↦ by
      rw [← zmod2_add_eq_zero_iff]
      rw [mulVec_aff6_apply B2 aF aFInv bF aG aGInv bG hspec2 hinvF2 hinvG2 isZ z i,
        mulVec_aff6_apply B2 aF aFInv bF aG aGInv bG hspec2 hinvF2 hinvG2 isZ z i,
        ← Finset.sum_add_distrib]
      have hterm : (∑ k : Fin 12,
          (z (finProdFinEquiv (k, ⟨affEval (2 * Q)
            (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).1.1
            (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).1.2 r.val,
            Nat.mod_lt _ (by omega)⟩)) +
           z (finProdFinEquiv (k, ⟨affEval (2 * Q)
            (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).1.1
            (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).1.2 (r.val + Q),
            Nat.mod_lt _ (by omega)⟩)))) =
          ∑ k : Fin 12,
            if m.testBit (k.val * qs + affEval qs
              (affEdgeParams qs aF aFInv bF aG aGInv bG isZ i k).1.1
              (affEdgeParams qs aF aFInv bF aG aGInv bG isZ i k).1.2 (r.val % qs))
            then (1 : ZMod 2) else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        let p2 := (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).1
        let pqs := (affEdgeParams qs aF aFInv bF aG aGInv bG isZ i k).1
        obtain ⟨a1Inv, ha1Inv⟩ := affEdgeParams_inv aF aFInv bF aG aGInv bG
          hinvF2 hinvG2 isZ i k |>.1
        have hhalf := affEval_add_half (b := p2.2) ha1Inv r
        have hdvd2Q : qs ∣ 2 * Q := dvd_trans hqsdvd (dvd_mul_left Q 2)
        have hmod := (affEdgeParams_mod_dvd hdvd2Q
          aF aFInv bF aG aGInv bG isZ i k r.val).1
        dsimp only [z]
        rw [finProdFinEquiv_divNat, finProdFinEquiv_modNat,
          finProdFinEquiv_divNat, finProdFinEquiv_modNat]
        dsimp only
        dsimp only [p2, pqs] at hhalf hmod ⊢
        rcases hhalf with ⟨hlt, heq⟩ | ⟨hge, heq⟩
        · have hne : ¬ (affEval (2 * Q) (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).1.1
              (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).1.2 (r.val + Q) < Q) := by
            omega
          rw [hmod]
          by_cases hmbit : m.testBit (k.val * qs + affEval qs
              (affEdgeParams qs aF aFInv bF aG aGInv bG isZ i k).1.1
              (affEdgeParams qs aF aFInv bF aG aGInv bG isZ i k).1.2 (r.val % qs)) = true
          · rw [ite_eq_left ⟨hlt, hmbit⟩, ite_eq_right fun h ↦ hne h.1, add_zero,
              ite_eq_left hmbit]
          · rw [ite_eq_right fun h ↦ hmbit h.2, ite_eq_right fun h ↦ hne h.1, add_zero,
              ite_eq_right hmbit]
        · have hdiv1 : affEval (2 * Q) (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).1.1
              (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).1.2 r.val < 2 * Q :=
            Nat.mod_lt _ (by omega : 0 < 2 * Q)
          have ht2 : affEval (2 * Q) (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).1.1
              (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).1.2 (r.val + Q) < Q := by
            omega
          have hne : ¬ (affEval (2 * Q) (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).1.1
              (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).1.2 r.val < Q) := by omega
          have hmq : affEval (2 * Q) (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).1.1
              (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).1.2 (r.val + Q) % qs =
              affEval qs (affEdgeParams qs aF aFInv bF aG aGInv bG isZ i k).1.1
              (affEdgeParams qs aF aFInv bF aG aGInv bG isZ i k).1.2 (r.val % qs) := by
            rw [← hmod, heq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hqsdvd, add_zero, Nat.mod_mod]
          rw [ite_eq_right fun h ↦ hne h.1, zero_add, hmq]
          by_cases hmbit : m.testBit (k.val * qs + affEval qs
              (affEdgeParams qs aF aFInv bF aG aGInv bG isZ i k).1.1
              (affEdgeParams qs aF aFInv bF aG aGInv bG isZ i k).1.2 (r.val % qs)) = true
          · rw [ite_eq_left ⟨ht2, hmbit⟩, ite_eq_left hmbit]
          · rw [ite_eq_right fun h ↦ hmbit h.2, ite_eq_right hmbit]
      rw [hterm, zmod2_sum_xor]
      simp only [checkSeed, Bool.and_eq_true] at hm
      let rq : Fin qs := ⟨r.val % qs, Nat.mod_lt _ (NeZero.pos qs)⟩
      have hrqs := List.all_eq_true.mp (List.all_eq_true.mp hm.2
        i (List.mem_finRange _)) rq (List.mem_finRange _)
      dsimp only [rq] at hrqs
      have hpar : (List.finRange 12).foldl (fun acc k ↦
          xor acc (m.testBit (k.val * qs + affEval qs
            (affEdgeParams qs aF aFInv bF aG aGInv bG isZ i k).1.1
            (affEdgeParams qs aF aFInv bF aG aGInv bG isZ i k).1.2 (r.val % qs)))) false =
          false := by
        cases hc : (List.finRange 12).foldl (fun acc k ↦
            xor acc (m.testBit (k.val * qs + affEval qs
              (affEdgeParams qs aF aFInv bF aG aGInv bG isZ i k).1.1
              (affEdgeParams qs aF aFInv bF aG aGInv bG isZ i k).1.2 (r.val % qs)))) false with
        | false => rfl
        | true => simp [hc] at hrqs
      rw [hpar]
      rfl
    have hsum_hi : ∀ i : Fin 3,
        (∑ r : Fin Q, (H2 *ᵥ z) (activeRowEquiv 3 (2 * Q) (i, ⟨r.val + Q, by omega⟩))) =
          if seedCoeff Q qs aF aFInv bF aG aGInv bG isZ m i then 1 else 0 := fun i ↦ by
      have hrw : ∀ r : Fin Q,
          (H2 *ᵥ z) (activeRowEquiv 3 (2 * Q) (i, ⟨r.val + Q, by omega⟩)) =
            ∑ k : Fin 12,
              let p := (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).1
              z (finProdFinEquiv (k, ⟨affEval (2 * Q) p.1 p.2 (r.val + Q),
                Nat.mod_lt _ (by omega)⟩)) := fun r ↦
        mulVec_aff6_apply B2 aF aFInv bF aG aGInv bG hspec2 hinvF2 hinvG2 isZ z i
          ⟨r.val + Q, by omega⟩
      simp_rw [hrw]
      rw [Finset.sum_comm]
      have hblock : ∀ k : Fin 12,
          (∑ r : Fin Q, z (finProdFinEquiv (k, ⟨affEval (2 * Q)
            (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).1.1
            (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).1.2 (r.val + Q),
            Nat.mod_lt _ (by omega)⟩))) =
          ∑ t : Fin Q,
            if m.testBit (k.val * qs + t.val % qs) &&
                decide (Q ≤ affEval (2 * Q)
                  (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.1
                  (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.2 t.val)
            then (1 : ZMod 2) else 0 := fun k ↦ by
        let p1 := (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).1
        let p2 := (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2
        let f (r : Fin Q) (t : Fin Q) : ZMod 2 :=
          if r.val + Q = affEval (2 * Q) p2.1 p2.2 t.val then
            if m.testBit (k.val * qs + t.val % qs) then 1 else 0
          else 0
        have heq_l : (∑ r : Fin Q, ∑ t : Fin Q, f r t) =
            ∑ r : Fin Q, z (finProdFinEquiv (k, ⟨affEval (2 * Q) p1.1 p1.2 (r.val + Q),
              Nat.mod_lt _ (by omega)⟩)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          let r' : Fin (2 * Q) := ⟨r.val + Q, by omega⟩
          let t0Val := affEval (2 * Q) p1.1 p1.2 r'.val
          have hchk_var : ∀ t : Fin Q,
              (r'.val = affEval (2 * Q) p2.1 p2.2 t.val) ↔ t.val = t0Val := fun t ↦ by
            let t' : Fin (2 * Q) := ⟨t.val, by omega⟩
            have h1 := (hmat_entry_iff_chk B2 aF aFInv bF aG aGInv bG hspec2 hinvF2 hinvG2 isZ
              (activeRowEquiv 3 (2 * Q) (i, r')) (finProdFinEquiv (k, t'))).symm
            have h2 := (hmat_entry_iff_var B2 aF aFInv bF aG aGInv bG hspec2 hinvF2 hinvG2 isZ
              (activeRowEquiv 3 (2 * Q) (i, r')) (finProdFinEquiv (k, t'))).symm
            simp only [activeRowEquiv_apply, finProdFinEquiv_divNat,
              finProdFinEquiv_modNat] at h1 h2
            exact h1.trans h2.symm
          dsimp only [z]
          rw [finProdFinEquiv_divNat, finProdFinEquiv_modNat]
          by_cases hlt : t0Val < Q
          · let t₀ : Fin Q := ⟨t0Val, hlt⟩
            rw [Finset.sum_eq_single t₀ (fun t _ ht ↦ ite_eq_right fun he ↦
                ht (Fin.ext ((hchk_var t).mp he)))
              (fun h ↦ False.elim (h (Finset.mem_univ _)))]
            have ht0 : r.val + Q = affEval (2 * Q) p2.1 p2.2
                (affEval (2 * Q) p1.1 p1.2 (r.val + Q)) := (hchk_var t₀).mpr rfl
            dsimp only [f, r', t₀, t0Val]
            rw [ite_eq_left ht0]
            by_cases hmbit : m.testBit (k.val * qs +
                (affEval (2 * Q) p1.1 p1.2 (r.val + Q)) % qs) = true
            · rw [ite_eq_left hmbit, ite_eq_left ⟨hlt, hmbit⟩]
            · rw [ite_eq_right hmbit, ite_eq_right fun h ↦ hmbit h.2]
          · rw [Finset.sum_eq_zero fun t _ ↦
              ite_eq_right fun he ↦ hlt ((hchk_var t).mp he ▸ t.isLt)]
            have hlt' : ¬ affEval (2 * Q) p1.1 p1.2 (r.val + Q) < Q := hlt
            rw [ite_eq_right fun h ↦ hlt' h.1]
        have heq_r : (∑ t : Fin Q, ∑ r : Fin Q, f r t) =
            ∑ t : Fin Q, if m.testBit (k.val * qs + t.val % qs) &&
                decide (Q ≤ affEval (2 * Q) p2.1 p2.2 t.val) then (1 : ZMod 2) else 0 := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          by_cases hge : Q ≤ affEval (2 * Q) p2.1 p2.2 t.val
          · have hlt2 : affEval (2 * Q) p2.1 p2.2 t.val < 2 * Q := Nat.mod_lt _ (by omega)
            let r₀ : Fin Q := ⟨affEval (2 * Q) p2.1 p2.2 t.val - Q, by omega⟩
            rw [Finset.sum_eq_single r₀ (fun r _ hr ↦
              ite_eq_right fun he ↦ hr (Fin.ext (by dsimp only [r₀]; omega)))
              (fun h ↦ False.elim (h (Finset.mem_univ _)))]
            dsimp only [f, r₀]
            rw [ite_eq_left (Nat.sub_add_cancel hge), decide_eq_true hge, Bool.and_true]
          · rw [Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun he ↦ hge (by omega)]
            simp only [show decide (Q ≤ affEval (2 * Q) p2.1 p2.2 t.val) = false from
              decide_eq_false hge, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [← heq_l, Finset.sum_comm, heq_r]
      simp_rw [hblock]
      rw [zmod2_double_xor]
      congr 1
      have hstep_b : (fun acc1 (k : Fin 12) ↦ (List.finRange Q).foldl (fun acc2 t ↦
          if m.testBit (k.val * qs + t.val % qs) && decide (Q ≤ affEval (2 * Q)
            (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.1
            (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.2 t.val)
          then xor acc2 true else acc2) acc1) =
        fun acc1 k ↦ (List.finRange Q).foldl (fun acc2 t ↦
          if m.testBit (k.val * qs + t.val % qs) then xor acc2 (decide (Q ≤ affEval (2 * Q)
            (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.1
            (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.2 t.val))
          else acc2) acc1 := by
        funext acc1 k
        congr 2; funext acc2 t
        cases m.testBit (k.val * qs + t.val % qs) <;>
          cases decide (Q ≤ affEval (2 * Q)
            (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.1
            (affEdgeParams (2 * Q) aF aFInv bF aG aGInv bG isZ i k).2.2 t.val) <;> simp
      rw [seedCoeff, hstep_b]
    have hsplit_dot : dotProduct (H2 *ᵥ z) v =
        ∑ i : Fin 3, ∑ r : Fin Q,
          ((H2 *ᵥ z) (activeRowEquiv 3 (2 * Q) (i, ⟨r.val, by omega⟩)) *
            v (activeRowEquiv 3 (2 * Q) (i, ⟨r.val, by omega⟩)) +
          (H2 *ᵥ z) (activeRowEquiv 3 (2 * Q) (i, ⟨r.val + Q, by omega⟩)) *
            v (activeRowEquiv 3 (2 * Q) (i, ⟨r.val + Q, by omega⟩))) := by
      rw [dotProduct, ← (activeRowEquiv 3 (2 * Q)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let fHalf (r' : Fin (2 * Q)) : ZMod 2 :=
        (H2 *ᵥ z) (activeRowEquiv 3 (2 * Q) (i, r')) * v (activeRowEquiv 3 (2 * Q) (i, r'))
      have hpart : (∑ r' : Fin (2 * Q), fHalf r') =
          (∑ r' ∈ Finset.univ.filter (fun r' : Fin (2 * Q) ↦ r'.val < Q), fHalf r') +
          (∑ r' ∈ Finset.univ.filter (fun r' : Fin (2 * Q) ↦ Q ≤ r'.val), fHalf r') := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r' : Fin (2 * Q) ↦ r'.val < Q)]
        congr 2; ext r'; simp [not_lt]
      rw [hpart, Finset.sum_add_distrib]
      congr 1
      · exact (Finset.sum_bij (fun (r : Fin Q) _ ↦ (⟨r.val, by omega⟩ : Fin (2 * Q)))
          (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using h))
          (fun r' hr' ↦ ⟨⟨r'.val, (Finset.mem_filter.mp hr').2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)).symm
      · exact (Finset.sum_bij (fun (r : Fin Q) _ ↦ (⟨r.val + Q, by omega⟩ : Fin (2 * Q)))
          (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_left Q r.val⟩)
          (fun r₁ _ r₂ _ h ↦ Fin.ext (by
            have hv := @congrArg (Fin (2 * Q)) ℕ _ _ Fin.val h
            dsimp at hv; omega))
          (fun r' hr' ↦ ⟨⟨r'.val - Q, by have := (Finset.mem_filter.mp hr').2; omega⟩,
            Finset.mem_univ _, Fin.ext (by
              have hle := (Finset.mem_filter.mp hr').2
              dsimp only; omega)⟩)
          (fun _ _ ↦ rfl)).symm
    rw [hsplit_dot] at hdot0
    have hsimp : (∑ i : Fin 3, ∑ r : Fin Q,
        ((H2 *ᵥ z) (activeRowEquiv 3 (2 * Q) (i, ⟨r.val, by omega⟩)) *
          v (activeRowEquiv 3 (2 * Q) (i, ⟨r.val, by omega⟩)) +
         (H2 *ᵥ z) (activeRowEquiv 3 (2 * Q) (i, ⟨r.val + Q, by omega⟩)) *
          v (activeRowEquiv 3 (2 * Q) (i, ⟨r.val + Q, by omega⟩)))) =
        ∑ i : Fin 3, wSum i *
          (if seedCoeff Q qs aF aFInv bF aG aGInv bG isZ m i then 1 else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrw : ∀ r : Fin Q,
          (H2 *ᵥ z) (activeRowEquiv 3 (2 * Q) (i, ⟨r.val, by omega⟩)) *
            v (activeRowEquiv 3 (2 * Q) (i, ⟨r.val, by omega⟩)) +
          (H2 *ᵥ z) (activeRowEquiv 3 (2 * Q) (i, ⟨r.val + Q, by omega⟩)) *
            v (activeRowEquiv 3 (2 * Q) (i, ⟨r.val + Q, by omega⟩)) =
          wSum i * (H2 *ᵥ z) (activeRowEquiv 3 (2 * Q) (i, ⟨r.val + Q, by omega⟩)) := fun r ↦ by
        have hws := congrFun hwSum_eq (activeRowEquiv 3 Q (i, r))
        simp only [vSum, constBlockVec_apply, activeRowEquiv_apply, finProdFinEquiv_divNat,
          finProdFinEquiv_modNat] at hws
        rw [hhalf_eq i r, ← mul_add, activeRowEquiv_apply, activeRowEquiv_apply, hws, mul_comm]
      simp_rw [hrw, ← Finset.mul_sum, hsum_hi i]
    rw [← hsimp]
    exact hdot0
  have hwSum_all0 : wSum 0 = 0 ∧ wSum 1 = 0 ∧ wSum 2 = 0 := by
    simp only [checkDoubleKills, List.all_eq_true, List.any_eq_true, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_append, List.mem_map] at hkills
    have hkill_triple : ∀ (c0 c1 c2 : Bool),
        (c0 = true ∧ c1 = true ∧ c2 = false) ∨ (c0 = true ∧ c1 = false ∧ c2 = true) ∨
          (c0 = false ∧ c1 = true ∧ c2 = true) →
        wSum 0 = (if c0 then 1 else 0) → wSum 1 = (if c1 then 1 else 0) →
        wSum 2 = (if c2 then 1 else 0) → False := fun c0 c1 c2 hc h0 h1 h2 ↦ by
      obtain ⟨α, hα, hdot⟩ := hkills (c0, c1, c2) (by
        rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl))
      have hcontr : ∀ (qs : ℕ) [NeZero qs] (hqsdvd : qs ∣ Q)
          (hq : qs = 1 ∨ (qs = 2 ∧ Q % 2 = 0)) (m : ℕ)
          (hseed : checkSeed qs aF aFInv bF aG aGInv bG isZ m = true)
          (hαeq : (fastSeedCoeff Q qs aF aFInv bF aG aGInv bG isZ m 0,
            fastSeedCoeff Q qs aF aFInv bF aG aGInv bG isZ m 1,
            fastSeedCoeff Q qs aF aFInv bF aG aGInv bG isZ m 2) = α), False :=
          fun qs _ hqsdvd hq m hseed hαeq ↦ by
        rw [fastSeedCoeff_eq_seedCoeff hQ hq, fastSeedCoeff_eq_seedCoeff hQ hq,
          fastSeedCoeff_eq_seedCoeff hQ hq] at hαeq
        have hkz := hkill_seed qs hqsdvd m hseed
        have hb : ∀ x y : Bool,
            ((if x then (1 : ZMod 2) else 0) * (if y then 1 else 0)) =
              if x && y then 1 else 0 := by decide
        have hxor : ∀ a b c : Bool,
            (if a then (1 : ZMod 2) else 0) + (if b then 1 else 0) +
              (if c then 1 else 0) = 0 → xor (xor a b) c = false := by decide
        rw [Fin.sum_univ_three, h0, h1, h2, hb, hb, hb] at hkz
        have hf := hxor _ _ _ hkz
        have hdot' : xor (xor (c0 && seedCoeff Q qs aF aFInv bF aG aGInv bG isZ m 0)
          (c1 && seedCoeff Q qs aF aFInv bF aG aGInv bG isZ m 1))
          (c2 && seedCoeff Q qs aF aFInv bF aG aGInv bG isZ m 2) = true := by
          rw [← hαeq] at hdot; exact hdot
        rw [hf] at hdot'
        cases hdot'
      rcases hα with ⟨m, hm, hαeq⟩ | hα2
      · exact hcontr 1 (one_dvd Q) (Or.inl rfl) m (hm1 m hm) hαeq
      · by_cases hQ2 : Q % 2 = 0
        · simp only [hQ2, ↓reduceIte, List.mem_map] at hα2
          obtain ⟨m, hm, hαeq⟩ := hα2
          exact hcontr 2 (Nat.dvd_of_mod_eq_zero hQ2) (Or.inr ⟨rfl, hQ2⟩) m (hm2 m hm) hαeq
        · simp [hQ2] at hα2
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (wSum 0) with h0 | h0 <;>
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (wSum 1) with h1 | h1 <;>
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (wSum 2) with h2 | h2
    · exact ⟨h0, h1, h2⟩
    · exfalso; rw [h0, h1, h2] at hwSum_zero; revert hwSum_zero; decide
    · exfalso; rw [h0, h1, h2] at hwSum_zero; revert hwSum_zero; decide
    · exact False.elim (hkill_triple false true true (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) h0 h1 h2)
    · exfalso; rw [h0, h1, h2] at hwSum_zero; revert hwSum_zero; decide
    · exact False.elim (hkill_triple true false true (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) h0 h1 h2)
    · exact False.elim (hkill_triple true true false (Or.inl ⟨rfl, rfl, rfl⟩) h0 h1 h2)
    · exfalso; rw [h0, h1, h2] at hwSum_zero; revert hwSum_zero; decide
  have hv_per : ∀ (i : Fin 3) (r : Fin Q),
      v (activeRowEquiv 3 (2 * Q) (i, ⟨r.val, by omega⟩)) =
        v (activeRowEquiv 3 (2 * Q) (i, ⟨r.val + Q, by omega⟩)) := fun i r ↦ by
    rw [← zmod2_add_eq_zero_iff]
    have hws := congrFun hwSum_eq (activeRowEquiv 3 Q (i, r))
    simp only [vSum, constBlockVec_apply, activeRowEquiv_apply, finProdFinEquiv_divNat,
      finProdFinEquiv_modNat] at hws
    rw [activeRowEquiv_apply, activeRowEquiv_apply, hws]
    fin_cases i <;> simp [hwSum_all0]
  let vLo : Fin (3 * Q) → ZMod 2 := fun idx ↦
    v (activeRowEquiv 3 (2 * Q) (idx.divNat, ⟨idx.modNat.val, by omega⟩))
  have hv_eq_vLo : ∀ (i : Fin 3) (r' : Fin (2 * Q)),
      v (activeRowEquiv 3 (2 * Q) (i, r')) =
        vLo (activeRowEquiv 3 Q (i, ⟨r'.val % Q, Nat.mod_lt _ hQ⟩)) := fun i r' ↦ by
    simp only [vLo, activeRowEquiv_apply, finProdFinEquiv_divNat, finProdFinEquiv_modNat]
    by_cases hlt : r'.val < Q
    · exact congrArg v (congrArg (finProdFinEquiv)
        (Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt hlt).symm)))
    · have hge : Q ≤ r'.val := by omega
      have hrw : (⟨r'.val % Q, Nat.mod_lt _ hQ⟩ : Fin Q).val = r'.val - Q := by
        dsimp only
        conv_lhs => rw [show r'.val = (r'.val - Q) + Q by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := r'.isLt; omega)]
      have heq := hv_per i ⟨r'.val % Q, Nat.mod_lt _ hQ⟩
      rw [activeRowEquiv_apply, activeRowEquiv_apply] at heq
      rw [heq]
      exact congrArg v (congrArg finProdFinEquiv
        (Prod.ext rfl (Fin.ext (by
          change r'.val = (⟨r'.val % Q, Nat.mod_lt _ hQ⟩ : Fin Q).val + Q
          rw [hrw, Nat.sub_add_cancel hge]))))
  have hvLo_ker : HQᵀ *ᵥ vLo = 0 := by
    ext col
    obtain ⟨⟨k, t⟩, rfl⟩ := (finProdFinEquiv (m := 2 * 6) (n := Q)).surjective col
    rw [mulVec_transpose_aff6_apply BQ aF aFInv bF aG aGInv bG hspecQ hinvFQ hinvGQ isZ _ k t,
      Pi.zero_apply]
    have hlo := congrFun hv (finProdFinEquiv (k, ⟨t.val, by omega⟩))
    rw [mulVec_transpose_aff6_apply B2 aF aFInv bF aG aGInv bG hspec2 hinvF2 hinvG2 isZ _ k,
      Pi.zero_apply] at hlo
    rw [← hlo]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hv_eq_vLo]
    have hmod := (affEdgeParams_mod_dvd (dvd_mul_left Q 2)
      aF aFInv bF aG aGInv bG isZ i k t.val).2
    rw [Nat.mod_eq_of_lt t.isLt] at hmod
    exact congrArg vLo (congrArg (activeRowEquiv 3 Q) (Prod.ext rfl (Fin.ext hmod.symm)))
  obtain ⟨w, hw_zero, hw_eq⟩ := (hasConstBlockKer_iff _).mp hKerQ vLo hvLo_ker
  refine ⟨w, hw_zero, ?_⟩
  ext row
  obtain ⟨⟨i, r'⟩, rfl⟩ := (activeRowEquiv 3 (2 * Q)).surjective row
  rw [hv_eq_vLo, hw_eq]
  simp [activeRowEquiv_apply, finProdFinEquiv_divNat]

private lemma hasConstBlockKer_congr {Q₁ Q₂ : ℕ} [inst₁ : NeZero Q₁] [inst₂ : NeZero Q₂]
    (hQ : Q₁ = Q₂) (B₁ : AffineAPMFamily 6 Q₁) (B₂ : AffineAPMFamily 6 Q₂)
    (ha : ∀ u : Fin 6, (B₁.aF (u.val : ZMod 6) : ZMod Q₁).val =
        (B₂.aF (u.val : ZMod 6) : ZMod Q₂).val ∧
      (B₁.bF (u.val : ZMod 6)).val = (B₂.bF (u.val : ZMod 6)).val ∧
      (B₁.aG (u.val : ZMod 6) : ZMod Q₁).val =
        (B₂.aG (u.val : ZMod 6) : ZMod Q₂).val ∧
      (B₁.bG (u.val : ZMod 6)).val = (B₂.bG (u.val : ZMod 6)).val)
    (isZ : Bool)
    (hker : HasConstBlockKer (if isZ then
      (B₁.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
    else (B₁.toAPMFamily.toCSSDecomposition 3 (by decide)).HX)) :
    HasConstBlockKer (if isZ then
      (B₂.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
    else (B₂.toAPMFamily.toCSSDecomposition 3 (by decide)).HX) := by
  cases hQ
  obtain rfl := Subsingleton.elim inst₁ inst₂
  have hB : B₁ = B₂ := by
    ext u <;> {
      let uf : Fin 6 := ⟨u.val, ZMod.val_lt u⟩
      rw [← ZMod.natCast_zmod_val u]
      first | exact (ZMod.val_injective Q₁) (ha uf).1
            | exact (ZMod.val_injective Q₁) (ha uf).2.1
            | exact (ZMod.val_injective Q₁) (ha uf).2.2.1
            | exact (ZMod.val_injective Q₁) (ha uf).2.2.2 }
  subst hB
  exact hker

private lemma hasConstBlockKer_congr_quot {P Q₁ Q₂ m₁ m₂ : ℕ} [NeZero P] [NeZero Q₁] [NeZero Q₂]
    (hQ : Q₁ = Q₂) (A : AffineAPMFamily 6 P) (hP₁ : P = m₁ * Q₁) (hP₂ : P = m₂ * Q₂)
    (aF bF aG bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (A.aF (u.val : ZMod 6) : ZMod P).val = aF u ∧
      (A.bF (u.val : ZMod 6)).val = bF u ∧ (A.aG (u.val : ZMod 6) : ZMod P).val = aG u ∧
      (A.bG (u.val : ZMod 6)).val = bG u)
    (isZ : Bool)
    (hker : HasConstBlockKer (if isZ then
      ((A.quotient m₁ Q₁ hP₁).toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
    else ((A.quotient m₁ Q₁ hP₁).toAPMFamily.toCSSDecomposition 3 (by decide)).HX)) :
    HasConstBlockKer (if isZ then
      ((A.quotient m₂ Q₂ hP₂).toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
    else ((A.quotient m₂ Q₂ hP₂).toAPMFamily.toCSSDecomposition 3 (by decide)).HX) :=
  hasConstBlockKer_congr hQ _ _ (fun u ↦ by
    have s1 := aff6_quot_spec A hP₁ aF bF aG bG hspec u
    have s2 := aff6_quot_spec A hP₂ aF bF aG bG hspec u
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [s1.1, s2.1, ZMod.val_natCast, ZMod.val_natCast, hQ]
    · rw [s1.2.1, s2.2.1, ZMod.val_natCast, ZMod.val_natCast, hQ]
    · rw [s1.2.2.1, s2.2.2.1, ZMod.val_natCast, ZMod.val_natCast, hQ]
    · rw [s1.2.2.2, s2.2.2.2, ZMod.val_natCast, ZMod.val_natCast, hQ]) isZ hker

/-- Propagate `HasConstBlockKer` along a doubling tower
`Q₀ \to 2 Q₀ \to \cdots \to Q₀ \cdot 2^s`. -/
theorem hasConstBlockKer_of_tower {P Q₀ s : ℕ} [NeZero P] [NeZero Q₀]
    (A : AffineAPMFamily 6 P) (hP : P = Q₀ * 2 ^ s)
    (aF aFInv bF aG aGInv bG : Fin 6 → ℕ)
    (hspec : ∀ u : Fin 6, (A.aF (u.val : ZMod 6) : ZMod P).val = aF u ∧
      (A.bF (u.val : ZMod 6)).val = bF u ∧ (A.aG (u.val : ZMod 6) : ZMod P).val = aG u ∧
      (A.bG (u.val : ZMod 6)).val = bG u)
    (hF : ∀ u : Fin 6, (aF u : ZMod P) * aFInv u = 1)
    (hG : ∀ u : Fin 6, (aG u : ZMod P) * aGInv u = 1)
    (isZ : Bool) (masks1 masks2 : List ℕ)
    (hbase : HasConstBlockKer (if isZ then
      ((A.quotient (2 ^ s) Q₀ (hP.trans (mul_comm Q₀ (2 ^ s)))).toAPMFamily.toCSSDecomposition 3
        (by decide)).HZ
    else ((A.quotient (2 ^ s) Q₀
      (hP.trans (mul_comm Q₀ (2 ^ s)))).toAPMFamily.toCSSDecomposition 3 (by decide)).HX))
    (htower : checkDoublingTower Q₀ s aF aFInv bF aG aGInv bG isZ masks1 masks2 = true) :
    HasConstBlockKer (if isZ then
      (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
    else (A.toAPMFamily.toCSSDecomposition 3 (by decide)).HX) := by
  simp only [checkDoublingTower, Bool.and_eq_true] at htower
  have hm1 : ∀ m ∈ masks1, checkSeed 1 aF aFInv bF aG aGInv bG isZ m = true :=
    fun m hm ↦ List.all_eq_true.mp htower.1.1 m hm
  have hm2 : ∀ m ∈ masks2, checkSeed 2 aF aFInv bF aG aGInv bG isZ m = true := by
    intro m hm
    cases masks2 with
    | nil => cases hm
    | cons _ _ =>
      have hsub := htower.1.2
      simp only [List.isEmpty_cons, Bool.false_eq_true, and_false, ↓reduceIte,
        Bool.and_eq_true] at hsub
      exact List.all_eq_true.mp hsub.2 m hm
  have hkills : ∀ t < s, checkDoubleKills (Q₀ * 2 ^ t) aF aFInv bF aG aGInv bG isZ
      masks1 masks2 = true := fun t ht ↦
    List.all_eq_true.mp htower.2 t (List.mem_range.mpr ht)
  have hcast_inv : ∀ (Q' : ℕ) [NeZero Q'], Q' ∣ P → ∀ a aInv : Fin 6 → ℕ,
      (∀ u : Fin 6, (a u : ZMod P) * aInv u = 1) →
      ∀ u : Fin 6, (a u * aInv u) % Q' = 1 % Q' := fun Q' _ hdvd a aInv h u ↦ by
    have h1 := congrArg (ZMod.castHom hdvd (ZMod Q')) (h u)
    rw [map_mul, map_natCast, map_natCast, map_one, ← Nat.cast_mul] at h1
    have h2 := congrArg ZMod.val h1
    rwa [← Nat.cast_one (R := ZMod Q'), ZMod.val_natCast, ZMod.val_natCast] at h2
  have hstep : ∀ t : ℕ, (ht : t ≤ s) →
      let Qt := Q₀ * 2 ^ t
      have : NeZero Qt :=
        ⟨Nat.ne_of_gt (Nat.mul_pos (NeZero.pos Q₀) (pow_pos (by decide) t))⟩
      HasConstBlockKer (if isZ then
        ((A.quotient (2 ^ (s - t)) Qt (by
          rw [mul_comm (2 ^ (s - t)), mul_assoc, ← pow_add, add_comm t,
            Nat.sub_add_cancel ht, hP])).toAPMFamily.toCSSDecomposition 3 (by decide)).HZ
      else ((A.quotient (2 ^ (s - t)) Qt (by
          rw [mul_comm (2 ^ (s - t)), mul_assoc, ← pow_add, add_comm t,
            Nat.sub_add_cancel ht, hP])).toAPMFamily.toCSSDecomposition 3 (by decide)).HX) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact hasConstBlockKer_congr_quot (mul_one Q₀).symm A _ _ aF bF aG bG hspec isZ hbase
    | succ t ih =>
      intro hts
      have ih_t := ih (Nat.le_of_succ_le hts)
      let Q := Q₀ * 2 ^ t
      have : NeZero Q := ⟨Nat.ne_of_gt (Nat.mul_pos (NeZero.pos Q₀) (pow_pos (by decide) t))⟩
      have : NeZero (2 * Q) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) (NeZero.pos Q))⟩
      have hPQ2 : P = 2 ^ (s - (t + 1)) * (2 * Q) := by
        rw [hP]
        calc Q₀ * 2 ^ s = Q₀ * (2 ^ (t + 1) * 2 ^ (s - (t + 1))) := by
              rw [← pow_add, add_comm (t + 1), Nat.sub_add_cancel hts]
          _ = 2 ^ (s - (t + 1)) * (2 * (Q₀ * 2 ^ t)) := by rw [pow_succ]; ring
      have hPQ : P = (2 ^ (s - t)) * Q := by
        rw [mul_comm (2 ^ (s - t)), mul_assoc, ← pow_add, add_comm t,
          Nat.sub_add_cancel (Nat.le_of_succ_le hts), hP]
      let B2 := A.quotient (2 ^ (s - (t + 1))) (2 * Q) hPQ2
      let BQ := A.quotient (2 ^ (s - t)) Q hPQ
      have hdbl := hasConstBlockKer_double B2 BQ aF aFInv bF aG aGInv bG
        (aff6_quot_spec A hPQ2 aF bF aG bG hspec) (aff6_quot_spec A hPQ aF bF aG bG hspec)
        (hcast_inv (2 * Q) (hPQ2 ▸ dvd_mul_left _ _) aF aFInv hF)
        (hcast_inv (2 * Q) (hPQ2 ▸ dvd_mul_left _ _) aG aGInv hG)
        (hcast_inv Q (hPQ ▸ dvd_mul_left _ _) aF aFInv hF)
        (hcast_inv Q (hPQ ▸ dvd_mul_left _ _) aG aGInv hG)
        isZ masks1 masks2 ih_t hm1 hm2 (hkills t (by omega))
      exact hasConstBlockKer_congr_quot
        (show 2 * Q = Q₀ * 2 ^ (t + 1) by dsimp [Q]; rw [pow_succ]; ring)
        A hPQ2 _ aF bF aG bG hspec isZ hdbl
  have hfin := hstep s le_rfl
  exact hasConstBlockKer_congr hP.symm _ A (fun u ↦ by
    have hsp := hspec u
    have hsq := aff6_quot_spec A (show P = 2 ^ (s - s) * (Q₀ * 2 ^ s) by
      rw [Nat.sub_self, pow_zero, one_mul, hP]) aF bF aG bG hspec u
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsq.1, ZMod.val_natCast, ← hP, Nat.mod_eq_of_lt (hsp.1 ▸ ZMod.val_lt _), hsp.1]
    · rw [hsq.2.1, ZMod.val_natCast, ← hP, Nat.mod_eq_of_lt (hsp.2.1 ▸ ZMod.val_lt _), hsp.2.1]
    · rw [hsq.2.2.1, ZMod.val_natCast, ← hP, Nat.mod_eq_of_lt (hsp.2.2.1 ▸ ZMod.val_lt _),
        hsp.2.2.1]
    · rw [hsq.2.2.2, ZMod.val_natCast, ← hP, Nat.mod_eq_of_lt (hsp.2.2.2 ▸ ZMod.val_lt _),
        hsp.2.2.2]) isZ hfin

end Papers.arxiv_2604_15307

end
