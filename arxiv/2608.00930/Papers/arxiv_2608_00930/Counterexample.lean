module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Coe Naig, Stephen A. Fenner, "Parallel
   Repetition in the Two-Player Quantum Cloning Game", arXiv:2608.00930,
   https://arxiv.org/abs/2608.00930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00930.BlockGram
public import Papers.arxiv_2608_00930.ChallengeBounds
public import Papers.arxiv_2608_00930.Defs
public import Papers.arxiv_2608_00930.MatrixNorm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity

/-!
# Two-Copy Counterexample and Challenge-Independent Strategies

Section 4 of Eli Coe Naig and Stephen A. Fenner, *Parallel Repetition in the Two-Player Quantum
Cloning Game* (`arXiv:2608.00930`): the explicit two-copy challenge-dependent strategy achieving
`(5 + √17) / 16 > 9 / 16` (Theorem `thm:counterexample`), unitary equivalence for the
anti-diagonal gate family `W_{α,β}` (Remark `rem:gate-family`), and the exact optimal value
`(3 / 4)^n` over challenge-independent strategies for every `n` (Proposition
`prop:challenge-independent`).

## Main definitions

* `gateGUnit`, `gateSWGUnit`, `counterexampleResponses`, `counterexampleVec`,
  `counterexampleStrategy`: the explicit two-copy strategy and top eigenvector `w` of
  Theorem `thm:counterexample`.
* `gateWUnit`, `gateSWWUnit`, `gateFamilyResponses`, `phaseDiagUnit`: the generalized
  anti-diagonal gate family `W_{α,β}` and diagonal phase conjugation unitary of Remark
  `rem:gate-family`.

## Main results

* `counterexampleStrategy_winProb`: the explicit two-copy strategy achieves exact winning
  probability `(5 + √17) / 16`.
* `twoCopy_counterexample_lower_bound`, `strong_parallel_repetition_fails`:
  **Theorem `thm:counterexample`**, `ω^*(QCG_2^{× 2}) ≥ (5 + √17) / 16 > 9 / 16 = (ω^*(QCG_2))^2`.
* `gateFamily_unitary_equiv`, `gateFamily_opNorm_eq`: **Remark `rem:gate-family`**, replacing
  `-iY` by any anti-diagonal unitary `W_{α,β}` preserves the averaged acceptance operator up to
  diagonal phase conjugation and leaves its operator norm unchanged.
* `challengeIndependentValue_eq`: **Proposition `prop:challenge-independent`**, the optimal value
  over challenge-independent strategies is `(3 / 4)^n` for every `n`.
* `not_challengeIndependent_of_gt_pow`: every strategy with winning probability `> (3 / 4)^n` is
  challenge-dependent.
* `gameValue_ge_three_fourths_pow`, `gameValue_one`: `(3 / 4)^n ≤ ω^*(QCG_2^{× n})` and
  `ω^*(QCG_2) = 3 / 4`.
-/

public section

namespace Papers.arxiv_2608_00930

open Matrix
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

/-! ### Signed permutation gates `G` and `SW G SW` and the two-copy counterexample -/

/-- Six computational-basis qubits ordered `(R_1, R_2, A_1, A_2, B_1, B_2)`. -/
abbrev SixBits : Type := Bool × Bool × Bool × Bool × Bool × Bool

/-- Bijection between `FullIdx 2 (Fin 1) (Fin 1)` and `SixBits`. -/
def sixBitsEquiv : FullIdx 2 (Fin 1) (Fin 1) ≃ SixBits where
  toFun p := (p.1 0, p.1 1, p.2.1.1 0, p.2.1.1 1, p.2.2.1 0, p.2.2.1 1)
  invFun b :=
    (![b.1, b.2.1], (![b.2.2.1, b.2.2.2.1], 0), (![b.2.2.2.2.1, b.2.2.2.2.2], 0))
  left_inv p := by
    rcases p with ⟨r, ⟨a, ea⟩, ⟨b, eb⟩⟩
    fin_cases ea; fin_cases eb
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) <;>
      (ext i; fin_cases i <;> rfl)
  right_inv b := by
    rcases b with ⟨r0, r1, a0, a1, b0, b1⟩
    rfl

private def permG (q : Bool × Bool) : Bool × Bool :=
  if q.2 then q else (!q.1, q.2)

private def signG (q : Bool × Bool) : ℤ :=
  if q.2 then 1 else if q.1 then -1 else 1

private def permSWG (q : Bool × Bool) : Bool × Bool :=
  if q.1 then q else (q.1, !q.2)

private def signSWG (q : Bool × Bool) : ℤ :=
  if q.1 then 1 else if q.2 then -1 else 1

private theorem permG_inv (q : Bool × Bool) : permG (permG q) = q := by
  rcases q with ⟨q0, q1⟩
  cases q0 <;> cases q1 <;> rfl

private theorem permSWG_inv (q : Bool × Bool) : permSWG (permSWG q) = q := by
  rcases q with ⟨q0, q1⟩
  cases q0 <;> cases q1 <;> rfl

private theorem signG_sq (q : Bool × Bool) : (signG q : ℂ) * (signG q : ℂ) = 1 := by
  rcases q with ⟨q0, q1⟩
  cases q0 <;> cases q1 <;> norm_num [signG]

private theorem signSWG_sq (q : Bool × Bool) : (signSWG q : ℂ) * (signSWG q : ℂ) = 1 := by
  rcases q with ⟨q0, q1⟩
  cases q0 <;> cases q1 <;> norm_num [signSWG]

/-- Unitary gate `G = (-iY) ⊗ |0⟩⟨0| + I ⊗ |1⟩⟨1|` on `Reg 2 × Fin 1` (Theorem
`thm:counterexample`). -/
def gateGUnit : Matrix.unitaryGroup (Reg 2 × Fin 1) ℂ :=
  ⟨Matrix.of fun p q =>
      if (p.1 0, p.1 1) = permG (q.1 0, q.1 1) then (signG (q.1 0, q.1 1) : ℂ) else 0,
    by
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
      ext ⟨a, ea⟩ ⟨b, eb⟩
      fin_cases ea; fin_cases eb
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_one]
      let q0 : Reg 2 := ![(permG (a 0, a 1)).1, (permG (a 0, a 1)).2]
      rw [Finset.sum_eq_single q0]
      · have hq0 : permG (q0 0, q0 1) = (a 0, a 1) := by
          simpa [q0] using permG_inv (a 0, a 1)
        by_cases hab : a = b
        · subst hab
          have hst : star (signG (q0 0, q0 1) : ℂ) = (signG (q0 0, q0 1) : ℂ) := by
            simp
          simp only [hq0, ↓reduceIte, hst, signG_sq]
        · have hne : (a, (0 : Fin 1)) ≠ (b, 0) :=
            fun h => hab (by simpa using congrArg Prod.fst h)
          have hne' : (b 0, b 1) ≠ (a 0, a 1) := by
            intro h
            apply hab
            ext i
            fin_cases i
            · exact (Prod.ext_iff.mp h).1.symm
            · exact (Prod.ext_iff.mp h).2.symm
          simp [hq0, hne, hne']
      · intro c _ hne
        have hne' : (a 0, a 1) ≠ permG (c 0, c 1) := by
          intro h
          apply hne
          have hinv := congrArg permG h
          rw [permG_inv] at hinv
          ext i
          fin_cases i
          · exact (Prod.ext_iff.mp hinv).1.symm
          · exact (Prod.ext_iff.mp hinv).2.symm
        simp [hne']
      · intro hm; exact (hm (Finset.mem_univ _)).elim⟩

/-- Conjugated unitary gate `SW * G * SW` on `Reg 2 × Fin 1` (Theorem `thm:counterexample`). -/
def gateSWGUnit : Matrix.unitaryGroup (Reg 2 × Fin 1) ℂ :=
  swapUnit * gateGUnit * swapUnit

private theorem gateSWGUnit_apply (a b : Reg 2) (ea eb : Fin 1) :
    (gateSWGUnit : Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ) (a, ea) (b, eb) =
      if (a 0, a 1) = permSWG (b 0, b 1) then (signSWG (b 0, b 1) : ℂ) else 0 := by
  fin_cases ea; fin_cases eb
  change ((swapUnit : Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ) *
      (gateGUnit : Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ) *
      (swapUnit : Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ)) (a, 0) (b, 0) = _
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, swapUnit_apply, gateGUnit,
    Matrix.of_apply]
  rw [Finset.sum_eq_single (swapReg b)]
  · rw [Finset.sum_eq_single (swapReg a)]
    · rw [swapReg_swapReg]
      simp only [↓reduceIte, and_self, one_mul, mul_one, swapReg_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : ((a 1, a 0) = permG (b 1, b 0)) ↔ ((a 0, a 1) = permSWG (b 0, b 1)) := by
        cases a 0 <;> cases a 1 <;> cases b 0 <;> cases b 1 <;> decide
      have h2 : signG (b 1, b 0) = signSWG (b 0, b 1) := by
        cases b 0 <;> cases b 1 <;> rfl
      rw [h2]
      by_cases hp : (a 0, a 1) = permSWG (b 0, b 1)
      · have hp' : (a 1, a 0) = permG (b 1, b 0) := h1.mpr hp
        simp only [hp, hp', ↓reduceIte]
      · have hp' : (a 1, a 0) ≠ permG (b 1, b 0) := fun h => hp (h1.mp h)
        simp only [hp, hp', ↓reduceIte]
    · intro c _ hne
      have hne' : a ≠ swapReg c := fun h => hne (by rw [h, swapReg_swapReg])
      simp [hne']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro c _ hne
    have hne' : c ≠ swapReg b := hne
    simp [hne']
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Explicit two-copy challenge-dependent response unitaries of Theorem `thm:counterexample`. -/
def counterexampleResponses : ResponseUnitaries 2 (Fin 1) (Fin 1) where
  alice x :=
    if x = ![false, true] then gateGUnit
    else if x = ![true, false] then gateSWGUnit
    else 1
  bob x :=
    if x = ![true, false] then gateGUnit
    else if x = ![false, true] then gateSWGUnit
    else 1

/-! ### Exact integer representation of `K = 4 H` and eigenvector `w` -/

private def permChall (x : Bool × Bool) (p : SixBits) : SixBits :=
  let (r0, r1, a0, a1, b0, b1) := p
  match x with
  | (false, false) => p
  | (true, true) => p
  | (false, true) =>
    let a' := permG (a0, a1)
    let b' := permSWG (b0, b1)
    (r0, r1, a'.1, a'.2, b'.1, b'.2)
  | (true, false) =>
    let a' := permSWG (a0, a1)
    let b' := permG (b0, b1)
    (r0, r1, a'.1, a'.2, b'.1, b'.2)

private def signChall (x : Bool × Bool) (p : SixBits) : ℤ :=
  let (_, _, a0, a1, b0, b1) := p
  match x with
  | (false, false) => 1
  | (true, true) => 1
  | (false, true) => signG (a0, a1) * signSWG (b0, b1)
  | (true, false) => signSWG (a0, a1) * signG (b0, b1)

private def fourPiInt (x : Bool × Bool) (p q : SixBits) : ℤ :=
  let (r0, r1, a0, a1, b0, b1) := p
  let (r0', r1', a0', a1', b0', b1') := q
  (if x.1 = false then
      if r0 = a0 ∧ r0' = a0' ∧ b0 = b0' then 1 else 0
    else
      if r0 = b0 ∧ r0' = b0' ∧ a0 = a0' then 1 else 0) *
  (if x.2 = false then
      if r1 = a1 ∧ r1' = a1' ∧ b1 = b1' then 1 else 0
    else
      if r1 = b1 ∧ r1' = b1' ∧ a1 = a1' then 1 else 0)

private def kIntEntry (p q : SixBits) : ℤ :=
  signChall (false, false) p * signChall (false, false) q *
      fourPiInt (false, false) (permChall (false, false) p) (permChall (false, false) q) +
  signChall (false, true) p * signChall (false, true) q *
      fourPiInt (false, true) (permChall (false, true) p) (permChall (false, true) q) +
  signChall (true, false) p * signChall (true, false) q *
      fourPiInt (true, false) (permChall (true, false) p) (permChall (true, false) q) +
  signChall (true, true) p * signChall (true, true) q *
      fourPiInt (true, true) (permChall (true, true) p) (permChall (true, true) q)

private def wInt0 (p : SixBits) : ℤ :=
  match p with
  | (false, false, false, false, true, true) => -16
  | (false, false, true, true, false, false) => -16
  | (false, false, false, true, true, false) => 13
  | (false, false, true, false, false, true) => 13
  | (false, true, false, false, true, false) => 4
  | (false, true, true, false, false, false) => 4
  | (true, false, false, false, false, true) => 4
  | (true, false, false, true, false, false) => 4
  | (false, true, false, true, true, true) => 1
  | (false, true, true, true, false, true) => 1
  | (true, false, true, false, true, true) => 1
  | (true, false, true, true, true, false) => 1
  | (true, true, false, false, false, false) => -8
  | (true, true, true, true, true, true) => 2
  | _ => 0

private def wInt1 (p : SixBits) : ℤ :=
  match p with
  | (false, false, false, false, true, true) => 4
  | (false, false, true, true, false, false) => 4
  | (false, false, false, true, true, false) => -3
  | (false, false, true, false, false, true) => -3
  | (false, true, false, false, true, false) => -1
  | (false, true, true, false, false, false) => -1
  | (true, false, false, false, false, true) => -1
  | (true, false, false, true, false, false) => -1
  | (true, true, false, false, false, false) => 2
  | _ => 0

private def wSupport : List SixBits :=
  [ (false, false, false, false, true, true),
    (false, false, true, true, false, false),
    (false, false, false, true, true, false),
    (false, false, true, false, false, true),
    (false, true, false, false, true, false),
    (false, true, true, false, false, false),
    (true, false, false, false, false, true),
    (true, false, false, true, false, false),
    (false, true, false, true, true, true),
    (false, true, true, true, false, true),
    (true, false, true, false, true, true),
    (true, false, true, true, true, false),
    (true, true, false, false, false, false),
    (true, true, true, true, true, true) ]

private theorem wSupport_nodup : wSupport.Nodup := by decide

private theorem wInt0_eq_zero_of_not_mem (p : SixBits) (hp : p ∉ wSupport) : wInt0 p = 0 := by
  revert p hp; decide

private theorem wInt1_eq_zero_of_not_mem (p : SixBits) (hp : p ∉ wSupport) : wInt1 p = 0 := by
  revert p hp; decide

private theorem kInt_mulVec_w0_list :
    ∀ p : SixBits, (wSupport.map fun q => kIntEntry p q * wInt0 q).sum =
      5 * wInt0 p + 17 * wInt1 p := by
  decide

private theorem kInt_mulVec_w1_list :
    ∀ p : SixBits, (wSupport.map fun q => kIntEntry p q * wInt1 q).sum =
      wInt0 p + 5 * wInt1 p := by
  decide

private theorem w_norm_sq_int0 :
    (wSupport.map fun p => wInt0 p * wInt0 p + 17 * (wInt1 p * wInt1 p)).sum = 1972 := by
  decide

private theorem w_norm_sq_int1 :
    (wSupport.map fun p => 2 * (wInt0 p * wInt1 p)).sum = -476 := by
  decide

private theorem sum_sixBits_eq_list {α : Type*} [AddCommMonoid α] (f : SixBits → α)
    (hf : ∀ p, p ∉ wSupport → f p = 0) :
    ∑ p : SixBits, f p = (wSupport.map f).sum := by
  rw [← Finset.sum_subset (Finset.subset_univ wSupport.toFinset)
    (fun p _ hp => hf p (by simpa using hp))]
  rw [List.sum_toFinset _ wSupport_nodup]

private theorem four_acceptProj_eq (x : Bool × Bool) (p q : FullIdx 2 (Fin 1) (Fin 1)) :
    (4 : ℂ) * acceptProj ![x.1, x.2] p q = (fourPiInt x (sixBitsEquiv p) (sixBitsEquiv q) : ℂ) := by
  rcases p with ⟨r, ⟨a, ea⟩, ⟨b, eb⟩⟩
  rcases q with ⟨r', ⟨a', ea'⟩, ⟨b', eb'⟩⟩
  fin_cases ea; fin_cases eb; fin_cases ea'; fin_cases eb'
  simp only [acceptProj_apply, and_self, ↓reduceIte, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, bellProj_apply, sixBitsEquiv, Equiv.coe_fn_mk, fourPiInt]
  cases hx0 : x.1 <;> cases hx1 : x.2 <;>
    simp only [↓reduceIte, Bool.true_eq_false] <;>
    by_cases h1 : r 0 = a 0 ∧ r' 0 = a' 0 <;>
    by_cases h2 : b 0 = b' 0 <;>
    by_cases h3 : r 0 = b 0 ∧ r' 0 = b' 0 <;>
    by_cases h4 : a 0 = a' 0 <;>
    by_cases h5 : r 1 = a 1 ∧ r' 1 = a' 1 <;>
    by_cases h6 : b 1 = b' 1 <;>
    by_cases h7 : r 1 = b 1 ∧ r' 1 = b' 1 <;>
    by_cases h8 : a 1 = a' 1 <;>
    simp [h1, h2, h3, h4, h5, h6, h7, h8] <;> norm_num

private theorem counterexample_responseOp_apply (x : Bool × Bool)
    (p q : FullIdx 2 (Fin 1) (Fin 1)) :
    responseOp counterexampleResponses ![x.1, x.2] p q =
      if sixBitsEquiv p = permChall x (sixBitsEquiv q) then
        (signChall x (sixBitsEquiv q) : ℂ)
      else 0 := by
  rcases p with ⟨r, ⟨a, ea⟩, ⟨b, eb⟩⟩
  rcases q with ⟨r', ⟨a', ea'⟩, ⟨b', eb'⟩⟩
  fin_cases ea; fin_cases eb; fin_cases ea'; fin_cases eb'
  rw [responseOp_eq]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, sixBitsEquiv, Equiv.coe_fn_mk]
  have hr_iff : r = r' ↔ r 0 = r' 0 ∧ r 1 = r' 1 := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption
  have ha_iff : a = a' ↔ a 0 = a' 0 ∧ a 1 = a' 1 := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption
  have hb_iff : b = b' ↔ b 0 = b' 0 ∧ b 1 = b' 1 := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption
  rcases x with ⟨x0, x1⟩
  cases x0 <;> cases x1
  · -- x = (false, false)
    have h1 : (![false, false] : Challenge 2) ≠ ![false, true] := by decide
    have h2 : (![false, false] : Challenge 2) ≠ ![true, false] := by decide
    simp only [counterexampleResponses, h1, h2, ↓reduceIte, OneMemClass.coe_one, Matrix.one_apply,
      Prod.mk.injEq, and_true, permChall, signChall, Int.cast_one, hr_iff, ha_iff, hb_iff]
    by_cases hr0 : r 0 = r' 0 <;> by_cases hr1 : r 1 = r' 1 <;>
      by_cases ha0 : a 0 = a' 0 <;> by_cases ha1 : a 1 = a' 1 <;>
      by_cases hb0 : b 0 = b' 0 <;> by_cases hb1 : b 1 = b' 1 <;>
      simp [hr0, hr1, ha0, ha1, hb0, hb1]
  · -- x = (false, true)
    have h2 : (![false, true] : Challenge 2) ≠ ![true, false] := by decide
    have hA : (counterexampleResponses.alice ![false, true] :
        Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ) =
        (gateGUnit : Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ) := by
      simp [counterexampleResponses]
    have hB : (counterexampleResponses.bob ![false, true] :
        Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ) =
        (gateSWGUnit : Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ) := by
      simp [counterexampleResponses, h2]
    rw [hA, hB, gateSWGUnit_apply]
    simp only [gateGUnit, Matrix.of_apply, permChall, signChall, Int.cast_mul, Prod.mk.injEq,
      hr_iff]
    by_cases hr0 : r 0 = r' 0 <;> by_cases hr1 : r 1 = r' 1 <;>
      by_cases ha0 : a 0 = (permG (a' 0, a' 1)).1 <;>
      by_cases ha1 : a 1 = (permG (a' 0, a' 1)).2 <;>
      by_cases hb0 : b 0 = (permSWG (b' 0, b' 1)).1 <;>
      by_cases hb1 : b 1 = (permSWG (b' 0, b' 1)).2 <;>
      simp [hr0, hr1, ha0, ha1, hb0, hb1, Prod.ext_iff]
  · -- x = (true, false)
    have h1 : (![true, false] : Challenge 2) ≠ ![false, true] := by decide
    have hA : (counterexampleResponses.alice ![true, false] :
        Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ) =
        (gateSWGUnit : Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ) := by
      simp [counterexampleResponses, h1]
    have hB : (counterexampleResponses.bob ![true, false] :
        Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ) =
        (gateGUnit : Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ) := by
      simp [counterexampleResponses]
    rw [hA, hB, gateSWGUnit_apply]
    simp only [gateGUnit, Matrix.of_apply, permChall, signChall, Int.cast_mul, Prod.mk.injEq,
      hr_iff]
    by_cases hr0 : r 0 = r' 0 <;> by_cases hr1 : r 1 = r' 1 <;>
      by_cases ha0 : a 0 = (permSWG (a' 0, a' 1)).1 <;>
      by_cases ha1 : a 1 = (permSWG (a' 0, a' 1)).2 <;>
      by_cases hb0 : b 0 = (permG (b' 0, b' 1)).1 <;>
      by_cases hb1 : b 1 = (permG (b' 0, b' 1)).2 <;>
      simp [hr0, hr1, ha0, ha1, hb0, hb1, Prod.ext_iff]
  · -- x = (true, true)
    have h1 : (![true, true] : Challenge 2) ≠ ![false, true] := by decide
    have h2 : (![true, true] : Challenge 2) ≠ ![true, false] := by decide
    simp only [counterexampleResponses, h1, h2, ↓reduceIte, OneMemClass.coe_one, Matrix.one_apply,
      Prod.mk.injEq, and_true, permChall, signChall, Int.cast_one, hr_iff, ha_iff, hb_iff]
    by_cases hr0 : r 0 = r' 0 <;> by_cases hr1 : r 1 = r' 1 <;>
      by_cases ha0 : a 0 = a' 0 <;> by_cases ha1 : a 1 = a' 1 <;>
      by_cases hb0 : b 0 = b' 0 <;> by_cases hb1 : b 1 = b' 1 <;>
      simp [hr0, hr1, ha0, ha1, hb0, hb1]

private theorem four_conjugatedProj_counterexample (x : Bool × Bool)
    (p q : FullIdx 2 (Fin 1) (Fin 1)) :
    (4 : ℂ) * conjugatedProj counterexampleResponses ![x.1, x.2] p q =
      ((signChall x (sixBitsEquiv p) * signChall x (sixBitsEquiv q) *
        fourPiInt x (permChall x (sixBitsEquiv p)) (permChall x (sixBitsEquiv q)) : ℤ) : ℂ) := by
  rw [conjugatedProj_eq]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, counterexample_responseOp_apply,
    Finset.mul_sum]
  rw [Finset.sum_eq_single (sixBitsEquiv.symm (permChall x (sixBitsEquiv q)))]
  · rw [Finset.sum_mul, Finset.mul_sum,
      Finset.sum_eq_single (sixBitsEquiv.symm (permChall x (sixBitsEquiv p)))]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, Int.cast_mul]
      have hst : star (signChall x (sixBitsEquiv p) : ℂ) = (signChall x (sixBitsEquiv p) : ℂ) := by
        simp
      rw [hst]
      have hpi := four_acceptProj_eq x (sixBitsEquiv.symm (permChall x (sixBitsEquiv p)))
        (sixBitsEquiv.symm (permChall x (sixBitsEquiv q)))
      simp only [Equiv.apply_symm_apply] at hpi
      calc (4 : ℂ) * ((signChall x (sixBitsEquiv p) : ℂ) *
              acceptProj ![x.1, x.2] (sixBitsEquiv.symm (permChall x (sixBitsEquiv p)))
                (sixBitsEquiv.symm (permChall x (sixBitsEquiv q))) *
              (signChall x (sixBitsEquiv q) : ℂ))
        _ = (signChall x (sixBitsEquiv p) : ℂ) * (signChall x (sixBitsEquiv q) : ℂ) *
              ((4 : ℂ) * acceptProj ![x.1, x.2]
                (sixBitsEquiv.symm (permChall x (sixBitsEquiv p)))
                (sixBitsEquiv.symm (permChall x (sixBitsEquiv q)))) := by ring
        _ = (signChall x (sixBitsEquiv p) : ℂ) * (signChall x (sixBitsEquiv q) : ℂ) *
              (fourPiInt x (permChall x (sixBitsEquiv p)) (permChall x (sixBitsEquiv q)) : ℂ) := by
            rw [hpi]
    · intro r _ hne
      have hne' : sixBitsEquiv r ≠ permChall x (sixBitsEquiv p) := fun h =>
        hne (sixBitsEquiv.injective (by simpa using h))
      simp [hne']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro r _ hne
    have hne' : sixBitsEquiv r ≠ permChall x (sixBitsEquiv q) := fun h =>
      hne (sixBitsEquiv.injective (by simpa using h))
    simp [hne']
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem four_sumConjugatedProj_counterexample (p q : FullIdx 2 (Fin 1) (Fin 1)) :
    (4 : ℂ) * sumConjugatedProj counterexampleResponses p q =
      (kIntEntry (sixBitsEquiv p) (sixBitsEquiv q) : ℂ) := by
  rw [sumConjugatedProj_eq, Matrix.sum_apply, Finset.mul_sum]
  let e : (Bool × Bool) ≃ Challenge 2 :=
    { toFun := fun b => ![b.1, b.2]
      invFun := fun x => (x 0, x 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun x => by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  change (4 : ℂ) * conjugatedProj counterexampleResponses ![true, true] p q +
      (4 : ℂ) * conjugatedProj counterexampleResponses ![true, false] p q +
      ((4 : ℂ) * conjugatedProj counterexampleResponses ![false, true] p q +
        (4 : ℂ) * conjugatedProj counterexampleResponses ![false, false] p q) = _
  rw [four_conjugatedProj_counterexample (true, true),
    four_conjugatedProj_counterexample (true, false),
    four_conjugatedProj_counterexample (false, true),
    four_conjugatedProj_counterexample (false, false)]
  simp only [kIntEntry, Int.cast_add, Int.cast_mul]
  ring

/-- The explicit unnormalized eigenvector `w` of `K = 4 H` for eigenvalue `5 + √17`
(Theorem `thm:counterexample`). -/
noncomputable def counterexampleVec : EuclideanSpace ℂ (FullIdx 2 (Fin 1) (Fin 1)) :=
  WithLp.toLp 2 fun p =>
    ((wInt0 (sixBitsEquiv p) : ℝ) + (wInt1 (sixBitsEquiv p) : ℝ) * Real.sqrt 17 : ℝ)

/-- `‖w‖^2 = 1972 - 476 √17` (Theorem `thm:counterexample`). -/
theorem norm_sq_counterexampleVec :
    ‖counterexampleVec‖ ^ 2 = 1972 - 476 * Real.sqrt 17 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ p : FullIdx 2 (Fin 1) (Fin 1),
      ‖counterexampleVec.ofLp p‖ ^ 2 =
        ((wInt0 (sixBitsEquiv p) * wInt0 (sixBitsEquiv p) +
          17 * (wInt1 (sixBitsEquiv p) * wInt1 (sixBitsEquiv p)) : ℤ) : ℝ) +
        ((2 * (wInt0 (sixBitsEquiv p) * wInt1 (sixBitsEquiv p)) : ℤ) : ℝ) * Real.sqrt 17 := by
    intro p
    simp only [counterexampleVec, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    push_cast
    nlinarith [h17]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul,
    Equiv.sum_comp sixBitsEquiv (fun b => ((wInt0 b * wInt0 b + 17 * (wInt1 b * wInt1 b) : ℤ) : ℝ)),
    Equiv.sum_comp sixBitsEquiv (fun b => ((2 * (wInt0 b * wInt1 b) : ℤ) : ℝ)),
    ← Int.cast_sum, ← Int.cast_sum]
  rw [sum_sixBits_eq_list (fun b => wInt0 b * wInt0 b + 17 * (wInt1 b * wInt1 b))
      (fun b hb => by simp [wInt0_eq_zero_of_not_mem b hb, wInt1_eq_zero_of_not_mem b hb]),
    sum_sixBits_eq_list (fun b => 2 * (wInt0 b * wInt1 b))
      (fun b hb => by simp [wInt0_eq_zero_of_not_mem b hb]),
    w_norm_sq_int0, w_norm_sq_int1]
  push_cast
  ring

theorem norm_sq_counterexampleVec_pos : 0 < ‖counterexampleVec‖ ^ 2 := by
  rw [norm_sq_counterexampleVec]
  have h17 : Real.sqrt 17 < 413 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

theorem norm_counterexampleVec_pos : 0 < ‖counterexampleVec‖ := by
  nlinarith [norm_sq_counterexampleVec_pos, norm_nonneg counterexampleVec]

/-- `K w = (5 + √17) w`, i.e., `(4 H) w = (5 + √17) w` (Theorem `thm:counterexample`). -/
theorem counterexampleVec_eigenvector :
    ((4 : ℂ) • sumConjugatedProj counterexampleResponses).toEuclideanLin counterexampleVec =
      ((5 + Real.sqrt 17 : ℝ) : ℂ) • counterexampleVec := by
  apply WithLp.ofLp_injective 2
  ext p
  change (((4 : ℂ) • sumConjugatedProj counterexampleResponses) *ᵥ counterexampleVec.ofLp) p =
    ((5 + Real.sqrt 17 : ℝ) : ℂ) * counterexampleVec.ofLp p
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
    four_sumConjugatedProj_counterexample]
  have hsplit :
      ∑ q : FullIdx 2 (Fin 1) (Fin 1),
        (kIntEntry (sixBitsEquiv p) (sixBitsEquiv q) : ℂ) * counterexampleVec.ofLp q =
      ((∑ q : SixBits, kIntEntry (sixBitsEquiv p) q * wInt0 q : ℤ) : ℂ) +
      ((∑ q : SixBits, kIntEntry (sixBitsEquiv p) q * wInt1 q : ℤ) : ℂ) * (Real.sqrt 17 : ℂ) := by
    have hsub : ∀ q : FullIdx 2 (Fin 1) (Fin 1),
        (kIntEntry (sixBitsEquiv p) (sixBitsEquiv q) : ℂ) * counterexampleVec.ofLp q =
          ((kIntEntry (sixBitsEquiv p) (sixBitsEquiv q) * wInt0 (sixBitsEquiv q) : ℤ) : ℂ) +
          ((kIntEntry (sixBitsEquiv p) (sixBitsEquiv q) * wInt1 (sixBitsEquiv q) : ℤ) : ℂ) *
            (Real.sqrt 17 : ℂ) := by
      intro q
      simp only [counterexampleVec, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
        Int.cast_mul]
      ring
    simp_rw [hsub]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul,
      Equiv.sum_comp sixBitsEquiv (fun b => ((kIntEntry (sixBitsEquiv p) b * wInt0 b : ℤ) : ℂ)),
      Equiv.sum_comp sixBitsEquiv (fun b => ((kIntEntry (sixBitsEquiv p) b * wInt1 b : ℤ) : ℂ)),
      ← Int.cast_sum, ← Int.cast_sum]
  rw [hsplit,
    sum_sixBits_eq_list (fun b => kIntEntry (sixBitsEquiv p) b * wInt0 b)
      (fun b hb => by simp [wInt0_eq_zero_of_not_mem b hb]),
    sum_sixBits_eq_list (fun b => kIntEntry (sixBitsEquiv p) b * wInt1 b)
      (fun b hb => by simp [wInt1_eq_zero_of_not_mem b hb]),
    kInt_mulVec_w0_list, kInt_mulVec_w1_list]
  have h17c : (Real.sqrt 17 : ℂ) * (Real.sqrt 17 : ℂ) = 17 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [counterexampleVec, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat]
  linear_combination -(wInt1 (sixBitsEquiv p) : ℂ) * h17c

/-- Normalized state vector `w / ‖w‖` for the two-copy counterexample. -/
noncomputable def counterexampleUnitVec : EuclideanSpace ℂ (FullIdx 2 (Fin 1) (Fin 1)) :=
  ((‖counterexampleVec‖⁻¹ : ℝ) : ℂ) • counterexampleVec

theorem norm_counterexampleUnitVec : ‖counterexampleUnitVec‖ = 1 := by
  simp only [counterexampleUnitVec, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ norm_counterexampleVec_pos.ne'

/-- Explicit two-copy strategy attaining winning probability `(5 + √17) / 16`
(Theorem `thm:counterexample`). -/
noncomputable def counterexampleStrategy : Strategy 2 (Fin 1) (Fin 1) where
  state := Cslib.Quantum.pureState counterexampleUnitVec
  isDensityMatrix := Cslib.Quantum.isDensityMatrix_pureState norm_counterexampleUnitVec
  responses := counterexampleResponses

/-- The explicit counterexample strategy attains exact winning probability `(5 + √17) / 16`. -/
theorem counterexampleStrategy_winProb :
    winProb counterexampleStrategy = (5 + Real.sqrt 17) / 16 := by
  rw [winProb_eq_trace_sumConjugatedProj]
  change ((2 : ℝ) ^ 2)⁻¹ *
    ((sumConjugatedProj counterexampleResponses *
      Cslib.Quantum.pureState counterexampleUnitVec).trace).re = _
  rw [trace_mul_pureState]
  have heig : (sumConjugatedProj counterexampleResponses).toEuclideanLin counterexampleUnitVec =
      (((5 + Real.sqrt 17) / 4 : ℝ) : ℂ) • counterexampleUnitVec := by
    have h4 : (4 : ℂ) • (sumConjugatedProj counterexampleResponses).toEuclideanLin
        counterexampleUnitVec =
        ((5 + Real.sqrt 17 : ℝ) : ℂ) • counterexampleUnitVec := by
      have hlin : (4 : ℂ) • (sumConjugatedProj counterexampleResponses).toEuclideanLin
          counterexampleUnitVec =
          ((4 : ℂ) • sumConjugatedProj counterexampleResponses).toEuclideanLin
            counterexampleUnitVec := by
        rw [map_smul, LinearMap.smul_apply]
      rw [hlin, counterexampleUnitVec, map_smul, counterexampleVec_eigenvector, smul_comm]
    calc (sumConjugatedProj counterexampleResponses).toEuclideanLin counterexampleUnitVec
      _ = (4 : ℂ)⁻¹ • ((4 : ℂ) • (sumConjugatedProj counterexampleResponses).toEuclideanLin
            counterexampleUnitVec) := by rw [smul_smul]; norm_num
      _ = (4 : ℂ)⁻¹ • (((5 + Real.sqrt 17 : ℝ) : ℂ) • counterexampleUnitVec) := by rw [h4]
      _ = (((5 + Real.sqrt 17) / 4 : ℝ) : ℂ) • counterexampleUnitVec := by
          rw [smul_smul]
          congr 1
          push_cast
          ring
  rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_counterexampleUnitVec]
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_one, one_pow, mul_one,
    Complex.ofReal_re]
  ring

/-- **Theorem `thm:counterexample` (Failure of strong parallel repetition)**:
`ω^*(QCG_2^{× 2}) ≥ (5 + √17) / 16 > 9 / 16`. -/
theorem twoCopy_counterexample_lower_bound :
    (5 + Real.sqrt 17) / 16 ≤ gameValue 2 ∧ (9 : ℝ) / 16 < (5 + Real.sqrt 17) / 16 := by
  constructor
  · rw [← counterexampleStrategy_winProb]
    exact winProb_le_gameValue counterexampleStrategy
  · have h17 : (4 : ℝ) < Real.sqrt 17 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith

/-! ### Remark `rem:gate-family`: Unitary equivalence for anti-diagonal gates `W_{α,β}` -/

private noncomputable def phaseW (α β : ℝ) (q : Bool × Bool) : ℂ :=
  if q.2 then 1 else if q.1 then Complex.exp (Complex.I * α) else Complex.exp (Complex.I * β)

private noncomputable def phaseSWW (α β : ℝ) (q : Bool × Bool) : ℂ :=
  phaseW α β (q.2, q.1)

private theorem phaseW_mul_star (α β : ℝ) (q : Bool × Bool) :
    phaseW α β q * star (phaseW α β q) = 1 := by
  rcases q with ⟨q0, q1⟩
  cases q0 <;> cases q1 <;>
    simp [phaseW, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add, mul_comm]

/-- Generalized two-qubit gate `G(α, β) = W_{α,β} ⊗ |0⟩⟨0| + I ⊗ |1⟩⟨1|` (Remark
`rem:gate-family`). -/
noncomputable def gateWUnit (α β : ℝ) : Matrix.unitaryGroup (Reg 2 × Fin 1) ℂ :=
  ⟨Matrix.of fun p q =>
      if (p.1 0, p.1 1) = permG (q.1 0, q.1 1) then phaseW α β (q.1 0, q.1 1) else 0,
    by
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
      ext ⟨a, ea⟩ ⟨b, eb⟩
      fin_cases ea; fin_cases eb
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_one]
      let q0 : Reg 2 := ![(permG (a 0, a 1)).1, (permG (a 0, a 1)).2]
      rw [Finset.sum_eq_single q0]
      · have hq0 : permG (q0 0, q0 1) = (a 0, a 1) := by
          simpa [q0] using permG_inv (a 0, a 1)
        by_cases hab : a = b
        · subst hab
          simp only [hq0, ↓reduceIte, phaseW_mul_star]
        · have hne : (a, (0 : Fin 1)) ≠ (b, 0) :=
            fun h => hab (by simpa using congrArg Prod.fst h)
          have hne' : (b 0, b 1) ≠ (a 0, a 1) := by
            intro h; apply hab; ext i; fin_cases i
            · exact (Prod.ext_iff.mp h).1.symm
            · exact (Prod.ext_iff.mp h).2.symm
          simp [hq0, hne, hne']
      · intro c _ hne
        have hne' : (a 0, a 1) ≠ permG (c 0, c 1) := by
          intro h; apply hne
          have hinv := congrArg permG h
          rw [permG_inv] at hinv
          ext i; fin_cases i
          · exact (Prod.ext_iff.mp hinv).1.symm
          · exact (Prod.ext_iff.mp hinv).2.symm
        simp [hne']
      · intro hm; exact (hm (Finset.mem_univ _)).elim⟩

/-- Conjugated generalized gate `SW * G(α, β) * SW` (Remark `rem:gate-family`). -/
noncomputable def gateSWWUnit (α β : ℝ) : Matrix.unitaryGroup (Reg 2 × Fin 1) ℂ :=
  swapUnit * gateWUnit α β * swapUnit

/-- Generalized two-copy response family using `W_{α,β}` (Remark `rem:gate-family`). -/
noncomputable def gateFamilyResponses (α β : ℝ) : ResponseUnitaries 2 (Fin 1) (Fin 1) where
  alice x :=
    if x = ![false, true] then gateWUnit α β
    else if x = ![true, false] then gateSWWUnit α β
    else 1
  bob x :=
    if x = ![true, false] then gateWUnit α β
    else if x = ![false, true] then gateSWWUnit α β
    else 1

private theorem gateWUnit_pi_zero : gateWUnit Real.pi 0 = gateGUnit := by
  apply Subtype.ext
  ext ⟨a, ea⟩ ⟨b, eb⟩
  fin_cases ea; fin_cases eb
  simp only [gateWUnit, gateGUnit, Matrix.of_apply, phaseW, signG]
  split_ifs with h0 h1 h2
  · norm_num
  · rw [mul_comm, Complex.exp_pi_mul_I]
    norm_num
  · simp
  · rfl

theorem gateFamilyResponses_pi_zero :
    gateFamilyResponses Real.pi 0 = counterexampleResponses := by
  ext x p q <;>
    simp [gateFamilyResponses, counterexampleResponses, gateSWWUnit, gateSWGUnit,
      gateWUnit_pi_zero]

private def bitReal (b : Bool) : ℝ := if b then 1 else 0

private noncomputable def phaseDiagEntry (α β : ℝ) (p : FullIdx 2 (Fin 1) (Fin 1)) : ℂ :=
  Complex.exp (Complex.I * (((β - α) / 2 : ℝ) *
    (-(bitReal (p.1 0) + bitReal (p.1 1)) +
      (bitReal (p.2.1.1 0) + bitReal (p.2.1.1 1)) +
      (bitReal (p.2.2.1 0) + bitReal (p.2.2.1 1))) : ℝ))

/-- Diagonal phase unitary conjugating the `W_{0,0}` averaged acceptance operator to the `W_{α,β}`
averaged acceptance operator (Remark `rem:gate-family`). -/
noncomputable def phaseDiagUnit (α β : ℝ) :
    Matrix.unitaryGroup (FullIdx 2 (Fin 1) (Fin 1)) ℂ :=
  ⟨Matrix.diagonal (phaseDiagEntry α β), by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext p q
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : p = q
    · subst h
      simp only [↓reduceIte, phaseDiagEntry, Pi.star_apply, RCLike.star_def, ← Complex.exp_conj,
        ← Complex.exp_add]
      have h0 : Complex.I * (((β - α) / 2 *
            (-(bitReal (p.1 0) + bitReal (p.1 1)) +
              (bitReal (p.2.1.1 0) + bitReal (p.2.1.1 1)) +
              (bitReal (p.2.2.1 0) + bitReal (p.2.2.1 1))) : ℝ) : ℂ) +
          (starRingEnd ℂ) (Complex.I * (((β - α) / 2 *
            (-(bitReal (p.1 0) + bitReal (p.1 1)) +
              (bitReal (p.2.1.1 0) + bitReal (p.2.1.1 1)) +
              (bitReal (p.2.2.1 0) + bitReal (p.2.2.1 1))) : ℝ) : ℂ)) = 0 := by
        rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [h0, Complex.exp_zero]
    · simp [h]⟩

private theorem gateSWWUnit_apply (α β : ℝ) (a b : Reg 2) (ea eb : Fin 1) :
    (gateSWWUnit α β : Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ) (a, ea) (b, eb) =
      if (a 0, a 1) = permSWG (b 0, b 1) then phaseSWW α β (b 0, b 1) else 0 := by
  fin_cases ea; fin_cases eb
  change ((swapUnit : Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ) *
      (gateWUnit α β : Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ) *
      (swapUnit : Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ)) (a, 0) (b, 0) = _
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, swapUnit_apply, gateWUnit,
    Matrix.of_apply]
  rw [Finset.sum_eq_single (swapReg b)]
  · rw [Finset.sum_eq_single (swapReg a)]
    · rw [swapReg_swapReg]
      simp only [↓reduceIte, and_self, one_mul, mul_one, swapReg_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, phaseSWW]
      have h1 : ((a 1, a 0) = permG (b 1, b 0)) ↔ ((a 0, a 1) = permSWG (b 0, b 1)) := by
        cases a 0 <;> cases a 1 <;> cases b 0 <;> cases b 1 <;> decide
      by_cases hp : (a 0, a 1) = permSWG (b 0, b 1)
      · have hp' : (a 1, a 0) = permG (b 1, b 0) := h1.mpr hp
        simp only [hp, hp', ↓reduceIte]
      · have hp' : (a 1, a 0) ≠ permG (b 1, b 0) := fun h => hp (h1.mp h)
        simp only [hp, hp', ↓reduceIte]
    · intro c _ hne
      have hne' : a ≠ swapReg c := fun h => hne (by rw [h, swapReg_swapReg])
      simp [hne']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro c _ hne
    simp [hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private noncomputable def phaseChall (α β : ℝ) (x : Bool × Bool) (p : SixBits) : ℂ :=
  let (_, _, a0, a1, b0, b1) := p
  match x with
  | (false, false) => 1
  | (true, true) => 1
  | (false, true) => phaseW α β (a0, a1) * phaseSWW α β (b0, b1)
  | (true, false) => phaseSWW α β (a0, a1) * phaseW α β (b0, b1)

private theorem gateFamily_responseOp_apply (α β : ℝ) (x : Bool × Bool)
    (p q : FullIdx 2 (Fin 1) (Fin 1)) :
    responseOp (gateFamilyResponses α β) ![x.1, x.2] p q =
      if sixBitsEquiv p = permChall x (sixBitsEquiv q) then
        phaseChall α β x (sixBitsEquiv q)
      else 0 := by
  rcases p with ⟨r, ⟨a, ea⟩, ⟨b, eb⟩⟩
  rcases q with ⟨r', ⟨a', ea'⟩, ⟨b', eb'⟩⟩
  fin_cases ea; fin_cases eb; fin_cases ea'; fin_cases eb'
  rw [responseOp_eq]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, sixBitsEquiv, Equiv.coe_fn_mk]
  have hr_iff : r = r' ↔ r 0 = r' 0 ∧ r 1 = r' 1 := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption
  have ha_iff : a = a' ↔ a 0 = a' 0 ∧ a 1 = a' 1 := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption
  have hb_iff : b = b' ↔ b 0 = b' 0 ∧ b 1 = b' 1 := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption
  rcases x with ⟨x0, x1⟩
  cases x0 <;> cases x1
  · have h1 : (![false, false] : Challenge 2) ≠ ![false, true] := by decide
    have h2 : (![false, false] : Challenge 2) ≠ ![true, false] := by decide
    simp only [gateFamilyResponses, h1, h2, ↓reduceIte, OneMemClass.coe_one, Matrix.one_apply,
      Prod.mk.injEq, and_true, permChall, phaseChall, hr_iff, ha_iff, hb_iff]
    by_cases hr0 : r 0 = r' 0 <;> by_cases hr1 : r 1 = r' 1 <;>
      by_cases ha0 : a 0 = a' 0 <;> by_cases ha1 : a 1 = a' 1 <;>
      by_cases hb0 : b 0 = b' 0 <;> by_cases hb1 : b 1 = b' 1 <;>
      simp [hr0, hr1, ha0, ha1, hb0, hb1]
  · have h2 : (![false, true] : Challenge 2) ≠ ![true, false] := by decide
    have hA : (gateFamilyResponses α β).alice ![false, true] = gateWUnit α β := by
      simp [gateFamilyResponses]
    have hB : (gateFamilyResponses α β).bob ![false, true] = gateSWWUnit α β := by
      simp [gateFamilyResponses, h2]
    rw [hA, hB, gateSWWUnit_apply]
    simp only [gateWUnit, Matrix.of_apply, permChall, phaseChall, Prod.mk.injEq, hr_iff]
    by_cases hr0 : r 0 = r' 0 <;> by_cases hr1 : r 1 = r' 1 <;>
      by_cases ha0 : a 0 = (permG (a' 0, a' 1)).1 <;>
      by_cases ha1 : a 1 = (permG (a' 0, a' 1)).2 <;>
      by_cases hb0 : b 0 = (permSWG (b' 0, b' 1)).1 <;>
      by_cases hb1 : b 1 = (permSWG (b' 0, b' 1)).2 <;>
      simp [hr0, hr1, ha0, ha1, hb0, hb1, Prod.ext_iff]
  · have h1 : (![true, false] : Challenge 2) ≠ ![false, true] := by decide
    have hA : (gateFamilyResponses α β).alice ![true, false] = gateSWWUnit α β := by
      simp [gateFamilyResponses, h1]
    have hB : (gateFamilyResponses α β).bob ![true, false] = gateWUnit α β := by
      simp [gateFamilyResponses]
    rw [hA, hB, gateSWWUnit_apply]
    simp only [gateWUnit, Matrix.of_apply, permChall, phaseChall, Prod.mk.injEq, hr_iff]
    by_cases hr0 : r 0 = r' 0 <;> by_cases hr1 : r 1 = r' 1 <;>
      by_cases ha0 : a 0 = (permSWG (a' 0, a' 1)).1 <;>
      by_cases ha1 : a 1 = (permSWG (a' 0, a' 1)).2 <;>
      by_cases hb0 : b 0 = (permG (b' 0, b' 1)).1 <;>
      by_cases hb1 : b 1 = (permG (b' 0, b' 1)).2 <;>
      simp [hr0, hr1, ha0, ha1, hb0, hb1, Prod.ext_iff]
  · have h1 : (![true, true] : Challenge 2) ≠ ![false, true] := by decide
    have h2 : (![true, true] : Challenge 2) ≠ ![true, false] := by decide
    simp only [gateFamilyResponses, h1, h2, ↓reduceIte, OneMemClass.coe_one, Matrix.one_apply,
      Prod.mk.injEq, and_true, permChall, phaseChall, hr_iff, ha_iff, hb_iff]
    by_cases hr0 : r 0 = r' 0 <;> by_cases hr1 : r 1 = r' 1 <;>
      by_cases ha0 : a 0 = a' 0 <;> by_cases ha1 : a 1 = a' 1 <;>
      by_cases hb0 : b 0 = b' 0 <;> by_cases hb1 : b 1 = b' 1 <;>
      simp [hr0, hr1, ha0, ha1, hb0, hb1]

private theorem gateFamily_conjugatedProj_apply (α β : ℝ) (x : Bool × Bool)
    (p q : FullIdx 2 (Fin 1) (Fin 1)) :
    conjugatedProj (gateFamilyResponses α β) ![x.1, x.2] p q =
      star (phaseChall α β x (sixBitsEquiv p)) *
        acceptProj ![x.1, x.2] (sixBitsEquiv.symm (permChall x (sixBitsEquiv p)))
          (sixBitsEquiv.symm (permChall x (sixBitsEquiv q))) *
        phaseChall α β x (sixBitsEquiv q) := by
  rw [conjugatedProj_eq]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gateFamily_responseOp_apply]
  rw [Finset.sum_eq_single (sixBitsEquiv.symm (permChall x (sixBitsEquiv q)))]
  · rw [Finset.sum_mul, Finset.sum_eq_single (sixBitsEquiv.symm (permChall x (sixBitsEquiv p)))]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    · intro r _ hne
      have hne' : sixBitsEquiv r ≠ permChall x (sixBitsEquiv p) := fun h =>
        hne (sixBitsEquiv.injective (by simpa using h))
      simp [hne']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro r _ hne
    have hne' : sixBitsEquiv r ≠ permChall x (sixBitsEquiv q) := fun h =>
      hne (sixBitsEquiv.injective (by simpa using h))
    simp [hne']
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem phaseW_rel (α β : ℝ) (u0 u1 v0 v1 : Bool) (h1 : u1 = v1) :
    star (phaseW α β (u0, u1)) * phaseW α β (v0, v1) =
      Complex.exp (Complex.I * (((β - α) / 2 : ℝ) *
        ((bitReal u0 + bitReal u1 - bitReal (permG (u0, u1)).1) -
          (bitReal v0 + bitReal v1 - bitReal (permG (v0, v1)).1)) : ℝ)) := by
  subst h1
  cases u1 <;> cases u0 <;> cases v0 <;>
    simp only [phaseW, permG, bitReal, ↓reduceIte, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add,
      map_mul, Complex.conj_I, Complex.conj_ofReal, star_one, mul_one]
  all_goals
    first
    | (rw [← Complex.exp_zero]; congr 1; push_cast; ring)
    | (congr 1; push_cast; ring)

private theorem phaseSWW_rel (α β : ℝ) (u0 u1 v0 v1 : Bool) (h0 : u0 = v0) :
    star (phaseSWW α β (u0, u1)) * phaseSWW α β (v0, v1) =
      Complex.exp (Complex.I * (((β - α) / 2 : ℝ) *
        ((bitReal u0 + bitReal u1 - bitReal (permSWG (u0, u1)).2) -
          (bitReal v0 + bitReal v1 - bitReal (permSWG (v0, v1)).2)) : ℝ)) := by
  have h := phaseW_rel α β u1 u0 v1 v0 h0
  cases u0 <;> cases v0 <;>
    simpa only [phaseSWW, permSWG, permG, ↓reduceIte, Bool.false_eq_true, add_comm] using h

private theorem gateFamily_conj_term (α β : ℝ) (x : Bool × Bool) :
    (phaseDiagUnit α β : Matrix _ _ ℂ) *
      conjugatedProj (gateFamilyResponses 0 0) ![x.1, x.2] *
      (phaseDiagUnit α β : Matrix _ _ ℂ)ᴴ =
      conjugatedProj (gateFamilyResponses α β) ![x.1, x.2] := by
  rcases x with ⟨x0, x1⟩
  ext p q
  change (Matrix.diagonal (phaseDiagEntry α β) *
      conjugatedProj (gateFamilyResponses 0 0) ![x0, x1] *
      (Matrix.diagonal (phaseDiagEntry α β))ᴴ) p q = _
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    gateFamily_conjugatedProj_apply 0 0 (x0, x1) p q,
    gateFamily_conjugatedProj_apply α β (x0, x1) p q]
  have h00 : phaseChall 0 0 (x0, x1) (sixBitsEquiv p) = 1 ∧
      phaseChall 0 0 (x0, x1) (sixBitsEquiv q) = 1 := by
    cases x0 <;> cases x1 <;> simp [phaseChall, phaseW, phaseSWW]
  rw [h00.1, h00.2, star_one, one_mul, mul_one]
  by_cases hpi : acceptProj ![x0, x1] (sixBitsEquiv.symm (permChall (x0, x1) (sixBitsEquiv p)))
      (sixBitsEquiv.symm (permChall (x0, x1) (sixBitsEquiv q))) = 0
  · simp [hpi]
  · -- Extract register equalities forced by `acceptProj ≠ 0`
    rcases p with ⟨r, ⟨a, ea⟩, ⟨b, eb⟩⟩
    rcases q with ⟨r', ⟨a', ea'⟩, ⟨b', eb'⟩⟩
    fin_cases ea; fin_cases eb; fin_cases ea'; fin_cases eb'
    have h4ne : fourPiInt (x0, x1) (permChall (x0, x1) (r 0, r 1, a 0, a 1, b 0, b 1))
        (permChall (x0, x1) (r' 0, r' 1, a' 0, a' 1, b' 0, b' 1)) ≠ 0 := by
      intro h0
      apply hpi
      have h4 := four_acceptProj_eq (x0, x1)
        (sixBitsEquiv.symm (permChall (x0, x1) (sixBitsEquiv (r, (a, 0), (b, 0)))))
        (sixBitsEquiv.symm (permChall (x0, x1) (sixBitsEquiv (r', (a', 0), (b', 0)))))
      simp only [Equiv.apply_symm_apply, sixBitsEquiv, Equiv.coe_fn_mk] at h4
      rw [h0, Int.cast_zero] at h4
      exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
    suffices hsuff :
        phaseDiagEntry α β (r, (a, 0), (b, 0)) * star (phaseDiagEntry α β (r', (a', 0), (b', 0))) =
          star (phaseChall α β (x0, x1) (r 0, r 1, a 0, a 1, b 0, b 1)) *
            phaseChall α β (x0, x1) (r' 0, r' 1, a' 0, a' 1, b' 0, b' 1) by
      calc phaseDiagEntry α β (r, (a, 0), (b, 0)) *
              acceptProj ![x0, x1]
                (sixBitsEquiv.symm (permChall (x0, x1) (sixBitsEquiv (r, (a, 0), (b, 0)))))
                (sixBitsEquiv.symm (permChall (x0, x1) (sixBitsEquiv (r', (a', 0), (b', 0))))) *
              star (phaseDiagEntry α β (r', (a', 0), (b', 0)))
        _ = (phaseDiagEntry α β (r, (a, 0), (b, 0)) *
              star (phaseDiagEntry α β (r', (a', 0), (b', 0)))) *
              acceptProj ![x0, x1]
                (sixBitsEquiv.symm (permChall (x0, x1) (sixBitsEquiv (r, (a, 0), (b, 0)))))
                (sixBitsEquiv.symm (permChall (x0, x1) (sixBitsEquiv (r', (a', 0), (b', 0))))) :=
            by ring
        _ = (star (phaseChall α β (x0, x1) (r 0, r 1, a 0, a 1, b 0, b 1)) *
              phaseChall α β (x0, x1) (r' 0, r' 1, a' 0, a' 1, b' 0, b' 1)) *
              acceptProj ![x0, x1]
                (sixBitsEquiv.symm (permChall (x0, x1) (sixBitsEquiv (r, (a, 0), (b, 0)))))
                (sixBitsEquiv.symm (permChall (x0, x1) (sixBitsEquiv (r', (a', 0), (b', 0))))) :=
            by rw [hsuff]
        _ = _ := by simp only [sixBitsEquiv, Equiv.coe_fn_mk]; ring
    have hdiag : phaseDiagEntry α β (r, (a, 0), (b, 0)) *
        star (phaseDiagEntry α β (r', (a', 0), (b', 0))) =
        Complex.exp (Complex.I * (((β - α) / 2 : ℝ) *
          ((-(bitReal (r 0) + bitReal (r 1)) + (bitReal (a 0) + bitReal (a 1)) +
            (bitReal (b 0) + bitReal (b 1))) -
          (-(bitReal (r' 0) + bitReal (r' 1)) + (bitReal (a' 0) + bitReal (a' 1)) +
            (bitReal (b' 0) + bitReal (b' 1)))) : ℝ)) := by
      simp only [phaseDiagEntry, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add,
        map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 1
      push_cast
      ring
    rw [hdiag]
    cases x0 <;> cases x1
    · -- x = (false, false)
      simp only [fourPiInt, permChall, ↓reduceIte] at h4ne
      have hcond1 : r 0 = a 0 ∧ r' 0 = a' 0 ∧ b 0 = b' 0 := by
        by_contra hc; simp [hc] at h4ne
      have hcond2 : r 1 = a 1 ∧ r' 1 = a' 1 ∧ b 1 = b' 1 := by
        by_contra hc; simp [hc] at h4ne
      simp only [phaseChall, star_one, mul_one]
      rw [hcond1.1, hcond1.2.1, hcond1.2.2, hcond2.1, hcond2.2.1, hcond2.2.2]
      have hz : Complex.I * (((β - α) / 2 *
          ((-(bitReal (a 0) + bitReal (a 1)) + (bitReal (a 0) + bitReal (a 1)) +
            (bitReal (b' 0) + bitReal (b' 1))) -
          (-(bitReal (a' 0) + bitReal (a' 1)) + (bitReal (a' 0) + bitReal (a' 1)) +
            (bitReal (b' 0) + bitReal (b' 1)))) : ℝ) : ℂ) = 0 := by
        push_cast; ring
      rw [hz, Complex.exp_zero]
    · -- x = (false, true)
      simp only [fourPiInt, permChall, ↓reduceIte, Bool.true_eq_false] at h4ne
      have hcond1 : r 0 = (permG (a 0, a 1)).1 ∧ r' 0 = (permG (a' 0, a' 1)).1 ∧
          (permSWG (b 0, b 1)).1 = (permSWG (b' 0, b' 1)).1 := by
        by_contra hc; simp [hc] at h4ne
      have hcond2 : r 1 = (permSWG (b 0, b 1)).2 ∧ r' 1 = (permSWG (b' 0, b' 1)).2 ∧
          (permG (a 0, a 1)).2 = (permG (a' 0, a' 1)).2 := by
        by_contra hc; simp [hc] at h4ne
      have ha1 : a 1 = a' 1 := by
        have h := hcond2.2.2
        cases ha1' : a 1 <;> cases ha1'' : a' 1 <;> simp [permG, ha1', ha1''] at h ⊢
      have hb0 : b 0 = b' 0 := by
        have h := hcond1.2.2
        cases hb0' : b 0 <;> cases hb0'' : b' 0 <;> simp [permSWG, hb0', hb0''] at h ⊢
      simp only [phaseChall, star_mul]
      calc Complex.exp _
        _ = (star (phaseW α β (a 0, a 1)) * phaseW α β (a' 0, a' 1)) *
              (star (phaseSWW α β (b 0, b 1)) * phaseSWW α β (b' 0, b' 1)) := by
            rw [phaseW_rel α β (a 0) (a 1) (a' 0) (a' 1) ha1,
              phaseSWW_rel α β (b 0) (b 1) (b' 0) (b' 1) hb0, ← Complex.exp_add,
              hcond1.1, hcond1.2.1, hcond2.1, hcond2.2.1]
            congr 1; push_cast; ring
        _ = _ := by ring
    · -- x = (true, false)
      simp only [fourPiInt, permChall, ↓reduceIte, Bool.true_eq_false] at h4ne
      have hcond1 : r 0 = (permG (b 0, b 1)).1 ∧ r' 0 = (permG (b' 0, b' 1)).1 ∧
          (permSWG (a 0, a 1)).1 = (permSWG (a' 0, a' 1)).1 := by
        by_contra hc; simp [hc] at h4ne
      have hcond2 : r 1 = (permSWG (a 0, a 1)).2 ∧ r' 1 = (permSWG (a' 0, a' 1)).2 ∧
          (permG (b 0, b 1)).2 = (permG (b' 0, b' 1)).2 := by
        by_contra hc; simp [hc] at h4ne
      have ha0 : a 0 = a' 0 := by
        have h := hcond1.2.2
        cases ha0' : a 0 <;> cases ha0'' : a' 0 <;> simp [permSWG, ha0', ha0''] at h ⊢
      have hb1 : b 1 = b' 1 := by
        have h := hcond2.2.2
        cases hb1' : b 1 <;> cases hb1'' : b' 1 <;> simp [permG, hb1', hb1''] at h ⊢
      simp only [phaseChall, star_mul]
      calc Complex.exp _
        _ = (star (phaseSWW α β (a 0, a 1)) * phaseSWW α β (a' 0, a' 1)) *
              (star (phaseW α β (b 0, b 1)) * phaseW α β (b' 0, b' 1)) := by
            rw [phaseSWW_rel α β (a 0) (a 1) (a' 0) (a' 1) ha0,
              phaseW_rel α β (b 0) (b 1) (b' 0) (b' 1) hb1, ← Complex.exp_add,
              hcond1.1, hcond1.2.1, hcond2.1, hcond2.2.1]
            congr 1; push_cast; ring
        _ = _ := by ring
    · -- x = (true, true)
      simp only [fourPiInt, permChall, ↓reduceIte, Bool.true_eq_false] at h4ne
      have hcond1 : r 0 = b 0 ∧ r' 0 = b' 0 ∧ a 0 = a' 0 := by
        by_contra hc; simp [hc] at h4ne
      have hcond2 : r 1 = b 1 ∧ r' 1 = b' 1 ∧ a 1 = a' 1 := by
        by_contra hc; simp [hc] at h4ne
      simp only [phaseChall, star_one, mul_one]
      rw [hcond1.1, hcond1.2.1, hcond1.2.2, hcond2.1, hcond2.2.1, hcond2.2.2]
      have hz : Complex.I * (((β - α) / 2 *
          ((-(bitReal (b 0) + bitReal (b 1)) + (bitReal (a' 0) + bitReal (a' 1)) +
            (bitReal (b 0) + bitReal (b 1))) -
          (-(bitReal (b' 0) + bitReal (b' 1)) + (bitReal (a' 0) + bitReal (a' 1)) +
            (bitReal (b' 0) + bitReal (b' 1)))) : ℝ) : ℂ) = 0 := by
        push_cast; ring
      rw [hz, Complex.exp_zero]

/-- **Remark `rem:gate-family`**: For every `α, β ∈ ℝ`, the summed acceptance operator for the
anti-diagonal gate `W_{α,β}` is unitarily equivalent to the `W_{0,0}` (Pauli `X`) operator under
the diagonal phase conjugation `phaseDiagUnit α β`. -/
theorem gateFamily_unitary_equiv (α β : ℝ) :
    (phaseDiagUnit α β : Matrix _ _ ℂ) *
      sumConjugatedProj (gateFamilyResponses 0 0) *
      (phaseDiagUnit α β : Matrix _ _ ℂ)ᴴ =
      sumConjugatedProj (gateFamilyResponses α β) := by
  rw [sumConjugatedProj_eq, sumConjugatedProj_eq, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [hx]
  exact gateFamily_conj_term α β (x 0, x 1)

/-- **Remark `rem:gate-family` (invariance of strategy value)**: For all `α, β ∈ ℝ`, replacing
`-iY` by `W_{α,β}` preserves the operator norm of `∑_x S_x^\dagger Π_x S_x`, and therefore leaves
the optimal strategy value over `ρ` unchanged. -/
theorem gateFamily_opNorm_eq (α β : ℝ) :
    ‖sumConjugatedProj (gateFamilyResponses α β)‖ =
      ‖sumConjugatedProj counterexampleResponses‖ := by
  have h1 : ∀ a b : ℝ,
      ‖sumConjugatedProj (gateFamilyResponses a b)‖ =
        ‖sumConjugatedProj (gateFamilyResponses 0 0)‖ := by
    intro a b
    rw [← gateFamily_unitary_equiv a b]
    have hU : (phaseDiagUnit a b : Matrix _ _ ℂ)ᴴ ∈
        Matrix.unitaryGroup (FullIdx 2 (Fin 1) (Fin 1)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp (phaseDiagUnit a b).2
    simpa only [Matrix.conjTranspose_conjTranspose] using
      l2_opNorm_conj_unitary hU (sumConjugatedProj (gateFamilyResponses 0 0))
  rw [h1 α β, ← h1 Real.pi 0, gateFamilyResponses_pi_zero]

/-! ### Proposition `prop:challenge-independent`: Challenge-independent strategies -/

/-- Coordinatewise tensor factorization of the averaged acceptance operator
`2^{-n} ∑_x Π_x = ((1/2)(Γ^A + Γ^B))^{⊗ n} ⊗ I_{E_A E_B}` (Proposition
`prop:challenge-independent`). -/
theorem avgAcceptProj_eq_reindex_tensorPi {n : ℕ} {EA EB : Type*}
    [DecidableEq EA] [DecidableEq EB] :
    ((2 : ℂ) ^ n)⁻¹ • (∑ x : Challenge n, acceptProj (EA := EA) (EB := EB) x) =
      Matrix.reindex (coordEquiv n EA EB) (coordEquiv n EA EB)
        (tensorPi (fun _ : Fin n => (2 : ℂ)⁻¹ • (gammaA + gammaB)) ⊗ₖ
          (1 : Matrix (EA × EB) (EA × EB) ℂ)) := by
  have hlin : ∀ (S : Finset (Challenge n))
      (F : Challenge n → Matrix ((Fin n → SingleIdx) × (EA × EB))
        ((Fin n → SingleIdx) × (EA × EB)) ℂ),
      ∑ x ∈ S, Matrix.reindex (coordEquiv n EA EB) (coordEquiv n EA EB) (F x) =
        Matrix.reindex (coordEquiv n EA EB) (coordEquiv n EA EB) (∑ x ∈ S, F x) := by
    intro S F
    ext p q
    simp only [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hsmul : ∀ (c : ℂ)
      (M : Matrix ((Fin n → SingleIdx) × (EA × EB))
        ((Fin n → SingleIdx) × (EA × EB)) ℂ),
      c • Matrix.reindex (coordEquiv n EA EB) (coordEquiv n EA EB) M =
        Matrix.reindex (coordEquiv n EA EB) (coordEquiv n EA EB) (c • M) := by
    intro c M
    ext p q
    simp only [Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp_rw [acceptProj_eq_reindex_tensorPi]
  rw [hlin, hsmul]
  congr 1
  ext ⟨s, ⟨ea, eb⟩⟩ ⟨s', ⟨ea', eb'⟩⟩
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, tensorPi_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases he : (ea, eb) = (ea', eb')
  · simp only [he, ↓reduceIte, mul_one]
    have hsum :
        ∑ x : Challenge n,
          ∏ j : Fin n, (if x j = false then gammaA else gammaB) (s j) (s' j) =
        ∏ j : Fin n, (gammaA (s j) (s' j) + gammaB (s j) (s' j)) := by
      let f : Fin n → Bool → ℂ := fun j bj =>
        (if bj = false then gammaA else gammaB) (s j) (s' j)
      change ∑ x : Fin n → Bool, ∏ j : Fin n, f j (x j) = _
      rw [← Fintype.prod_sum f]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fintype.sum_bool]
      simp only [f, Bool.true_eq_false, ↓reduceIte]
      ring
    rw [hsum]
    have hpow : ((2 : ℂ) ^ n)⁻¹ = ∏ _j : Fin n, (2 : ℂ)⁻¹ := by
      simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Matrix.add_apply]
  · simp [he]

/-- `‖2^{-n} ∑_x Π_x‖ = (3 / 4)^n` for arbitrary finite nonempty private registers `E_A, E_B`
(Proposition `prop:challenge-independent`). -/
theorem l2_opNorm_avgAcceptProj {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Nonempty EA]
    [Fintype EB] [DecidableEq EB] [Nonempty EB] :
    ‖((2 : ℂ) ^ n)⁻¹ • (∑ x : Challenge n, acceptProj (EA := EA) (EB := EB) x)‖ =
      (3 / 4 : ℝ) ^ n := by
  rw [avgAcceptProj_eq_reindex_tensorPi, l2_opNorm_reindex, l2_opNorm_kronecker,
    l2_opNorm_tensorPi, l2_opNorm_one_eq, mul_one]
  have hsingle : ‖(2 : ℂ)⁻¹ • (gammaA + gammaB)‖ = (3 / 4 : ℝ) := by
    rw [norm_smul, l2_opNorm_gammaA_add_gammaB]
    norm_num
  simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For every challenge-independent response family, `2^{-n} ‖∑_x P_x‖ = (3 / 4)^n`. -/
theorem challengeIndependent_sumConjugatedProj_norm {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Nonempty EA]
    [Fintype EB] [DecidableEq EB] [Nonempty EB]
    {resp : ResponseUnitaries n EA EB} (h : IsChallengeIndependent resp) :
    ((2 : ℝ) ^ n)⁻¹ * ‖sumConjugatedProj resp‖ = (3 / 4 : ℝ) ^ n := by
  let x0 : Challenge n := fun _ => false
  have hS_const : ∀ x : Challenge n, responseOp resp x = responseOp resp x0 := by
    intro x
    rw [responseOp_eq, responseOp_eq, (isChallengeIndependent_iff resp).mp h |>.1 x x0,
      (isChallengeIndependent_iff resp).mp h |>.2 x x0]
  have hsum : sumConjugatedProj resp =
      (responseOp resp x0)ᴴ * (∑ x : Challenge n, acceptProj x) * responseOp resp x0 := by
    rw [sumConjugatedProj_eq, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [conjugatedProj_eq, hS_const x]
  have hnorm_smul : ((2 : ℝ) ^ n)⁻¹ * ‖sumConjugatedProj resp‖ =
      ‖((2 : ℂ) ^ n)⁻¹ • (∑ x : Challenge n, acceptProj (EA := EA) (EB := EB) x)‖ := by
    rw [hsum, l2_opNorm_conj_unitary (responseOp_mem_unitaryGroup resp x0), norm_smul]
    congr 1
    simp only [norm_inv, norm_pow, Complex.norm_ofNat]
  rw [hnorm_smul, l2_opNorm_avgAcceptProj]

/-- Every challenge-independent strategy on arbitrary finite nonempty private registers has
winning probability at most `(3 / 4)^n`. -/
theorem winProb_le_of_isChallengeIndependent {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Nonempty EA]
    [Fintype EB] [DecidableEq EB] [Nonempty EB]
    {s : Strategy n EA EB} (h : IsChallengeIndependent s.responses) :
    winProb s ≤ (3 / 4 : ℝ) ^ n := by
  calc winProb s
    _ ≤ ((2 : ℝ) ^ n)⁻¹ * ‖sumConjugatedProj s.responses‖ :=
        winProb_le_l2_opNorm_sumConjugatedProj s
    _ = (3 / 4 : ℝ) ^ n := challengeIndependent_sumConjugatedProj_norm h

/-- **Proposition `prop:challenge-independent`**: For every `n`, the optimal value of
`QCG_2^{× n}` over challenge-independent strategies is exactly `(3 / 4)^n`. -/
theorem challengeIndependentValue_eq (n : ℕ) :
    challengeIndependentValue n = (3 / 4 : ℝ) ^ n := by
  obtain ⟨s0, hs0_resp, hs0_win⟩ :=
    exists_strategy_winProb_eq_l2_opNorm (trivialResponses n (Fin (1 : ℕ+)) (Fin (1 : ℕ+)))
  have hs0_ci : IsChallengeIndependent s0.responses := by
    rw [hs0_resp]
    exact trivialResponses_isChallengeIndependent n (Fin (1 : ℕ+)) (Fin (1 : ℕ+))
  have hs0_val : winProb s0 = (3 / 4 : ℝ) ^ n := by
    rw [hs0_win, ← l2_opNorm_sumConjugatedProj_eq_blockGram, ← hs0_resp]
    exact challengeIndependent_sumConjugatedProj_norm hs0_ci
  let S := { v : ℝ |
    ∃ (dA dB : ℕ+) (s : Strategy n (Fin dA) (Fin dB)),
      IsChallengeIndependent s.responses ∧ winProb s = v }
  have hmem : (3 / 4 : ℝ) ^ n ∈ S := ⟨1, 1, s0, hs0_ci, hs0_val⟩
  rw [challengeIndependentValue_eq_sSup]
  apply le_antisymm
  · refine csSup_le ⟨(3 / 4 : ℝ) ^ n, hmem⟩ ?_
    rintro _ ⟨dA, dB, s, hci, rfl⟩
    exact winProb_le_of_isChallengeIndependent hci
  · refine le_csSup ?_ hmem
    refine ⟨(3 / 4 : ℝ) ^ n, ?_⟩
    rintro _ ⟨dA, dB, s, hci, rfl⟩
    exact winProb_le_of_isChallengeIndependent hci

/-- Consequence of **Proposition `prop:challenge-independent`**: every strategy with value
strictly exceeding `(3 / 4)^n` is challenge-dependent. -/
theorem not_challengeIndependent_of_gt_pow {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Nonempty EA]
    [Fintype EB] [DecidableEq EB] [Nonempty EB]
    {s : Strategy n EA EB} (hgt : (3 / 4 : ℝ) ^ n < winProb s) :
    ¬ IsChallengeIndependent s.responses := by
  intro hci
  exact not_lt.mpr (winProb_le_of_isChallengeIndependent hci) hgt

/-- Lower bound `(3 / 4)^n ≤ ω^*(QCG_2^{× n})` (Eq. `eq:previous`). -/
theorem gameValue_ge_three_fourths_pow (n : ℕ) :
    (3 / 4 : ℝ) ^ n ≤ gameValue n := by
  obtain ⟨s0, hs0_resp, hs0_win⟩ :=
    exists_strategy_winProb_eq_l2_opNorm (trivialResponses n (Fin (1 : ℕ+)) (Fin (1 : ℕ+)))
  have hs0_ci : IsChallengeIndependent s0.responses := by
    rw [hs0_resp]
    exact trivialResponses_isChallengeIndependent n (Fin (1 : ℕ+)) (Fin (1 : ℕ+))
  have hs0_val : winProb s0 = (3 / 4 : ℝ) ^ n := by
    rw [hs0_win, ← l2_opNorm_sumConjugatedProj_eq_blockGram, ← hs0_resp]
    exact challengeIndependent_sumConjugatedProj_norm hs0_ci
  rw [← hs0_val]
  exact winProb_le_gameValue s0

/-- Exact one-copy value `ω^*(QCG_2) = 3 / 4` ([CES25, Theorem 6], Section 3). -/
theorem gameValue_one : gameValue 1 = 3 / 4 :=
  le_antisymm gameValue_one_le (by simpa using gameValue_ge_three_fourths_pow 1)

/-- Strong parallel repetition fails at `n = 2`: `ω^*(QCG_2^{× 2}) > (ω^*(QCG_2))^2`
(Theorem `thm:counterexample`). -/
theorem strong_parallel_repetition_fails : (gameValue 1) ^ 2 < gameValue 2 := by
  rw [gameValue_one]
  have h := twoCopy_counterexample_lower_bound
  linarith

end Papers.arxiv_2608_00930
