module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youlong Ding, "Linear-Time Verification of
   Rings and Fields", arXiv:2608.07272, https://arxiv.org/abs/2608.07272. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07272.Defs
public import CslibFrontier.Computability.WordRAM.Time
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Memory Layout and Certified Primitives

This module defines the linear-memory workspace layout for the abelian-group, ring, and field
verification algorithms of Youlong Ding, *"Linear-Time Verification of Rings and Fields"*
(`arXiv:2608.07272`), together with reusable `Memory.Prog` loop combinators and certified
low-level subroutines (`fillRange`, `copyRange`, `nsmulAProg`).

## Main definitions

* `Papers.arxiv_2608_07272.abelianScratch`, `Papers.arxiv_2608_07272.abelianWorkspace`,
  `Papers.arxiv_2608_07272.ringScratch`, `Papers.arxiv_2608_07272.ringWorkspace`: scratch and
  total workspace sizes for abelian-group and ring/field verification.
* `Papers.arxiv_2608_07272.TableLoaded`, `Papers.arxiv_2608_07272.RingTablesLoaded`: memory
  predicates linking `encodeAbelianInput` and `encodeRingInput` to flat linear memory.
* `Papers.arxiv_2608_07272.AbelianMemReady`, `Papers.arxiv_2608_07272.RingMemReady`: monotone
  memory well-formedness and frontier invariants.
* `Papers.arxiv_2608_07272.fillRange`, `Papers.arxiv_2608_07272.copyRange`,
  `Papers.arxiv_2608_07272.nsmulAProg`: certified `O(len)` range fill/copy and `O(log m + 1)`
  binary-doubling scalar multiplication over a table in linear memory.

## Main results

* `Papers.arxiv_2608_07272.inputFits_encodeAbelianInput`,
  `Papers.arxiv_2608_07272.inputFits_encodeRingInput`: `InputFits` certificates.
* `Papers.arxiv_2608_07272.fillRange_realizes`, `Papers.arxiv_2608_07272.copyRange_realizes`,
  `Papers.arxiv_2608_07272.nsmulAProg_realizes`: exact-basis `Realizes` certificates with zero
  residual local work.
* `Papers.arxiv_2608_07272.nsmulAProg_spec`: functional correctness and `O(log m + 1)` cost
  bound for binary doubling over any abelian group table.
-/

public section

namespace Papers.arxiv_2608_07272

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-! ### Memory Address Layout and Workspace Sizes -/

/-- Scratch cells required for cyclic decomposition and abelian-group verification (`20 (n + 1)`
words, organized as 20 contiguous slots of stride `n + 1`). -/
abbrev abelianScratch (n : ℕ) : ℕ := 20 * (n + 1)

/-- Total memory frontier for abelian-group decomposition and verification on `encodeAbelianInput`:
`2 + n^2 + 20 (n + 1)` words. -/
abbrev abelianWorkspace (n : ℕ) : ℕ := 2 + n * n + abelianScratch n

/-- Scratch cells required for ring and field verification: the 20 abelian slots plus two `n × n`
tables (`cArr` and `phiArr`). -/
abbrev ringScratch (n : ℕ) : ℕ := abelianScratch n + 2 * (n * n)

/-- Total memory frontier for ring and field verification on `encodeRingInput`:
`2 + 2 n^2 + 20 (n + 1) + 2 n^2` words. -/
abbrev ringWorkspace (n : ℕ) : ℕ := 2 + 2 * (n * n) + ringScratch n

/-- Address of `A(x, y)` in `Memory.State.init` for both `encodeAbelianInput` and
`encodeRingInput`. -/
abbrev addAddr (n x y : ℕ) : ℕ := 2 + x * n + y

/-- Address of `M(x, y)` in `Memory.State.init (encodeRingInput A M)`. -/
abbrev mulAddr (n x y : ℕ) : ℕ := 2 + n * n + x * n + y

/-- Slot 0: `0`/`1` membership indicator for the current Sylow `p`-subgroup `P`. -/
abbrev inPBase (base _n : ℕ) : ℕ := base
/-- Slot 1: dense list of elements of `P`. -/
abbrev elemOfPBase (base n : ℕ) : ℕ := base + 1 * (n + 1)
/-- Slot 2: map `x ↦ index of x in P`. -/
abbrev idxInPBase (base n : ℕ) : ℕ := base + 2 * (n + 1)
/-- Slot 3: dense list of elements of partial subgroup `H_t ≤ P`. -/
abbrev elemOfHBase (base n : ℕ) : ℕ := base + 3 * (n + 1)
/-- Slot 4: mixed-radix rank in `H_t` indexed by `idxInP[h]`. -/
abbrev hRankBase (base n : ℕ) : ℕ := base + 4 * (n + 1)
/-- Slot 5: coset ID in `P / H_t` indexed by `idxInP[x]`. -/
abbrev cosetIDBase (base n : ℕ) : ℕ := base + 5 * (n + 1)
/-- Slot 6: coset representative in `P` indexed by coset ID. -/
abbrev repBase (base n : ℕ) : ℕ := base + 6 * (n + 1)
/-- Slot 7: local generators of the current `p`-group `P`. -/
abbrev localGBase (base n : ℕ) : ℕ := base + 7 * (n + 1)
/-- Slot 8: local cyclic orders of the current `p`-group `P`. -/
abbrev localDBase (base n : ℕ) : ℕ := base + 8 * (n + 1)
/-- Slot 9: output cyclic generators `g_0, …, g_{k-1}`. -/
abbrev outGBase (base n : ℕ) : ℕ := base + 9 * (n + 1)
/-- Slot 10: output cyclic orders `d_0, …, d_{k-1}`. -/
abbrev outDBase (base n : ℕ) : ℕ := base + 10 * (n + 1)
/-- Slot 11: mixed-radix strides `∏_{j < i} d_j`. -/
abbrev strideBase (base n : ℕ) : ℕ := base + 11 * (n + 1)
/-- Slot 12: outer odometer digits for `a`. -/
abbrev aDigBase (base n : ℕ) : ℕ := base + 12 * (n + 1)
/-- Slot 13: inner odometer digits for `b`. -/
abbrev bDigBase (base n : ℕ) : ℕ := base + 13 * (n + 1)
/-- Slot 14: odometer digits for `z = a ⊕ b`. -/
abbrev zDigBase (base n : ℕ) : ℕ := base + 14 * (n + 1)
/-- Slot 15: isomorphism table `τ : [0..n-1] → [0..n-1]`. -/
abbrev tauBase (base n : ℕ) : ℕ := base + 15 * (n + 1)
/-- Slot 16: inverse isomorphism table `σ = τ⁻¹ : [0..n-1] → [0..n-1]`. -/
abbrev sigmaBase (base n : ℕ) : ℕ := base + 16 * (n + 1)
/-- Slot 17: `0`/`1` seen array for checking bijectivity of `τ`. -/
abbrev seenTauBase (base n : ℕ) : ℕ := base + 17 * (n + 1)
/-- Slot 18: row accumulator `r[y]` in `VerifyDistributive`. -/
abbrev rowRBase (base n : ℕ) : ℕ := base + 18 * (n + 1)
/-- Slot 19: scalar metadata outputs (`+ 0 = k`, `+ 1 = zeroElem`, `+ 2 = oneElem`). -/
abbrev metaBase (base n : ℕ) : ℕ := base + 19 * (n + 1)

/-- Ring-only slot: generator product table `c_{i,j} = M(g_i, g_j)` at `cArrBase + i * n + j`. -/
abbrev cArrBase (base n : ℕ) : ℕ := base + abelianScratch n

/-- Ring-only slot: generator rows `φ_i[y] = M̃(g_i, y)` at `phiArrBase + i * n + y`. -/
abbrev phiArrBase (base n : ℕ) : ℕ := base + abelianScratch n + n * n

/-! ### Input Memory Predicates and Readiness Invariants -/

/-- The additive table `A` is stored in linear memory starting at address `2`, with `n` at
address `1`. -/
@[expose] def TableLoaded {n : ℕ} (A : Fin n → Fin n → Fin n) (s : Memory.State) : Prop :=
  s.mem 1 = n ∧ ∀ x y : Fin n, s.mem (addAddr n x.1 y.1) = (A x y).1

/-- Both `A` and `M` are stored in linear memory in `encodeRingInput` layout. -/
@[expose] def RingTablesLoaded {n : ℕ} (A M : Fin n → Fin n → Fin n) (s : Memory.State) : Prop :=
  TableLoaded A s ∧ ∀ x y : Fin n, s.mem (mulAddr n x.1 y.1) = (M x y).1

/-- Well-formed memory state with allocated abelian scratch workspace starting at `base`. -/
abbrev AbelianMemReady (w base n : ℕ) (s : Memory.State) : Prop :=
  Memory.WellFormed w s ∧ 2 + n * n ≤ base ∧ base + abelianScratch n ≤ s.frontier

/-- Well-formed memory state with allocated ring scratch workspace starting at `base`. -/
abbrev RingMemReady (w base n : ℕ) (s : Memory.State) : Prop :=
  Memory.WellFormed w s ∧ 2 + 2 * (n * n) ≤ base ∧ base + ringScratch n ≤ s.frontier

/-- `RingMemReady` implies `AbelianMemReady` at the same `base`. -/
theorem RingMemReady.toAbelian {w base n : ℕ} {s : Memory.State} (hs : RingMemReady w base n s) :
    AbelianMemReady w base n s := by
  refine ⟨hs.1, by have := hs.2.1; omega, ?_⟩
  have h2 := hs.2.2
  dsimp only [ringScratch, abelianScratch] at h2 ⊢
  omega

instance instMonotoneMemInv_abelianMemReady (w base n : ℕ) :
    MonotoneMemInv w (AbelianMemReady w base n) :=
  ⟨fun hs hv =>
    ⟨wellFormed_clientState hs.1 hv, hs.2.1,
      hs.2.2.trans (Memory.frontier_le_clientState (w := 0) _ _)⟩⟩

instance instMonotoneMemInv_ringMemReady (w base n : ℕ) :
    MonotoneMemInv w (RingMemReady w base n) :=
  ⟨fun hs hv =>
    ⟨wellFormed_clientState hs.1 hv, hs.2.1,
      hs.2.2.trans (Memory.frontier_le_clientState (w := 0) _ _)⟩⟩

theorem abelianMemReady_write {w base n : ℕ} {s : Memory.State} (hs : AbelianMemReady w base n s)
    (a v : ℕ) (hv : Fits w v) :
    AbelianMemReady w base n ⟨Function.update s.mem a v, s.frontier⟩ := by
  refine ⟨⟨hs.1.frontier_fits, fun b => ?_⟩, hs.2.1, hs.2.2⟩
  dsimp only
  by_cases hb : b = a
  · subst hb; simpa using hv
  · rw [Function.update_of_ne hb]; exact hs.1.mem_fits b

theorem ringMemReady_write {w base n : ℕ} {s : Memory.State} (hs : RingMemReady w base n s)
    (a v : ℕ) (hv : Fits w v) :
    RingMemReady w base n ⟨Function.update s.mem a v, s.frontier⟩ := by
  refine ⟨⟨hs.1.frontier_fits, fun b => ?_⟩, hs.2.1, hs.2.2⟩
  dsimp only
  by_cases hb : b = a
  · subst hb; simpa using hv
  · rw [Function.update_of_ne hb]; exact hs.1.mem_fits b

theorem validHistory_bind_abelianReady {α β : Type} {w base n : ℕ} {s : Memory.State}
    (hs : AbelianMemReady w base n s) {p : Memory.Prog α} {q : α → Memory.Prog β}
    (hp : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p))
    (hq : ∀ x t, AbelianMemReady w base n t →
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (q x))) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (p >>= q)) :=
  validHistory_bind_step hp (hq _ _ (MonotoneMemInv.pres hs hp))

theorem validHistory_bind_ringReady {α β : Type} {w base n : ℕ} {s : Memory.State}
    (hs : RingMemReady w base n s) {p : Memory.Prog α} {q : α → Memory.Prog β}
    (hp : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p))
    (hq : ∀ x t, RingMemReady w base n t →
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (q x))) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (p >>= q)) :=
  validHistory_bind_step hp (hq _ _ (MonotoneMemInv.pres hs hp))

theorem tableLoaded_init_abelian {n : ℕ} (A : Fin n → Fin n → Fin n) :
    TableLoaded A (Memory.State.init (encodeAbelianInput A)) := by
  refine ⟨rfl, fun x y => ?_⟩
  simp only [Memory.State.init, Data.init, addAddr]
  rw [ite_eq_right (by omega)]
  have hsub : 2 + x.1 * n + y.1 - 1 = x.1 * n + y.1 + 1 := by omega
  rw [hsub]
  exact getD_encodeAbelianInput_add A x y

theorem ringTablesLoaded_init {n : ℕ} (A M : Fin n → Fin n → Fin n) :
    RingTablesLoaded A M (Memory.State.init (encodeRingInput A M)) := by
  refine ⟨⟨rfl, fun x y => ?_⟩, fun x y => ?_⟩
  · simp only [Memory.State.init, Data.init, addAddr]
    rw [ite_eq_right (by omega)]
    have hsub : 2 + x.1 * n + y.1 - 1 = x.1 * n + y.1 + 1 := by omega
    rw [hsub]
    exact getD_encodeRingInput_add A M x y
  · simp only [Memory.State.init, Data.init, mulAddr]
    rw [ite_eq_right (by omega)]
    have hsub : 2 + n * n + x.1 * n + y.1 - 1 = n * n + (x.1 * n + y.1) + 1 := by omega
    rw [hsub]
    exact getD_encodeRingInput_mul A M x y

theorem tableLoaded_of_preserves {n : ℕ} {A : Fin n → Fin n → Fin n} {s t : Memory.State}
    (h : TableLoaded A s) (hp : ∀ a < 2 + n * n, t.mem a = s.mem a) : TableLoaded A t := by
  refine ⟨(hp 1 (by omega)).trans h.1, fun x y => ?_⟩
  exact (hp _ (by dsimp only [addAddr]; nlinarith [x.2, y.2])).trans (h.2 x y)

theorem ringTablesLoaded_of_preserves {n : ℕ} {A M : Fin n → Fin n → Fin n} {s t : Memory.State}
    (h : RingTablesLoaded A M s) (hp : ∀ a < 2 + 2 * (n * n), t.mem a = s.mem a) :
    RingTablesLoaded A M t := by
  refine ⟨tableLoaded_of_preserves h.1 fun a ha => hp a (by omega), fun x y => ?_⟩
  exact (hp _ (by dsimp only [mulAddr]; nlinarith [x.2, y.2])).trans (h.2 x y)

private theorem mem_encodeTable_lt {n : ℕ} (T : Fin n → Fin n → Fin n) {v : ℕ}
    (hv : v ∈ encodeTable T) : v < n := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  rw [length_encodeTable] at hi
  have hn : 0 < n := by nlinarith
  let x : Fin n := ⟨i / n, (Nat.div_lt_iff_lt_mul hn).mpr hi⟩
  let y : Fin n := ⟨i % n, Nat.mod_lt i hn⟩
  have heq : x.1 * n + y.1 = i := by
    dsimp only [x, y]; rw [Nat.mul_comm]; exact Nat.div_add_mod i n
  have hget := getElem_encodeTable T x y
  have : (encodeTable T)[i] = (T x y).1 := by
    convert hget using 2; exact heq.symm
  rw [this]
  exact (T x y).2

theorem inputFits_encodeAbelianInput {n w : ℕ} (A : Fin n → Fin n → Fin n)
    (hw : Fits w (abelianWorkspace n)) : InputFits w (encodeAbelianInput A) := by
  refine ⟨?_, ?_⟩
  · rw [length_encodeAbelianInput]
    exact hw.of_le (by dsimp only [abelianWorkspace, abelianScratch]; omega)
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact hw.of_le (by dsimp only [abelianWorkspace, abelianScratch]; omega)
    · have hlt := mem_encodeTable_lt A hv'
      exact hw.of_le (by dsimp only [abelianWorkspace, abelianScratch]; omega)

theorem inputFits_encodeRingInput {n w : ℕ} (A M : Fin n → Fin n → Fin n)
    (hw : Fits w (ringWorkspace n)) : InputFits w (encodeRingInput A M) := by
  refine ⟨?_, ?_⟩
  · rw [length_encodeRingInput]
    exact hw.of_le (by dsimp only [ringWorkspace, ringScratch, abelianScratch]; omega)
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact hw.of_le (by dsimp only [ringWorkspace, ringScratch, abelianScratch]; omega)
    · rcases List.mem_append.mp hv' with hvA | hvM
      · have hlt := mem_encodeTable_lt A hvA
        exact hw.of_le (by dsimp only [ringWorkspace, ringScratch, abelianScratch]; omega)
      · have hlt := mem_encodeTable_lt M hvM
        exact hw.of_le (by dsimp only [ringWorkspace, ringScratch, abelianScratch]; omega)

/-! ### Width-Independent Loop Combinators -/

/-- Step-indexed invariant and constant per-step cost bound for `iterate`. -/
theorem iterate_inv_and_cost {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (c : ℕ) (d : δ) (Inv : ℕ → σ → Memory.State → Prop)
    (hstep : ∀ rem a t, Inv (rem + 1) a t →
      memoryCost (body (d, a)) t ≤ c ∧
        Inv rem ((Memory.spec 0).clientResult t (body (d, a)))
          ((Memory.spec 0).clientState t (body (d, a)))) :
    ∀ m a s, Inv m a s →
      memoryCost (iterate body d m a) s ≤ c * m ∧
        Inv 0 ((Memory.spec 0).clientResult s (iterate body d m a))
          ((Memory.spec 0).clientState s (iterate body d m a))
  | 0, a, s, h => ⟨by simp [iterate], h⟩
  | m + 1, a, s, h => by
    obtain ⟨hc1, hinv1⟩ := hstep m a s h
    obtain ⟨hcm, hinvm⟩ := iterate_inv_and_cost body c d Inv hstep m _ _ hinv1
    rw [show iterate body d (m + 1) a = (body (d, a) >>= iterate body d m) from rfl]
    refine ⟨?_, ?_⟩
    · rw [memoryCost_bind', Nat.mul_succ]; omega
    · rw [clientResult_bind, clientState_bind]; exact hinvm

/-- Width-independent termination, invariant, and cost bound for `boundedWhile` via a strictly
decreasing rank function. -/
theorem boundedWhile_spec_and_cost {δ σ : Type}
    (guard : δ → σ → Prop) [∀ d a, Decidable (guard d a)]
    (body : δ × σ → Memory.Prog σ) (d : δ)
    (I : σ → Memory.State → Prop) (rank : σ → Memory.State → ℕ) (c : ℕ)
    (hzero : ∀ a s, I a s → rank a s = 0 → ¬guard d a)
    (hstep : ∀ a s, I a s → guard d a →
      memoryCost (body (d, a)) s ≤ c ∧
      I ((Memory.spec 0).clientResult s (body (d, a)))
        ((Memory.spec 0).clientState s (body (d, a))) ∧
      rank ((Memory.spec 0).clientResult s (body (d, a)))
        ((Memory.spec 0).clientState s (body (d, a))) < rank a s) :
    ∀ m a s, I a s → rank a s ≤ m →
      memoryCost (boundedWhile guard body d m a) s ≤ c * rank a s ∧
      I ((Memory.spec 0).clientResult s (boundedWhile guard body d m a))
        ((Memory.spec 0).clientState s (boundedWhile guard body d m a)) ∧
      ¬guard d ((Memory.spec 0).clientResult s (boundedWhile guard body d m a))
  | 0, a, s, hi, hr =>
    ⟨by simp [boundedWhile], hi, hzero a s hi (by omega)⟩
  | m + 1, a, s, hi, hr => by
    by_cases hg : guard d a
    · obtain ⟨hc1, hi1, hr1⟩ := hstep a s hi hg
      obtain ⟨hcm, him, hstop⟩ := boundedWhile_spec_and_cost guard body d I rank c hzero hstep
        m _ _ hi1 (by omega)
      have hbw : boundedWhile guard body d (m + 1) a =
          (body (d, a) >>= boundedWhile guard body d m) := by
        simp [boundedWhile, hg]
      rw [hbw]
      refine ⟨?_, ?_, ?_⟩
      · rw [memoryCost_bind']
        have hmul : c + c * rank ((Memory.spec 0).clientResult s (body (d, a)))
            ((Memory.spec 0).clientState s (body (d, a))) ≤ c * rank a s := by
          have : rank ((Memory.spec 0).clientResult s (body (d, a)))
              ((Memory.spec 0).clientState s (body (d, a))) + 1 ≤ rank a s := hr1
          calc c + c * rank _ _ = c * (rank _ _ + 1) := by ring
            _ ≤ c * rank a s := Nat.mul_le_mul_left c this
        omega
      · rw [clientResult_bind, clientState_bind]; exact him
      · rw [clientResult_bind]; exact hstop
    · have hbw : boundedWhile guard body d (m + 1) a = pure a := by
        simp [boundedWhile, hg]
      rw [hbw, memoryCost_pure, clientResult_pure, clientState_pure]
      exact ⟨Nat.zero_le _, hi, hg⟩

/-- Frame lemma along `boundedWhile`. -/
theorem preservesAt_boundedWhile {a : ℕ} {δ σ : Type}
    (guard : δ → σ → Prop) [∀ d x, Decidable (guard d x)]
    {body : δ × σ → Memory.Prog σ} {d : δ}
    (hstep : ∀ x, guard d x → PreservesAt a (body (d, x))) (m : ℕ) (x₀ : σ) :
    PreservesAt a (boundedWhile guard body d m x₀) := fun s =>
  boundedWhile_invariant_of guard body d (fun _ t => t.mem a = s.mem a)
    (fun x t ht hg => (hstep x hg t).trans ht) m x₀ s rfl

/-- Frame lemma along an indexed iteration preserving the first state coordinate. -/
theorem preservesAt_iterate_fst {a : ℕ} {δ β : Type}
    {body : δ × (ℕ × β) → Memory.Prog (ℕ × β)} {d : δ}
    {m : ℕ} (b₀ : β) (hstep : ∀ i < m, ∀ b, PreservesAt a (body (d, (i, b))) ∧
      ∀ s, ((Memory.spec 0).clientResult s (body (d, (i, b)))).1 = i + 1) :
    PreservesAt a (iterate body d m (0, b₀)) := fun s =>
  (iterate_invariant_of body d (fun rem (ib : ℕ × β) t => ib.1 + rem = m ∧ t.mem a = s.mem a)
    (fun rem ib t ⟨hsum, hmem⟩ => by
      obtain ⟨hp, hr⟩ := hstep ib.1 (by omega) ib.2
      exact ⟨by rw [hr]; omega, (hp t).trans hmem⟩)
    ⟨Nat.zero_add _, rfl⟩).2

/-- Width-independent `whileSafe` from a rank function (no `ValidHistory` hypothesis needed). -/
theorem whileSafe_of_rank {δ σ : Type}
    (guard : δ → σ → Prop) [∀ d a, Decidable (guard d a)]
    (body : δ × σ → Memory.Prog σ) (safe : ℕ → (δ × σ) → Memory.State → Prop)
    (w : ℕ) (d : δ) (I : σ → Memory.State → Prop) (rank : σ → Memory.State → ℕ)
    (hzero : ∀ a s, I a s → rank a s = 0 → ¬guard d a)
    (hstep : ∀ a s, I a s → guard d a →
      safe w (d, a) s ∧
      I ((Memory.spec 0).clientResult s (body (d, a)))
        ((Memory.spec 0).clientState s (body (d, a))) ∧
      rank ((Memory.spec 0).clientResult s (body (d, a)))
        ((Memory.spec 0).clientState s (body (d, a))) < rank a s) :
    ∀ {m : ℕ} {a : σ} {s : Memory.State}, I a s → rank a s ≤ m →
      whileSafe guard body safe w d m a s
  | 0, a, s, hi, hr => hzero a s hi (by omega)
  | m + 1, a, s, hi, hr => by
    by_cases hg : guard d a
    · obtain ⟨hs, hi', hr'⟩ := hstep a s hi hg
      simpa only [whileSafe, hg, ↓reduceIte] using
        ⟨hs, whileSafe_of_rank guard body safe w d I rank hzero hstep hi' (by omega)⟩
    · simp [whileSafe, hg]

/-- `ValidHistory` of `boundedWhile` via a combined state/memory invariant. -/
theorem validHistory_boundedWhile_stateInv {δ σ : Type} {w : ℕ}
    (guard : δ → σ → Prop) [∀ d a, Decidable (guard d a)]
    (body : δ × σ → Memory.Prog σ) (d : δ)
    (I : σ → Memory.State → Prop)
    (hstep : ∀ a t, I a t → guard d a →
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (body (d, a))) ∧
      I ((Memory.spec 0).clientResult t (body (d, a)))
        ((Memory.spec 0).clientState t (body (d, a)))) :
    ∀ m a s, I a s →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (boundedWhile guard body d m a))
  | 0, a, s, _ => validHistory_pure w s a
  | m + 1, a, s, hi => by
    unfold boundedWhile
    exact validHistory_ite
      (fun hg =>
        let ⟨hv, hi'⟩ := hstep a s hi hg
        validHistory_bind_step hv
          (validHistory_boundedWhile_stateInv guard body d I hstep m _ _ hi'))
      (fun _ => validHistory_pure w s a)

/-! ### Certified `fillRange` and `copyRange` -/

private def fillStep : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((base, val), idx) => do
    Memory.write (base + idx) val
    pure (idx + 1)

/-- Fill `len` contiguous cells starting at `base` with `val`, for `d = ((base, val), len)`. -/
def fillRange (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let _ ← iterate fillStep d.1 d.2 0
  pure ()

private theorem fillStep_realizes :
    Realizes .exact fillStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (d.1.1 + d.2) ∧ Fits w (d.2 + 1)) (fun _ _ => 0) := by
  unfold fillStep
  realize
  · exact h.1
  · exact h.2

/-- Exact-basis realization certificate for `fillRange`. -/
theorem fillRange_realizes :
    Realizes .exact fillRange (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => let ((base, _), len) := d; Fits w (base + len)) (fun _ _ => 0) := by
  unfold fillRange
  realize [fillStep_realizes]
  refine iterationSafe_of_stepInv _ _ w d
    (fun rem (idx : ℕ) _ => idx + rem = d.2 ∧ Fits w (d.1.1 + d.2)) ?_ ⟨Nat.zero_add _, h⟩
  intro rem idx t ⟨hsum, hfit⟩
  dsimp only [fillStep]
  simp only [client_simps]
  exact ⟨⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩, by omega, hfit⟩

/-- Functional specification of `fillRange`. -/
theorem fillRange_spec (base val len : ℕ) (s : Memory.State) :
    let t := (Memory.spec 0).clientState s (fillRange ((base, val), len))
    (∀ i < len, t.mem (base + i) = val) ∧
    (∀ a, a < base ∨ base + len ≤ a → t.mem a = s.mem a) ∧
    t.frontier = s.frontier := by
  unfold fillRange
  rw [clientState_bind, clientState_pure]
  have hinv := iterate_invariant_of fillStep (base, val)
    (fun rem (idx : ℕ) t =>
      idx + rem = len ∧
      (∀ i < idx, t.mem (base + i) = val) ∧
      (∀ a, a < base ∨ base + idx ≤ a → t.mem a = s.mem a) ∧
      t.frontier = s.frontier)
    (fun rem idx t ⟨hsum, hfill, hpres, hfr⟩ => by
      dsimp only [fillStep]
      rw [clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
      refine ⟨by omega, fun i hi => ?_, fun a ha => ?_, hfr⟩
      · dsimp only
        by_cases hEq : i = idx
        · subst hEq; simp
        · rw [Function.update_of_ne (by omega)]; exact hfill i (by omega)
      · dsimp only
        rw [Function.update_of_ne (by omega)]
        rcases ha with ha | ha <;> exact hpres a (by omega))
    (n := len) (a := 0) (s := s) ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl, rfl⟩
  obtain ⟨hsum, hfill, hpres, hfr⟩ := hinv
  have hidx : (Memory.spec 0).clientResult s (iterate fillStep (base, val) len 0) = len := by omega
  rw [hidx] at hfill hpres
  exact ⟨hfill, hpres, hfr⟩

theorem memoryCost_fillRange_le (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (fillRange d) s ≤ d.2 := by
  unfold fillRange
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
  exact le_trans (memoryCost_iterate_le_of fillStep 1 d.1 (fun _ _ => le_rfl) d.2 0 s) (by simp)

theorem validHistory_fillRange {w : ℕ} {Inv : Memory.State → Prop} [MonotoneMemInv w Inv]
    {base val len : ℕ} {s : Memory.State} (hinv : Inv s)
    (hfr : ∀ t, Inv t → base + len ≤ t.frontier) (hval : Fits w val) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (fillRange ((base, val), len))) := by
  unfold fillRange
  refine validHistory_bind_step (validHistory_iterate_nat (Inv := Inv) len 0
    (fun i hi t ht => ⟨?_, rfl⟩) hinv) (validHistory_pure _ _ _)
  exact validHistory_write_bind (by have := hfr t ht; omega) hval (validHistory_pure _ _ _)

private def copyStep : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((src, dst), idx) => do
    let v ← Memory.read (src + idx)
    Memory.write (dst + idx) v
    pure (idx + 1)

/-- Copy `len` contiguous words from `src` to `dst` (non-overlapping), for
`d = ((src, dst), len)`. -/
def copyRange (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let _ ← iterate copyStep d.1 d.2 0
  pure ()

private theorem copyStep_realizes :
    Realizes .exact copyStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (d.1.1 + d.2) ∧ Fits w (d.1.2 + d.2) ∧ Fits w (d.2 + 1))
      (fun _ _ => 0) := by
  unfold copyStep
  realize
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- Exact-basis realization certificate for `copyRange`. -/
theorem copyRange_realizes :
    Realizes .exact copyRange (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => let ((src, dst), len) := d; Fits w (src + len) ∧ Fits w (dst + len))
      (fun _ _ => 0) := by
  unfold copyRange
  realize [copyStep_realizes]
  refine iterationSafe_of_stepInv _ _ w d
    (fun rem (idx : ℕ) _ => idx + rem = d.2 ∧ Fits w (d.1.1 + d.2) ∧ Fits w (d.1.2 + d.2))
    ?_ ⟨Nat.zero_add _, h.1, h.2⟩
  intro rem idx t ⟨hsum, hf1, hf2⟩
  dsimp only [copyStep]
  simp only [client_simps]
  exact ⟨⟨hf1.of_le (by omega), hf2.of_le (by omega), hf1.of_le (by omega)⟩, by omega, hf1, hf2⟩

/-- Functional specification of `copyRange` on disjoint source and destination slices. -/
theorem copyRange_spec {src dst len : ℕ} (hdisj : src + len ≤ dst ∨ dst + len ≤ src)
    (s : Memory.State) :
    let t := (Memory.spec 0).clientState s (copyRange ((src, dst), len))
    (∀ i < len, t.mem (dst + i) = s.mem (src + i)) ∧
    (∀ a, a < dst ∨ dst + len ≤ a → t.mem a = s.mem a) ∧
    t.frontier = s.frontier := by
  unfold copyRange
  rw [clientState_bind, clientState_pure]
  have hinv := iterate_invariant_of copyStep (src, dst)
    (fun rem (idx : ℕ) t =>
      idx + rem = len ∧
      (∀ i < idx, t.mem (dst + i) = s.mem (src + i)) ∧
      (∀ a, a < dst ∨ dst + idx ≤ a → t.mem a = s.mem a) ∧
      t.frontier = s.frontier)
    (fun rem idx t ⟨hsum, hcopy, hpres, hfr⟩ => by
      dsimp only [copyStep]
      rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_write,
        clientState_bind_write, clientResult_pure, clientState_pure]
      have hsrc : t.mem (src + idx) = s.mem (src + idx) := hpres _ (by omega)
      refine ⟨by omega, fun i hi => ?_, fun a ha => ?_, hfr⟩
      · dsimp only
        by_cases hEq : i = idx
        · subst hEq; simp [hsrc]
        · rw [Function.update_of_ne (by omega)]; exact hcopy i (by omega)
      · dsimp only
        rw [Function.update_of_ne (by omega)]
        rcases ha with ha | ha <;> exact hpres a (by omega))
    (n := len) (a := 0) (s := s) ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl, rfl⟩
  obtain ⟨hsum, hcopy, hpres, hfr⟩ := hinv
  have hidx : (Memory.spec 0).clientResult s (iterate copyStep (src, dst) len 0) = len := by omega
  rw [hidx] at hcopy hpres
  exact ⟨hcopy, hpres, hfr⟩

theorem memoryCost_copyRange_le (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (copyRange d) s ≤ 2 * d.2 := by
  unfold copyRange
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
  exact memoryCost_iterate_le_of copyStep 2 d.1 (fun _ _ => le_rfl) d.2 0 s

theorem validHistory_copyRange {w : ℕ} {Inv : Memory.State → Prop} [MonotoneMemInv w Inv]
    {src dst len : ℕ} {s : Memory.State} (hinv : Inv s)
    (hwf : ∀ t, Inv t → Memory.WellFormed w t)
    (hfr : ∀ t, Inv t → src + len ≤ t.frontier ∧ dst + len ≤ t.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (copyRange ((src, dst), len))) := by
  unfold copyRange
  refine validHistory_bind_step (validHistory_iterate_nat (Inv := Inv) len 0
    (fun i hi t ht => ⟨?_, rfl⟩) hinv) (validHistory_pure _ _ _)
  obtain ⟨hf1, hf2⟩ := hfr t ht
  exact validHistory_read_bind (by omega)
    (validHistory_write_bind (by omega) ((hwf t ht).mem_fits _) (validHistory_pure _ _ _))

/-! ### Certified Binary-Doubling Scalar Multiplication `nsmulAProg` -/

/-- One binary-doubling step for `nsmulAProg`.
Environment: `(n, zeroElem)`. State: `((ok, acc), (cur, rem))`. -/
private def nsmulAStep : (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ))
  | ((n, z), ((ok, acc), (cur, rem))) => do
    let _ ← Memory.read 0
    if ok = 1 then
      if rem % 2 = 1 then
        let v ← Memory.read (addAddr n acc cur)
        if v < n then
          let rem' := rem / 2
          if 0 < rem' then
            let w ← Memory.read (addAddr n cur cur)
            if w < n then pure ((1, v), (w, rem'))
            else pure ((0, z), (z, 0))
          else pure ((1, v), (cur, 0))
        else pure ((0, z), (z, 0))
      else
        let rem' := rem / 2
        if 0 < rem' then
          let w ← Memory.read (addAddr n cur cur)
          if w < n then pure ((1, acc), (w, rem'))
          else pure ((0, z), (z, 0))
        else pure ((1, acc), (cur, 0))
    else pure ((0, z), (z, 0))

private theorem nsmulAStep_realizes :
    Realizes .exact nsmulAStep
      (WordEncoding.encode (α := (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w d _ => Fits w (2 + d.1.1 * d.1.1) ∧ d.2.1.2 < d.1.1 ∧ d.2.2.1 < d.1.1)
      (fun _ _ => 0) := by
  unfold nsmulAStep
  realize
  all_goals first
    | omega
    | (apply h.1.of_le; nlinarith [h.2.1, h.2.2])

private theorem nsmulAStep_preserves (d : (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) (s : Memory.State) :
    (Memory.spec 0).clientState s (nsmulAStep d) = s := by
  rcases d with ⟨⟨n, z⟩, ⟨⟨ok, acc⟩, ⟨cur, rem⟩⟩⟩
  unfold nsmulAStep
  dsimp only
  rw [clientState_bind_read]
  by_cases h1 : ok = 1
  · rw [ite_eq_left h1]
    by_cases h2 : rem % 2 = 1
    · rw [ite_eq_left h2, clientState_bind_read]
      by_cases h3 : s.mem (addAddr n acc cur) < n
      · rw [ite_eq_left h3]
        by_cases h4 : 0 < rem / 2
        · rw [ite_eq_left h4, clientState_bind_read]
          split_ifs <;> rfl
        · rw [ite_eq_right h4]; rfl
      · rw [ite_eq_right h3]; rfl
    · rw [ite_eq_right h2]
      by_cases h4 : 0 < rem / 2
      · rw [ite_eq_left h4, clientState_bind_read]
        split_ifs <;> rfl
      · rw [ite_eq_right h4]; rfl
  · rw [ite_eq_right h1]; rfl

private theorem nsmulAStep_cost (d : (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) (s : Memory.State) :
    memoryCost (nsmulAStep d) s ≤ 3 := by
  rcases d with ⟨⟨n, z⟩, ⟨⟨ok, acc⟩, ⟨cur, rem⟩⟩⟩
  unfold nsmulAStep
  dsimp only
  rw [memoryCost_bind', memoryCost_read]
  split_ifs
  all_goals first
    | (simp only [memoryCost_pure]; omega)
    | (rw [memoryCost_bind', memoryCost_read]
       split_ifs
       all_goals first
         | (simp only [memoryCost_pure]; omega)
         | (rw [memoryCost_bind', memoryCost_read]
            split_ifs <;> simp only [memoryCost_pure] <;> omega))

private theorem nsmulAStep_query (d : (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) (s : Memory.State) :
    1 ≤ memoryCost (nsmulAStep d) s := by
  rcases d with ⟨⟨n, z⟩, ⟨⟨ok, acc⟩, ⟨cur, rem⟩⟩⟩
  unfold nsmulAStep
  rw [memoryCost_bind', memoryCost_read]
  omega

/-- Binary-doubling scalar multiplication `m • x` in `([n], A)`, for input
`d = ((n, zeroElem), (x, m))`. Returns `(ok, res)` with `ok ∈ {0, 1}`. Read-only on memory. -/
def nsmulAProg (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let ((n, z), (x, m)) := d
  if z < n ∧ x < n then
    let st ← boundedWhile (fun _ st => st.2.2 ≠ 0) nsmulAStep (n, z) (Nat.log 2 m + 1)
      ((1, z), (x, m))
    pure st.1
  else pure (0, 0)

/-- Rank function `rem ↦ if rem = 0 then 0 else Nat.log 2 rem + 1`. -/
private def bitLen (r : ℕ) : ℕ := if r = 0 then 0 else Nat.log 2 r + 1

private theorem bitLen_div_two_lt {r : ℕ} (hr : r ≠ 0) : bitLen (r / 2) < bitLen r := by
  unfold bitLen
  simp only [hr, ↓reduceIte]
  by_cases h2 : r / 2 = 0
  · simp [h2]
  · simp only [h2, ↓reduceIte]
    have hlog := Nat.log_div_base 2 r
    have hr2 : 2 ≤ r := by omega
    have hpos : 0 < Nat.log 2 r := Nat.log_pos (by decide) hr2
    omega

private theorem bitLen_le_log_succ (m : ℕ) : bitLen m ≤ Nat.log 2 m + 1 := by
  unfold bitLen; split_ifs <;> omega

private theorem nsmulAStep_rem_lt {n z : ℕ} (st : (ℕ × ℕ) × (ℕ × ℕ)) {s : Memory.State}
    (hrem : st.2.2 ≠ 0) (hacc : st.1.2 < n) (hcur : st.2.1 < n) (hz : z < n) :
    let r := (Memory.spec 0).clientResult s (nsmulAStep ((n, z), st))
    bitLen r.2.2 < bitLen st.2.2 ∧ r.1.2 < n ∧ r.2.1 < n ∧ r.1.1 ≤ 1 := by
  rcases st with ⟨⟨ok, acc⟩, ⟨cur, rem⟩⟩
  dsimp only at hrem hacc hcur ⊢
  unfold nsmulAStep
  dsimp only
  rw [clientResult_bind_read]
  have hbit0 : 0 < bitLen rem := by unfold bitLen; simp [hrem]
  have hdiv : bitLen (rem / 2) < bitLen rem := bitLen_div_two_lt hrem
  by_cases h1 : ok = 1
  · rw [ite_eq_left h1]
    by_cases h2 : rem % 2 = 1
    · rw [ite_eq_left h2, clientResult_bind_read]
      by_cases h3 : s.mem (addAddr n acc cur) < n
      · rw [ite_eq_left h3]
        by_cases h4 : 0 < rem / 2
        · rw [ite_eq_left h4, clientResult_bind_read]
          by_cases h5 : s.mem (addAddr n cur cur) < n
          · rw [ite_eq_left h5, clientResult_pure]; exact ⟨hdiv, h3, h5, le_rfl⟩
          · rw [ite_eq_right h5, clientResult_pure]; exact ⟨hbit0, hz, hz, Nat.zero_le 1⟩
        · rw [ite_eq_right h4, clientResult_pure]; exact ⟨hbit0, h3, hcur, le_rfl⟩
      · rw [ite_eq_right h3, clientResult_pure]; exact ⟨hbit0, hz, hz, Nat.zero_le 1⟩
    · rw [ite_eq_right h2]
      by_cases h4 : 0 < rem / 2
      · rw [ite_eq_left h4, clientResult_bind_read]
        by_cases h5 : s.mem (addAddr n cur cur) < n
        · rw [ite_eq_left h5, clientResult_pure]; exact ⟨hdiv, hacc, h5, le_rfl⟩
        · rw [ite_eq_right h5, clientResult_pure]; exact ⟨hbit0, hz, hz, Nat.zero_le 1⟩
      · rw [ite_eq_right h4, clientResult_pure]; exact ⟨hbit0, hacc, hcur, le_rfl⟩
  · rw [ite_eq_right h1, clientResult_pure]; exact ⟨hbit0, hz, hz, Nat.zero_le 1⟩

private theorem bitLen_eq_zero_iff {r : ℕ} : bitLen r = 0 → r = 0 := by
  intro h
  unfold bitLen at h
  by_cases h0 : r = 0
  · exact h0
  · rw [ite_eq_right h0] at h; omega

/-- Exact-basis realization certificate for `nsmulAProg` with zero residual local work. -/
theorem nsmulAProg_realizes :
    Realizes .exact nsmulAProg (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => Fits w (2 + d.1.1 * d.1.1)) (fun _ _ => 0) := by
  unfold nsmulAProg
  realize [nsmulAStep_realizes]
  · exact h.of_le (by omega)
  · intro _
    refine whileSafe_of_rank (fun _ st => st.2.2 ≠ 0) nsmulAStep
      _ w (d.1.1, d.1.2)
      (fun st _ => st.1.2 < d.1.1 ∧ st.2.1 < d.1.1)
      (fun st _ => bitLen st.2.2)
      (fun st _ _ hzero => not_not.mpr (bitLen_eq_zero_iff hzero))
      (fun st t ⟨hacc, hcur⟩ hne => by
        have hst := nsmulAStep_rem_lt (n := d.1.1) (z := d.1.2) st (s := t) hne hacc hcur
          (by assumption)
        exact ⟨⟨h, hacc, hcur⟩, ⟨hst.2.1, hst.2.2.1⟩, hst.1⟩)
      (a := ((1, d.1.2), (d.2.1, d.2.2))) (s := s)
      ⟨by assumption, by assumption⟩ (bitLen_le_log_succ d.2.2)

/-- `nsmulAProg` is completely read-only on memory. -/
theorem clientState_nsmulAProg (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (nsmulAProg d) = s := by
  rcases d with ⟨⟨n, z⟩, ⟨x, m⟩⟩
  unfold nsmulAProg
  dsimp only
  split_ifs
  · rw [clientState_bind, clientState_pure]
    exact clientState_boundedWhile_eq_of _ _ _ (fun _ t _ => nsmulAStep_preserves _ t) _ _ s
  · rfl

/-- `nsmulAProg` preserves every memory address. -/
theorem preservesAt_nsmulAProg (a : ℕ) (d : (ℕ × ℕ) × (ℕ × ℕ)) :
    PreservesAt a (nsmulAProg d) := fun s => by
  rw [clientState_nsmulAProg]

/-- Memory cost of `nsmulAProg` is at most `3 * (Nat.log 2 m + 1)` on EVERY input. -/
theorem memoryCost_nsmulAProg_le (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (nsmulAProg d) s ≤ 3 * (Nat.log 2 d.2.2 + 1) := by
  rcases d with ⟨⟨n, z⟩, ⟨x, m⟩⟩
  unfold nsmulAProg
  dsimp only
  split_ifs with hlt
  · rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
    obtain ⟨hcost, _, _⟩ := boundedWhile_spec_and_cost (fun _ st => st.2.2 ≠ 0) nsmulAStep (n, z)
      (fun st _ => st.1.2 < n ∧ st.2.1 < n) (fun st _ => bitLen st.2.2) 3
      (fun st _ _ hzero => not_not.mpr (bitLen_eq_zero_iff hzero))
      (fun st t ⟨hacc, hcur⟩ hne => by
        have hst := nsmulAStep_rem_lt (n := n) (z := z) st (s := t) hne hacc hcur hlt.1
        exact ⟨nsmulAStep_cost _ t, ⟨hst.2.1, hst.2.2.1⟩, hst.1⟩)
      (Nat.log 2 m + 1) ((1, z), (x, m)) s ⟨hlt.1, hlt.2⟩ (bitLen_le_log_succ m)
    exact le_trans hcost (Nat.mul_le_mul_left 3 (bitLen_le_log_succ m))
  · simp [memoryCost_pure]

/-- History admissibility of `nsmulAProg` whenever `2 + n * n ≤ s.frontier`. -/
theorem validHistory_nsmulAProg {w : ℕ} {d : (ℕ × ℕ) × (ℕ × ℕ)} {s : Memory.State}
    (hfr : 2 + d.1.1 * d.1.1 ≤ s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (nsmulAProg d)) := by
  rcases d with ⟨⟨n, z⟩, ⟨x, m⟩⟩
  dsimp only at hfr
  unfold nsmulAProg
  dsimp only
  refine validHistory_ite (fun hlt => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
  refine validHistory_boundedWhile_stateInv (fun _ st => st.2.2 ≠ 0) nsmulAStep (n, z)
    (fun st t => st.1.2 < n ∧ st.2.1 < n ∧ 2 + n * n ≤ t.frontier)
    (fun st t ⟨hacc, hcur, hfrt⟩ hne => ?_) (Nat.log 2 m + 1) ((1, z), (x, m)) s
    ⟨hlt.1, hlt.2, hfr⟩
  have hst := nsmulAStep_rem_lt (n := n) (z := z) st (s := t) hne hacc hcur hlt.1
  have hpres := nsmulAStep_preserves ((n, z), st) t
  refine ⟨?_, ?_⟩
  · unfold nsmulAStep
    dsimp only
    refine validHistory_read_bind (by omega) ?_
    refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
    refine validHistory_ite (fun _ => ?_) (fun _ => ?_)
    · refine validHistory_read_bind (by dsimp only [addAddr]; nlinarith) ?_
      refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      exact validHistory_read_bind (by dsimp only [addAddr]; nlinarith)
        (validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _))
    · refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
      exact validHistory_read_bind (by dsimp only [addAddr]; nlinarith)
        (validHistory_ite (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _))
  · rw [hpres]
    exact ⟨hst.2.1, hst.2.2.1, hfrt⟩

/-- On any table `A` loaded in memory, `nsmulAProg` returns `(ok, res)` with `ok ≤ 1` and
`res < n` whenever `z < n` and `x < n`. -/
theorem nsmulAProg_bounds {n z x m : ℕ} (hz : z < n) (hx : x < n) (s : Memory.State) :
    let r := (Memory.spec 0).clientResult s (nsmulAProg ((n, z), (x, m)))
    r.1 ≤ 1 ∧ r.2 < n := by
  unfold nsmulAProg
  simp only [hz, hx, and_self, ↓reduceIte, clientResult_bind, clientResult_pure]
  have hinv := boundedWhile_invariant_of (fun _ st => st.2.2 ≠ 0) nsmulAStep (n, z)
    (fun st _ => st.1.1 ≤ 1 ∧ st.1.2 < n ∧ st.2.1 < n)
    (fun st t ⟨_, hacc, hcur⟩ hne => by
      have hst := nsmulAStep_rem_lt (n := n) (z := z) st (s := t) hne hacc hcur hz
      exact ⟨hst.2.2.2, hst.2.1, hst.2.2.1⟩)
    (Nat.log 2 m + 1) ((1, z), (x, m)) s ⟨le_rfl, hz, hx⟩
  exact ⟨hinv.1, hinv.2.1⟩

private theorem addCommGroup_add_zero {α : Type*} (G : AddCommGroup α) (x : α) :
    G.add x G.zero = x := G.add_zero x

private theorem addCommGroup_zero_add {α : Type*} (G : AddCommGroup α) (x : α) :
    G.add G.zero x = x := G.zero_add x

private theorem addCommGroup_add_assoc {α : Type*} (G : AddCommGroup α) (a b c : α) :
    G.add (G.add a b) c = G.add a (G.add b c) := G.add_assoc a b c

private theorem addCommGroup_nsmul_zero {α : Type*} (G : AddCommGroup α) (x : α) :
    G.nsmul 0 x = G.zero := G.nsmul_zero x

private theorem addCommGroup_nsmul_succ {α : Type*} (G : AddCommGroup α) (k : ℕ) (x : α) :
    G.nsmul (k + 1) x = G.add (G.nsmul k x) x := G.nsmul_succ k x

private theorem addCommGroup_nsmul_add {α : Type*} (G : AddCommGroup α) (a b : ℕ) (x : α) :
    G.nsmul (a + b) x = G.add (G.nsmul a x) (G.nsmul b x) := by
  induction b with
  | zero => rw [Nat.add_zero, addCommGroup_nsmul_zero, addCommGroup_add_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, addCommGroup_nsmul_succ, addCommGroup_nsmul_succ, ih,
      addCommGroup_add_assoc]

private theorem addCommGroup_nsmul_two_mul {α : Type*} (G : AddCommGroup α) (k : ℕ) (x : α) :
    G.nsmul (2 * k) x = G.nsmul k (G.add x x) := by
  induction k with
  | zero => rw [Nat.mul_zero, addCommGroup_nsmul_zero, addCommGroup_nsmul_zero]
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2, addCommGroup_nsmul_add, ih, addCommGroup_nsmul_succ, addCommGroup_nsmul_succ,
      addCommGroup_nsmul_succ, addCommGroup_nsmul_zero, addCommGroup_zero_add]

/-- **Functional correctness of `nsmulAProg`**: if `TableLoaded A s` and `G` is an `AddCommGroup`
structure on `Fin n` whose addition agrees with `A`, then `nsmulAProg ((n, G.zero.1), (x.1, m))`
returns `(1, (G.nsmul m x).1)`. -/
theorem nsmulAProg_spec {n : ℕ} {A : Fin n → Fin n → Fin n} {s : Memory.State}
    (hA : TableLoaded A s) (G : AddCommGroup (Fin n)) (hG : ∀ a b : Fin n, G.add a b = A a b)
    (x : Fin n) (m : ℕ) :
    (Memory.spec 0).clientResult s (nsmulAProg ((n, G.zero.1), (x.1, m))) =
      (1, (G.nsmul m x).1) := by
  have hzero : G.zero.1 < n := G.zero.2
  have hx : x.1 < n := x.2
  unfold nsmulAProg
  simp only [hzero, hx, and_self, ↓reduceIte, clientResult_bind, clientResult_pure]
  let Inv (st : (ℕ × ℕ) × (ℕ × ℕ)) (t : Memory.State) : Prop :=
    t = s ∧ st.1.1 = 1 ∧
    ∃ (acc cur : Fin n), st.1.2 = acc.1 ∧ st.2.1 = cur.1 ∧
      G.add acc (G.nsmul st.2.2 cur) = G.nsmul m x
  have hstep : ∀ st t, Inv st t → st.2.2 ≠ 0 →
      memoryCost (nsmulAStep ((n, G.zero.1), st)) t ≤ 3 ∧
      Inv ((Memory.spec 0).clientResult t (nsmulAStep ((n, G.zero.1), st)))
        ((Memory.spec 0).clientState t (nsmulAStep ((n, G.zero.1), st))) ∧
      bitLen ((Memory.spec 0).clientResult t (nsmulAStep ((n, G.zero.1), st))).2.2 <
        bitLen st.2.2 := by
    rintro ⟨⟨ok, accN⟩, ⟨curN, rem⟩⟩ t ⟨ht, hok, acc, cur, hacc_eq, hcur_eq, heq⟩ hrem
    dsimp only at hok hacc_eq hcur_eq heq hrem
    subst ht; subst hacc_eq; subst hcur_eq
    refine ⟨nsmulAStep_cost _ t, ?_, ?_⟩
    · rw [nsmulAStep_preserves]
      unfold nsmulAStep
      dsimp only
      rw [clientResult_bind_read, ite_eq_left hok]
      by_cases hodd : rem % 2 = 1
      · rw [ite_eq_left hodd, clientResult_bind_read, hA.2 acc cur, ite_eq_left (A acc cur).2]
        by_cases hpos : 0 < rem / 2
        · rw [ite_eq_left hpos, clientResult_bind_read, hA.2 cur cur, ite_eq_left (A cur cur).2,
            clientResult_pure]
          refine ⟨rfl, rfl, A acc cur, A cur cur, rfl, rfl, ?_⟩
          dsimp only
          rw [← hG acc cur, ← hG cur cur, ← addCommGroup_nsmul_two_mul, addCommGroup_add_assoc]
          have h1 : G.add cur (G.nsmul (2 * (rem / 2)) cur) = G.nsmul rem cur := by
            have hrem_eq : rem = 1 + 2 * (rem / 2) := by omega
            conv_rhs => rw [hrem_eq]
            rw [addCommGroup_nsmul_add, addCommGroup_nsmul_succ,
              addCommGroup_nsmul_zero, addCommGroup_zero_add]
          rw [h1]
          exact heq
        · have hr1 : rem = 1 := by omega
          rw [ite_eq_right hpos, clientResult_pure]
          refine ⟨rfl, rfl, A acc cur, cur, rfl, rfl, ?_⟩
          dsimp only
          rw [← hG acc cur, addCommGroup_nsmul_zero, addCommGroup_add_zero]
          rw [hr1, addCommGroup_nsmul_succ, addCommGroup_nsmul_zero, addCommGroup_zero_add] at heq
          exact heq
      · rw [ite_eq_right hodd]
        have hpos : 0 < rem / 2 := by omega
        rw [ite_eq_left hpos, clientResult_bind_read, hA.2 cur cur, ite_eq_left (A cur cur).2,
          clientResult_pure]
        refine ⟨rfl, rfl, acc, A cur cur, rfl, rfl, ?_⟩
        dsimp only
        rw [← hG cur cur, ← addCommGroup_nsmul_two_mul, show 2 * (rem / 2) = rem by omega]
        exact heq
    · have hst := nsmulAStep_rem_lt (n := n) (z := G.zero.1) ((ok, acc.1), (cur.1, rem))
        (s := t) hrem acc.2 cur.2 hzero
      exact hst.1
  obtain ⟨_, ⟨_, hok_end, acc_end, cur_end, hacc_eq, _, heq_end⟩, hstop⟩ :=
    boundedWhile_spec_and_cost (fun _ st => st.2.2 ≠ 0) nsmulAStep (n, G.zero.1)
      Inv (fun st _ => bitLen st.2.2) 3
      (fun st _ _ h0 => not_not.mpr (bitLen_eq_zero_iff h0))
      hstep (Nat.log 2 m + 1) ((1, G.zero.1), (x.1, m)) s
      ⟨rfl, rfl, G.zero, x, rfl, rfl, addCommGroup_zero_add G _⟩
      (bitLen_le_log_succ m)
  have hrem0 : ((Memory.spec 0).clientResult s (boundedWhile (fun _ st => st.2.2 ≠ 0) nsmulAStep
      (n, G.zero.1) (Nat.log 2 m + 1) ((1, G.zero.1), (x.1, m)))).2.2 = 0 :=
    not_not.mp hstop
  rw [hrem0, addCommGroup_nsmul_zero, addCommGroup_add_zero] at heq_end
  exact Prod.ext hok_end (hacc_eq.trans (congrArg Fin.val heq_end))

end Papers.arxiv_2608_07272
