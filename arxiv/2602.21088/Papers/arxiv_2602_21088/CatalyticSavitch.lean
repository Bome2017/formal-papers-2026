module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Edenhofer, "A Space-space Trade-off
   for Directed st-Connectivity", arXiv:2602.21088, https://arxiv.org/abs/2602.21088. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21088.CatalyticWalkCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directed `st`-Connectivity (`STCON`) Space-Space Trade-off (Theorems 1.1 and 2.5)

Compiles `CRRWalkState` with an on-the-fly target self-loop (`withTargetLoop I.adj I.t`) on the
canonical upstream problem `Cslib.Complexity.STCON` (`Cslib.Complexity.encSTCON`) for any
space-constructible partition parameter `1 ≤ k(n) ≤ n` to prove:

* **Theorem 1.1 (`theorem_1_1_stcon_tradeoff`, `theorem_1_1_stcon_cspace`)**: for every
  logspace-computable `1 ≤ k(n) ≤ n`, `STCON` is decidable catalytically in regular workspace
  `O(log n · log k + log n)` and catalytic space `O((n / k) · log² n)`.
* **Theorem 2.5 (`theorem_2_5_stcon_tradeoff`, `theorem_2_5_stcon_cspace`,
  `theorem_2_5_stcon_mem_CL`)**: the `k = 1` catalytic endpoint placing `STCON` in
  `CSPACE(O(log n), O(n · log² n))` and `CL`.
* **Savitch endpoint (`theorem_1_1_savitch_endpoint`)**: the `k = n` specialization placing
  `STCON` in `CSPACE(O(log² n), O(log² n))`.
* Concrete non-degenerate joint non-vacuity witnesses (`n = 4` cyclic graph with `s ≠ t`,
  `k = 2`, `ℓ = 3`, `q = 5`).

## Main results

* `Papers.arxiv_2602_21088.theorem_1_1_stcon_tradeoff`
* `Papers.arxiv_2602_21088.theorem_1_1_stcon_cspace`
* `Papers.arxiv_2602_21088.theorem_1_1_savitch_endpoint`
* `Papers.arxiv_2602_21088.theorem_2_5_stcon_tradeoff`
* `Papers.arxiv_2602_21088.theorem_2_5_stcon_cspace`
* `Papers.arxiv_2602_21088.theorem_2_5_stcon_mem_CL`
-/

public section

namespace Papers.arxiv_2602_21088

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.Complexity

/-! ### Part 1: `STCONDecRAM` on Canonical `Cslib.Complexity.STCON` -/

private abbrev STCONDecState := (ℕ × ℕ × ℕ × ℕ × ℕ) × CRRWalkState

private def encSTCONDecState : STCONDecState ↪ List Bool :=
  encPair encNat5 encCRRWalkState

private theorem length_encSTCONDecState_le (ph pos a1 a2 a3 : ℕ) (cw : CRRWalkState) :
    (encSTCONDecState ((ph, pos, a1, a2, a3), cw)).length ≤
      32 * ((encNat ph).length + (encNat pos).length + (encNat a1).length +
        (encNat a2).length + (encNat a3).length) +
      (encCRRWalkState cw).length + 64 := by
  change (encPair encNat5 encCRRWalkState _).length ≤ _
  enc_len

private def stconDecInit : STCONDecState :=
  ((0, 0, 0, 0, 0), crrWalkInit 0 0 0 0 0 0 0 0)

private def stconDecRAM (kParam : ℕ → ℕ) : CatalyticRAM STCONDecState where
  init := stconDecInit
  query st :=
    let phase := st.1.1
    let pos := st.1.2.1
    let n := st.1.2.2.1
    if phase = 3 then pos + (crrWalkEdgeQuery st.2).1 * n + (crrWalkEdgeQuery st.2).2
    else pos
  catIdx st := if st.1.1 = 3 ∧ !crrWalkDone st.2 then crrWalkCatIdx st.2 else 0
  catWrite p :=
    if p.1.1.1 = 3 ∧ !crrWalkDone p.1.2 then crrWalkCatWrite p.1.2 p.2.2 else p.2.2
  emit _ := []
  halted st := decide (st.1.1 = 3) && crrWalkDone st.2
  finish st := [crrWalkAnyOne st.2]
  next p :=
    let st := p.1
    let inp := p.2.1
    let cb := p.2.2
    let phase := st.1.1
    let pos := st.1.2.1
    let n := st.1.2.2.1
    let s := st.1.2.2.2.1
    let t := st.1.2.2.2.2
    let cw := st.2
    if phase = 0 then
      if inp == some true then ((0, pos + 1, n + 1, s, t), cw)
      else ((1, pos + 1, n, s, t), cw)
    else if phase = 1 then
      if inp == some true then ((1, pos + 1, n, s + 1, t), cw)
      else ((2, pos + 1, n, s, t), cw)
    else if phase = 2 then
      if inp == some true then ((2, pos + 1, n, s, t + 1), cw)
      else
        let k := kParam n
        let r := natClog2 n
        let blk := (n + k - 1) / k
        let N := n * (Nat.log2 n + 1) + 1
        ((3, pos + 1, n, s, t), crrWalkInit n s t n k r blk N)
    else
      let eq := crrWalkEdgeQuery cw
      let eb := inp.getD false || (decide (eq.1 = t) && decide (eq.2 = t))
      ((3, pos, n, s, t), crrWalkStep cw eb cb)

private theorem stconDecRAM_query_inSpace (kParam : ℕ → ℕ) :
    ComputableInSpace (stconDecRAM kParam).query encSTCONDecState encNat
      fun st => (encSTCONDecState st).length := by
  have hid := inSpace_id encSTCONDecState
  have hphase := fst' (fst' hid)
  have hpos := fst' (snd' (fst' hid))
  have hn := fst' (snd' (snd' (fst' hid)))
  have hcw := snd' hid
  have heq := budget_crrWalkEdgeQuery hcw
  refine (budget_ite (budget_natEq hphase (bNatConst 3))
    (budget_natAdd (budget_natAdd hpos (budget_natMul (fst' heq) hn)) (snd' heq))
    hpos).of_enc_eq fun st => ?_
  simp [stconDecRAM]

private theorem stconDecRAM_catIdx_inSpace (kParam : ℕ → ℕ) :
    ComputableInSpace (stconDecRAM kParam).catIdx encSTCONDecState encNat
      fun st => (encSTCONDecState st).length := by
  have hid := inSpace_id encSTCONDecState
  have hphase := fst' (fst' hid)
  have hcw := snd' hid
  have hdone := snd' (snd' (snd' (fst' (snd' hcw))))
  have hcond := budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && !p.2)
    (budget_prod (budget_natEq hphase (bNatConst 3)) hdone)
  refine (budget_ite hcond (budget_crrWalkCatIdx hcw) (bNatConst 0)).of_enc_eq fun st => ?_
  simp [stconDecRAM, crrWalkDone_eq]

private theorem stconDecRAM_catWrite_inSpace (kParam : ℕ → ℕ) :
    ComputableInSpace (stconDecRAM kParam).catWrite
      (CatalyticQueryMachine.encCatStateRead encSTCONDecState) encBool
      fun p => (CatalyticQueryMachine.encCatStateRead encSTCONDecState p).length := by
  have hst := fst encSTCONDecState (encPair (encOption encBool) encBool)
  have hcb := snd' (snd encSTCONDecState (encPair (encOption encBool) encBool))
  have hphase := fst' (fst' hst)
  have hcw := snd' hst
  have hdone := snd' (snd' (snd' (fst' (snd' hcw))))
  have hcond := budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && !p.2)
    (budget_prod (budget_natEq hphase (bNatConst 3)) hdone)
  refine (budget_ite hcond (budget_crrWalkCatWrite hcw hcb) hcb).of_enc_eq fun p => ?_
  simp [stconDecRAM, crrWalkDone_eq]

private theorem stconDecRAM_emit_inSpace (kParam : ℕ → ℕ) :
    ComputableInSpace (stconDecRAM kParam).emit
      (CatalyticQueryMachine.encCatStateRead encSTCONDecState) encBits
      fun p => (CatalyticQueryMachine.encCatStateRead encSTCONDecState p).length :=
  budget_const (encB := encBits) []

private theorem stconDecRAM_halted_inSpace (kParam : ℕ → ℕ) :
    ComputableInSpace (stconDecRAM kParam).halted encSTCONDecState encBool
      fun st => (encSTCONDecState st).length := by
  have hid := inSpace_id encSTCONDecState
  have hphase := fst' (fst' hid)
  have hcw := snd' hid
  have hdone := snd' (snd' (snd' (fst' (snd' hcw))))
  refine (budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && p.2)
    (budget_prod (budget_natEq hphase (bNatConst 3)) hdone)).of_enc_eq fun st => ?_
  simp [stconDecRAM, crrWalkDone_eq]

private theorem stconDecRAM_finish_inSpace (kParam : ℕ → ℕ) :
    ComputableInSpace (stconDecRAM kParam).finish encSTCONDecState encBits
      fun st => (encSTCONDecState st).length := by
  have hid := inSpace_id encSTCONDecState
  have hany := fst' (snd' (snd' (fst' (snd' (snd' hid)))))
  exact (computableInSpace_encBool_to_encBits hany).of_enc_eq fun _ => rfl

private theorem stconDecRAM_next_inSpace {kParam : ℕ → ℕ}
    (hkSpace : ComputableInSpace kParam encNat encNat fun n => Nat.log2 n + 1) :
    ComputableInSpace (stconDecRAM kParam).next
      (CatalyticQueryMachine.encCatStateRead encSTCONDecState) encSTCONDecState
      fun p => (CatalyticQueryMachine.encCatStateRead encSTCONDecState p).length := by
  let encIn := CatalyticQueryMachine.encCatStateRead encSTCONDecState
  have hst := fst encSTCONDecState (encPair (encOption encBool) encBool)
  have hrest := snd encSTCONDecState (encPair (encOption encBool) encBool)
  have hinp := fst' hrest
  have hcb := snd' hrest
  have h5 := fst' hst
  have hphase := fst' h5
  have hpos := fst' (snd' h5)
  have hn := fst' (snd' (snd' h5))
  have hs := fst' (snd' (snd' (snd' h5)))
  have ht := snd' (snd' (snd' (snd' h5)))
  have hcw := snd' hst
  have heb0 := budget_finite (encC := encBool) (fun o : Option Bool => o.getD false) hinp
  have hisT := budget_finite (encC := encBool) (fun o : Option Bool => o == some true) hinp
  have hmk : ∀ (cph cpos cn cs ct : _ → ℕ) (ccw : _ → CRRWalkState),
      ComputableInSpace cph encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace cpos encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace cn encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace cs encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace ct encIn encNat (fun p => (encIn p).length) →
      ComputableInSpace ccw encIn encCRRWalkState (fun p => (encIn p).length) →
      ComputableInSpace
        (fun p => ((cph p, cpos p, cn p, cs p, ct p), ccw p))
        encIn encSTCONDecState (fun p => (encIn p).length) :=
    fun _ _ _ _ _ _ iph ipos in_ is_ it_ icw =>
      budget_prod (budget_prod iph (budget_prod ipos (budget_prod in_ (budget_prod is_ it_)))) icw
  have hpos1 := budget_natSucc hpos
  have hb0 := budget_ite hisT
    (hmk _ _ _ _ _ _ (bNatConst 0) hpos1 (budget_natSucc hn) hs ht hcw)
    (hmk _ _ _ _ _ _ (bNatConst 1) hpos1 hn hs ht hcw)
  have hb1 := budget_ite hisT
    (hmk _ _ _ _ _ _ (bNatConst 1) hpos1 hn (budget_natSucc hs) ht hcw)
    (hmk _ _ _ _ _ _ (bNatConst 2) hpos1 hn hs ht hcw)
  have hk := budget_comp_linear (computableInSpace_natLog2_to_len hkSpace) hn
  have hr := budget_natClog2 hn
  have hblk := budget_natDiv (budget_natSub (budget_natAdd hn hk) (bNatConst 1)) hk
  have hN := budget_natAdd (budget_natMul hn
    (budget_natAdd (budget_comp_linear natLog2_inSpace hn) (bNatConst 1))) (bNatConst 1)
  have hcwInit := budget_crrWalkInit hn hs ht hn hk hr hblk hN
  have hb2 := budget_ite hisT
    (hmk _ _ _ _ _ _ (bNatConst 2) hpos1 hn hs (budget_natSucc ht) hcw)
    (hmk _ _ _ _ _ _ (bNatConst 3) hpos1 hn hs ht hcwInit)
  have heq := budget_crrWalkEdgeQuery hcw
  have hloop := budget_finite (encC := encBool)
    (fun p : Bool × Bool × Bool => p.1 || (p.2.1 && p.2.2))
    (budget_prod heb0 (budget_prod (budget_natEq (fst' heq) ht) (budget_natEq (snd' heq) ht)))
  have hb3 := hmk _ _ _ _ _ _ (bNatConst 3) hpos hn hs ht (budget_crrWalkStep hcw hloop hcb)
  have hfull := budget_ite (budget_natEq hphase (bNatConst 0)) hb0
    (budget_ite (budget_natEq hphase (bNatConst 1)) hb1
      (budget_ite (budget_natEq hphase (bNatConst 2)) hb2 hb3))
  refine hfull.of_enc_eq fun p => ?_
  dsimp only [stconDecRAM]
  simp only [decide_eq_true_eq]

private theorem stconDecRAM_readUnary (kParam : ℕ → ℕ) (w : List Bool) (p₀ u phase n s t : ℕ)
    (cw : CRRWalkState) (cat : ℤ → Bool) (hph : phase = 0 ∨ phase = 1 ∨ phase = 2)
    (h0 : (phase = 0 → n = 0) ∧ (phase = 1 → s = 0) ∧ (phase = 2 → t = 0))
    (hw : ∀ i ≤ u, w[p₀ + i]? = some (decide (i < u))) :
    let st0 : STCONDecState := ((phase, p₀, n, s, t), cw)
    ∀ i ≤ u,
      let cfg := (stconDecRAM kParam).runFrom w st0 cat i
      (stconDecRAM kParam).halted cfg.1 = false ∧ (stconDecRAM kParam).catIdx cfg.1 = 0 ∧
      cfg.1 = ((phase, p₀ + i,
        if phase = 0 then i else n,
        if phase = 1 then i else s,
        if phase = 2 then i else t), cw) ∧
      cfg.2 = cat := by
  dsimp only
  set st0 : STCONDecState := ((phase, p₀, n, s, t), cw)
  intro i hi
  induction i with
  | zero =>
    rcases hph with rfl | rfl | rfl <;> simp [st0, stconDecRAM, h0]
  | succ i ih =>
    obtain ⟨_, _, hst, hcat⟩ := ih (by omega)
    have hbit : w[p₀ + i]? = some true := by simpa [show i < u by omega] using hw i (by omega)
    rw [CatalyticRAM.runFrom_succ]
    have hcfg : (stconDecRAM kParam).runFrom w st0 cat i =
        (((phase, p₀ + i, if phase = 0 then i else n, if phase = 1 then i else s,
          if phase = 2 then i else t), cw), cat) := Prod.ext hst hcat
    rw [hcfg]
    rcases hph with rfl | rfl | rfl <;>
      (rw [CatalyticRAM.step_of_not_halted _ _ (by simp [stconDecRAM])];
       simp [stconDecRAM, hbit, Nat.add_assoc])

/-! ### Part 2: Main Trade-off Theorems (Theorems 1.1 and 2.5) -/

/-- **Theorem 1.1 (`STCON` Decision Trade-off, Vertex-Count Form)**: for every logspace-computable
parameter `1 ≤ k(n) ≤ n`, `Cslib.Complexity.STCON` is catalytically decidable in regular workspace
`O((Nat.log2 n + 1) · (Nat.log2 (k n) + 1))` and catalytic space
`O(((n / k n) + 1) · (Nat.log2 n + 1)²)`. -/
theorem theorem_1_1_stcon_tradeoff {kParam : ℕ → ℕ}
    (hkSpace : ComputableInSpace kParam encNat encNat fun n => Nat.log2 n + 1)
    (hkBounds : ∀ n, 1 ≤ n → 1 ≤ kParam n ∧ kParam n ≤ n) :
    ∃ t c₁ c₂, DecidableInCatalyticTimeAndSpace Cslib.Complexity.STCON Cslib.Complexity.encSTCON t
      (fun I => c₁ * ((Nat.log2 I.n + 1) * (Nat.log2 (kParam I.n) + 1)))
      (fun I => c₂ * (((I.n / kParam I.n) + 1) * (Nat.log2 I.n + 1) ^ 2)) := by
  let S (I : STCONInstance) : ℕ :=
    64 * ((Nat.log2 I.n + 1) * (Nat.log2 (kParam I.n) + 1))
  let cap (I : STCONInstance) : ℕ :=
    let r := Nat.clog 2 I.n
    let blk := blockLen I.n (kParam I.n)
    let N := I.n * (Nat.log2 I.n + 1) + 1
    baseQBits (oddPrimeBound ((N + 4) * (N + 1))) ((r + 2) * blk)
  have hinit : ComputableInSpace (fun _ : STCONInstance => stconDecInit)
      encSTCON encSTCONDecState S := budget_const stconDecInit
  have hlog : ∀ I : STCONInstance, Nat.log2 (encSTCON I).length + 1 ≤ S I := by
    intro I
    have hlen : (encSTCON I).length ≤ 7 * I.n ^ 2 := by
      have h1 : (encSTCON I).length = I.n + I.s + I.t + 3 + I.n * I.n := I.length_encode
      have hs := I.s.isLt; have ht := I.t.isLt; have hn := I.n_pos
      nlinarith
    have h1 : Nat.log2 (encSTCON I).length ≤ Nat.log2 (7 * I.n ^ 2) := log2_mono hlen
    have h2 := log2_mul_le 7 (I.n ^ 2)
    have h3 := log2_pow_le I.n 2
    have h7 : Nat.log2 7 = 2 := by decide
    have hmul : Nat.log2 I.n + 1 ≤ (Nat.log2 I.n + 1) * (Nat.log2 (kParam I.n) + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [S]; omega
  have hlogCap : ∀ I : STCONInstance, Nat.log2 (cap I) + 1 ≤ S I := by
    intro I
    obtain ⟨hk1, hkn⟩ := hkBounds I.n I.n_pos
    obtain ⟨hW, _, _⟩ := crrWalk_bounds (le_refl I.n) hk1 hkn
    have hcapW : cap I ≤ max (max I.n I.n)
        (max (kParam I.n) (max (Nat.clog 2 I.n + 2)
          (max (oddPrimeBound ((I.n * (Nat.log2 I.n + 1) + 1 + 4) *
              (I.n * (Nat.log2 I.n + 1) + 1 + 1)))
            (max (cap I) (128 * (2 * (I.n * (Nat.log2 I.n + 1) + 1) + 4) ^ 3))))) :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_left _ _))))
    have hle := log2_mono hcapW
    have hmul : Nat.log2 I.n + 1 ≤ (Nat.log2 I.n + 1) * (Nat.log2 (kParam I.n) + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [S, cap] at hle ⊢; omega
  have hexec : ∀ (I : STCONInstance) (cat : ℤ → Bool), ∃ T,
      (stconDecRAM kParam).halted
        ((stconDecRAM kParam).runFrom (encSTCON I) stconDecInit cat T).1 = true ∧
      (∀ i < T, (stconDecRAM kParam).halted
          ((stconDecRAM kParam).runFrom (encSTCON I) stconDecInit cat i).1 = false ∧
        (stconDecRAM kParam).catIdx
          ((stconDecRAM kParam).runFrom (encSTCON I) stconDecInit cat i).1 < cap I) ∧
      (∀ i ≤ T, (encSTCONDecState
          ((stconDecRAM kParam).runFrom (encSTCON I) stconDecInit cat i).1).length ≤
          500000000 * S I) ∧
      ((stconDecRAM kParam).runFrom (encSTCON I) stconDecInit cat T).2 = cat ∧
      (stconDecRAM kParam).outputFrom (encSTCON I) stconDecInit cat T =
        encBool (MultiTapeTM.indicator STCON I) := by
    intro I cat
    set n := I.n; set s := I.s.val; set t := I.t.val
    set k := kParam n
    obtain ⟨hk1, hkn⟩ := hkBounds n I.n_pos
    set r := Nat.clog 2 n; set blk := blockLen n k; set m := (r + 2) * blk
    set N := n * (Nat.log2 n + 1) + 1
    set pMax := oddPrimeBound ((N + 4) * (N + 1))
    set Bmax := baseQBits pMax m
    set precMax := 128 * (2 * N + 4) ^ 3
    set Wmax := max (max n n) (max k (max (r + 2) (max pMax (max Bmax precMax))))
    set capMax := baseQFieldCap pMax m
    set w := encSTCON I
    have hw_eq : w = I.encode := rfl
    have hBpos : 0 < Bmax := by
      have hp3 : 3 ≤ pMax := by
        have h0 : 3 ≤ oddPrime 0 := by have := oddPrime_ge 0; omega
        exact (h0.trans (oddPrime_le_bound 0)).trans (oddPrimeBound_mono (Nat.zero_le _))
      have hm1 : 1 ≤ m := by have := blockLen_pos I.n_pos hk1; dsimp only [m]; nlinarith
      exact baseQBits_pos (by omega) hm1
    have hsplit : ∀ st c a b, (stconDecRAM kParam).runFrom w st c (a + b) =
        (stconDecRAM kParam).runFrom w ((stconDecRAM kParam).runFrom w st c a).1
          ((stconDecRAM kParam).runFrom w st c a).2 b := fun st c a b =>
      (stconDecRAM kParam).runFrom_add w st c a b
    -- Parse unary `n, s, t`.
    have hph0 := stconDecRAM_readUnary kParam w 0 n 0 0 0 0
      (crrWalkInit 0 0 0 0 0 0 0 0) cat (Or.inl rfl) ⟨fun _ => rfl, by omega, by omega⟩
      (fun i hi => by simpa [hw_eq] using I.getElem?_encode_n hi)
    have hph1 := stconDecRAM_readUnary kParam w (n + 1) s 1 n 0 0
      (crrWalkInit 0 0 0 0 0 0 0 0) cat (Or.inr (Or.inl rfl)) ⟨by omega, fun _ => rfl, by omega⟩
      (fun i hi => by simpa [hw_eq] using I.getElem?_encode_s hi)
    have hph2 := stconDecRAM_readUnary kParam w (n + 1 + s + 1) t 2 n s 0
      (crrWalkInit 0 0 0 0 0 0 0 0) cat (Or.inr (Or.inr rfl)) ⟨by omega, by omega, fun _ => rfl⟩
      (fun i hi => by simpa [hw_eq] using I.getElem?_encode_t hi)
    have hstep0end : (stconDecRAM kParam).runFrom w stconDecInit cat (n + 1) =
        (((1, n + 1, n, 0, 0), crrWalkInit 0 0 0 0 0 0 0 0), cat) := by
      obtain ⟨_, _, hst, hcat⟩ := hph0 n le_rfl
      simp only [Nat.zero_add, ↓reduceIte, show (0 : ℕ) ≠ 1 by decide,
        show (0 : ℕ) ≠ 2 by decide] at hst
      rw [CatalyticRAM.runFrom_succ]
      have hcfg : (stconDecRAM kParam).runFrom w stconDecInit cat n =
          (((0, n, n, 0, 0), crrWalkInit 0 0 0 0 0 0 0 0), cat) := Prod.ext hst hcat
      rw [hcfg]
      have hf : w[n]? = some false := by simpa [hw_eq, n] using I.getElem?_encode_n (le_refl I.n)
      rw [CatalyticRAM.step_of_not_halted _ _ (by simp [stconDecRAM])]
      simp [stconDecRAM, hf]
    have hstep1end : (stconDecRAM kParam).runFrom w
        ((1, n + 1, n, 0, 0), crrWalkInit 0 0 0 0 0 0 0 0) cat (s + 1) =
        (((2, n + 1 + s + 1, n, s, 0), crrWalkInit 0 0 0 0 0 0 0 0), cat) := by
      obtain ⟨_, _, hst, hcat⟩ := hph1 s le_rfl
      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (1 : ℕ) ≠ 2 by decide] at hst
      rw [CatalyticRAM.runFrom_succ]
      have hcfg : (stconDecRAM kParam).runFrom w _ cat s =
          (((1, n + 1 + s, n, s, 0), crrWalkInit 0 0 0 0 0 0 0 0), cat) := Prod.ext hst hcat
      rw [hcfg]
      have hf : w[n + 1 + s]? = some false := by
        simpa [hw_eq, n, s] using I.getElem?_encode_s (le_refl I.s.val)
      rw [CatalyticRAM.step_of_not_halted _ _ (by simp [stconDecRAM])]
      simp [stconDecRAM, hf]
    set matStart := n + s + t + 3
    set cw0 := crrWalkInit n s t n k r blk N
    have hstep2end : (stconDecRAM kParam).runFrom w
        ((2, n + 1 + s + 1, n, s, 0), crrWalkInit 0 0 0 0 0 0 0 0) cat (t + 1) =
        (((3, matStart, n, s, t), cw0), cat) := by
      obtain ⟨_, _, hst, hcat⟩ := hph2 t le_rfl
      simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hst
      rw [CatalyticRAM.runFrom_succ]
      have hcfg : (stconDecRAM kParam).runFrom w _ cat t =
          (((2, n + 1 + s + 1 + t, n, s, t), crrWalkInit 0 0 0 0 0 0 0 0), cat) :=
        Prod.ext hst hcat
      rw [hcfg]
      have hf : w[n + 1 + s + 1 + t]? = some false := by
        simpa [hw_eq, n, s, t] using I.getElem?_encode_t (le_refl I.t.val)
      have hr_eq : natClog2 n = r := natClog2_eq n
      rw [CatalyticRAM.step_of_not_halted _ _ (by simp [stconDecRAM])]
      simp only [stconDecRAM, show (2 : ℕ) ≠ 3 by decide, false_and, Bool.false_eq_true, ↓reduceIte,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, hf,
        show (some false == some true) = false by decide, hr_eq, Function.update_eq_self]
      refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext (by dsimp only [matStart]; omega) rfl))
        rfl) rfl
    set Tparse := (n + 1) + (s + 1) + (t + 1)
    have hrunParse : (stconDecRAM kParam).runFrom w stconDecInit cat Tparse =
        (((3, matStart, n, s, t), cw0), cat) := by
      rw [show Tparse = ((n + 1) + (s + 1)) + (t + 1) from rfl, hsplit, hsplit _ _ (n + 1) (s + 1),
        hstep0end, hstep1end, hstep2end]
    -- Phase 3: run `crrWalk_correct` on `withTargetLoop I.adj I.t`.
    let edge : ℕ → ℕ → Bool :=
      fun u v => (w[matStart + u * n + v]?).getD false || (decide (u = t) && decide (v = t))
    have hedge : ∀ (u v : ℕ) (hu : u < n) (hv : v < n),
        edge u v = withTargetLoop I.adj I.t ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro u v hu hv
      dsimp only [edge]
      rw [withTargetLoop_apply,
        show matStart + u * n + v = n + s + t + 3 + (u * n + v) by dsimp only [matStart]; omega,
        hw_eq, I.getElem?_encode_matrix hu hv, Option.getD_some]
      have hu' : decide (u = t) = decide ((⟨u, hu⟩ : Fin I.n) = I.t) :=
        decide_eq_decide.mpr (by simp [Fin.ext_iff, t])
      have hv' : decide (v = t) = decide ((⟨v, hv⟩ : Fin I.n) = I.t) :=
        decide_eq_decide.mpr (by simp [Fin.ext_iff, t])
      rw [hu', hv']
    have hx : walkCount (withTargetLoop I.adj I.t) n I.s I.t < 2 ^ N :=
      walkCount_lt_two_pow_bits (withTargetLoop I.adj I.t) n I.s I.t
    obtain ⟨Tcw, hcwD0, hcwPre0, hcwBnd0, hcwCat0, _, hcwAny0⟩ :=
      crrWalk_correct (withTargetLoop I.adj I.t) edge hedge I.n_pos I.s.isLt I.t.isLt
        I.n_pos hk1 le_rfl (by dsimp only [N]; omega) hx cat
    have hcwD : crrWalkDone (crrWalkRun edge cw0 cat Tcw).1 = true := hcwD0
    have hcwPre : ∀ i < Tcw, crrWalkDone (crrWalkRun edge cw0 cat i).1 = false ∧
        crrWalkCatIdx (crrWalkRun edge cw0 cat i).1 < Bmax := hcwPre0
    have hcwBnd : ∀ i ≤ Tcw, CRRWalkBounded Wmax capMax r k (crrWalkRun edge cw0 cat i).1 := hcwBnd0
    have hcwCat : (crrWalkRun edge cw0 cat Tcw).2 = cat := hcwCat0
    have hcwAny : crrWalkAnyOne (crrWalkRun edge cw0 cat Tcw).1 =
        decide (0 < walkCount (withTargetLoop I.adj I.t) n I.s I.t) := hcwAny0
    have hsim3 : ∀ i ≤ Tcw,
        (stconDecRAM kParam).runFrom w ((3, matStart, n, s, t), cw0) cat i =
        (((3, matStart, n, s, t), (crrWalkRun edge cw0 cat i).1),
          (crrWalkRun edge cw0 cat i).2) := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [CatalyticRAM.runFrom_succ, ih (by omega)]
        have hnh := (hcwPre i (by omega)).1
        rw [crrWalkRun_succ,
          CatalyticRAM.step_of_not_halted _ _ (by simp [stconDecRAM, hnh]),
          crrWalkStepCfg_of_not_done edge hnh]
        simp only [stconDecRAM, hnh, Bool.not_false, and_self, ↓reduceIte,
          show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
        rfl
    -- State size bounds.
    obtain ⟨hWlog, hcaplog, _⟩ := crrWalk_bounds (le_refl n) hk1 hkn
    have hWlog' : Nat.log2 Wmax + 1 ≤ 45 * (Nat.log2 I.n + 1) := hWlog
    have hcaplog' : Nat.log2 capMax + 1 ≤ 1200 * (Nat.log2 I.n + 1) := hcaplog
    have hnW : n ≤ Wmax := le_max_of_le_left (le_max_left _ _)
    have hsW : s ≤ Wmax := I.s.isLt.le.trans hnW
    have htW : t ≤ Wmax := I.t.isLt.le.trans hnW
    have hmul_log : Nat.log2 I.n + 1 ≤ (Nat.log2 I.n + 1) * (Nat.log2 (kParam I.n) + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hpos_len : (encNat matStart).length ≤ S I := by
      have hle : matStart ≤ w.length := by
        rw [hw_eq, I.length_encode]; dsimp only [matStart]; omega
      exact (length_encNat_le_log2 hle).trans (hlog I)
    have hW_S : (encNat Wmax).length ≤ S I :=
      (length_encNat_le_log2 le_rfl).trans (by dsimp only [S]; omega)
    have hcap_S : (encNat capMax).length ≤ 20 * S I :=
      (length_encNat_le_log2 le_rfl).trans (by dsimp only [S]; omega)
    have hcw0_len := length_encCRRWalkInit_zero
    have hsz_parse : ∀ (ph pos a1 a2 a3 : ℕ), ph ≤ 3 → pos ≤ matStart → a1 ≤ n → a2 ≤ s → a3 ≤ t →
        (encSTCONDecState ((ph, pos, a1, a2, a3), crrWalkInit 0 0 0 0 0 0 0 0)).length ≤
          500000000 * S I := by
      intro ph pos a1 a2 a3 hph hpos ha1 ha2 ha3
      have h0 := length_encSTCONDecState_le ph pos a1 a2 a3 (crrWalkInit 0 0 0 0 0 0 0 0)
      have h1 : (encNat ph).length ≤ 2 := (length_encNat_mono hph).trans (by decide)
      have h2 : (encNat pos).length ≤ S I := (length_encNat_mono hpos).trans hpos_len
      have ha1' := (length_encNat_mono (ha1.trans hnW)).trans hW_S
      have ha2' := (length_encNat_mono (ha2.trans hsW)).trans hW_S
      have ha3' := (length_encNat_mono (ha3.trans htW)).trans hW_S
      have hS1 : 1 ≤ S I := by dsimp only [S]; omega
      omega
    refine ⟨Tparse + Tcw, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsplit, hrunParse, hsim3 Tcw le_rfl]
      simp [stconDecRAM, hcwD]
    · intro i hi
      by_cases hi1 : i < Tparse
      · have hzero : (stconDecRAM kParam).halted
            ((stconDecRAM kParam).runFrom w stconDecInit cat i).1 = false ∧
            (stconDecRAM kParam).catIdx
            ((stconDecRAM kParam).runFrom w stconDecInit cat i).1 = 0 := by
          by_cases c0 : i < n + 1
          · exact ⟨(hph0 i (by omega)).1, (hph0 i (by omega)).2.1⟩
          · by_cases c1 : i < (n + 1) + (s + 1)
            · rw [show i = (n + 1) + (i - (n + 1)) by omega, hsplit, hstep0end]
              exact ⟨(hph1 (i - (n + 1)) (by omega)).1, (hph1 (i - (n + 1)) (by omega)).2.1⟩
            · rw [show i = ((n + 1) + (s + 1)) + (i - ((n + 1) + (s + 1))) by omega,
                hsplit, hsplit _ _ (n + 1) (s + 1), hstep0end, hstep1end]
              exact ⟨(hph2 (i - ((n + 1) + (s + 1))) (by omega)).1,
                (hph2 (i - ((n + 1) + (s + 1))) (by omega)).2.1⟩
        exact ⟨hzero.1, hzero.2.symm ▸ hBpos⟩
      · rw [show i = Tparse + (i - Tparse) by omega, hsplit, hrunParse,
          hsim3 (i - Tparse) (by omega)]
        obtain ⟨h1, h2⟩ := hcwPre (i - Tparse) (by omega)
        exact ⟨by simp [stconDecRAM, h1], by simpa [stconDecRAM, h1, cap] using h2⟩
    · intro i hi
      by_cases hi1 : i < Tparse
      · by_cases c0 : i < n + 1
        · dsimp only [stconDecInit]; rw [(hph0 i (by omega)).2.2.1]
          simp only [Nat.zero_add, ↓reduceIte, show (0 : ℕ) ≠ 1 by decide,
            show (0 : ℕ) ≠ 2 by decide]
          exact hsz_parse 0 _ _ _ _ (by omega) (by dsimp only [matStart]; omega) (by omega)
            (by omega) (by omega)
        · by_cases c1 : i < (n + 1) + (s + 1)
          · rw [show i = (n + 1) + (i - (n + 1)) by omega, hsplit, hstep0end,
              (hph1 (i - (n + 1)) (by omega)).2.2.1]
            simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (1 : ℕ) ≠ 2 by decide]
            exact hsz_parse 1 _ _ _ _ (by omega) (by dsimp only [matStart]; omega) le_rfl
              (by omega) (by omega)
          · rw [show i = ((n + 1) + (s + 1)) + (i - ((n + 1) + (s + 1))) by omega,
              hsplit, hsplit _ _ (n + 1) (s + 1), hstep0end, hstep1end,
              (hph2 (i - ((n + 1) + (s + 1))) (by omega)).2.2.1]
            simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
            exact hsz_parse 2 _ _ _ _ (by omega) (by dsimp only [matStart]; omega) le_rfl le_rfl
              (by omega)
      · rw [show i = Tparse + (i - Tparse) by omega, hsplit, hrunParse,
          hsim3 (i - Tparse) (by omega)]
        dsimp only
        have h0 := length_encSTCONDecState_le 3 matStart n s t
          (crrWalkRun edge cw0 cat (i - Tparse)).1
        have hcwLen := length_encCRRWalkState_of_bounded (hcwBnd (i - Tparse) (by omega))
        have hk_len : (encNat k).length ≤ Nat.log2 k + 1 := length_encNat_le_log2 le_rfl
        have hr_le : r ≤ Nat.log2 n + 1 := clog2_le_log2_succ n
        have hrk : r * ((encNat k).length + 8) ≤ S I := by
          have h9 : r * ((encNat k).length + 8) ≤ 9 * ((Nat.log2 n + 1) * (Nat.log2 k + 1)) := by
            calc r * ((encNat k).length + 8) ≤ (Nat.log2 n + 1) * (Nat.log2 k + 9) :=
                  Nat.mul_le_mul hr_le (by omega)
              _ ≤ (Nat.log2 n + 1) * (9 * (Nat.log2 k + 1)) := Nat.mul_le_mul_left _ (by omega)
              _ = 9 * ((Nat.log2 n + 1) * (Nat.log2 k + 1)) := by ring
          dsimp only [S, n, k] at h9 ⊢; omega
        have hj : 1024 * r * ((encNat k).length + 8) =
            1024 * (r * ((encNat k).length + 8)) := by ring
        have h3len : (encNat 3).length = 2 := by decide
        have hn' := (length_encNat_mono hnW).trans hW_S
        have hs' := (length_encNat_mono hsW).trans hW_S
        have ht' := (length_encNat_mono htW).trans hW_S
        have hS1 : 1 ≤ S I := by dsimp only [S]; omega
        omega
    · rw [hsplit, hrunParse, hsim3 Tcw le_rfl]
      exact hcwCat
    · rw [CatalyticRAM.outputFrom_eq_flatten_append]
      have hnil : ((List.range (Tparse + Tcw)).map fun j =>
          let cfg := (stconDecRAM kParam).runFrom w stconDecInit cat j
          if (stconDecRAM kParam).halted cfg.1 then []
          else (stconDecRAM kParam).emit (cfg.1, w[(stconDecRAM kParam).query cfg.1]?,
            cfg.2 ((stconDecRAM kParam).catIdx cfg.1 : ℤ))).flatten = [] := by
        rw [List.flatten_eq_nil_iff]
        intro l hl
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
        simp [stconDecRAM]
      rw [hnil, List.nil_append, hsplit, hrunParse, hsim3 Tcw le_rfl]
      dsimp only [stconDecRAM]
      rw [hcwAny]
      change [decide (0 < walkCount (withTargetLoop I.adj I.t) I.n I.s I.t)] =
        [MultiTapeTM.indicator STCON I]
      congr 1
      have hiff := mem_STCON_iff_walkCount_withTargetLoop_ne_zero I (Nat.sub_le I.n 1)
      have hind : I ∈ STCON ↔ MultiTapeTM.indicator STCON I = true :=
        (MultiTapeTM.indicator_eq_iff (A := STCON) (g := MultiTapeTM.indicator STCON)).mp rfl I
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, ← hind, hiff]
      omega
  obtain ⟨t, c, hcomp⟩ := (stconDecRAM kParam).computableInCatalyticSpace_of_bounded
    (stconDecRAM_query_inSpace kParam) (stconDecRAM_catIdx_inSpace kParam)
    (stconDecRAM_next_inSpace hkSpace) (stconDecRAM_catWrite_inSpace kParam)
    (stconDecRAM_emit_inSpace kParam) (stconDecRAM_halted_inSpace kParam)
    (stconDecRAM_finish_inSpace kParam) S cap hinit hlog hlogCap hexec
  refine ⟨t, c * 64, 90, hcomp.mono (fun _ => le_rfl)
    (fun I => by dsimp only [S]; rw [mul_assoc]) (fun I => ?_)⟩
  obtain ⟨hk1, hkn⟩ := hkBounds I.n I.n_pos
  obtain ⟨_, _, hB⟩ := crrWalk_bounds (le_refl I.n) hk1 hkn
  have hr : Nat.clog 2 I.n + 2 ≤ 3 * (Nat.log2 I.n + 1) := by
    have := clog2_le_log2_succ I.n; omega
  have hB' : cap I ≤ 90 * (((I.n / kParam I.n) + 1) * (Nat.log2 I.n + 1) ^ 2) := by
    calc cap I ≤ 30 * ((I.n / kParam I.n) + 1) * (Nat.clog 2 I.n + 2) * (Nat.log2 I.n + 1) := hB
      _ ≤ 30 * ((I.n / kParam I.n) + 1) * (3 * (Nat.log2 I.n + 1)) * (Nat.log2 I.n + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)
      _ = 90 * (((I.n / kParam I.n) + 1) * (Nat.log2 I.n + 1) ^ 2) := by ring
  have h1 : 1 ≤ 90 * (((I.n / kParam I.n) + 1) * (Nat.log2 I.n + 1) ^ 2) :=
    Nat.mul_pos (by decide) (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _)))
  exact max_le hB' h1

/-- Encoding-length relation: for every `STCONInstance`, `I.n ≤ Nat.sqrt I.encode.length ≤ I.n + 1`
(so `Nat.sqrt m = Θ(n)` for encoded length `m = (encSTCON I).length`). -/
theorem stcon_n_le_sqrt_encode (I : STCONInstance) :
    I.n ≤ Nat.sqrt (encSTCON I).length ∧ Nat.sqrt (encSTCON I).length ≤ I.n + 1 := by
  have hlen : (encSTCON I).length = I.n + I.s + I.t + 3 + I.n * I.n := I.length_encode
  have hs := I.s.isLt; have ht := I.t.isLt; have hn := I.n_pos
  constructor
  · exact Nat.le_sqrt.mpr (by rw [hlen]; nlinarith)
  · have hlt : (encSTCON I).length < (I.n + 2) ^ 2 := by rw [hlen]; nlinarith
    have := Nat.sqrt_lt'.mpr hlt
    omega

/-- **Theorem 1.1 (`CSPACE` Membership Form)**: for any logspace-computable smooth trade-off
parameter `1 ≤ k(n) ≤ n` (with `k(n) ≤ k(n + 1) ≤ 2 · k(n)`),
`STCON ∈ CSPACE(O(log m · log k(√m) + log m), O((√m / k(√m)) · log² m))` on `encSTCON`
(where `√m = Θ(n)` is the graph vertex count). -/
theorem theorem_1_1_stcon_cspace {kParam : ℕ → ℕ}
    (hkSpace : ComputableInSpace kParam encNat encNat fun n => Nat.log2 n + 1)
    (hkBounds : ∀ n, 1 ≤ n → 1 ≤ kParam n ∧ kParam n ≤ n)
    (hkSmooth : ∀ n, 1 ≤ n → kParam n ≤ kParam (n + 1) ∧ kParam (n + 1) ≤ 2 * kParam n) :
    Cslib.Complexity.STCON ∈ CSPACE Cslib.Complexity.encSTCON
      (fun m => (Nat.log2 m + 1) * (Nat.log2 (kParam (Nat.sqrt m)) + 1))
      (fun m => ((Nat.sqrt m / kParam (Nat.sqrt m)) + 1) * (Nat.log2 m + 1) ^ 2) := by
  obtain ⟨t, c₁, c₂, hdec⟩ := theorem_1_1_stcon_tradeoff hkSpace hkBounds
  refine ⟨c₁, 0, 2 * c₂, 0, t, hdec.mono (fun _ => le_rfl) (fun I => ?_) (fun I => ?_)⟩
  · have hns := stcon_n_le_sqrt_encode I
    have hlogn : Nat.log2 I.n ≤ Nat.log2 (encSTCON I).length := log2_mono I.n_le_length_encode
    have hk_le : kParam I.n ≤ kParam (Nat.sqrt (encSTCON I).length) := by
      rcases (by omega : Nat.sqrt (encSTCON I).length = I.n ∨
          Nat.sqrt (encSTCON I).length = I.n + 1) with heq | heq
      · rw [heq]
      · rw [heq]; exact (hkSmooth I.n I.n_pos).1
    have hlogk : Nat.log2 (kParam I.n) ≤ Nat.log2 (kParam (Nat.sqrt (encSTCON I).length)) :=
      log2_mono hk_le
    rw [Nat.add_zero]
    exact Nat.mul_le_mul_left c₁ (Nat.mul_le_mul (by omega) (by omega))
  · have hns := stcon_n_le_sqrt_encode I
    have hlogn : Nat.log2 I.n ≤ Nat.log2 (encSTCON I).length := log2_mono I.n_le_length_encode
    have hk_up : kParam (Nat.sqrt (encSTCON I).length) ≤ 2 * kParam I.n := by
      rcases (by omega : Nat.sqrt (encSTCON I).length = I.n ∨
          Nat.sqrt (encSTCON I).length = I.n + 1) with heq | heq
      · rw [heq]; omega
      · rw [heq]; exact (hkSmooth I.n I.n_pos).2
    have hdiv : I.n / kParam I.n + 1 ≤
        2 * (Nat.sqrt (encSTCON I).length / kParam (Nat.sqrt (encSTCON I).length) + 1) := by
      set a := kParam I.n
      set b := kParam (Nat.sqrt (encSTCON I).length)
      have ha : 1 ≤ a := (hkBounds I.n I.n_pos).1
      have hpos_sq : 1 ≤ Nat.sqrt (encSTCON I).length := I.n_pos.trans_le hns.1
      have hb : 1 ≤ b := (hkBounds (Nat.sqrt (encSTCON I).length) hpos_sq).1
      have h1 : b * (Nat.sqrt (encSTCON I).length / b + 1) > Nat.sqrt (encSTCON I).length := by
        have := Nat.div_add_mod (Nat.sqrt (encSTCON I).length) b
        have := Nat.mod_lt (Nat.sqrt (encSTCON I).length) (by omega : 0 < b)
        nlinarith
      have h2 : a * (I.n / a) ≤ I.n := Nat.mul_div_le I.n a
      have h3 : a * (I.n / a) < 2 * a * (Nat.sqrt (encSTCON I).length / b + 1) := by
        calc a * (I.n / a) ≤ I.n := h2
          _ ≤ Nat.sqrt (encSTCON I).length := hns.1
          _ < b * (Nat.sqrt (encSTCON I).length / b + 1) := h1
          _ ≤ (2 * a) * (Nat.sqrt (encSTCON I).length / b + 1) :=
              Nat.mul_le_mul_right _ hk_up
      have h4 : I.n / a < 2 * (Nat.sqrt (encSTCON I).length / b + 1) := by
        by_contra hge
        have : 2 * a * (Nat.sqrt (encSTCON I).length / b + 1) ≤ a * (I.n / a) := by
          calc 2 * a * (Nat.sqrt (encSTCON I).length / b + 1)
              = a * (2 * (Nat.sqrt (encSTCON I).length / b + 1)) := by ring
            _ ≤ a * (I.n / a) := Nat.mul_le_mul_left a (by omega)
        omega
      omega
    rw [Nat.add_zero]
    calc c₂ * ((I.n / kParam I.n + 1) * (Nat.log2 I.n + 1) ^ 2)
        ≤ c₂ * ((2 * (Nat.sqrt (encSTCON I).length / kParam (Nat.sqrt (encSTCON I).length) + 1)) *
            (Nat.log2 (encSTCON I).length + 1) ^ 2) :=
          Nat.mul_le_mul_left c₂ (Nat.mul_le_mul hdiv (Nat.pow_le_pow_left (by omega) 2))
      _ = 2 * c₂ * ((Nat.sqrt (encSTCON I).length / kParam (Nat.sqrt (encSTCON I).length) + 1) *
            (Nat.log2 (encSTCON I).length + 1) ^ 2) := by ring

/-- **Theorem 2.5 (Warmup `STCON` Endpoint, Vertex-Count Form)**: `STCON` is decidable
catalytically in `O(log n)` regular workspace and `O(n · log² n)` catalytic space. -/
theorem theorem_2_5_stcon_tradeoff :
    ∃ t c₁ c₂, DecidableInCatalyticTimeAndSpace Cslib.Complexity.STCON Cslib.Complexity.encSTCON t
      (fun I => c₁ * (Nat.log2 I.n + 1))
      (fun I => c₂ * (I.n * (Nat.log2 I.n + 1) ^ 2)) := by
  obtain ⟨t, c₁, c₂, hdec⟩ := theorem_1_1_stcon_tradeoff (kParam := fun _ => 1)
    (bNatConst 1) (fun n hn => ⟨le_rfl, hn⟩)
  refine ⟨t, c₁, 2 * c₂, hdec.mono (fun _ => le_rfl) (fun I => ?_) (fun I => ?_)⟩
  · have h0 : Nat.log2 1 = 0 := by decide
    simp [h0]
  · have hdiv : I.n / 1 + 1 ≤ 2 * I.n := by have := I.n_pos; omega
    calc c₂ * ((I.n / 1 + 1) * (Nat.log2 I.n + 1) ^ 2)
        ≤ c₂ * ((2 * I.n) * (Nat.log2 I.n + 1) ^ 2) :=
          Nat.mul_le_mul_left c₂ (Nat.mul_le_mul_right _ hdiv)
      _ = 2 * c₂ * (I.n * (Nat.log2 I.n + 1) ^ 2) := by ring

/-- **Theorem 2.5 (`CSPACE` Membership Form)**:
`STCON ∈ CSPACE(O(log m), O(√m · log² m))` on `encSTCON` (where `√m = Θ(n)`). -/
theorem theorem_2_5_stcon_cspace :
    Cslib.Complexity.STCON ∈ CSPACE Cslib.Complexity.encSTCON
      (fun m => Nat.log2 m + 1)
      (fun m => (Nat.sqrt m + 1) * (Nat.log2 m + 1) ^ 2) := by
  have h := theorem_1_1_stcon_cspace (kParam := fun _ => 1)
    (bNatConst 1) (fun n hn => ⟨le_rfl, hn⟩) (fun _ _ => ⟨le_rfl, by omega⟩)
  have h0 : Nat.log2 1 = 0 := by decide
  simpa [h0, Nat.div_one] using h

/-- **Theorem 2.5 (`CL` Membership)**: `STCON ∈ CL` (`CSPACE(O(log m), poly(m))`). -/
theorem theorem_2_5_stcon_mem_CL :
    Cslib.Complexity.STCON ∈ CL Cslib.Complexity.encSTCON := by
  refine ⟨3, CSPACE_mono (fun _ => le_rfl) (fun m => ?_) theorem_2_5_stcon_cspace⟩
  have h1 : Nat.sqrt m + 1 ≤ m + 1 := by have := Nat.sqrt_le_self m; omega
  have h2 : Nat.log2 m + 1 ≤ m + 1 := by have := Nat.log2_le_self m; omega
  calc (Nat.sqrt m + 1) * (Nat.log2 m + 1) ^ 2
      ≤ (m + 1) * (m + 1) ^ 2 := Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 2)
    _ = (m + 1) ^ 3 := by ring

/-- **Savitch Endpoint (`k = n`)**: specializing Theorem 1.1 to `k(n) = n` recovers
`STCON ∈ CSPACE(O(log² m), O(log² m))` (matching Savitch's `O(log² n)` space bound). -/
theorem theorem_1_1_savitch_endpoint :
    Cslib.Complexity.STCON ∈ CSPACE Cslib.Complexity.encSTCON
      (fun m => (Nat.log2 m + 1) ^ 2)
      (fun m => (Nat.log2 m + 1) ^ 2) := by
  have hid : ComputableInSpace (fun n : ℕ => n) encNat encNat fun n => Nat.log2 n + 1 :=
    (inSpace_id encNat).mono_le fun n => length_encNat_le_log2 le_rfl
  have h := theorem_1_1_stcon_cspace (kParam := fun n => n) hid (fun _ hn => ⟨hn, le_rfl⟩)
    (fun _ hn => ⟨by omega, by omega⟩)
  refine CSPACE_mono_of_le_mul_add (Cs := 1) (Cc := 2) (fun m => ?_) (fun m => ?_) h
  · have hle : Nat.log2 (Nat.sqrt m) ≤ Nat.log2 m := log2_mono (Nat.sqrt_le_self m)
    have hmul : (Nat.log2 m + 1) * (Nat.log2 (Nat.sqrt m) + 1) ≤ (Nat.log2 m + 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  · have hdiv : Nat.sqrt m / Nat.sqrt m ≤ 1 := by
      rcases Nat.eq_zero_or_pos (Nat.sqrt m) with h0 | hpos
      · rw [h0]; simp
      · rw [Nat.div_self hpos]
    have hmul : (Nat.sqrt m / Nat.sqrt m + 1) * (Nat.log2 m + 1) ^ 2 ≤
        2 * (Nat.log2 m + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    omega

/-! ### Part 3: Concrete Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Non-degenerate 4-vertex cyclic directed graph `0 → 1 → 2 → 3 → 0` with chord `0 → 2`,
`s = 0`, `t = 3`. -/
@[expose] def exampleCyclicSTCON : STCONInstance where
  n := 4
  adj u v :=
    (decide (u.val = 0) && decide (v.val = 1)) ||
    (decide (u.val = 1) && decide (v.val = 2)) ||
    (decide (u.val = 2) && decide (v.val = 3)) ||
    (decide (u.val = 3) && decide (v.val = 0)) ||
    (decide (u.val = 0) && decide (v.val = 2))
  s := ⟨0, by decide⟩
  t := ⟨3, by decide⟩

theorem exampleCyclicSTCON_mem_STCON : exampleCyclicSTCON ∈ Cslib.Complexity.STCON := by
  rw [mem_STCON]
  exact Relation.ReflTransGen.head (show exampleCyclicSTCON.Adj ⟨0, by decide⟩ ⟨2, by decide⟩ from
    rfl)
    (Relation.ReflTransGen.single (show exampleCyclicSTCON.Adj ⟨2, by decide⟩ ⟨3, by decide⟩ from
      rfl))

theorem exampleCyclicSTCON_walkCount :
    walkCount exampleCyclicSTCON.adj 3 exampleCyclicSTCON.s exampleCyclicSTCON.t = 1 := by
  simp [walkCount_succ, walkCount_zero, Fin.sum_univ_four, exampleCyclicSTCON]

/-- Non-degenerate `STCONModQuery` witness (`n = 4, ℓ = 3, k = 2, q = 5`). -/
@[expose] def exampleSTCONModQuery : STCONModQuery where
  graph := exampleCyclicSTCON
  len := 3
  param := 2
  modulus := 5
  hlen_pos := by decide
  hlen_le := by decide
  hparam_pos := by decide
  hparam_le := by decide
  hmodulus := by decide

/-- Non-degenerate `STCONWalkQuery` witness (`n = 4, ℓ = 3, k = 2`). -/
@[expose] def exampleSTCONWalkQuery : STCONWalkQuery where
  graph := exampleCyclicSTCON
  len := 3
  param := 2
  hlen_pos := by decide
  hlen_le := by decide
  hparam_pos := by decide
  hparam_le := by decide

theorem example_tradeoff_kParam_inhabited :
    ∃ kParam : ℕ → ℕ,
      ComputableInSpace kParam encNat encNat (fun n => Nat.log2 n + 1) ∧
      (∀ n, 1 ≤ n → 1 ≤ kParam n ∧ kParam n ≤ n) ∧
      (∀ n, 1 ≤ n → kParam n ≤ kParam (n + 1) ∧ kParam (n + 1) ≤ 2 * kParam n) ∧
      kParam 4 = 2 := by
  refine ⟨fun n => max 1 (n / 2), ?_, fun n hn => by dsimp only; omega,
    fun n hn => by dsimp only; omega, by decide⟩
  have hid := inSpace_id encNat
  have hhalf := budget_natDiv hid (bNatConst 2)
  have hmax := budget_ite (budget_natLt hhalf (bNatConst 1)) (bNatConst 1) hhalf
  refine (hmax.mono_le fun n => length_encNat_le_log2 le_rfl).of_enc_eq fun n => ?_
  dsimp only [id]
  by_cases h : n / 2 < 1
  · simp [h, Nat.max_eq_left (by omega : n / 2 ≤ 1)]
  · simp [h, Nat.max_eq_right (by omega : 1 ≤ n / 2)]

end Papers.arxiv_2602_21088
