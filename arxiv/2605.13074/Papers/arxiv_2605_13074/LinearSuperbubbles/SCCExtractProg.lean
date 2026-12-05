module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.LinearSuperbubbles.SCCExtractSteps
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Engine 2c-i (Word-RAM): Linear-Time SCC Induced Subgraph & Boundary Extraction

Composes the passes of `SCCExtractSteps` with boundary scanning (`findBdProg`) and
`buildCSRFromPairs` into `extractSCCProg`, extracting the induced subgraph CSR, `MultiDigraph` arc
pairs, external-arc flags, and boundary index `findBdIdx G C` of a single SCC slice `C` in
`O(|C| + deg^+(C) + deg^-(C))` time and `4 * |C| + 3 * deg^+(C) + 1` newly allocated words.

## Main definitions

* `Papers.«arxiv-2605.13074».extractSCCSpace`: exact workspace allocation `4 * k + 3 * dOut + 1`.
* `Papers.«arxiv-2605.13074».extractSCCProg`: linear-time SCC extraction `Memory.Prog`.

## Main results

* `Papers.«arxiv-2605.13074».extractSCCProg_spec`: functional, framing, `ValidHistory`, and
  `O(|C| + deg^+(C) + deg^-(C))` cost specification.
* `Papers.«arxiv-2605.13074».extractSCCProg_realizes`: `Basis.exact` realization certificate with
  zero absorbed local work.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Boundary index scan (`findBdProg`) -/

/-- Scan `(extInB[a], extOutB[a])` to compute `findBdIdx G C`. -/
def findBdStep : (ℕ × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((extInB, extOutB), (a, bd)) => do
    let ei ← Memory.read (extInB + a)
    let eo ← Memory.read (extOutB + a)
    if ei = 1 then
      pure (a + 1, a)
    else if eo = 1 then
      pure (a + 1, a)
    else
      pure (a + 1, bd)

/-- Realization precondition for `findBdStep`. -/
@[expose] def findBdSafe (w : ℕ) (d : (ℕ × ℕ) × (ℕ × ℕ)) (_s : Memory.State) : Prop :=
  let ((extInB, extOutB), (a, _bd)) := d
  Fits w (extInB + a) ∧ Fits w (extOutB + a) ∧ Fits w (a + 1)

theorem findBdStep_realizes :
    Realizes .exact findBdStep (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) findBdSafe (fun _ _ => 0) := by
  unfold findBdStep
  realize
  all_goals (
    rcases d with ⟨⟨eiB, eoB⟩, ⟨a, bd⟩⟩
    dsimp only [findBdSafe] at h ⊢
    first | exact h.1 | exact h.2.1 | exact h.2.2 | exact h.2.2.of_le (by omega))

/-- Standalone loop wrapper for `findBdStep`. -/
@[expose] def findBdProg : ((ℕ × ℕ) × ℕ) → Memory.Prog (ℕ × ℕ)
  | (env, k) => iterate findBdStep env k (0, k)

theorem findBdProg_realizes :
    Realizes .exact findBdProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe findBdStep findBdSafe w d.1 d.2 (0, d.2) s)
      (fun _ _ => 0) := by
  unfold findBdProg
  realize [findBdStep_realizes]
  rcases d with ⟨⟨eiB, eoB⟩, k⟩
  refine iterationSafe_map (step := findBdStep) (safe := findBdSafe)
    ?_ ?_ _ _ _ h <;> intros <;> first | rfl | assumption

theorem findBd_spec (G : Graph) (C : List (Fin G.n)) {w extInB extOutB : ℕ}
    (hfit : Fits w (max (extInB + C.length) (extOutB + C.length)))
    {s : Memory.State} (hfr_i : extInB + C.length ≤ s.frontier)
    (hfr_o : extOutB + C.length ≤ s.frontier)
    (hei : ∀ a : Fin C.length, s.mem (extInB + a.val) = (hasExtInB G C a).toNat)
    (heo : ∀ a : Fin C.length, s.mem (extOutB + a.val) = (hasExtOutB G C a).toNat) :
    let prog := iterate findBdStep (extInB, extOutB) C.length (0, C.length)
    iterationSafe findBdStep findBdSafe w (extInB, extOutB) C.length (0, C.length) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 2 * C.length ∧
    (Memory.spec 0).clientResult s prog = (C.length, findBdIdx G C) ∧
    (Memory.spec 0).clientState s prog = s := by
  let stepF : ℕ → Fin C.length → ℕ :=
    fun acc a => if hasExtInB G C a || hasExtOutB G C a then a.val else acc
  have hgo : ∀ (rem a : ℕ), (hsum : a + rem = C.length) →
      let acc := ((List.finRange C.length).take a).foldl stepF C.length
      let prog := iterate findBdStep (extInB, extOutB) rem (a, acc)
      iterationSafe findBdStep findBdSafe w (extInB, extOutB) rem (a, acc) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      memoryCost prog s ≤ 2 * rem ∧
      (Memory.spec 0).clientResult s prog = (C.length, findBdIdx G C) ∧
      (Memory.spec 0).clientState s prog = s := by
    intro rem
    induction rem with
    | zero =>
      intro a hsum
      have ha : a = C.length := by omega
      subst ha
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; rw [clientResult_pure, List.take_of_length_le (by simp)]; rfl,
        by unfold iterate; rw [clientState_pure]⟩
    | succ rem ih =>
      intro a hsum
      have ha_lt : a < C.length := by omega
      let aF : Fin C.length := ⟨a, ha_lt⟩
      set acc := ((List.finRange C.length).take a).foldl stepF C.length
      have hacc_s : ((List.finRange C.length).take (a + 1)).foldl stepF C.length =
          stepF acc aF := by
        have hlt : a < (List.finRange C.length).length := by simp [ha_lt]
        rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons,
          List.foldl_nil, List.getElem_finRange]; rfl
      have hres1 : (Memory.spec 0).clientResult s (findBdStep ((extInB, extOutB), (a, acc))) =
          (a + 1, stepF acc aF) := by
        unfold findBdStep
        rw [clientResult_bind_read, hei aF, clientResult_bind_read, heo aF]
        have h01 : (0 : ℕ) ≠ 1 := by decide
        cases h1 : hasExtInB G C aF <;> cases h2 : hasExtOutB G C aF
        · rw [Bool.toNat_false, ite_eq_right h01, ite_eq_right h01, clientResult_pure]
          simp [stepF, h1, h2]
        · rw [Bool.toNat_false, Bool.toNat_true, ite_eq_right h01, ite_eq_left rfl,
            clientResult_pure]
          simp [stepF, h1, h2, aF]
        · rw [Bool.toNat_true, ite_eq_left rfl, clientResult_pure]
          simp [stepF, h1, h2, aF]
        · rw [Bool.toNat_true, ite_eq_left rfl, clientResult_pure]
          simp [stepF, h1, h2, aF]
      have hst1 : (Memory.spec 0).clientState s (findBdStep ((extInB, extOutB), (a, acc))) =
          s := by
        unfold findBdStep
        rw [clientState_bind_read, hei aF, clientState_bind_read, heo aF]
        split_ifs
        · rw [clientState_pure]
        · rw [clientState_pure]
        · rw [clientState_pure]
      have hvh1 : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (findBdStep ((extInB, extOutB), (a, acc)))) := by
        unfold findBdStep
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
        split_ifs <;> exact validHistory_pure _ _ _
      have hmc1 : memoryCost (findBdStep ((extInB, extOutB), (a, acc))) s = 2 := by
        unfold findBdStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
        split_ifs <;> simp [memoryCost_pure]
      have hsafe1 : findBdSafe w ((extInB, extOutB), (a, acc)) s :=
        ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega)⟩
      have hih := ih (a + 1) (by omega)
      rw [hacc_s] at hih
      refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
        validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hmc1, hres1, hst1]; have := hih.2.2.1; omega,
        by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2⟩
  simpa using hgo C.length 0 (Nat.zero_add _)

/-! ### Top-level `extractSCCProg`, specification, and realization -/

/-- Exact newly allocated workspace size for `extractSCCProg`: `4 * k + 3 * dOut + 1`. -/
@[expose] def extractSCCSpace (k dOut : ℕ) : ℕ := 4 * k + 3 * dOut + 1

/-- Linear-time Word-RAM program extracting induced subgraph CSR, `MultiDigraph` arc pairs,
external-arc flags, and a boundary witness index `bdLoc ≤ k` for one SCC slice `[cStart, cStart+k)`.
Returns `((indPairB, indOffB, indEdgeB), (extInB, extOutB), (mC, bdLoc))`. -/
def extractSCCProg :
    (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) →
      Memory.Prog ((ℕ × ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))
  | (((offB, edgeB), (revOffB, revEdgeB)), ((compOfB, compVertsB, locIdB), (cStart, k, cId))) => do
    let (_, degOut) ← initLocDegProg (((compVertsB, locIdB), (offB, cStart)), k)
    let base ← Memory.allocDirty (k + k + k + k + degOut + degOut + degOut + 1)
    let extInB := base
    let extOutB := extInB + k
    let indCurB := extOutB + k
    let indOffB := indCurB + k
    let indPairB := indOffB + k + 1
    let indEdgeB := indPairB + degOut + degOut
    fillRange ((extInB, 0), k)
    fillRange ((extOutB, 0), k)
    let (_, mC) ← scanFwdSCCProg
      ((((offB, edgeB), (compOfB, compVertsB)), ((locIdB, extOutB), (indPairB, cStart, cId))), k)
    let _ ← scanRevSCCProg
      ((((revOffB, revEdgeB), (compOfB, compVertsB)), (extInB, cStart, cId)), k)
    buildCSRFromPairs (((indPairB, indCurB), (indOffB, indEdgeB)), (k, mC))
    let (_, bdLoc) ← findBdProg ((extInB, extOutB), k)
    pure ((indPairB, indOffB, indEdgeB), (extInB, extOutB), (mC, bdLoc))

/-- Full functional, framing, `ValidHistory`, and `O(|C| + deg^+(C) + deg^-(C))` cost
specification of `extractSCCProg`. -/
theorem extractSCCProg_spec (G : Graph) {C : List (Fin G.n)} (hnd : C.Nodup)
    {w offB edgeB revOffB revEdgeB compOfB compVertsB locIdB cStart cId : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hdo : offB + G.n + 1 ≤ locIdB) (hde : edgeB + G.m ≤ locIdB)
    (hdro : revOffB + G.n + 1 ≤ locIdB) (hdre : revEdgeB + G.m ≤ locIdB)
    (hdco : compOfB + G.n ≤ locIdB) (hdcv : compVertsB + cStart + C.length ≤ locIdB)
    (hfr_l : locIdB + G.n ≤ s.frontier)
    (hfit : Fits w (s.frontier + extractSCCSpace C.length (outDegreeSum G.adj C) + 1))
    (hcsr : CSRAt G.adj offB edgeB s.mem)
    (hrcsr : CSRAt (transposeAdj G.adj (List.finRange G.n)) revOffB revEdgeB s.mem)
    (hco : ∀ v : Fin G.n, s.mem (compOfB + v.val) = cId ↔ v ∈ C)
    (hcv : FinAt C (compVertsB + cStart) s.mem) :
    let dOut := outDegreeSum G.adj C
    let dIn := outDegreeSum (transposeAdj G.adj (List.finRange G.n)) C
    let base := s.frontier
    let extInB := base
    let extOutB := base + C.length
    let indOffB := base + 3 * C.length
    let indPairB := base + 4 * C.length + 1
    let indEdgeB := base + 4 * C.length + 1 + 2 * dOut
    let prog := extractSCCProg
      (((offB, edgeB), (revOffB, revEdgeB)),
        ((compOfB, compVertsB, locIdB), (cStart, C.length, cId)))
    let t := (Memory.spec 0).clientState s prog
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 19 * C.length + 13 * dOut + 3 * dIn + 2 ∧
    (Memory.spec 0).clientResult s prog =
      ((indPairB, indOffB, indEdgeB), (extInB, extOutB),
        ((indPairs G C).length, findBdIdx G C)) ∧
    t.frontier = s.frontier + extractSCCSpace C.length dOut ∧
    PairsAt (indPairs G C) indPairB t.mem ∧
    CSRAt (indGraph G C).adj indOffB indEdgeB t.mem ∧
    (∀ a : Fin C.length, t.mem (extInB + a.val) = (hasExtInB G C a).toNat) ∧
    (∀ a : Fin C.length, t.mem (extOutB + a.val) = (hasExtOutB G C a).toNat) ∧
    (∀ addr, addr < locIdB → t.mem addr = s.mem addr) := by
  have hm_eq : G.m = csrOffset G.adj G.n := rfl
  set revAdj := transposeAdj G.adj (List.finRange G.n)
  have hm_rev : csrOffset revAdj G.n = G.m := by
    rw [show revAdj = adjFromPairs G.n (revPairs G) from (adjFromPairs_revPairs G).symm,
      csrOffset_adjFromPairs_full, length_revPairs]; rfl
  have hC_le : C.length ≤ G.n := by
    have h1 := List.toFinset_card_of_nodup hnd
    have h2 := Finset.card_le_univ C.toFinset
    simp only [Fintype.card_fin] at h2; omega
  set dOut := outDegreeSum G.adj C
  have hmC_le : (indPairs G C).length ≤ dOut := length_indPairs_le G C
  set base := s.frontier
  set extInB := base
  set extOutB := extInB + C.length
  set indCurB := extOutB + C.length
  set indOffB := indCurB + C.length
  set indPairB := indOffB + C.length + 1
  set indEdgeB := indPairB + dOut + dOut
  have h1 := initLocDeg_spec G hnd (w := w) (offB := offB) (compVertsB := compVertsB)
    (locIdB := locIdB) (cStart := cStart) (Or.inl hdo) (Or.inl hdcv)
    (hfit.of_le (by dsimp [extractSCCSpace]; omega)) (by omega) (by omega) hfr_l hcsr.1 hcv
  set s1 := (Memory.spec 0).clientState s
    (iterate initLocDegStep ((compVertsB, locIdB), (offB, cStart)) C.length (0, 0))
  have hs1_fr : s1.frontier = base := h1.2.2.2.2.1
  set s2 : Memory.State :=
    ⟨s1.mem, base + (C.length + C.length + C.length + C.length + dOut + dOut + dOut + 1)⟩
  have hs2_fr : s2.frontier = base + extractSCCSpace C.length dOut := by
    dsimp [s2, extractSCCSpace]; omega
  set s3 := (Memory.spec 0).clientState s2 (fillRange ((extInB, 0), C.length))
  have hs3 := fillRange_mem (base := extInB) (val := 0) (len := C.length) s2
  have hv3 := validHistory_fillRange (w := w) (base := extInB) (val := 0) (len := C.length)
    (s := s2) (by rw [hs2_fr]; dsimp [extractSCCSpace]; omega) (fits_zero w)
  set s4 := (Memory.spec 0).clientState s3 (fillRange ((extOutB, 0), C.length))
  have hs4 := fillRange_mem (base := extOutB) (val := 0) (len := C.length) s3
  have hv4 := validHistory_fillRange (w := w) (base := extOutB) (val := 0) (len := C.length)
    (s := s3) (by rw [hs3.1, hs2_fr]; dsimp [extractSCCSpace]; omega) (fits_zero w)
  have hs4_fr : s4.frontier = base + extractSCCSpace C.length dOut := by
    rw [hs4.1, hs3.1, hs2_fr]
  have hs4_lt_base : ∀ addr, addr < base → s4.mem addr = s1.mem addr := fun addr ha =>
    (hs4.2.2 addr (Or.inl (by omega))).trans (hs3.2.2 addr (Or.inl (by omega)))
  have hs4_lt_loc : ∀ addr, addr < locIdB → s4.mem addr = s.mem addr := fun addr ha =>
    (hs4_lt_base addr (by omega)).trans (h1.2.2.2.2.2.2 addr (Or.inl ha))
  have hcsr4 : CSRAt G.adj offB edgeB s4.mem := csrAt_of_eqOn hcsr (le_of_eq hm_eq.symm)
    (fun addr _ ha2 => hs4_lt_loc addr (by omega)) (fun addr _ ha2 => hs4_lt_loc addr (by omega))
  have hrcsr4 : CSRAt revAdj revOffB revEdgeB s4.mem := csrAt_of_eqOn hrcsr (le_of_eq hm_rev)
    (fun addr _ ha2 => hs4_lt_loc addr (by omega)) (fun addr _ ha2 => hs4_lt_loc addr (by omega))
  have hco4 : ∀ v : Fin G.n, s4.mem (compOfB + v.val) = cId ↔ v ∈ C := fun v => by
    rw [hs4_lt_loc _ (by have := v.isLt; omega)]; exact hco v
  have hcv4 : FinAt C (compVertsB + cStart) s4.mem := fun q hq => by
    rw [hs4_lt_loc _ (by omega)]; exact hcv q hq
  have hloc4 : ∀ a : Fin C.length, s4.mem (locIdB + C[a].val) = a.val := fun a => by
    rw [hs4_lt_base _ (by have := C[a].isLt; omega)]; exact h1.2.2.2.2.2.1 a
  have h5 := scanFwdSCC_spec G hnd (w := w) (offB := offB) (edgeB := edgeB) (compOfB := compOfB)
    (compVertsB := compVertsB) (locIdB := locIdB) (extOutB := extOutB) (indPairB := indPairB)
    (cStart := cStart) (cId := cId) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (hfit.of_le (by dsimp [extractSCCSpace]; omega))
    (by rw [hs4_fr]; dsimp [extractSCCSpace]; omega) hcsr4 hco4 hcv4 hloc4 hs4.2.1
  set s5 := (Memory.spec 0).clientState s4
    (iterate scanFwdSCCRowStep ((((offB, edgeB), (compOfB, compVertsB)),
      ((locIdB, extOutB), (indPairB, cStart, cId)))) C.length (0, 0))
  have hs5_fr : s5.frontier = base + extractSCCSpace C.length dOut := by rw [h5.2.2.2.2.1, hs4_fr]
  have hs5_lt_eo : ∀ addr, addr < extOutB → s5.mem addr = s4.mem addr := fun addr ha =>
    h5.2.2.2.2.2.2.2 addr (Or.inl ha) (Or.inl (by omega))
  have hrcsr5 : CSRAt revAdj revOffB revEdgeB s5.mem := csrAt_of_eqOn hrcsr4 (le_of_eq hm_rev)
    (fun addr _ ha2 => hs5_lt_eo addr (by omega)) (fun addr _ ha2 => hs5_lt_eo addr (by omega))
  have hco5 : ∀ v : Fin G.n, s5.mem (compOfB + v.val) = cId ↔ v ∈ C := fun v => by
    rw [hs5_lt_eo _ (by have := v.isLt; omega)]; exact hco4 v
  have hcv5 : FinAt C (compVertsB + cStart) s5.mem := fun q hq => by
    rw [hs5_lt_eo _ (by omega)]; exact hcv4 q hq
  have hei5 : ∀ a < C.length, s5.mem (extInB + a) = 0 := fun a ha => by
    rw [hs5_lt_eo _ (by omega), hs4.2.2 _ (Or.inl (by omega))]; exact hs3.2.1 a ha
  have h6 := scanRevSCC_spec G (C := C) (w := w) (revOffB := revOffB) (revEdgeB := revEdgeB)
    (compOfB := compOfB) (compVertsB := compVertsB) (extInB := extInB) (cStart := cStart)
    (cId := cId) (by omega) (by omega) (by omega) (by omega)
    (hfit.of_le (by dsimp [extractSCCSpace]; omega))
    (by rw [hs5_fr]; dsimp [extractSCCSpace]; omega) hrcsr5 hco5 hcv5 hei5
  set s6 := (Memory.spec 0).clientState s5
    (iterate scanRevSCCRowStep ((((revOffB, revEdgeB), (compOfB, compVertsB)),
      (extInB, cStart, cId))) C.length 0)
  have hs6_fr : s6.frontier = base + extractSCCSpace C.length dOut := by rw [h6.2.2.2.1, hs5_fr]
  have hpairs6 : PairsAt (indPairs G C) indPairB s6.mem := fun q hq => by
    rw [h6.2.2.2.2.2 _ (Or.inr (by omega)), h6.2.2.2.2.2 _ (Or.inr (by omega))]
    exact h5.2.2.2.2.2.1 q hq
  have hlay_csr : BuildCSRLayout indPairB indCurB indOffB indEdgeB C.length (indPairs G C).length :=
    ⟨Or.inr (by omega), Or.inr (by omega), Or.inl (by omega),
     Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
  have h7 := buildCSRFromPairs_spec (indPairs G C) hlay_csr hpairs6
  have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf h1.2.1
  have hv2 : (Memory.spec w).ValidHistory s1
      ((Memory.spec w).clientHistory s1
        (Memory.allocDirty (C.length + C.length + C.length + C.length + dOut + dOut + dOut + 1))) :=
    validHistory_allocDirty (by rw [hs1_fr]; exact hfit.of_le (by dsimp [extractSCCSpace]; omega))
  have hwf2 : Memory.WellFormed w s2 := by
    have hwf2' := wellFormed_clientState hwf1 hv2
    rw [clientState_allocDirty, hs1_fr] at hwf2'
    exact hwf2'
  have hwf6 : Memory.WellFormed w s6 :=
    wellFormed_clientState (wellFormed_clientState (wellFormed_clientState
      (wellFormed_clientState hwf2 hv3) hv4) h5.2.1) h6.2.1
  have hv7 := validHistory_buildCSRFromPairs (w := w) (indPairs G C) hwf6 hlay_csr hpairs6
    (by rw [hs6_fr]; dsimp [extractSCCSpace]; omega)
    (by rw [hs6_fr]; dsimp [extractSCCSpace]; omega)
    (by rw [hs6_fr]; dsimp [extractSCCSpace]; omega)
    (by rw [hs6_fr]; dsimp [extractSCCSpace]; omega)
    (hfit.of_le (by dsimp [extractSCCSpace]; omega))
    (hfit.of_le (by dsimp [extractSCCSpace]; omega))
  set s7 := (Memory.spec 0).clientState s6
    (buildCSRFromPairs (((indPairB, indCurB), (indOffB, indEdgeB)),
      (C.length, (indPairs G C).length)))
  have hs7_fr : s7.frontier = base + extractSCCSpace C.length dOut := by rw [h7.1, hs6_fr]
  have hs7_lt_cur : ∀ addr, addr < indCurB → s7.mem addr = s6.mem addr := fun addr ha =>
    h7.2.2 addr (Or.inl ha) (Or.inl (by omega)) (Or.inl (by omega))
  have hei7 : ∀ a : Fin C.length, s7.mem (extInB + a.val) = (hasExtInB G C a).toNat := fun a => by
    rw [hs7_lt_cur _ (by have := a.isLt; omega)]; exact h6.2.2.2.2.1 a
  have heo7 : ∀ a : Fin C.length, s7.mem (extOutB + a.val) = (hasExtOutB G C a).toNat := fun a => by
    rw [hs7_lt_cur _ (by have := a.isLt; omega),
      h6.2.2.2.2.2 _ (Or.inr (by omega))]
    exact h5.2.2.2.2.2.2.1 a
  have h8 := findBd_spec G C (w := w) (extInB := extInB) (extOutB := extOutB)
    (hfit.of_le (by dsimp [extractSCCSpace]; omega))
    (by rw [hs7_fr]; dsimp [extractSCCSpace]; omega)
    (by rw [hs7_fr]; dsimp [extractSCCSpace]; omega) hei7 heo7
  have hstep2_res : (Memory.spec 0).clientResult s1
      (Memory.allocDirty (C.length + C.length + C.length + C.length + dOut + dOut + dOut + 1)) =
      base := by rw [clientResult_allocDirty, hs1_fr]
  have hstep2_st : (Memory.spec 0).clientState s1
      (Memory.allocDirty (C.length + C.length + C.length + C.length + dOut + dOut + dOut + 1)) =
      s2 := by rw [clientState_allocDirty, hs1_fr]
  have hres_all : (Memory.spec 0).clientResult s
      (extractSCCProg (((offB, edgeB), (revOffB, revEdgeB)),
        ((compOfB, compVertsB, locIdB), (cStart, C.length, cId)))) =
      ((base + 4 * C.length + 1, base + 3 * C.length, base + 4 * C.length + 1 + 2 * dOut),
        (base, base + C.length), ((indPairs G C).length, findBdIdx G C)) := by
    unfold extractSCCProg findBdProg
    simp only [initLocDegProg_eq_iterate, scanFwdSCCProg_eq_iterate, scanRevSCCProg_eq_iterate]
    rw [clientResult_bind, h1.2.2.2.1]; dsimp only
    rw [clientResult_bind, clientResult_allocDirty, hs1_fr, clientState_allocDirty, hs1_fr,
      clientResult_bind, clientResult_bind, clientResult_bind, h5.2.2.2.1,
      clientResult_bind, clientResult_bind, clientResult_bind, h8.2.2.2.1, clientResult_pure]
    refine Prod.ext (Prod.ext (by dsimp only [dOut]; omega)
        (Prod.ext (by dsimp only [dOut]; omega) (by dsimp only [dOut]; omega)))
      (Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl rfl))
  have hst_all : (Memory.spec 0).clientState s
      (extractSCCProg (((offB, edgeB), (revOffB, revEdgeB)),
        ((compOfB, compVertsB, locIdB), (cStart, C.length, cId)))) = s7 := by
    unfold extractSCCProg findBdProg
    simp only [initLocDegProg_eq_iterate, scanFwdSCCProg_eq_iterate, scanRevSCCProg_eq_iterate]
    rw [clientState_bind, h1.2.2.2.1, clientState_bind, hstep2_res, hstep2_st,
      clientState_bind, clientState_bind, clientState_bind, h5.2.2.2.1,
      clientState_bind, clientState_bind, clientState_bind, h8.2.2.2.2, clientState_pure]
  refine ⟨?_, ?_, hres_all, by rw [hst_all]; exact hs7_fr, ?_, ?_, ?_, ?_, ?_⟩
  · unfold extractSCCProg findBdProg
    simp only [initLocDegProg_eq_iterate, scanFwdSCCProg_eq_iterate, scanRevSCCProg_eq_iterate]
    refine validHistory_bind_step h1.2.1 ?_
    rw [h1.2.2.2.1]
    refine validHistory_bind_step hv2 ?_
    rw [hstep2_res, hstep2_st]
    refine validHistory_bind_step hv3 (validHistory_bind_step hv4
      (validHistory_bind_step h5.2.1 ?_))
    rw [h5.2.2.2.1]
    exact validHistory_bind_step h6.2.1 (validHistory_bind_step hv7
      (validHistory_bind_step h8.2.1 (validHistory_pure _ _ _)))
  · unfold extractSCCProg findBdProg
    simp only [initLocDegProg_eq_iterate, scanFwdSCCProg_eq_iterate, scanRevSCCProg_eq_iterate]
    rw [memoryCost_bind', h1.2.2.2.1, memoryCost_bind', hstep2_res, hstep2_st,
      memoryCost_allocDirty, memoryCost_bind', memoryCost_bind', memoryCost_bind', h5.2.2.2.1,
      memoryCost_bind', memoryCost_bind', memoryCost_bind', h8.2.2.2.2, memoryCost_pure]
    have mc1 := h1.2.2.1
    have mc3 := memoryCost_fillRange extInB 0 C.length s2
    have mc4 := memoryCost_fillRange extOutB 0 C.length s3
    have mc5 := h5.2.2.1
    have mc6 := h6.2.2.1
    have mc7 := memoryCost_buildCSRFromPairs indPairB indCurB indOffB indEdgeB C.length
      (indPairs G C).length s6
    have mc8 := h8.2.2.1
    dsimp only [s7, s6, s5, s4, s3, s2, s1, indEdgeB, indPairB, indOffB, indCurB,
      extOutB, extInB, base, dOut, revAdj] at mc1 mc3 mc4 mc5 mc6 mc7 mc8 ⊢
    omega
  · rw [hst_all]; intro q hq
    have ha1 := h7.2.2 (indPairB + q + q)
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
    have ha2 := h7.2.2 (indPairB + q + q + 1)
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
    have hp_eq : extInB + 4 * C.length + 1 = indPairB := by omega
    rw [hp_eq, ha1, ha2]; exact hpairs6 q hq
  · rw [hst_all]
    have h1' : base + 3 * C.length = indOffB := by omega
    have h2' : base + 4 * C.length + 1 + 2 * dOut = indEdgeB := by omega
    rw [h1', h2']; exact h7.2.1
  · rw [hst_all]; exact hei7
  · rw [hst_all]; exact heo7
  · intro addr haddr
    rw [hst_all, hs7_lt_cur addr (by omega), h6.2.2.2.2.2 addr (Or.inl (by omega)),
      hs5_lt_eo addr (by omega), hs4_lt_loc addr haddr]

private theorem extractSCC_realize_aux (G : Graph) {C : List (Fin G.n)} (hnd : C.Nodup)
    {w offB edgeB revOffB revEdgeB compOfB compVertsB locIdB cStart cId : ℕ}
    {s : Memory.State}
    (hdo : offB + G.n + 1 ≤ locIdB) (hde : edgeB + G.m ≤ locIdB)
    (hdro : revOffB + G.n + 1 ≤ locIdB) (hdre : revEdgeB + G.m ≤ locIdB)
    (hdco : compOfB + G.n ≤ locIdB) (hdcv : compVertsB + cStart + C.length ≤ locIdB)
    (hfr_l : locIdB + G.n ≤ s.frontier)
    (hfit : Fits w (s.frontier + extractSCCSpace C.length (outDegreeSum G.adj C) + 1))
    (hcsr : CSRAt G.adj offB edgeB s.mem)
    (hrcsr : CSRAt (transposeAdj G.adj (List.finRange G.n)) revOffB revEdgeB s.mem)
    (hco : ∀ v : Fin G.n, s.mem (compOfB + v.val) = cId ↔ v ∈ C)
    (hcv : FinAt C (compVertsB + cStart) s.mem) :
    let dOut := outDegreeSum G.adj C
    let s1 := (Memory.spec 0).clientState s
      (iterate initLocDegStep ((compVertsB, locIdB), (offB, cStart)) C.length (0, 0))
    let extInB := s1.frontier
    let extOutB := extInB + C.length
    let indCurB := extOutB + C.length
    let indOffB := indCurB + C.length
    let indPairB := indOffB + C.length + 1
    let indEdgeB := indPairB + dOut + dOut
    let s2 : Memory.State :=
      ⟨s1.mem, extInB + (C.length + C.length + C.length + C.length + dOut + dOut + dOut + 1)⟩
    let s3 := (Memory.spec 0).clientState s2 (fillRange ((extInB, 0), C.length))
    let s4 := (Memory.spec 0).clientState s3 (fillRange ((extOutB, 0), C.length))
    let s5 := (Memory.spec 0).clientState s4
      (iterate scanFwdSCCRowStep ((((offB, edgeB), (compOfB, compVertsB)),
        ((locIdB, extOutB), (indPairB, cStart, cId)))) C.length (0, 0))
    let s6 := (Memory.spec 0).clientState s5
      (iterate scanRevSCCRowStep ((((revOffB, revEdgeB), (compOfB, compVertsB)),
        (extInB, cStart, cId))) C.length 0)
    let s7 := (Memory.spec 0).clientState s6
      (buildCSRFromPairs (((indPairB, indCurB), (indOffB, indEdgeB)),
        (C.length, (indPairs G C).length)))
    iterationSafe initLocDegStep initLocDegSafe w ((compVertsB, locIdB), (offB, cStart))
      C.length (0, 0) s ∧
    (Memory.spec 0).clientResult s
      (iterate initLocDegStep ((compVertsB, locIdB), (offB, cStart)) C.length (0, 0)) =
      (C.length, dOut) ∧
    s1.frontier = s.frontier ∧
    iterationSafe scanFwdSCCRowStep scanFwdSCCRowSafe w
      ((((offB, edgeB), (compOfB, compVertsB)), ((locIdB, extOutB), (indPairB, cStart, cId))))
      C.length (0, 0) s4 ∧
    (Memory.spec 0).clientResult s4
      (iterate scanFwdSCCRowStep ((((offB, edgeB), (compOfB, compVertsB)),
        ((locIdB, extOutB), (indPairB, cStart, cId)))) C.length (0, 0)) =
      (C.length, (indPairs G C).length) ∧
    iterationSafe scanRevSCCRowStep scanRevSCCRowSafe w
      ((((revOffB, revEdgeB), (compOfB, compVertsB)), (extInB, cStart, cId))) C.length 0 s5 ∧
    BuildCSRLayout indPairB indCurB indOffB indEdgeB C.length (indPairs G C).length ∧
    PairsAt (indPairs G C) indPairB s6.mem ∧
    iterationSafe findBdStep findBdSafe w (extInB, extOutB) C.length (0, C.length) s7 := by
  have hm_eq : G.m = csrOffset G.adj G.n := rfl
  set revAdj := transposeAdj G.adj (List.finRange G.n)
  have hm_rev : csrOffset revAdj G.n = G.m := by
    rw [show revAdj = adjFromPairs G.n (revPairs G) from (adjFromPairs_revPairs G).symm,
      csrOffset_adjFromPairs_full, length_revPairs]; rfl
  have hC_le : C.length ≤ G.n := by
    have h1 := List.toFinset_card_of_nodup hnd
    have h2 := Finset.card_le_univ C.toFinset
    simp only [Fintype.card_fin] at h2; omega
  set dOut := outDegreeSum G.adj C
  have hmC_le : (indPairs G C).length ≤ dOut := length_indPairs_le G C
  have h1 := initLocDeg_spec G hnd (w := w) (offB := offB) (compVertsB := compVertsB)
    (locIdB := locIdB) (cStart := cStart) (Or.inl hdo) (Or.inl hdcv)
    (hfit.of_le (by dsimp [extractSCCSpace]; omega)) (by omega) (by omega) hfr_l hcsr.1 hcv
  set s1 := (Memory.spec 0).clientState s
    (iterate initLocDegStep ((compVertsB, locIdB), (offB, cStart)) C.length (0, 0))
  have hs1_fr : s1.frontier = s.frontier := h1.2.2.2.2.1
  set extInB := s1.frontier
  set extOutB := extInB + C.length
  set indCurB := extOutB + C.length
  set indOffB := indCurB + C.length
  set indPairB := indOffB + C.length + 1
  set indEdgeB := indPairB + dOut + dOut
  set s2 : Memory.State :=
    ⟨s1.mem, extInB + (C.length + C.length + C.length + C.length + dOut + dOut + dOut + 1)⟩
  have hs2_fr : s2.frontier = s.frontier + extractSCCSpace C.length dOut := by
    dsimp [s2, extractSCCSpace]; omega
  set s3 := (Memory.spec 0).clientState s2 (fillRange ((extInB, 0), C.length))
  have hs3 := fillRange_mem (base := extInB) (val := 0) (len := C.length) s2
  set s4 := (Memory.spec 0).clientState s3 (fillRange ((extOutB, 0), C.length))
  have hs4 := fillRange_mem (base := extOutB) (val := 0) (len := C.length) s3
  have hs4_fr : s4.frontier = s.frontier + extractSCCSpace C.length dOut := by
    rw [hs4.1, hs3.1, hs2_fr]
  have hs4_lt_base : ∀ addr, addr < extInB → s4.mem addr = s1.mem addr := fun a ha => by
    rw [hs4.2.2 a (Or.inl (by omega)), hs3.2.2 a (Or.inl (by omega))]
  have hs4_lt_loc : ∀ addr, addr < locIdB → s4.mem addr = s.mem addr := fun a ha =>
    (hs4_lt_base a (by omega)).trans (h1.2.2.2.2.2.2 a (Or.inl ha))
  have hcsr4 : CSRAt G.adj offB edgeB s4.mem := csrAt_of_eqOn hcsr (le_of_eq hm_eq.symm)
    (fun a _ ha2 => hs4_lt_loc a (by omega)) (fun a _ ha2 => hs4_lt_loc a (by omega))
  have hrcsr4 : CSRAt revAdj revOffB revEdgeB s4.mem :=
    csrAt_of_eqOn hrcsr (le_of_eq hm_rev)
      (fun a _ ha2 => hs4_lt_loc a (by omega)) (fun a _ ha2 => hs4_lt_loc a (by omega))
  have hco4 : ∀ v : Fin G.n, s4.mem (compOfB + v.val) = cId ↔ v ∈ C := fun v => by
    rw [hs4_lt_loc _ (by have := v.isLt; omega)]; exact hco v
  have hcv4 : FinAt C (compVertsB + cStart) s4.mem := fun q hq => by
    rw [hs4_lt_loc _ (by omega)]; exact hcv q hq
  have hloc4 : ∀ a : Fin C.length, s4.mem (locIdB + C[a].val) = a.val := fun a => by
    rw [hs4_lt_base _ (by have := C[a].isLt; omega)]; exact h1.2.2.2.2.2.1 a
  have h5 := scanFwdSCC_spec G hnd (w := w) (offB := offB) (edgeB := edgeB)
    (compOfB := compOfB) (compVertsB := compVertsB) (locIdB := locIdB)
    (extOutB := extOutB) (indPairB := indPairB) (cStart := cStart) (cId := cId)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (hfit.of_le (by dsimp [extractSCCSpace]; omega))
    (by rw [hs4_fr]; dsimp [extractSCCSpace]; omega) hcsr4 hco4 hcv4 hloc4 hs4.2.1
  set s5 := (Memory.spec 0).clientState s4
    (iterate scanFwdSCCRowStep ((((offB, edgeB), (compOfB, compVertsB)),
      ((locIdB, extOutB), (indPairB, cStart, cId)))) C.length (0, 0))
  have hs5_fr : s5.frontier = s.frontier + extractSCCSpace C.length dOut := by
    rw [h5.2.2.2.2.1, hs4_fr]
  have hs5_lt_eo : ∀ a, a < extOutB → s5.mem a = s4.mem a := fun a ha =>
    h5.2.2.2.2.2.2.2 a (Or.inl ha) (Or.inl (by omega))
  have hrcsr5 : CSRAt revAdj revOffB revEdgeB s5.mem :=
    csrAt_of_eqOn hrcsr4 (le_of_eq hm_rev)
      (fun a _ ha2 => hs5_lt_eo a (by omega)) (fun a _ ha2 => hs5_lt_eo a (by omega))
  have hco5 : ∀ v : Fin G.n, s5.mem (compOfB + v.val) = cId ↔ v ∈ C := fun v => by
    rw [hs5_lt_eo _ (by have := v.isLt; omega)]; exact hco4 v
  have hcv5 : FinAt C (compVertsB + cStart) s5.mem := fun q hq => by
    rw [hs5_lt_eo _ (by omega)]; exact hcv4 q hq
  have hei5 : ∀ a < C.length, s5.mem (extInB + a) = 0 := fun a ha => by
    rw [hs5_lt_eo _ (by omega), hs4.2.2 _ (Or.inl (by omega))]; exact hs3.2.1 a ha
  have h6 := scanRevSCC_spec G (C := C) (w := w) (revOffB := revOffB)
    (revEdgeB := revEdgeB) (compOfB := compOfB) (compVertsB := compVertsB)
    (extInB := extInB) (cStart := cStart) (cId := cId) (by omega) (by omega)
    (by omega) (by omega) (hfit.of_le (by dsimp [extractSCCSpace]; omega))
    (by rw [hs5_fr]; dsimp [extractSCCSpace]; omega) hrcsr5 hco5 hcv5 hei5
  set s6 := (Memory.spec 0).clientState s5
    (iterate scanRevSCCRowStep ((((revOffB, revEdgeB), (compOfB, compVertsB)),
      (extInB, cStart, cId))) C.length 0)
  have hs6_fr : s6.frontier = s.frontier + extractSCCSpace C.length dOut := by
    rw [h6.2.2.2.1, hs5_fr]
  have hpairs6 : PairsAt (indPairs G C) indPairB s6.mem := fun q hq => by
    rw [h6.2.2.2.2.2 _ (Or.inr (by omega)), h6.2.2.2.2.2 _ (Or.inr (by omega))]
    exact h5.2.2.2.2.2.1 q hq
  have hlay_csr : BuildCSRLayout indPairB indCurB indOffB indEdgeB
      C.length (indPairs G C).length :=
    ⟨Or.inr (by omega), Or.inr (by omega), Or.inl (by omega),
     Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
  have h7 := buildCSRFromPairs_spec (indPairs G C) hlay_csr hpairs6
  set s7 := (Memory.spec 0).clientState s6
    (buildCSRFromPairs (((indPairB, indCurB), (indOffB, indEdgeB)),
      (C.length, (indPairs G C).length)))
  have hs7_fr : s7.frontier = s.frontier + extractSCCSpace C.length dOut := by
    rw [h7.1, hs6_fr]
  have hs7_lt_cur : ∀ a, a < indCurB → s7.mem a = s6.mem a := fun a ha =>
    h7.2.2 a (Or.inl ha) (Or.inl (by omega)) (Or.inl (by omega))
  have hei7 : ∀ a : Fin C.length, s7.mem (extInB + a.val) = (hasExtInB G C a).toNat := fun a => by
    rw [hs7_lt_cur _ (by have := a.isLt; omega)]; exact h6.2.2.2.2.1 a
  have heo7 : ∀ a : Fin C.length, s7.mem (extOutB + a.val) = (hasExtOutB G C a).toNat := fun a => by
    rw [hs7_lt_cur _ (by have := a.isLt; omega), h6.2.2.2.2.2 _ (Or.inr (by omega))]
    exact h5.2.2.2.2.2.2.1 a
  have h8 := findBd_spec G C (w := w) (extInB := extInB) (extOutB := extOutB)
    (hfit.of_le (by dsimp [extractSCCSpace]; omega))
    (by rw [hs7_fr]; dsimp [extractSCCSpace]; omega)
    (by rw [hs7_fr]; dsimp [extractSCCSpace]; omega) hei7 heo7
  exact ⟨h1.1, h1.2.2.2.1, hs1_fr, h5.1, h5.2.2.2.1, h6.1, hlay_csr, hpairs6, h8.1⟩

/-- Exact-basis realization certificate for `extractSCCProg` with zero absorbed local work. -/
theorem extractSCCProg_realizes :
    Realizes .exact extractSCCProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w d s =>
        let (((offB, edgeB), (revOffB, revEdgeB)),
          ((compOfB, compVertsB, locIdB), (cStart, k, cId))) := d
        ∃ (G : Graph) (C : List (Fin G.n)),
          C.Nodup ∧ C.length = k ∧
          offB + G.n + 1 ≤ locIdB ∧ edgeB + G.m ≤ locIdB ∧
          revOffB + G.n + 1 ≤ locIdB ∧ revEdgeB + G.m ≤ locIdB ∧
          compOfB + G.n ≤ locIdB ∧ compVertsB + cStart + k ≤ locIdB ∧
          locIdB + G.n ≤ s.frontier ∧
          Fits w (s.frontier + extractSCCSpace k (outDegreeSum G.adj C) + 1) ∧
          CSRAt G.adj offB edgeB s.mem ∧
          CSRAt (transposeAdj G.adj (List.finRange G.n)) revOffB revEdgeB s.mem ∧
          (∀ v : Fin G.n, s.mem (compOfB + v.val) = cId ↔ v ∈ C) ∧
          FinAt C (compVertsB + cStart) s.mem)
      (fun _ _ => 0) := by
  unfold extractSCCProg
  realize [initLocDegProg_realizes, fillRange_realizes, scanFwdSCCProg_realizes,
    scanRevSCCProg_realizes, buildCSRFromPairs_realizes, findBdProg_realizes]
  all_goals (
    rcases d with ⟨⟨⟨offB, edgeB⟩, ⟨revOffB, revEdgeB⟩⟩,
      ⟨⟨compOfB, compVertsB, locIdB⟩, ⟨cStart, k, cId⟩⟩⟩
    simp only [initLocDegProg_eq_iterate, scanFwdSCCProg_eq_iterate,
      scanRevSCCProg_eq_iterate] at h ⊢
    obtain ⟨G, C, hnd, rfl, hdo, hde, hdro, hdre, hdco, hdcv, hfr_l, hfit,
      hcsr, hrcsr, hco, hcv⟩ := h
    have ha := extractSCC_realize_aux G hnd hdo hde hdro hdre hdco hdcv hfr_l hfit
      hcsr hrcsr hco hcv
    have hfr1 := ha.2.2.1
    try rw [ha.2.1]; dsimp only
    try rw [ha.2.2.2.2.1]; dsimp only
    first
    | exact ha.1
    | exact ha.2.2.2.1
    | exact ha.2.2.2.2.2.1
    | exact ha.2.2.2.2.2.2.1
    | exact ⟨indPairs G C, rfl, ha.2.2.2.2.2.2.2.1⟩
    | exact ha.2.2.2.2.2.2.2.2
    | exact hfit.of_le (by
        rw [hfr1]; dsimp [extractSCCSpace]; have := length_indPairs_le G C; omega)
    | exact hfit.of_le (by dsimp [extractSCCSpace]; have := length_indPairs_le G C; omega))

end Papers.arxiv_2605_13074
