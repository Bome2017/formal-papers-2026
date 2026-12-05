module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keigo Oka, "Counting Linear Extensions
   Faster than $2^n$", arXiv:2608.19505, https://arxiv.org/abs/2608.19505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19505.Defs
public import Papers.arxiv_2608_19505.ProfileDecoding
public import Papers.arxiv_2608_19505.DeadlineDP
public import Papers.arxiv_2608_19505.PatternEnumTM
public import Papers.arxiv_2608_19505.ProfileEnumTM
public import Papers.arxiv_2608_19505.Branch2Bridge
public import Papers.arxiv_2608_19505.Branch2Init
public import Papers.arxiv_2608_19505.Branch2Expand
public import Papers.arxiv_2608_19505.LayeredDP
public import Papers.arxiv_2608_19505.RadixMerge
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import Papers.arxiv_2608_19505.StateCount
import Papers.arxiv_2608_19505.MaxAntichainTM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Branch 2: Layered Deadline Dynamic Program and Complexity Bound

This module wires together Stage 2a (`initBranch2`) and Stage 2b (`expandBranch2`) inside the
streaming layered-DP engine (`layeredDP`) to obtain the complete Branch 2 counting algorithm
`countBranch2`, prove its exact correctness `countBranch2 P = P.numLinearExtensions` (combining
Equations (5), (7), (8) and Lemmas 1–2 of `main.tex`), and certify its multi-tape Turing machine
time and space bound $O^*((n + 1) \cdot 2^k \binom{n}{k})$ when $2 k < n$.

## Main definitions

* `branch2Layer`: the `m`-th layer of the streaming Branch 2 deadline dynamic program.
* `countBranch2`: full Branch 2 linear-extension counter summing the terminal layer `m = n`.
* `branch2StateBound`: unconditional upper bound on the number of active states per layer, equal
  to $(n + 1) \cdot 2^k \binom{n}{k}$ when $2 k < n$ and $2^{3 n + 1}$ otherwise.

## Main results

* `branch2Layer_invariant`: exact bijection and weight equality between `branch2Layer P m` and
  all reachable `(R, st)` states across consistent patterns at layer `m`.
* `countBranch2_eq`: exact correctness `countBranch2 P = P.numLinearExtensions`.
* `length_branch2Layer_le`: layer size bound `(branch2Layer P m).length ≤ branch2StateBound P`.
* `countBranch2_inO`: multi-tape TM time and space bound
  $O((\mathrm{branch2StateBound}(P) + 1) \cdot (n + 1)^D)$.
-/

public section

namespace Papers.arxiv_2608_19505

open Turing.MultiTapeTM

section Branch2FullDP

/-! ## Definitions and basic bounds -/

/-- The `m`-th layer of the streaming Branch 2 deadline dynamic program. -/
def branch2Layer (P : FinitePoset) (m : ℕ) : List Entry :=
  layeredDP expandBranch2 m (orientCtx P) (branch2KeyLen (orientCtx P)) (initBranch2 P)

/-- Zero-step equation for `branch2Layer`. -/
theorem branch2Layer_zero (P : FinitePoset) :
    branch2Layer P 0 = initBranch2 P :=
  layeredDP_zero expandBranch2 (orientCtx P) (branch2KeyLen (orientCtx P)) (initBranch2 P)

/-- Step equation for `branch2Layer`. -/
theorem branch2Layer_succ (P : FinitePoset) (m : ℕ) :
    branch2Layer P (m + 1) =
      dpLayerStep expandBranch2 (orientCtx P) (branch2KeyLen (orientCtx P))
        (branch2Layer P m) :=
  layeredDP_succ expandBranch2 m (orientCtx P) (branch2KeyLen (orientCtx P)) (initBranch2 P)

/-- Complete Branch 2 algorithm: run `n` layers of the deadline dynamic program across all
consistent patterns simultaneously and sum all terminal weights. -/
def countBranch2 (P : FinitePoset) : ℕ :=
  sumWeights (branch2Layer P P.n)

/-- Upper bound on the number of states stored at any layer `m ≤ P.n` of Branch 2:
$(n + 1) \cdot 2^k \binom{n}{k}$ when $2 k < n$, and $2^{3 n + 1}$ otherwise. -/
noncomputable def branch2StateBound (P : FinitePoset) : ℕ :=
  if 2 * P.coreSize < P.n then
    (P.n + 1) * (2 ^ P.coreSize * P.n.choose P.coreSize)
  else
    2 ^ (3 * P.n + 1)

/-- Definitional expansion of `branch2StateBound`. -/
theorem branch2StateBound_eq (P : FinitePoset) :
    branch2StateBound P =
      if 2 * P.coreSize < P.n then
        (P.n + 1) * (2 ^ P.coreSize * P.n.choose P.coreSize)
      else
        2 ^ (3 * P.n + 1) := by rfl

/-- `branch2ProfileBound P ≤ branch2StateBound P` unconditionally. -/
theorem branch2ProfileBound_le_stateBound (P : FinitePoset) :
    branch2ProfileBound P ≤ branch2StateBound P := by
  rw [branch2ProfileBound_eq, branch2StateBound_eq]
  split_ifs
  · have h1 : P.n.choose P.coreSize ≤ 2 ^ P.coreSize * P.n.choose P.coreSize :=
      Nat.le_mul_of_pos_left _ (by positivity)
    exact h1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · exact Nat.pow_le_pow_right (by omega) (by omega)

/-- `branch2StateBound P ≤ 2 ^ (3 * P.n + 1)` unconditionally. -/
theorem branch2StateBound_le_two_pow (P : FinitePoset) :
    branch2StateBound P ≤ 2 ^ (3 * P.n + 1) := by
  rw [branch2StateBound_eq]
  split_ifs with hlt
  · have hkLe : P.coreSize ≤ P.n := by omega
    have hch : P.n.choose P.coreSize ≤ 2 ^ P.n := by
      have hmem : P.coreSize ∈ Finset.range (P.n + 1) := Finset.mem_range.mpr (by omega)
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem).trans_eq
        (Nat.sum_range_choose P.n)
    have hpowK : 2 ^ P.coreSize ≤ 2 ^ P.n := Nat.pow_le_pow_right (by omega) hkLe
    have hn1 : P.n + 1 ≤ 2 ^ (P.n + 1) := Nat.lt_two_pow_self.le
    calc (P.n + 1) * (2 ^ P.coreSize * P.n.choose P.coreSize)
        ≤ 2 ^ (P.n + 1) * (2 ^ P.n * 2 ^ P.n) :=
          Nat.mul_le_mul hn1 (Nat.mul_le_mul hpowK hch)
      _ = 2 ^ (3 * P.n + 1) := by
          rw [← pow_add, ← pow_add]
          congr 1; omega
  · exact le_rfl

/-! ## Private list-weight and arithmetic helpers -/

private theorem listWeight_of_nodup_dp {L : List Entry} (hnd : (L.map Prod.fst).Nodup)
    {k : List Bool} {v : ℕ} (hmem : (k, v) ∈ L) : listWeight L k = v := by
  rw [listWeight_eq]
  induction L with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · have hrestNil : rest.filter (fun x => decide (x.1 = k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [decide_eq_true_eq]
        intro hEq
        exact hnd.1 (List.mem_map.mpr ⟨x, hx, hEq⟩)
      simp [hrestNil]
    · have hne : a.1 ≠ k := fun hEq => hnd.1 (hEq ▸ List.mem_map_of_mem hrest)
      have hdec : decide (a.1 = k) = false := decide_eq_false hne
      simp only [List.filter_cons, hdec, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 hrest

private theorem listWeight_of_not_mem_dp {L : List Entry} {k : List Bool}
    (hnot : ∀ e ∈ L, e.1 ≠ k) : listWeight L k = 0 := by
  rw [listWeight_eq]
  have hf : L.filter (fun x => decide (x.1 = k)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [decide_eq_true_eq]
    exact hnot x hx
  simp [hf]

private theorem exists_mem_of_listWeight_pos {L : List Entry} {k : List Bool}
    (hpos : 0 < listWeight L k) : ∃ e ∈ L, e.1 = k := by
  by_contra hno
  push Not at hno
  have h0 := listWeight_of_not_mem_dp hno
  omega

private theorem listWeight_le_length_mul {L : List Entry} {k : List Bool} {M : ℕ}
    (hM : ∀ e ∈ L, e.2 ≤ M) : listWeight L k ≤ L.length * M := by
  rw [listWeight_eq]
  induction L with
  | nil => simp
  | cons a rest ih =>
    have ha : a.2 ≤ M := hM a List.mem_cons_self
    have hrest := ih fun e he => hM e (List.mem_cons_of_mem _ he)
    simp only [List.filter_cons, List.length_cons, Nat.succ_mul]
    split_ifs
    · simp only [List.map_cons, List.sum_cons]; omega
    · omega

private theorem list_map_sum_eq_toFinset_sum {α : Type*} [DecidableEq α] {L : List α}
    (hnd : L.Nodup) (f : α → ℕ) : (L.map f).sum = ∑ x ∈ L.toFinset, f x := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.nodup_cons] at hnd
    have haNot : a ∉ rest.toFinset := by simpa using hnd.1
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert haNot, ih hnd.2]

private theorem two_mul_add_one_le_two_pow_succ (n : ℕ) : 2 * n + 1 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    rw [pow_succ]
    omega

private theorem two_mul_lt_two_pow_dp {d : ℕ} (hd : 3 ≤ d) : 2 * d < 2 ^ d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h3 : 3 ≤ d
    · have hih := ih h3; rw [pow_succ]; omega
    · have hd2 : d = 2 := by omega
      subst hd2; decide

private theorem branch2_setup_inO :
    ∃ D0 : ℕ,
      let T0 : FinitePoset → ℕ := fun P => (branch2StateBound P + 1) * (P.n + 1) ^ D0
      ComputableInO FinitePoset.n encFinitePoset encNat T0 T0 ∧
      ComputableInO orientCtx encFinitePoset (encPair (encList encBits) encBits) T0 T0 ∧
      ComputableInO (fun P => branch2KeyLen (orientCtx P)) encFinitePoset encUnary T0 T0 ∧
      ComputableInO initBranch2 encFinitePoset (encList encEntry) T0 T0 := by
  obtain ⟨Dinit, hInitO⟩ := initBranch2_inO
  have hStepsPT : ComputableInPolyTime FinitePoset.n encFinitePoset encNat :=
    ComputableInPolyTime.unary_to_binary.comp n_computableInPolyTime
  have hKeyLenPT : ComputableInPolyTime (fun P : FinitePoset => branch2KeyLen (orientCtx P))
      encFinitePoset encUnary :=
    branch2KeyLen_polyTime.comp orientCtx_polyTime
  obtain ⟨T1, S1, hT1, hS1, hStepsO⟩ := hStepsPT.exists_computableInO
  obtain ⟨T2, S2, hT2, hS2, hCtxO⟩ := orientCtx_polyTime.exists_computableInO
  obtain ⟨T3, S3, hT3, hS3, hKeyO⟩ := hKeyLenPT.exists_computableInO
  obtain ⟨c1, d1, hT1Le⟩ := hT1.exists_le
  obtain ⟨cs1, ds1, hS1Le⟩ := hS1.exists_le
  obtain ⟨c2, d2, hT2Le⟩ := hT2.exists_le
  obtain ⟨cs2, ds2, hS2Le⟩ := hS2.exists_le
  obtain ⟨c3, d3, hT3Le⟩ := hT3.exists_le
  obtain ⟨cs3, ds3, hS3Le⟩ := hS3.exists_le
  let dMax := max (max d1 ds1) (max (max d2 ds2) (max d3 ds3))
  let D0 := max Dinit (2 * dMax)
  let c0 := max (max c1 cs1) (max (max c2 cs2) (max c3 cs3)) + 1
  let T0 : FinitePoset → ℕ := fun P => (branch2StateBound P + 1) * (P.n + 1) ^ D0
  have hEncLen : ∀ P : FinitePoset, (encFinitePoset P).length + 1 ≤ 3 * (P.n + 1) ^ 2 := fun P => by
    rw [length_encFinitePoset]; nlinarith
  have hLiftPoly : ∀ (c d : ℕ) (P : FinitePoset), c ≤ c0 → d ≤ dMax →
      c * ((encFinitePoset P).length + 1) ^ d ≤ c0 * 3 ^ dMax * T0 P := fun c d P hc hd => by
    have h1 : ((encFinitePoset P).length + 1) ^ d ≤ 3 ^ dMax * (P.n + 1) ^ D0 := by
      calc ((encFinitePoset P).length + 1) ^ d
          ≤ (3 * (P.n + 1) ^ 2) ^ d := Nat.pow_le_pow_left (hEncLen P) d
        _ = 3 ^ d * ((P.n + 1) ^ 2) ^ d := mul_pow _ _ _
        _ = 3 ^ d * (P.n + 1) ^ (2 * d) := by rw [← pow_mul]
        _ ≤ 3 ^ dMax * (P.n + 1) ^ D0 :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hd)
              (Nat.pow_le_pow_right (Nat.succ_pos _)
                ((Nat.mul_le_mul_left 2 hd).trans (le_max_right _ _)))
    have hT0ge : (P.n + 1) ^ D0 ≤ T0 P := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    calc c * ((encFinitePoset P).length + 1) ^ d
        ≤ c0 * (3 ^ dMax * (P.n + 1) ^ D0) := Nat.mul_le_mul hc h1
      _ ≤ c0 * (3 ^ dMax * T0 P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hT0ge)
      _ = c0 * 3 ^ dMax * T0 P := by ring
  have hd1 : d1 ≤ dMax := (le_max_left _ _).trans (le_max_left _ _)
  have hds1 : ds1 ≤ dMax := (le_max_right _ _).trans (le_max_left _ _)
  have hd2 : d2 ≤ dMax := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hds2 : ds2 ≤ dMax := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hd3 : d3 ≤ dMax := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hds3 : ds3 ≤ dMax := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hc1 : c1 ≤ c0 := ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_succ _)
  have hcs1 : cs1 ≤ c0 := ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_succ _)
  have hc2 : c2 ≤ c0 :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (Nat.le_succ _)
  have hcs2 : cs2 ≤ c0 :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (Nat.le_succ _)
  have hc3 : c3 ≤ c0 :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (Nat.le_succ _)
  have hcs3 : cs3 ≤ c0 :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (Nat.le_succ _)
  refine ⟨D0, ?_, ?_, ?_, ?_⟩
  · exact hStepsO.mono (c0 * 3 ^ dMax)
      (fun P => ((hT1Le P).trans (hLiftPoly c1 d1 P hc1 hd1)).trans
        (Nat.mul_le_mul_left _ (Nat.le_succ _)))
      (fun P => ((hS1Le P).trans (hLiftPoly cs1 ds1 P hcs1 hds1)).trans
        (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  · exact hCtxO.mono (c0 * 3 ^ dMax)
      (fun P => ((hT2Le P).trans (hLiftPoly c2 d2 P hc2 hd2)).trans
        (Nat.mul_le_mul_left _ (Nat.le_succ _)))
      (fun P => ((hS2Le P).trans (hLiftPoly cs2 ds2 P hcs2 hds2)).trans
        (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  · exact hKeyO.mono (c0 * 3 ^ dMax)
      (fun P => ((hT3Le P).trans (hLiftPoly c3 d3 P hc3 hd3)).trans
        (Nat.mul_le_mul_left _ (Nat.le_succ _)))
      (fun P => ((hS3Le P).trans (hLiftPoly cs3 ds3 P hcs3 hds3)).trans
        (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  · exact hInitO.mono 1
      (fun P => by
        have h1 : (branch2ProfileBound P + 1) * (P.n + 1) ^ Dinit ≤ T0 P :=
          Nat.mul_le_mul (Nat.add_le_add_right (branch2ProfileBound_le_stateBound P) 1)
            (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
        simpa using h1.trans (Nat.le_succ _))
      (fun P => by
        have h1 : (branch2ProfileBound P + 1) * (P.n + 1) ^ Dinit ≤ T0 P :=
          Nat.mul_le_mul (Nat.add_le_add_right (branch2ProfileBound_le_stateBound P) 1)
            (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
        simpa using h1.trans (Nat.le_succ _))

/-! ## Layer invariant and exact correctness -/

/-- **Exact layer invariant for `branch2Layer`:** for every `m : ℕ`, `branch2Layer P m` is
deduplicated with uniform key length `branch2KeyLen (orientCtx P)` and positive weights, every
entry encodes a reachable deadline-DP state `(R, st)` at layer `m` for a consistent pattern `R`,
and the table weight of every encoded state `(R, st)` equals
`pathWeightFrom B R m (initialState B R) st`. -/
theorem branch2Layer_invariant (P : FinitePoset) :
    let Q := orientPoset P
    let B := orientAntichain P
    let maskB := maxAntichainMask P
    let hmask := (orientAntichain_spec P).2.2.2.2.2
    ∀ m : ℕ,
      let L := branch2Layer P m
      (L.map Prod.fst).Nodup ∧
      (∀ e ∈ L, 0 < e.2 ∧ e.1.length = branch2KeyLen (orientCtx P)) ∧
      (∀ e ∈ L, ∃ (R : Pattern B) (_ : R.IsConsistent B) (st : DeadlineState B),
        st ∈ reachableLayer B R m ∧ e.1 = encodeBranch2State Q B maskB hmask R st) ∧
      (∀ (R : Pattern B) (_ : R.IsConsistent B) (st : DeadlineState B),
        st.ideal ⊆ core B → (∀ c, st.queue c ≤ Q.n) →
        listWeight L (encodeBranch2State Q B maskB hmask R st) =
          pathWeightFrom B R m (initialState B R) st) := by
  classical
  dsimp only
  set Q := orientPoset P
  set B := orientAntichain P
  set maskB := maxAntichainMask P
  obtain ⟨hB, _, _, _, _, hmask⟩ := orientAntichain_spec P
  intro m
  induction m with
  | zero =>
    obtain ⟨hnd, hlen, hsound, hcomp⟩ := initBranch2_spec P
    rw [branch2Layer_zero]
    refine ⟨hnd, fun e he => ⟨by have := (hlen e he).2; omega, (hlen e he).1⟩, ?_, ?_⟩
    · intro e he
      obtain ⟨R, hR, heKey⟩ := hsound e he
      exact ⟨R, hR, initialState B R, by simp [reachableLayer_zero, B], heKey⟩
    · intro R hR st hI hq
      rw [pathWeightFrom_zero]
      by_cases hEq : initialState B R = st
      · subst hEq
        rw [ite_eq_left rfl]
        exact listWeight_of_nodup_dp hnd (hcomp R hR)
      · rw [ite_eq_right hEq]
        refine listWeight_of_not_mem_dp fun e he heKey => ?_
        obtain ⟨R', hR', heKey'⟩ := hsound e he
        have hinitReach : initialState B R' ∈ reachableLayer B R' 0 := by simp [reachableLayer_zero]
        obtain ⟨hco', hq'⟩ := mem_reachableLayer_core_and_queue_le hB hR' hinitReach
        obtain ⟨hReq, hstEq⟩ := encodeBranch2State_inj Q B maskB hmask hR' hR
          (isCoreIdeal_iff.mp hco').1 hI hq' hq (heKey'.symm.trans heKey)
        subst hReq
        exact hEq hstEq
  | succ m ih =>
    obtain ⟨hnd, hpos, hreach, hwt⟩ := ih
    rw [branch2Layer_succ]
    set L := branch2Layer P m
    have hlenExp : ∀ e ∈ L, ∀ e' ∈ expandBranch2 (orientCtx P, e),
        e'.1.length = branch2KeyLen (orientCtx P) :=
      fun _ _ _ he' => (expandBranch2_mem_props he').1
    obtain ⟨hwt', _, hnd', hpos', hmem'⟩ :=
      dpLayerStep_spec expandBranch2 (orientCtx P) (branch2KeyLen (orientCtx P)) L hlenExp
    refine ⟨hnd', hpos', ?_, ?_⟩
    · intro e' he'
      have hsumPos : 0 < (L.map fun e => listWeight (expandBranch2 (orientCtx P, e)) e'.1).sum :=
        (hmem' e'.1).mp (List.mem_map_of_mem he')
      have hex : ∃ e ∈ L, 0 < listWeight (expandBranch2 (orientCtx P, e)) e'.1 := by
        by_contra hno
        push Not at hno
        have h0 : (L.map fun e => listWeight (expandBranch2 (orientCtx P, e)) e'.1).sum = 0 := by
          apply List.sum_eq_zero
          intro x hx
          rw [List.mem_map] at hx
          obtain ⟨e, he, rfl⟩ := hx
          exact Nat.eq_zero_of_le_zero (hno e he)
        omega
      obtain ⟨e, heL, hlwPos⟩ := hex
      obtain ⟨x, hxExp, hxKey⟩ := exists_mem_of_listWeight_pos hlwPos
      obtain ⟨R, hR, st, hst, heKey⟩ := hreach e heL
      have hePair : e = (encodeBranch2State Q B maskB hmask R st, e.2) := Prod.ext heKey rfl
      rw [hePair] at hxExp
      obtain ⟨st', hst', hxEnc⟩ := (expandBranch2_sound_and_weight P m R hR st hst e.2).1 x hxExp
      exact ⟨R, hR, st', hst', hxKey.symm.trans hxEnc⟩
    · intro R' hR' st' hI' hq'
      rw [hwt', pathWeightFrom_succ_right]
      have hLnodup : L.Nodup := List.Nodup.of_map Prod.fst hnd
      rw [list_map_sum_eq_toFinset_sum hLnodup]
      let LR' := L.toFinset.filter fun e =>
        ∃ st ∈ reachableLayer B R' m, e.1 = encodeBranch2State Q B maskB hmask R' st
      have hsub : LR' ⊆ L.toFinset := Finset.filter_subset _ _
      have hotherZero : ∀ e ∈ L.toFinset, e ∉ LR' →
          listWeight (expandBranch2 (orientCtx P, e))
            (encodeBranch2State Q B maskB hmask R' st') = 0 := by
        intro e heMem heNot
        have heL : e ∈ L := List.mem_toFinset.mp heMem
        obtain ⟨R, hR, st, hst, heKey⟩ := hreach e heL
        have hneR : R ≠ R' := by
          intro hEq
          subst hEq
          exact heNot (Finset.mem_filter.mpr ⟨heMem, st, hst, heKey⟩)
        have hePair : e = (encodeBranch2State Q B maskB hmask R st, e.2) := Prod.ext heKey rfl
        rw [hePair]
        exact (expandBranch2_sound_and_weight P m R hR st hst e.2).2.2 R' hR' hneR st' hI' hq'
      rw [← Finset.sum_subset hsub hotherZero]
      symm
      refine Finset.sum_bij
        (fun st _ =>
          (encodeBranch2State Q B maskB hmask R' st, pathWeightFrom B R' m (initialState B R') st))
        (fun st hst => ?_)
        (fun st₁ hst₁ st₂ hst₂ hEq => ?_)
        (fun e he => ?_)
        (fun st hst => ?_)
      · obtain ⟨hco, hq⟩ := mem_reachableLayer_core_and_queue_le hB hR' hst
        have hlwPos : 0 < listWeight L (encodeBranch2State Q B maskB hmask R' st) := by
          rw [hwt R' hR' st (isCoreIdeal_iff.mp hco).1 hq]
          exact (pathWeightFrom_pos_iff_mem_reachableLayer m st).mpr hst
        obtain ⟨e, heL, heKey⟩ := exists_mem_of_listWeight_pos hlwPos
        have heWt : e.2 = pathWeightFrom B R' m (initialState B R') st := by
          have h1 := listWeight_of_nodup_dp hnd (show (e.1, e.2) ∈ L from heL)
          rw [heKey, hwt R' hR' st (isCoreIdeal_iff.mp hco).1 hq] at h1
          exact h1.symm
        have heEq : (encodeBranch2State Q B maskB hmask R' st,
            pathWeightFrom B R' m (initialState B R') st) = e :=
          Prod.ext heKey.symm heWt.symm
        rw [heEq]
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr heL, st, hst, heKey⟩
      · obtain ⟨hco₁, hq₁⟩ := mem_reachableLayer_core_and_queue_le hB hR' hst₁
        obtain ⟨hco₂, hq₂⟩ := mem_reachableLayer_core_and_queue_le hB hR' hst₂
        have hkEq := (Prod.mk.inj hEq).1
        exact (encodeBranch2State_inj Q B maskB hmask hR' hR'
          (isCoreIdeal_iff.mp hco₁).1 (isCoreIdeal_iff.mp hco₂).1 hq₁ hq₂ hkEq).2
      · obtain ⟨heMem, st, hst, heKey⟩ := Finset.mem_filter.mp he
        have heL : e ∈ L := List.mem_toFinset.mp heMem
        obtain ⟨hco, hq⟩ := mem_reachableLayer_core_and_queue_le hB hR' hst
        have heWt : e.2 = pathWeightFrom B R' m (initialState B R') st := by
          have h1 := listWeight_of_nodup_dp hnd (show (e.1, e.2) ∈ L from heL)
          rw [heKey, hwt R' hR' st (isCoreIdeal_iff.mp hco).1 hq] at h1
          exact h1.symm
        exact ⟨st, hst, Prod.ext heKey.symm heWt.symm⟩
      · exact ((expandBranch2_sound_and_weight P m R' hR' st hst
          (pathWeightFrom B R' m (initialState B R') st)).2.1 st' hI' hq').symm

/-- **Exact correctness of Branch 2:** `countBranch2 P` equals the exact number of linear
extensions `P.numLinearExtensions`. -/
theorem countBranch2_eq (P : FinitePoset) :
    countBranch2 P = P.numLinearExtensions := by
  classical
  set Q := orientPoset P
  set B := orientAntichain P
  set maskB := maxAntichainMask P
  obtain ⟨hB, _, _, _, _, hmask⟩ := orientAntichain_spec P
  have hQn : Q.n = P.n := orientPoset_n P
  have hCardQ : Fintype.card Q.Elem = P.n := by rw [Q.card_elem, hQn]
  let _ : Fintype { R : Pattern B // R.IsConsistent B } := Fintype.ofFinite _
  have hNumEq : P.numLinearExtensions =
      ∑ R : { R : Pattern B // R.IsConsistent B },
        pathWeightFrom B R.1 P.n (initialState B R.1) (terminalState B) := by
    rw [← numLinearExtensions_orientPoset P, Q.numLinearExtensions_eq,
      numLinearExtensionsOf_eq_sum_deadlineDP hB, hCardQ]
  rw [hNumEq]
  unfold countBranch2
  rw [sumWeights_eq]
  obtain ⟨hnd, hpos, hreach, hwt⟩ := branch2Layer_invariant P P.n
  set L := branch2Layer P P.n
  have hLnodup : L.Nodup := List.Nodup.of_map Prod.fst hnd
  rw [list_map_sum_eq_toFinset_sum hLnodup]
  have hTermOnly : ∀ (R : Pattern B) (_ : R.IsConsistent B) (st : DeadlineState B),
      st ∈ reachableLayer B R P.n → st = terminalState B := by
    intro R hR st hst
    obtain ⟨J, _, hcardJ, rfl⟩ := exists_ideal_of_mem_reachableLayer hB hR P.n st hst
    have hcardUniv : Fintype.card (PatternPoset B R hR) = P.n :=
      (Fintype.card_congr (patternPosetEquiv B R hR)).trans hCardQ
    have hJuniv : J = Finset.univ := Finset.eq_univ_of_card J (hcardJ.trans hcardUniv.symm)
    rw [hJuniv, idealProjection_univ hR]
  have hTermI : (terminalState B).ideal ⊆ core B := by
    rw [terminalState_ideal]
  have hTermQ : ∀ c : DeadlineClass B, (terminalState B).queue c ≤ Q.n := fun c => by
    rw [terminalState_queue]; exact Nat.zero_le _
  let posPats := (Finset.univ : Finset { R : Pattern B // R.IsConsistent B }).filter fun R =>
    0 < pathWeightFrom B R.1 P.n (initialState B R.1) (terminalState B)
  have hZeroRest : ∀ R ∈ (Finset.univ : Finset { R : Pattern B // R.IsConsistent B }),
      R ∉ posPats → pathWeightFrom B R.1 P.n (initialState B R.1) (terminalState B) = 0 := by
    intro R _ hNot
    simp only [posPats, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
      Nat.le_zero] at hNot
    exact hNot
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hZeroRest]
  symm
  refine Finset.sum_bij
    (fun R _ =>
      (encodeBranch2State Q B maskB hmask R.1 (terminalState B),
        pathWeightFrom B R.1 P.n (initialState B R.1) (terminalState B)))
    (fun R hR => ?_)
    (fun R₁ _ R₂ _ hEq => ?_)
    (fun e he => ?_)
    (fun _ _ => rfl)
  · have hposW : 0 < pathWeightFrom B R.1 P.n (initialState B R.1) (terminalState B) :=
      (Finset.mem_filter.mp hR).2
    have hlwPos : 0 < listWeight L (encodeBranch2State Q B maskB hmask R.1 (terminalState B)) := by
      rw [hwt R.1 R.2 (terminalState B) hTermI hTermQ]; exact hposW
    obtain ⟨e, heL, heKey⟩ := exists_mem_of_listWeight_pos hlwPos
    have heWt : e.2 = pathWeightFrom B R.1 P.n (initialState B R.1) (terminalState B) := by
      have h1 := listWeight_of_nodup_dp hnd (show (e.1, e.2) ∈ L from heL)
      rw [heKey, hwt R.1 R.2 (terminalState B) hTermI hTermQ] at h1
      exact h1.symm
    have heEq : (encodeBranch2State Q B maskB hmask R.1 (terminalState B),
        pathWeightFrom B R.1 P.n (initialState B R.1) (terminalState B)) = e :=
      Prod.ext heKey.symm heWt.symm
    rw [heEq]
    exact List.mem_toFinset.mpr heL
  · have hkEq := (Prod.mk.inj hEq).1
    exact Subtype.ext (encodeBranch2State_inj Q B maskB hmask R₁.2 R₂.2
      hTermI hTermI hTermQ hTermQ hkEq).1
  · have heL : e ∈ L := List.mem_toFinset.mp he
    obtain ⟨R, hR, st, hst, heKey⟩ := hreach e heL
    have hstEq : st = terminalState B := hTermOnly R hR st hst
    subst hstEq
    have heWt : e.2 = pathWeightFrom B R P.n (initialState B R) (terminalState B) := by
      have h1 := listWeight_of_nodup_dp hnd (show (e.1, e.2) ∈ L from heL)
      rw [heKey, hwt R hR (terminalState B) hTermI hTermQ] at h1
      exact h1.symm
    have hposW : 0 < pathWeightFrom B R P.n (initialState B R) (terminalState B) := by
      rw [← heWt]; exact (hpos e heL).1
    exact ⟨⟨R, hR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hposW⟩,
      Prod.ext heKey.symm heWt.symm⟩

/-! ## Layer size, weight, and multi-tape TM complexity bounds -/

/-- **Layer size bound:** for every layer `m ≤ P.n`, `branch2Layer P m` stores at most
`branch2StateBound P` states. -/
theorem length_branch2Layer_le (P : FinitePoset) {m : ℕ} (hm : m ≤ P.n) :
    (branch2Layer P m).length ≤ branch2StateBound P := by
  classical
  obtain ⟨hB, hBcard, _, hcoreCard, hcpLe, hmask⟩ := orientAntichain_spec P
  set Q := orientPoset P
  set B := orientAntichain P
  set maskB := maxAntichainMask P
  have hBwidth : B.card = posetWidth Q.Elem := hBcard.trans Q.width_eq
  have hQn : Q.n = P.n := orientPoset_n P
  have hCardQ : Fintype.card Q.Elem = P.n := by rw [Q.card_elem, hQn]
  obtain ⟨hnd, _, hreach, _⟩ := branch2Layer_invariant P m
  set L := branch2Layer P m
  let _ : Fintype { R : Pattern B // R.IsConsistent B } := Fintype.ofFinite _
  let allStates : Finset (Σ R : { R : Pattern B // R.IsConsistent B }, DeadlineState B) :=
    Finset.univ.sigma fun R => reachableStates B R.1
  have hSubImg : (L.map Prod.fst).toFinset ⊆
      allStates.image (fun p => encodeBranch2State Q B maskB hmask p.1.1 p.2) := by
    intro k hk
    rw [List.mem_toFinset, List.mem_map] at hk
    obtain ⟨e, heL, rfl⟩ := hk
    obtain ⟨R, hR, st, hst, heKey⟩ := hreach e heL
    rw [Finset.mem_image]
    refine ⟨⟨⟨R, hR⟩, st⟩, ?_, heKey.symm⟩
    rw [Finset.mem_sigma]
    exact ⟨Finset.mem_univ _, reachableLayer_subset_reachableStates (by rw [hCardQ]; exact hm) hst⟩
  have hCardSum : L.length ≤
      ∑ R : { R : Pattern B // R.IsConsistent B }, (reachableStates B R.1).card := by
    calc L.length = (L.map Prod.fst).length := (List.length_map Prod.fst).symm
      _ = (L.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (allStates.image (fun p => encodeBranch2State Q B maskB hmask p.1.1 p.2)).card :=
          Finset.card_le_card hSubImg
      _ ≤ allStates.card := Finset.card_image_le
      _ = ∑ R : { R : Pattern B // R.IsConsistent B }, (reachableStates B R.1).card :=
          Finset.card_sigma _ _
  rw [branch2StateBound_eq]
  split_ifs with hk
  · have hbound := sum_card_reachableStates_le_binom hB hBwidth
      (by rw [hCardQ, hcoreCard]; exact hk) hcpLe
    rw [hCardQ, hcoreCard] at hbound
    exact hCardSum.trans hbound
  · have hbound := sum_card_reachableStates_le hB hBwidth
    have hcoreLe : (core B).card ≤ P.n := (Finset.card_le_univ _).trans_eq hCardQ
    have hBLe : B.card ≤ P.n := (Finset.card_le_univ _).trans_eq hCardQ
    have hMLe : B.card + 2 * (corePlus B).card + 1 ≤ 2 * P.n + 1 := by omega
    have hch : (B.card + 2 * (corePlus B).card + 1).choose (2 * (corePlus B).card + 1) ≤
        2 ^ (2 * P.n + 1) := by
      have hmem : 2 * (corePlus B).card + 1 ∈
          Finset.range (B.card + 2 * (corePlus B).card + 1 + 1) :=
        Finset.mem_range.mpr (by omega)
      have h1 := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem).trans_eq
        (Nat.sum_range_choose (B.card + 2 * (corePlus B).card + 1))
      exact h1.trans (Nat.pow_le_pow_right (by omega) hMLe)
    have hpowK : 2 ^ (core B).card ≤ 2 ^ P.n := Nat.pow_le_pow_right (by omega) hcoreLe
    calc L.length
        ≤ 2 ^ (core B).card *
            (B.card + 2 * (corePlus B).card + 1).choose (2 * (corePlus B).card + 1) :=
          hCardSum.trans hbound
      _ ≤ 2 ^ P.n * 2 ^ (2 * P.n + 1) := Nat.mul_le_mul hpowK hch
      _ = 2 ^ (3 * P.n + 1) := by rw [← pow_add]; congr 1; omega

/-- **Entry-weight bound across all layers `m ≤ P.n`:** every entry `e ∈ branch2Layer P m` has
weight at most `2 ^ (m * (5 * P.n + 3))`. -/
theorem branch2Layer_weight_le (P : FinitePoset) :
    ∀ m ≤ P.n, ∀ e ∈ branch2Layer P m, e.2 ≤ 2 ^ (m * (5 * P.n + 3)) := by
  intro m
  induction m with
  | zero =>
    intro _ e he
    rw [branch2Layer_zero] at he
    have hw1 : e.2 = 1 := ((initBranch2_spec P).2.1 e he).2
    simp [hw1]
  | succ m ih =>
    intro hm e' he'
    have hm' : m ≤ P.n := by omega
    set L := branch2Layer P m
    have hlenExp : ∀ e ∈ L, ∀ x ∈ expandBranch2 (orientCtx P, e),
        x.1.length = branch2KeyLen (orientCtx P) :=
      fun _ _ _ hx => (expandBranch2_mem_props hx).1
    obtain ⟨hwt', _, hnd', _, _⟩ :=
      dpLayerStep_spec expandBranch2 (orientCtx P) (branch2KeyLen (orientCtx P)) L hlenExp
    rw [branch2Layer_succ] at he'
    have he'Wt : e'.2 = (L.map fun e => listWeight (expandBranch2 (orientCtx P, e)) e'.1).sum := by
      have h1 := listWeight_of_nodup_dp hnd' (show (e'.1, e'.2) ∈ _ from he')
      rw [hwt' e'.1] at h1
      exact h1.symm
    obtain ⟨_, _, _, _, _, hmask⟩ := orientAntichain_spec P
    set Q := orientPoset P
    set B := orientAntichain P
    have hQn : Q.n = P.n := orientPoset_n P
    have hCardQ : Fintype.card Q.Elem = P.n := by rw [Q.card_elem, hQn]
    have hsLe : (corePlusList (orientCtx P).1 (orientCtx P).2).length ≤ P.n := by
      rw [orientCtx_fst, orientCtx_snd, length_corePlusList Q B (maxAntichainMask P) hmask]
      exact (Finset.card_le_univ _).trans_eq hCardQ
    have hkLe : (coreList (orientCtx P).1 (orientCtx P).2).length ≤ P.n := by
      rw [orientCtx_fst, orientCtx_snd, length_coreList Q B (maxAntichainMask P) hmask]
      exact (Finset.card_le_univ _).trans_eq hCardQ
    have hEach : ∀ e ∈ L,
        listWeight (expandBranch2 (orientCtx P, e)) e'.1 ≤
          2 ^ (2 * P.n + 2) * 2 ^ (m * (5 * P.n + 3)) := by
      intro e heL
      have hwE : e.2 ≤ 2 ^ (m * (5 * P.n + 3)) := ih hm' e heL
      have hMaxX : ∀ x ∈ expandBranch2 (orientCtx P, e),
          x.2 ≤ 2 ^ (m * (5 * P.n + 3)) * (P.n + 1) := fun x hx => by
        have hxW := (expandBranch2_mem_props hx).2
        rw [orientCtx_fst, Q.length_adjMatrix, hQn] at hxW
        exact hxW.trans (Nat.mul_le_mul_right _ hwE)
      have hLw := listWeight_le_length_mul (k := e'.1) hMaxX
      have hFan : (expandBranch2 (orientCtx P, e)).length ≤ 2 * P.n + 1 :=
        (length_expandBranch2_le (orientCtx P) e).trans (by omega)
      have h2n1 : 2 * P.n + 1 ≤ 2 ^ (P.n + 1) := two_mul_add_one_le_two_pow_succ P.n
      have hn1 : P.n + 1 ≤ 2 ^ (P.n + 1) := Nat.lt_two_pow_self.le
      calc listWeight (expandBranch2 (orientCtx P, e)) e'.1
          ≤ (expandBranch2 (orientCtx P, e)).length * (2 ^ (m * (5 * P.n + 3)) * (P.n + 1)) := hLw
        _ ≤ (2 * P.n + 1) * (2 ^ (m * (5 * P.n + 3)) * (P.n + 1)) :=
            Nat.mul_le_mul_right _ hFan
        _ = ((2 * P.n + 1) * (P.n + 1)) * 2 ^ (m * (5 * P.n + 3)) := by ring
        _ ≤ (2 ^ (P.n + 1) * 2 ^ (P.n + 1)) * 2 ^ (m * (5 * P.n + 3)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h2n1 hn1)
        _ = 2 ^ (2 * P.n + 2) * 2 ^ (m * (5 * P.n + 3)) := by
            rw [← pow_add]; congr 2; omega
    have hSumLe : ∀ M : List Entry, (∀ e ∈ M, e ∈ L) →
        (M.map fun e => listWeight (expandBranch2 (orientCtx P, e)) e'.1).sum ≤
          M.length * (2 ^ (2 * P.n + 2) * 2 ^ (m * (5 * P.n + 3))) := by
      intro M hM
      induction M with
      | nil => simp
      | cons a rest ihM =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
          Nat.add_comm (rest.length * _)]
        exact Nat.add_le_add (hEach a (hM a List.mem_cons_self))
          (ihM fun e he => hM e (List.mem_cons_of_mem _ he))
    have hLenL : L.length ≤ 2 ^ (3 * P.n + 1) :=
      (length_branch2Layer_le P hm').trans (branch2StateBound_le_two_pow P)
    rw [he'Wt]
    calc (L.map fun e => listWeight (expandBranch2 (orientCtx P, e)) e'.1).sum
        ≤ L.length * (2 ^ (2 * P.n + 2) * 2 ^ (m * (5 * P.n + 3))) := hSumLe L (fun _ h => h)
      _ ≤ 2 ^ (3 * P.n + 1) * (2 ^ (2 * P.n + 2) * 2 ^ (m * (5 * P.n + 3))) :=
          Nat.mul_le_mul_right _ hLenL
      _ = 2 ^ ((m + 1) * (5 * P.n + 3)) := by
          rw [← pow_add, ← pow_add]
          congr 1; ring

/-- **Multi-tape TM time and space bound for `countBranch2`:** computes `countBranch2 P` in time
and space $O((\mathrm{branch2StateBound}(P) + 1) \cdot (n + 1)^D)$, which is
$O^*((n + 1) \cdot 2^k \binom{n}{k})$ whenever $2 k < n$. -/
theorem countBranch2_inO :
    ∃ D : ℕ, ComputableInO countBranch2 encFinitePoset encNat
      (fun P => (branch2StateBound P + 1) * (P.n + 1) ^ D)
      (fun P => (branch2StateBound P + 1) * (P.n + 1) ^ D) := by
  obtain ⟨D0, hSteps0, hCtx0, hKey0, hInit0⟩ := branch2_setup_inO
  let T0 : FinitePoset → ℕ := fun P => (branch2StateBound P + 1) * (P.n + 1) ^ D0
  let Smax : FinitePoset → ℕ := branch2StateBound
  let lMax : FinitePoset → ℕ := fun P => 20 * (P.n + 1) ^ 2 + 20
  have hCoreLens : ∀ P : FinitePoset,
      (coreList (orientCtx P).1 (orientCtx P).2).length ≤ P.n ∧
      (corePlusList (orientCtx P).1 (orientCtx P).2).length ≤ P.n := fun P => by
    obtain ⟨_, _, _, _, _, hmask⟩ := orientAntichain_spec P
    set Q := orientPoset P
    set B := orientAntichain P
    have hCardQ : Fintype.card Q.Elem = P.n := by rw [Q.card_elem, orientPoset_n P]
    rw [orientCtx_fst, orientCtx_snd, length_coreList Q B (maxAntichainMask P) hmask,
      length_corePlusList Q B (maxAntichainMask P) hmask]
    exact ⟨(Finset.card_le_univ _).trans_eq hCardQ, (Finset.card_le_univ _).trans_eq hCardQ⟩
  have hKeyLenLe : ∀ P : FinitePoset, branch2KeyLen (orientCtx P) ≤ 3 * (P.n + 1) ^ 2 := fun P => by
    obtain ⟨hkLe, hsLe⟩ := hCoreLens P
    rw [branch2KeyLen_eq, orientCtx_fst, orientCtx_snd, (orientPoset P).length_adjMatrix,
      orientPoset_n P]
    have hbw : bwOf P.n ≤ P.n + 1 := bwOf_le P.n
    rw [orientCtx_fst, orientCtx_snd] at hkLe hsLe
    nlinarith
  have hCtxLen : ∀ P : FinitePoset,
      ((encPair (encList encBits) encBits) (orientCtx P)).length ≤ 10 * (P.n + 1) ^ 2 := fun P => by
    set Q := orientPoset P
    have hQn : Q.n = P.n := orientPoset_n P
    rw [length_encPair, orientCtx_fst, orientCtx_snd, encBits_apply]
    have hAdj : (encList encBits Q.adjMatrix).length ≤ Q.n * (2 * Q.n + 1) := by
      have h1 := length_encList_le encBits Q.adjMatrix fun r hr => by
        simpa [encBits_apply] using (Q.length_adjMatrix_row hr).le
      rwa [Q.length_adjMatrix] at h1
    have hMaskLen : (maxAntichainMask P).length = P.n := length_maxAntichainMask P
    rw [hQn] at hAdj
    nlinarith
  have hSizeAll : ∀ P : FinitePoset, ((lMax P + 1) * (Smax P + 1)).size ≤ lMax P := fun P => by
    apply Nat.size_le.mpr
    have hS : Smax P + 1 ≤ 2 ^ (3 * P.n + 2) := by
      have h1 := branch2StateBound_le_two_pow P
      have h2 : 1 ≤ 2 ^ (3 * P.n + 1) := Nat.one_le_two_pow
      rw [pow_succ]; dsimp only [Smax]; omega
    let d := lMax P - (3 * P.n + 2)
    have hge : 3 * P.n + 2 + 3 ≤ lMax P := by dsimp only [lMax]; nlinarith
    have hAdd : d + (3 * P.n + 2) = lMax P := Nat.sub_add_cancel (by omega)
    have hd3 : 3 ≤ d := by omega
    have h2l : lMax P + 1 + 2 * (3 * P.n + 2) ≤ 2 * lMax P := by dsimp only [lMax]; nlinarith
    have hL2d : lMax P + 1 ≤ 2 * d := by omega
    have hLt : lMax P + 1 < 2 ^ d := lt_of_le_of_lt hL2d (two_mul_lt_two_pow_dp hd3)
    calc (lMax P + 1) * (Smax P + 1)
        ≤ (lMax P + 1) * 2 ^ (3 * P.n + 2) := Nat.mul_le_mul_left _ hS
      _ < 2 ^ d * 2 ^ (3 * P.n + 2) := Nat.mul_lt_mul_of_pos_right hLt (by positivity)
      _ = 2 ^ lMax P := by rw [← pow_add, hAdd]
  have hElemL : ∀ P m, m ≤ P.n → maxElemLen encEntry (branch2Layer P m) ≤ lMax P :=
    fun P m hm => by
      refine maxElemLen_le_of_forall encEntry fun e he => ?_
      have hkey : e.1.length = branch2KeyLen (orientCtx P) :=
        ((branch2Layer_invariant P m).2.1 e he).2
      have hwt : e.2 ≤ 2 ^ (m * (5 * P.n + 3)) := branch2Layer_weight_le P m hm e he
      have hpowLe : 2 ^ (m * (5 * P.n + 3)) < 2 ^ (5 * P.n ^ 2 + 3 * P.n + 1) :=
        Nat.pow_lt_pow_right (by omega) (by nlinarith)
      have hsz : e.2.size ≤ 5 * P.n ^ 2 + 3 * P.n + 1 :=
        Nat.size_le.mpr (lt_of_le_of_lt hwt hpowLe)
      have hkl := hKeyLenLe P
      rw [length_encEntry_le_of_key_weight, hkey]
      dsimp only [lMax]; nlinarith
  obtain ⟨D1, hLayerO⟩ := layeredDP_inO (encIn := encFinitePoset)
    (encS := encPair (encList encBits) encBits)
    expandBranch2_polyTime (T₀ := T0) (S₀ := T0) (Smax := Smax) (lMax := lMax)
    hSteps0 hCtx0 hKey0 hInit0
    (fun P m hm => length_branch2Layer_le P hm)
    (fun P m hm => by
      rw [flatMapList_eq, List.length_flatMap]
      obtain ⟨hkLe, hsLe⟩ := hCoreLens P
      have hsumLe : ∀ L : List Entry,
          (L.map fun e => (expandBranch2 (orientCtx P, e)).length).sum ≤
            L.length * (2 * P.n + 1) := by
        intro L
        induction L with
        | nil => simp
        | cons e rest ihL =>
          rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
            Nat.add_comm (rest.length * _)]
          have h1 : (expandBranch2 (orientCtx P, e)).length ≤ 2 * P.n + 1 :=
            (length_expandBranch2_le (orientCtx P) e).trans (by omega)
          exact Nat.add_le_add h1 ihL
      have h1 := hsumLe (branch2Layer P m)
      have hL : (branch2Layer P m).length ≤ Smax P := length_branch2Layer_le P hm
      have h2 : 2 * P.n + 1 ≤ lMax P + 1 := by dsimp only [lMax]; nlinarith
      calc ((branch2Layer P m).map fun e => (expandBranch2 (orientCtx P, e)).length).sum
          ≤ (branch2Layer P m).length * (2 * P.n + 1) := h1
        _ ≤ (Smax P + 1) * (lMax P + 1) := Nat.mul_le_mul (hL.trans (Nat.le_succ _)) h2
        _ = (lMax P + 1) * (Smax P + 1) := mul_comm _ _)
    (fun P m hm => ⟨hElemL P m hm, by
      refine maxElemLen_le_of_forall encEntry fun e' he' => ?_
      rw [flatMapList_eq, List.mem_flatMap] at he'
      obtain ⟨e, he, he'⟩ := he'
      obtain ⟨hkey, hwtMul⟩ := expandBranch2_mem_props he'
      rw [orientCtx_fst, (orientPoset P).length_adjMatrix, orientPoset_n P] at hwtMul
      have hwtE := branch2Layer_weight_le P m hm e he
      have hn1 : P.n + 1 ≤ 2 ^ (P.n + 1) := Nat.lt_two_pow_self.le
      have hwt' : e'.2 < 2 ^ (5 * P.n ^ 2 + 4 * P.n + 2) := by
        calc e'.2 ≤ e.2 * (P.n + 1) := hwtMul
          _ ≤ 2 ^ (m * (5 * P.n + 3)) * 2 ^ (P.n + 1) := Nat.mul_le_mul hwtE hn1
          _ = 2 ^ (m * (5 * P.n + 3) + (P.n + 1)) := (pow_add _ _ _).symm
          _ < 2 ^ (5 * P.n ^ 2 + 4 * P.n + 2) :=
              Nat.pow_lt_pow_right (by omega) (by nlinarith)
      have hsz : e'.2.size ≤ 5 * P.n ^ 2 + 4 * P.n + 2 := Nat.size_le.mpr hwt'
      have hkl := hKeyLenLe P
      rw [length_encEntry_le_of_key_weight, hkey]
      dsimp only [lMax]; nlinarith⟩)
    (fun P => ⟨(hCtxLen P).trans (by dsimp only [lMax]; nlinarith),
      (hKeyLenLe P).trans (by dsimp only [lMax]; nlinarith),
      hSizeAll P, by dsimp only [lMax]; nlinarith⟩)
  -- Immediately compress `hLayerO` into `(Smax P + 1) * (P.n + 1) ^ D1'` before `sumWeights_inO`.
  let D1' := max D0 (2 * D1 + 1)
  let U1 : FinitePoset → ℕ := fun P => (Smax P + 1) * (P.n + 1) ^ D1'
  have hLMaxLe : ∀ P : FinitePoset, lMax P + 1 ≤ 41 * (P.n + 1) ^ 2 := fun P => by
    have h1 : 1 ≤ (P.n + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
    dsimp only [lMax]; nlinarith
  have hT0U1 : ∀ P, T0 P ≤ U1 P := fun P =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  have hLayU1 : ∀ P, (P.n + 1) * (Smax P + 1) * (lMax P + 1) ^ D1 ≤ 41 ^ D1 * U1 P := fun P => by
    have h1 : (lMax P + 1) ^ D1 ≤ 41 ^ D1 * (P.n + 1) ^ (2 * D1) := by
      calc (lMax P + 1) ^ D1 ≤ (41 * (P.n + 1) ^ 2) ^ D1 := Nat.pow_le_pow_left (hLMaxLe P) D1
        _ = 41 ^ D1 * ((P.n + 1) ^ 2) ^ D1 := mul_pow _ _ _
        _ = 41 ^ D1 * (P.n + 1) ^ (2 * D1) := by rw [← pow_mul]
    have h2 : (P.n + 1) * (P.n + 1) ^ (2 * D1) ≤ (P.n + 1) ^ D1' := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    calc (P.n + 1) * (Smax P + 1) * (lMax P + 1) ^ D1
        ≤ (P.n + 1) * (Smax P + 1) * (41 ^ D1 * (P.n + 1) ^ (2 * D1)) :=
          Nat.mul_le_mul_left _ h1
      _ = 41 ^ D1 * ((Smax P + 1) * ((P.n + 1) * (P.n + 1) ^ (2 * D1))) := by ring
      _ ≤ 41 ^ D1 * U1 P := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
  have hLayerSimple : ComputableInO (fun P => branch2Layer P P.n)
      encFinitePoset (encList encEntry) U1 U1 := by
    refine hLayerO.mono (1 + 41 ^ D1) (fun P => ?_) (fun P => ?_)
    · calc T0 P + (P.n + 1) * (Smax P + 1) * (lMax P + 1) ^ D1
          ≤ U1 P + 41 ^ D1 * U1 P := Nat.add_le_add (hT0U1 P) (hLayU1 P)
        _ = (1 + 41 ^ D1) * U1 P := by ring
        _ ≤ (1 + 41 ^ D1) * (U1 P + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    · have h2 : (Smax P + 1) * (lMax P + 1) ^ D1 ≤ 41 ^ D1 * U1 P := by
        have h := hLayU1 P; rw [mul_assoc] at h
        exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos P.n)).trans h
      calc T0 P + (Smax P + 1) * (lMax P + 1) ^ D1
          ≤ U1 P + 41 ^ D1 * U1 P := Nat.add_le_add (hT0U1 P) h2
        _ = (1 + 41 ^ D1) * U1 P := by ring
        _ ≤ (1 + 41 ^ D1) * (U1 P + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  -- Compose with `sumWeights_inO`.
  obtain ⟨D2, hSumO⟩ := sumWeights_inO
  have hFinal := hSumO.comp hLayerSimple
  let D := max D1' (2 * D2 + 2)
  let U : FinitePoset → ℕ := fun P => (Smax P + 1) * (P.n + 1) ^ D
  have hSumStep : ∀ P : FinitePoset,
      let L := branch2Layer P P.n
      (encList encEntry L).length +
          (L.length + 1) * (maxElemLen encEntry L + L.length.size + 1) ^ D2
        ≤ (82 + 82 ^ D2) * U P := fun P => by
    set L := branch2Layer P P.n
    have hLlen : L.length ≤ Smax P := length_branch2Layer_le P le_rfl
    have hLmax : maxElemLen encEntry L ≤ lMax P := hElemL P P.n le_rfl
    have hLsz : L.length.size ≤ lMax P :=
      (Nat.size_le_size (hLlen.trans ((Nat.le_succ _).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))).trans (hSizeAll P)
    have hNge1 : 1 ≤ P.n + 1 := Nat.succ_pos _
    have hSqD : (P.n + 1) ^ 2 ≤ (P.n + 1) ^ D :=
      Nat.pow_le_pow_right hNge1 ((by omega : 2 ≤ 2 * D2 + 2).trans (le_max_right _ _))
    have hEncL : (encList encEntry L).length ≤ 82 * U P := by
      have h1 : (encList encEntry L).length ≤ Smax P * (2 * lMax P + 1) :=
        (length_encList_le encEntry L fun e he =>
          (length_le_maxElemLen_of_mem encEntry he).trans hLmax).trans
          (Nat.mul_le_mul_right _ hLlen)
      have h2 : 2 * lMax P + 1 ≤ 82 * (P.n + 1) ^ 2 := by have := hLMaxLe P; omega
      calc (encList encEntry L).length
          ≤ Smax P * (2 * lMax P + 1) := h1
        _ ≤ (Smax P + 1) * (82 * (P.n + 1) ^ D) :=
            Nat.mul_le_mul (Nat.le_succ (Smax P)) (h2.trans (Nat.mul_le_mul_left 82 hSqD))
        _ = 82 * U P := by ring
    have hSumB : (L.length + 1) * (maxElemLen encEntry L + L.length.size + 1) ^ D2 ≤
        82 ^ D2 * U P := by
      have hbase : maxElemLen encEntry L + L.length.size + 1 ≤ 82 * (P.n + 1) ^ 2 := by
        have := hLMaxLe P; omega
      have h1 : (maxElemLen encEntry L + L.length.size + 1) ^ D2 ≤ 82 ^ D2 * (P.n + 1) ^ D := by
        calc _ ≤ (82 * (P.n + 1) ^ 2) ^ D2 := Nat.pow_le_pow_left hbase D2
          _ = 82 ^ D2 * ((P.n + 1) ^ 2) ^ D2 := mul_pow _ _ _
          _ = 82 ^ D2 * (P.n + 1) ^ (2 * D2) := by rw [← pow_mul]
          _ ≤ 82 ^ D2 * (P.n + 1) ^ D :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hNge1
                ((by omega : 2 * D2 ≤ 2 * D2 + 2).trans (le_max_right _ _)))
      calc (L.length + 1) * (maxElemLen encEntry L + L.length.size + 1) ^ D2
          ≤ (Smax P + 1) * (82 ^ D2 * (P.n + 1) ^ D) :=
            Nat.mul_le_mul (Nat.add_le_add_right hLlen 1) h1
        _ = 82 ^ D2 * U P := by ring
    calc _ ≤ 82 * U P + 82 ^ D2 * U P := Nat.add_le_add hEncL hSumB
      _ = (82 + 82 ^ D2) * U P := by ring
  have hU1LeU : ∀ P, U1 P ≤ U P := fun P =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  refine ⟨D, hFinal.mono (83 + 82 ^ D2) (fun P => ?_) (fun P => ?_)⟩ <;>
  · calc U1 P + _ ≤ U P + (82 + 82 ^ D2) * U P := Nat.add_le_add (hU1LeU P) (hSumStep P)
      _ = (83 + 82 ^ D2) * U P := by ring
      _ ≤ (83 + 82 ^ D2) * (U P + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

end Branch2FullDP

end Papers.arxiv_2608_19505
