module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danny Hermelin, Dvir Shabtay, "Fast
   Makespan Minimization via Short ILPs", arXiv:2602.06514, https://arxiv.org/abs/2602.06514.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_06514/README.md.
-/

public import Papers.arxiv_2602_06514.R2WordRAMPrep
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Greedy Prefix and Forward `dpAdd` Subroutines for `R2 || C_max`

This module implements and verifies Stages 4a (`greedyCode`) and 4b (`dpAddRunCode`) of the
unconditional `Cslib.WordRAM` algorithm for Corollary 1 (`main.tex:510-512`), together with the
shared register-preservation, memory-view, and prefix-decomposition helpers reused by
`R2WordRAMDecide`:

* `greedyCode` / `greedy_exec`: executes `greedyAux ts C false` in `O((P + 1)^2)` instructions,
  writing `g[0..K-1]` and accumulating `rWg = typeWeight ts g`, `rVg = typeValue ts g`.
* `zeroUsedCode` / `zeroUsed_exec`: zeros the per-weight counter array `usedA[0..P]`.
* `dpAddRunCode` / `dpAddRun_exec`: computes `dpAdd (addItems P ts C)` on
  `[addBase, addBase + 2 P²]` in `O((P + 1)^4)` instructions via `sum_capForwardAux_le`.
-/

public section

namespace Papers.arxiv_2602_06514

open Finset Cslib.WordRAM

/-! ## Shared Register Preservation and Memory-View Predicates -/

/-- Preservation of all global layout registers (`0..18`) and binary-search registers (`19..21`). -/
@[expose] def PreservesLow (d d' : Data 36) : Prop :=
  ∀ r : Fin 36, r.val ≤ 21 → d'.regs r = d.regs r

theorem PreservesLow.refl (d : Data 36) : PreservesLow d d := fun _ _ => rfl

theorem PreservesLow.trans {a b c : Data 36} (h1 : PreservesLow a b) (h2 : PreservesLow b c) :
    PreservesLow a c := fun r hr => (h2 r hr).trans (h1 r hr)

theorem PreservesLow.set_gt {d : Data 36} {r : Fin 36} (hr : 21 < r.val) (v : ℕ) :
    PreservesLow d (d.set r v) :=
  fun r' hr' => Data.set_regs_of_ne (by intro h; subst h; omega) v

theorem PreservesLow.write_mem {d : Data 36} (a v : ℕ) : PreservesLow d (d.write a v) :=
  fun _ _ => rfl

theorem PreservesLow.set_gt_right {x d : Data 36} (h : PreservesLow x d)
    {r : Fin 36} (hr : 21 < r.val) (v : ℕ) : PreservesLow x (d.set r v) :=
  h.trans (PreservesLow.set_gt hr v)

theorem PreservesLow.write_mem_right {x d : Data 36} (h : PreservesLow x d) (a v : ℕ) :
    PreservesLow x (d.write a v) :=
  h.trans (PreservesLow.write_mem a v)

theorem PreservesLow.hasLayout {inst : R2Instance} {d d' : Data 36}
    (h : PreservesLow d d') (hL : HasLayout inst d) : HasLayout inst d' :=
  hL.of_regs_eq fun r hr => h r (by omega)

/-- Memory view stating that `[gBase, gBase + K)` holds `greedyVec ts C`. -/
@[expose] def HoldsGreedy (n P C : ℕ) (ts : List JobType) (mem : ℕ → ℕ) : Prop :=
  ∀ k (hk : k < ts.length), mem (gBase n P + k) = greedyVec ts C ⟨k, hk⟩

/-- Memory view stating that `[addBase, addBase + 2 P²]` holds `dpAdd items`. -/
@[expose] def HoldsAddDP (n P : ℕ) (items : List (ℕ × ℕ)) (mem : ℕ → ℕ) : Prop :=
  ∀ w ≤ 2 * P * P, mem (addBase n P + w) = dpAdd items w

/-- Memory view stating that `[remBase, remBase + 2 P²]` holds `dpRemInf (2 P³ + 1) items`. -/
@[expose] def HoldsRemDP (n P : ℕ) (items : List (ℕ × ℕ)) (mem : ℕ → ℕ) : Prop :=
  ∀ w ≤ 2 * P * P, mem (remBase n P + w) = dpRemInf (2 * P * P * P + 1) items w

theorem holdsTypes_of_mem_eq_lt_gBase {n P : ℕ} {ts : List JobType} {m₁ m₂ : ℕ → ℕ}
    (hT : HoldsTypes n P ts m₁) (hmem : ∀ a < gBase n P, m₂ a = m₁ a) :
    HoldsTypes n P ts m₂ where
  len_eq := hT.len_eq
  a_eq := fun k hk => by
    rw [hmem _ (aBase_add_lt_gBase (hT.len_eq ▸ hk))]; exact hT.a_eq k hk
  b_eq := fun k hk => by
    rw [hmem _ (bBase_add_lt_gBase (hT.len_eq ▸ hk))]; exact hT.b_eq k hk
  c_eq := fun k hk => by
    rw [hmem _ (cBase_add_lt_gBase (hT.len_eq ▸ hk))]; exact hT.c_eq k hk

theorem holdsGreedy_of_mem_eq_lt_usedBase {n P C : ℕ} {ts : List JobType} {m₁ m₂ : ℕ → ℕ}
    (hlen : ts.length = P * (P + 1)) (hG : HoldsGreedy n P C ts m₁)
    (hmem : ∀ a < usedBase n P, m₂ a = m₁ a) :
    HoldsGreedy n P C ts m₂ := fun k hk => by
  rw [hmem _ (gBase_add_lt_usedBase (hlen ▸ hk))]; exact hG k hk

theorem holdsAddDP_of_mem_eq_lt_remBase {n P : ℕ} {items : List (ℕ × ℕ)} {m₁ m₂ : ℕ → ℕ}
    (hA : HoldsAddDP n P items m₁)
    (hmem : ∀ a, addBase n P ≤ a → a < remBase n P → m₂ a = m₁ a) :
    HoldsAddDP n P items m₂ := fun w hw => by
  rw [hmem _ (by omega) (addBase_add_lt_remBase hw)]; exact hA w hw

/-! ## Shared Prefix Decomposition and Counting Helpers -/

/-- State of per-weight usage counters after running `capForwardAux` on a prefix. -/
def capStepUsed : List JobType → List ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | [], _, _, used => used
  | _, [], _, used => used
  | t :: rest, av :: avs, limit, used =>
    let take := min av (limit - used t.a)
    capStepUsed rest avs limit (Function.update used t.a (used t.a + take))

theorem capStepUsed_nil_left (avail : List ℕ) (limit : ℕ) (used : ℕ → ℕ) :
    capStepUsed [] avail limit used = used := by rfl

theorem capStepUsed_cons (t : JobType) (rest : List JobType) (av : ℕ) (avs : List ℕ)
    (limit : ℕ) (used : ℕ → ℕ) :
    capStepUsed (t :: rest) (av :: avs) limit used =
      capStepUsed rest avs limit
        (Function.update used t.a (used t.a + min av (limit - used t.a))) := by rfl

theorem capStepUsed_append (l₁ l₂ : List JobType) (av₁ av₂ : List ℕ)
    (hlen : av₁.length = l₁.length) (limit : ℕ) (used : ℕ → ℕ) :
    capStepUsed (l₁ ++ l₂) (av₁ ++ av₂) limit used =
      capStepUsed l₂ av₂ limit (capStepUsed l₁ av₁ limit used) := by
  induction l₁ generalizing av₁ used with
  | nil =>
    cases av₁ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons t rest ih =>
    cases av₁ with
    | nil => simp at hlen
    | cons av avs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simpa only [List.cons_append, capStepUsed] using ih avs hlen _

theorem capForwardAux_append (l₁ l₂ : List JobType) (av₁ av₂ : List ℕ)
    (hlen : av₁.length = l₁.length) (limit : ℕ) (used : ℕ → ℕ) :
    capForwardAux (l₁ ++ l₂) (av₁ ++ av₂) limit used =
      capForwardAux l₁ av₁ limit used ++
        capForwardAux l₂ av₂ limit (capStepUsed l₁ av₁ limit used) := by
  induction l₁ generalizing av₁ used with
  | nil =>
    cases av₁ with
    | nil => rw [List.nil_append, List.nil_append, capForwardAux_nil_left, List.nil_append]; rfl
    | cons _ _ => simp at hlen
  | cons t rest ih =>
    cases av₁ with
    | nil => simp at hlen
    | cons av avs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simpa only [List.cons_append, capForwardAux_cons, capStepUsed] using
        congrArg (min av (limit - used t.a) :: ·) (ih avs hlen _)

theorem capStepUsed_le (l : List JobType) (av : List ℕ) (limit : ℕ) (used : ℕ → ℕ)
    (hused : ∀ a, used a ≤ limit) :
    ∀ a, capStepUsed l av limit used a ≤ limit := by
  induction l generalizing av used with
  | nil => exact hused
  | cons t rest ih =>
    cases av with
    | nil => exact hused
    | cons a₀ avs =>
      refine ih avs _ fun a => ?_
      by_cases hEq : a = t.a
      · subst hEq; simp only [Function.update_self]; have := hused t.a; omega
      · rw [Function.update_of_ne hEq]; exact hused a

theorem expandCap_append (l₁ l₂ : List JobType) (k₁ k₂ : List ℕ)
    (hlen : k₁.length = l₁.length) :
    expandCap (l₁ ++ l₂) (k₁ ++ k₂) = expandCap l₁ k₁ ++ expandCap l₂ k₂ := by
  induction l₁ generalizing k₁ with
  | nil =>
    cases k₁ with
    | nil => rw [List.nil_append, List.nil_append, expandCap_nil_left, List.nil_append]
    | cons _ _ => simp at hlen
  | cons t rest ih =>
    cases k₁ with
    | nil => simp at hlen
    | cons k ks =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.cons_append, expandCap_cons, ih ks hlen, List.append_assoc]

theorem list_take_succ_eq {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp

theorem sublist_sum_le_nat {l₁ l₂ : List ℕ} (h : l₁.Sublist l₂) : l₁.sum ≤ l₂.sum := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.sum_cons]; omega

theorem sum_type_counts_le_n {n P : ℕ} {p₁ p₂ : Fin n → ℕ} {ts : List JobType}
    (hts : ValidTypeList p₁ p₂ P ts) (i : Fin ts.length) : ts[i.val].c ≤ n := by
  rw [hts.count_eq ts[i.val] (List.getElem_mem i.isLt)]
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem typeValue_le_sum_p2_of_bounded {n P : ℕ} {p₁ p₂ : Fin n → ℕ} {ts : List JobType}
    (hts : ValidTypeList p₁ p₂ P ts) (x : Fin ts.length → ℕ) (hx : BoundedCount ts x) :
    typeValue ts x ≤ ∑ j : Fin n, p₂ j := by
  have hle : typeValue ts x ≤ ∑ i : Fin ts.length, ts[i.val].b * ts[i.val].c := by
    rw [typeValue_eq]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ((boundedCount_iff ts x).1 hx i)
  refine hle.trans ?_
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin ts.length)) : Set (Fin ts.length))
      (fun i : Fin ts.length =>
        univ.filter fun j : Fin n => p₁ j = ts[i.val].a ∧ p₂ j = ts[i.val].b) := by
    intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro j h₁ h₂
    have ha : ts[i₁.val].a = ts[i₂.val].a :=
      (mem_filter.mp h₁).2.1.symm.trans (mem_filter.mp h₂).2.1
    have hb : ts[i₁.val].b = ts[i₂.val].b :=
      (mem_filter.mp h₁).2.2.symm.trans (mem_filter.mp h₂).2.2
    have hpair := List.pairwise_iff_getElem.mp hts.nodup_ab
    have hi₁ : i₁.val < (ts.map fun t => (t.a, t.b)).length := by
      rw [List.length_map]; exact i₁.isLt
    have hi₂ : i₂.val < (ts.map fun t => (t.a, t.b)).length := by
      rw [List.length_map]; exact i₂.isLt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hpair i₁.val i₂.val hi₁ hi₂ hlt
        (by simp only [List.getElem_map, Prod.mk.injEq]; exact ⟨ha, hb⟩)
    · exact hpair i₂.val i₁.val hi₂ hi₁ hlt
        (by simp only [List.getElem_map, Prod.mk.injEq]; exact ⟨ha.symm, hb.symm⟩)
  have hsum_eq : ∑ i : Fin ts.length, ts[i.val].b * ts[i.val].c =
      ∑ j ∈ (univ : Finset (Fin ts.length)).biUnion
        (fun i => univ.filter fun j : Fin n => p₁ j = ts[i.val].a ∧ p₂ j = ts[i.val].b),
        p₂ j := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hts.count_eq ts[i.val] (List.getElem_mem i.isLt)]
    have hconst : ∑ j ∈ univ.filter (fun j : Fin n => p₁ j = ts[i.val].a ∧ p₂ j = ts[i.val].b),
        p₂ j = ∑ _j ∈ univ.filter (fun j : Fin n => p₁ j = ts[i.val].a ∧ p₂ j = ts[i.val].b),
        ts[i.val].b := Finset.sum_congr rfl fun j hj => (mem_filter.mp hj).2.2
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum_eq]
  exact Finset.sum_le_sum_of_subset (subset_univ _)

private lemma filter_lt_succ_sum {m : ℕ} (k : ℕ) (hk : k < m) (f : Fin m → ℕ) :
    (∑ j : Fin m with j.val < k + 1, f j) =
      (∑ j : Fin m with j.val < k, f j) + f ⟨k, hk⟩ := by
  have hsplit : (univ.filter fun j : Fin m => j.val < k + 1) =
      insert ⟨k, hk⟩ (univ.filter fun j : Fin m => j.val < k) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨k, hk⟩ : Fin m) ∉ univ.filter (fun j : Fin m => j.val < k) := by simp
  rw [hsplit, Finset.sum_insert hnotmem, add_comm]

private def greedyStepState : List JobType → ℕ → Bool → ℕ × Bool
  | [], rem, st => (rem, st)
  | _ :: rest, rem, true => greedyStepState rest rem true
  | t :: rest, rem, false =>
    if t.a * t.c ≤ rem then greedyStepState rest (rem - t.a * t.c) false
    else greedyStepState rest (rem - t.a * (rem / t.a)) true

private lemma greedyStepState_append (l₁ l₂ : List JobType) (rem : ℕ) (st : Bool) :
    greedyStepState (l₁ ++ l₂) rem st =
      greedyStepState l₂ (greedyStepState l₁ rem st).1 (greedyStepState l₁ rem st).2 := by
  induction l₁ generalizing rem st with
  | nil => rfl
  | cons t rest ih =>
    cases st
    · simp only [List.cons_append, greedyStepState]
      split_ifs <;> exact ih _ _
    · simp only [List.cons_append, greedyStepState]
      exact ih _ _

private lemma greedyAux_append (l₁ l₂ : List JobType) (rem : ℕ) (st : Bool) :
    greedyAux (l₁ ++ l₂) rem st =
      greedyAux l₁ rem st ++
        greedyAux l₂ (greedyStepState l₁ rem st).1 (greedyStepState l₁ rem st).2 := by
  induction l₁ generalizing rem st with
  | nil => rw [List.nil_append, greedyAux_nil, List.nil_append]; rfl
  | cons t rest ih =>
    cases st
    · simp only [List.cons_append, greedyAux_cons_false, greedyStepState]
      split_ifs <;> simp [ih]
    · simp only [List.cons_append, greedyAux_cons_true, greedyStepState]
      simp [ih]

private lemma greedyStepState_rem_le (l : List JobType) (rem : ℕ) (st : Bool) :
    (greedyStepState l rem st).1 ≤ rem := by
  induction l generalizing rem st with
  | nil => exact le_rfl
  | cons t rest ih =>
    cases st
    · simp only [greedyStepState]
      split_ifs
      · exact (ih _ _).trans (Nat.sub_le _ _)
      · exact (ih _ _).trans (Nat.sub_le _ _)
    · exact ih _ _

/-! ## Stage 4a: Greedy Fractional-Prefix Pass (`greedyCode`) -/

/-- Loop body of Stage 4a: greedily take type `i`, write `g[i]`, update `rW`, `rWg`, `rVg`. -/
def greedyBody : Code .standard 36 := ram[
  rT1 ← #0;
  if rStop = rT1 then [
    rAddr ← rAB + rI; rA ← *rAddr;
    rAddr ← rBB + rI; rBv ← *rAddr;
    rAddr ← rCB + rI; rCnt ← *rAddr;
    rT2 ← rA * rCnt;
    if rW < rT2 then [
      rCnt ← rW / rA;
      rStop ← #1
    ] else [ rT1 ← #0 ];
    rAddr ← rGB + rI; *rAddr ← rCnt;
    rT2 ← rA * rCnt;
    rW ← rW - rT2;
    rWg ← rWg + rT2;
    rT3 ← rBv * rCnt;
    rVg ← rVg + rT3
  ] else [
    rAddr ← rGB + rI; *rAddr ← rT1
  ];
  rI ← rI + rOne
]

/-- Stage 4a: compute greedy counts `g[0..K-1]`, total weight `rWg`, and total value `rVg`. -/
def greedyCode : Code .standard 36 := ram[
  rW ← rC;
  rStop ← #0;
  rWg ← #0;
  rVg ← #0;
  rI ← #0;
  while rI < rK do [ ⟪greedyBody⟫ ]
]

private lemma greedyBody_exec_active {w i a b c rem wg vg : ℕ} (inst : R2Instance)
    (hw : logWidth 8 (sizeR2 inst) ≤ w) (d : Data 36) (hdL : HasLayout inst d)
    (hi : i < pMaxR2 inst.p₁ inst.p₂ * (pMaxR2 inst.p₁ inst.p₂ + 1))
    (haP : a ≤ pMaxR2 inst.p₁ inst.p₂)
    (hc_le : c ≤ inst.n) (hrem_le : rem ≤ inst.n * pMaxR2 inst.p₁ inst.p₂)
    (hi_reg : d.regs rI = i) (hW_reg : d.regs rW = rem) (hSt_reg : d.regs rStop = 0)
    (hWg_reg : d.regs rWg = wg) (hVg_reg : d.regs rVg = vg)
    (ha_m : d.mem (aBase inst.n (pMaxR2 inst.p₁ inst.p₂) + i) = a)
    (hb_m : d.mem (bBase inst.n (pMaxR2 inst.p₁ inst.p₂) + i) = b)
    (hc_m : d.mem (cBase inst.n (pMaxR2 inst.p₁ inst.p₂) + i) = c)
    (htake_w : wg + a * (if rem < a * c then rem / a else c) ≤ inst.n * pMaxR2 inst.p₁ inst.p₂)
    (htake_v : vg + b * (if rem < a * c then rem / a else c) ≤ inst.n * pMaxR2 inst.p₁ inst.p₂) :
    let P := pMaxR2 inst.p₁ inst.p₂
    let take := if rem < a * c then rem / a else c
    ∃ z, ExecWithin w greedyBody d z 24 ∧
      PreservesLow d z ∧
      z.mem = Function.update d.mem (gBase inst.n P + i) take ∧
      z.regs rW = rem - a * take ∧
      z.regs rStop = (if rem < a * c then 1 else 0) ∧
      z.regs rWg = wg + a * take ∧
      z.regs rVg = vg + b * take ∧
      z.regs rI = i + 1 := by
  dsimp only
  set P := pMaxR2 inst.p₁ inst.p₂
  rw [sizeR2_eq] at hw
  have hF := fits_valBound hw
  obtain ⟨_, hFa, hFb, hFc, hFg, _, _, _⟩ := fits_blocks hw
  have hK_exp : P * (P + 1) = P * P + P := by ring
  have hac_le : a * c ≤ inst.n * P := by have := Nat.mul_le_mul haP hc_le; nlinarith
  have hdAB : d.regs rAB = aBase inst.n P := hdL.aB_eq
  have hdBB : d.regs rBB = bBase inst.n P := hdL.bB_eq
  have hdCB : d.regs rCB = cBase inst.n P := hdL.cB_eq
  have hdGB : d.regs rGB = gBase inst.n P := hdL.gB_eq
  have hdiv_le : rem / a ≤ rem := Nat.div_le_self _ _
  have hprod_a : a * (rem / a) ≤ rem := Nat.mul_div_le _ _
  by_cases hlt : rem < a * c
  · simp only [hlt, ↓reduceIte] at htake_w htake_v ⊢
    refine WP.exists_execWithin ?_
    unfold greedyBody
    wram_exec * [hdL.one_eq, hdAB, hdBB, hdCB, hdGB, hi_reg, hW_reg, hSt_reg, hWg_reg, hVg_reg,
      ha_m, hb_m, hc_m]
    refine ⟨?_, by simp only [Data.set_mem, Data.write_mem], by wram_simp *, by wram_simp *,
      by wram_simp *, by wram_simp *, by wram_simp *⟩
    repeat (first | exact PreservesLow.refl _ | apply PreservesLow.write_mem_right |
      apply PreservesLow.set_gt_right _ (by decide))
  · simp only [hlt, ↓reduceIte] at htake_w htake_v ⊢
    refine WP.exists_execWithin ?_
    unfold greedyBody
    wram_exec * [hdL.one_eq, hdAB, hdBB, hdCB, hdGB, hi_reg, hW_reg, hSt_reg, hWg_reg, hVg_reg,
      ha_m, hb_m, hc_m]
    refine ⟨?_, by simp only [Data.set_mem, Data.write_mem], by wram_simp *, by wram_simp *,
      by wram_simp *, by wram_simp *, by wram_simp *⟩
    repeat (first | exact PreservesLow.refl _ | apply PreservesLow.write_mem_right |
      apply PreservesLow.set_gt_right _ (by decide))

private lemma greedyBody_exec_stopped {w i rem wg vg : ℕ} (inst : R2Instance)
    (hw : logWidth 8 (sizeR2 inst) ≤ w) (d : Data 36) (hdL : HasLayout inst d)
    (hi : i < pMaxR2 inst.p₁ inst.p₂ * (pMaxR2 inst.p₁ inst.p₂ + 1))
    (hi_reg : d.regs rI = i) (hW_reg : d.regs rW = rem) (hSt_reg : d.regs rStop = 1)
    (hWg_reg : d.regs rWg = wg) (hVg_reg : d.regs rVg = vg) :
    let P := pMaxR2 inst.p₁ inst.p₂
    ∃ z, ExecWithin w greedyBody d z 24 ∧
      PreservesLow d z ∧
      z.mem = Function.update d.mem (gBase inst.n P + i) 0 ∧
      z.regs rW = rem ∧ z.regs rStop = 1 ∧
      z.regs rWg = wg ∧ z.regs rVg = vg ∧ z.regs rI = i + 1 := by
  dsimp only
  set P := pMaxR2 inst.p₁ inst.p₂
  rw [sizeR2_eq] at hw
  have hF := fits_valBound hw
  obtain ⟨_, _, _, _, hFg, _, _, _⟩ := fits_blocks hw
  have hK_exp : P * (P + 1) = P * P + P := by ring
  have hdGB : d.regs rGB = gBase inst.n P := hdL.gB_eq
  refine WP.exists_execWithin ?_
  unfold greedyBody
  wram_exec * [hdL.one_eq, hdGB, hi_reg, hW_reg, hSt_reg, hWg_reg, hVg_reg]
  refine ⟨?_, by simp only [Data.set_mem, Data.write_mem], by wram_simp * [hW_reg],
    by wram_simp * [hSt_reg], by wram_simp * [hWg_reg], by wram_simp * [hVg_reg], by wram_simp *⟩
  repeat (first | exact PreservesLow.refl _ | apply PreservesLow.write_mem_right |
    apply PreservesLow.set_gt_right _ (by decide))

theorem greedy_exec {w C : ℕ} (inst : R2Instance) (hw : logWidth 8 (sizeR2 inst) ≤ w)
    {ts : List JobType} (hvalid : ValidTypeList inst.p₁ inst.p₂ (pMaxR2 inst.p₁ inst.p₂) ts)
    (x : Data 36) (hL : HasLayout inst x)
    (hT : HoldsTypes inst.n (pMaxR2 inst.p₁ inst.p₂) ts x.mem)
    (hC_reg : x.regs rC = C) (hC_le : C ≤ inst.n * pMaxR2 inst.p₁ inst.p₂) :
    let P := pMaxR2 inst.p₁ inst.p₂
    ∃ y, ExecWithin w greedyCode x y (26 * (P * (P + 1)) + 8) ∧
      PreservesLow x y ∧
      (∀ a < gBase inst.n P, y.mem a = x.mem a) ∧
      HoldsGreedy inst.n P C ts y.mem ∧
      y.regs rWg = typeWeight ts (greedyVec ts C) ∧
      y.regs rVg = typeValue ts (greedyVec ts C) := by
  dsimp only
  set P := pMaxR2 inst.p₁ inst.p₂
  set K := P * (P + 1)
  have hK : ts.length = K := hT.len_eq
  have hw_raw : logWidth 8 (inst.n + P + 2) ≤ w := by simpa [sizeR2_eq] using hw
  have hF := fits_valBound hw_raw
  have hpos : ∀ t ∈ ts, 1 ≤ t.a := fun t ht => (hvalid.type_bounds t ht).1
  obtain ⟨hgB, hgW, _⟩ := greedyVec_spec ts C hpos
  have hgV_le : typeValue ts (greedyVec ts C) ≤ inst.n * P :=
    (typeValue_le_sum_p2_of_bounded hvalid _ hgB).trans (sum_p2_le inst)
  have hpref_get : ∀ i k (hk : k < i) (hi : i ≤ K),
      (greedyAux (ts.take i) C false)[k]'(by
        rw [length_greedyAux, List.length_take]; omega) =
        greedyVec ts C ⟨k, by omega⟩ := by
    intro i k hk hi
    have hsplit : greedyAux ts C false =
        greedyAux (ts.take i) C false ++
          greedyAux (ts.drop i) (greedyStepState (ts.take i) C false).1
            (greedyStepState (ts.take i) C false).2 := by
      conv_lhs => rw [← List.take_append_drop i ts]
      exact greedyAux_append _ _ C false
    rw [greedyVec_apply]
    have hlt1 : k < (greedyAux (ts.take i) C false).length := by
      rw [length_greedyAux, List.length_take]; omega
    have hget := congrArg (fun l => l[k]?) hsplit
    rw [List.getElem?_eq_getElem (by rw [length_greedyAux]; omega),
      List.getElem?_append_left hlt1, List.getElem?_eq_getElem hlt1] at hget
    exact (Option.some.inj hget).symm
  let Inv (i : ℕ) (d : Data 36) : Prop :=
    PreservesLow x d ∧
    (∀ a < gBase inst.n P, d.mem a = x.mem a) ∧
    d.regs rW = (greedyStepState (ts.take i) C false).1 ∧
    d.regs rStop = (if (greedyStepState (ts.take i) C false).2 then 1 else 0) ∧
    (∀ k (hk : k < i) (hkt : k < ts.length),
      d.mem (gBase inst.n P + k) = greedyVec ts C ⟨k, hkt⟩) ∧
    d.regs rWg = (∑ k : Fin ts.length with k.val < i, ts[k.val].a * greedyVec ts C k) ∧
    d.regs rVg = (∑ k : Fin ts.length with k.val < i, ts[k.val].b * greedyVec ts C k)
  have hbody : ∀ d, Inv (d.regs rI) d → d.regs rI < K →
      ∃ z, ExecWithin w greedyBody d z 24 ∧ Inv (d.regs rI + 1) z ∧
        z.regs rI = d.regs rI + 1 := by
    intro d hInv hi
    obtain ⟨hPL, hmem_lo, hW_eq, hSt_eq, hG_pref, hWg_eq, hVg_eq⟩ := hInv
    set i := d.regs rI
    have hi_def : d.regs rI = i := rfl
    have hi_lt : i < ts.length := hK.symm ▸ hi
    have hdL : HasLayout inst d := hPL.hasLayout hL
    have hT_d : HoldsTypes inst.n P ts d.mem := holdsTypes_of_mem_eq_lt_gBase hT hmem_lo
    have htb : 1 ≤ ts[i].a ∧ ts[i].a ≤ P ∧ ts[i].b ≤ P :=
      hvalid.type_bounds ts[i] (List.getElem_mem hi_lt)
    have htc_le : ts[i].c ≤ inst.n := sum_type_counts_le_n hvalid ⟨i, hi_lt⟩
    set stPair := greedyStepState (ts.take i) C false
    have hrem_le : stPair.1 ≤ C := greedyStepState_rem_le (ts.take i) C false
    have hstep_st : greedyStepState (ts.take (i + 1)) C false =
        greedyStepState [ts[i]] stPair.1 stPair.2 := by
      rw [list_take_succ_eq ts hi_lt, greedyStepState_append]
    have hstep_gi : greedyVec ts C ⟨i, hi_lt⟩ =
        (greedyAux [ts[i]] stPair.1 stPair.2)[0]'(by simp [length_greedyAux]) := by
      have h1 := hpref_get (i + 1) i (by omega) (by omega)
      rw [← h1]
      have hcat : greedyAux (ts.take (i + 1)) C false =
          greedyAux (ts.take i) C false ++ greedyAux [ts[i]] stPair.1 stPair.2 := by
        rw [list_take_succ_eq ts hi_lt, greedyAux_append]
      have hlen_l : (greedyAux (ts.take i) C false).length = i := by
        rw [length_greedyAux, List.length_take]; omega
      have hget := congrArg (fun l => l[i]?) hcat
      rw [List.getElem?_eq_getElem (by rw [length_greedyAux, List.length_take]; omega),
        List.getElem?_append_right (by omega), hlen_l, Nat.sub_self,
        List.getElem?_eq_getElem (by simp [length_greedyAux])] at hget
      exact Option.some.inj hget
    have hWg_le_C : (∑ k : Fin ts.length with k.val < i, ts[k.val].a * greedyVec ts C k) +
        ts[i].a * greedyVec ts C ⟨i, hi_lt⟩ ≤ C := by
      rw [← filter_lt_succ_sum i hi_lt (fun k : Fin ts.length => ts[k.val].a * greedyVec ts C k)]
      exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (by
        rw [typeWeight_eq] at hgW; exact hgW)
    have hVg_le_nP : (∑ k : Fin ts.length with k.val < i, ts[k.val].b * greedyVec ts C k) +
        ts[i].b * greedyVec ts C ⟨i, hi_lt⟩ ≤ inst.n * P := by
      rw [← filter_lt_succ_sum i hi_lt (fun k : Fin ts.length => ts[k.val].b * greedyVec ts C k)]
      exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (by
        rw [typeValue_eq] at hgV_le; exact hgV_le)
    cases hst : stPair.2
    · have hSt0 : d.regs rStop = 0 := by rw [hSt_eq, hst]; rfl
      have hgi_val : greedyVec ts C ⟨i, hi_lt⟩ =
          if stPair.1 < ts[i].a * ts[i].c then stPair.1 / ts[i].a else ts[i].c := by
        rw [hstep_gi, hst]
        by_cases hlt : stPair.1 < ts[i].a * ts[i].c
        · simp [greedyAux_cons_false, hlt, show ¬ ts[i].a * ts[i].c ≤ stPair.1 by omega]
        · simp [greedyAux_cons_false, hlt, show ts[i].a * ts[i].c ≤ stPair.1 by omega]
      have hst_next : greedyStepState (ts.take (i + 1)) C false =
          (stPair.1 - ts[i].a * (if stPair.1 < ts[i].a * ts[i].c then stPair.1 / ts[i].a
            else ts[i].c), decide (stPair.1 < ts[i].a * ts[i].c)) := by
        rw [hstep_st, hst]
        by_cases hlt : stPair.1 < ts[i].a * ts[i].c
        · simp [greedyStepState, hlt, show ¬ ts[i].a * ts[i].c ≤ stPair.1 by omega]
        · simp [greedyStepState, hlt, show ts[i].a * ts[i].c ≤ stPair.1 by omega]
      obtain ⟨z, hzExec, hzPL, hzmem, hzW, hzSt, hzWg, hzVg, hzI⟩ :=
        greedyBody_exec_active inst hw d hdL hi htb.2.1 htc_le (hrem_le.trans hC_le)
          hi_def hW_eq hSt0 hWg_eq hVg_eq (hT_d.a_eq i hi_lt) (hT_d.b_eq i hi_lt)
          (hT_d.c_eq i hi_lt) (by rw [← hgi_val]; exact hWg_le_C.trans hC_le)
          (by rw [← hgi_val]; exact hVg_le_nP)
      change z.mem = Function.update d.mem (gBase inst.n P + i) _ at hzmem
      refine ⟨z, hzExec, ⟨hPL.trans hzPL, ?_, ?_, ?_, ?_, ?_, ?_⟩, hzI⟩
      · intro a ha; rw [hzmem, Function.update_of_ne (by omega)]; exact hmem_lo a ha
      · rw [hzW, hst_next]
      · rw [hzSt, hst_next]
        by_cases h : stPair.1 < ts[i].a * ts[i].c <;> simp [h]
      · intro k hk hkt
        rw [hzmem]
        by_cases hki : k = i
        · subst hki; rw [Function.update_self, hgi_val]
        · rw [Function.update_of_ne (by omega)]; exact hG_pref k (by omega) hkt
      · rw [hzWg, filter_lt_succ_sum i hi_lt
          (fun k : Fin ts.length => ts[k.val].a * greedyVec ts C k), hgi_val]
      · rw [hzVg, filter_lt_succ_sum i hi_lt
          (fun k : Fin ts.length => ts[k.val].b * greedyVec ts C k), hgi_val]
    · have hSt1 : d.regs rStop = 1 := by rw [hSt_eq, hst]; rfl
      have hgi_val : greedyVec ts C ⟨i, hi_lt⟩ = 0 := by
        rw [hstep_gi, hst]; simp [greedyAux_cons_true]
      have hst_next : greedyStepState (ts.take (i + 1)) C false = (stPair.1, true) := by
        rw [hstep_st, hst]; simp [greedyStepState]
      obtain ⟨z, hzExec, hzPL, hzmem, hzW, hzSt, hzWg, hzVg, hzI⟩ :=
        greedyBody_exec_stopped inst hw d hdL hi hi_def hW_eq hSt1 hWg_eq hVg_eq
      change z.mem = Function.update d.mem (gBase inst.n P + i) 0 at hzmem
      refine ⟨z, hzExec, ⟨hPL.trans hzPL, ?_, ?_, ?_, ?_, ?_, ?_⟩, hzI⟩
      · intro a ha; rw [hzmem, Function.update_of_ne (by omega)]; exact hmem_lo a ha
      · rw [hzW, hst_next]
      · rw [hzSt, hst_next]; rfl
      · intro k hk hkt
        rw [hzmem]
        by_cases hki : k = i
        · subst hki; rw [Function.update_self, hgi_val]
        · rw [Function.update_of_ne (by omega)]; exact hG_pref k (by omega) hkt
      · rw [hzWg, filter_lt_succ_sum i hi_lt
          (fun k : Fin ts.length => ts[k.val].a * greedyVec ts C k), hgi_val]; simp
      · rw [hzVg, filter_lt_succ_sum i hi_lt
          (fun k : Fin ts.length => ts[k.val].b * greedyVec ts C k), hgi_val]; simp
  refine WP.exists_execWithin ?_
  unfold greedyCode
  wram_exec * [hC_reg]
  let d₀ := ((((x.set rW C).set rStop 0).set rWg 0).set rVg 0).set rI 0
  have hPL₀ : PreservesLow x d₀ := by
    dsimp only [d₀]
    repeat (first | exact PreservesLow.refl _ | apply PreservesLow.set_gt_right _ (by decide))
  have hinit_inv : Inv 0 d₀ := by
    refine ⟨hPL₀, fun _ _ => rfl, by dsimp only [d₀]; wram_simp *; rfl,
      by dsimp only [d₀]; wram_simp *; rfl,
      fun _ h => absurd h (Nat.not_lt_zero _), ?_, ?_⟩ <;>
      (dsimp only [d₀]; wram_simp *; simp)
  obtain ⟨y, hyExec, hyInv, _⟩ :=
    ExecWithin.loop_count Inv (fun d h => (h.1.hasLayout hL).K_eq) hbody
      (by simp [d₀] : d₀.regs rI ≤ K)
      (by simpa [d₀, Data.set_regs_self] using hinit_inv)
  refine WP.of_execWithin hyExec ?_
  obtain ⟨hPL, hmem_lo, _, _, hG_all, hWg, hVg⟩ := hyInv
  have hf_all : (univ.filter fun k : Fin ts.length => k.val < K) = univ := by
    ext k; simp [← hK]
  dsimp only [K, P] at hK ⊢
  simp only [d₀, Data.set_regs_self, Nat.sub_zero] at *
  refine ⟨by omega, hPL, hmem_lo, fun k hk => hG_all k (by omega) hk, ?_, ?_⟩
  · rw [hWg, typeWeight_eq]; exact Finset.sum_congr hf_all fun _ _ => rfl
  · rw [hVg, typeValue_eq]; exact Finset.sum_congr hf_all fun _ _ => rfl

/-! ## Stage 4b: Forward Weight-Capped `dpAdd` Table (`dpAddRunCode`) -/

/-- Single in-place reverse inner loop step of `dpAddStep` at `w = B - j`. -/
def dpAddPassBody : Code .standard 36 := ram[
  rW ← rB - rJ;
  rT1 ← rW - rA;
  rAddr ← rAddB + rT1; rT2 ← *rAddr;
  rT2 ← rT2 + rBv;
  rAddr ← rAddB + rW; rT3 ← *rAddr;
  if rT3 < rT2 then [ *rAddr ← rT2 ] else [ rT1 ← #0 ];
  rJ ← rJ + rOne
]

/-- Single full 0-1 max-knapsack pass updating `dpAdd[0..B]` by `dpAddStep rA rBv`. -/
def dpAddPassCode : Code .standard 36 := ram[
  rJ ← #0;
  rT1 ← rB - rA;
  rStop ← rT1 + rOne;
  while rJ < rStop do [ ⟪dpAddPassBody⟫ ]
]

/-- Repeat `dpAddPassCode` `rCnt` times, decrementing `rCnt` down to `0`. -/
def dpAddRepeatCode : Code .standard 36 := ram[
  rOk ← #0;
  while rOk < rCnt do [
    ⟪dpAddPassCode⟫;
    rCnt ← rCnt - rOne
  ]
]

/-- Zeroing loop for `usedA[0..P]`. -/
def zeroUsedCode : Code .standard 36 := ram[
  rI ← #0;
  rT1 ← #0;
  while rI < rP1 do [
    rAddr ← rUsedB + rI; *rAddr ← rT1;
    rI ← rI + rOne
  ]
]

/-- Zeroing loop for `dpAdd[0..B]`. -/
def zeroAddCode : Code .standard 36 := ram[
  rI ← #0;
  rT1 ← #0;
  rStop ← rB + rOne;
  while rI < rStop do [
    rAddr ← rAddB + rI; *rAddr ← rT1;
    rI ← rI + rOne
  ]
]

/-- Setup prefix of `dpAddOuterBody`: read `(A[i], B[i], C[i], g[i])`, cap by `2 P - used[a]`,
and update `used[a]`. -/
def dpAddSetupCode : Code .standard 36 := ram[
  rAddr ← rAB + rI; rA ← *rAddr;
  rAddr ← rBB + rI; rBv ← *rAddr;
  rAddr ← rCB + rI; rCnt ← *rAddr;
  rAddr ← rGB + rI; rT1 ← *rAddr;
  rCnt ← rCnt - rT1;
  rAddr ← rUsedB + rA; rT2 ← *rAddr;
  rT3 ← rTwo * rP;
  rT3 ← rT3 - rT2;
  if rCnt < rT3 then [ rT1 ← #0 ] else [ rCnt ← rT3 ];
  rT2 ← rT2 + rCnt;
  *rAddr ← rT2
]

/-- Outer loop body of Stage 4b: cap `c_i - g_i` to `2 P - used[a_i]` and run `dpAddRepeatCode`. -/
def dpAddOuterBody : Code .standard 36 := ram[
  ⟪dpAddSetupCode⟫;
  ⟪dpAddRepeatCode⟫;
  rI ← rI + rOne
]

/-- Stage 4b: build `dpAdd[0..B]` matching `dpAdd (addItems P ts C)`. -/
def dpAddRunCode : Code .standard 36 := ram[
  ⟪zeroUsedCode⟫;
  ⟪zeroAddCode⟫;
  rI ← #0;
  while rI < rK do [ ⟪dpAddOuterBody⟫ ]
]

theorem zeroUsed_exec {w : ℕ} (inst : R2Instance) (hw : logWidth 8 (sizeR2 inst) ≤ w)
    (x : Data 36) (hL : HasLayout inst x) :
    let P := pMaxR2 inst.p₁ inst.p₂
    ∃ y, ExecWithin w zeroUsedCode x y (7 * (P + 1) + 4) ∧
      PreservesLow x y ∧
      y.regs rWg = x.regs rWg ∧ y.regs rVg = x.regs rVg ∧
      (∀ addr, addr < usedBase inst.n P ∨ addBase inst.n P ≤ addr → y.mem addr = x.mem addr) ∧
      (∀ a ≤ P, y.mem (usedBase inst.n P + a) = 0) := by
  dsimp only
  set P := pMaxR2 inst.p₁ inst.p₂
  rw [sizeR2_eq] at hw
  have hF := fits_valBound hw
  obtain ⟨_, _, _, _, _, hFu, _, _⟩ := fits_blocks hw
  let Inv (k : ℕ) (d : Data 36) : Prop :=
    PreservesLow x d ∧ d.regs rWg = x.regs rWg ∧ d.regs rVg = x.regs rVg ∧ d.regs rT1 = 0 ∧
    (∀ addr, addr < usedBase inst.n P ∨ addBase inst.n P ≤ addr → d.mem addr = x.mem addr) ∧
    (∀ a < k, d.mem (usedBase inst.n P + a) = 0)
  have hbody : ∀ d, Inv (d.regs rI) d → d.regs rI < P + 1 →
      ∃ z, ExecWithin w (ram[ rAddr ← rUsedB + rI; *rAddr ← rT1; rI ← rI + rOne ]) d z 5 ∧
        Inv (d.regs rI + 1) z ∧ z.regs rI = d.regs rI + 1 := by
    intro d hInv hk
    obtain ⟨hPL, hWg, hVg, hT1, hfr, hzero⟩ := hInv
    have hdL := hPL.hasLayout hL
    have hdUB : d.regs rUsedB = usedBase inst.n P := hdL.usedB_eq
    refine WP.exists_execWithin ?_
    wram_exec * [hdL.one_eq, hdUB, hT1]
    refine ⟨⟨?_, by wram_simp * [hWg], by wram_simp * [hVg], by wram_simp * [hT1], ?_, ?_⟩,
      by wram_simp *⟩
    · repeat (first | exact hPL | apply PreservesLow.write_mem_right |
        apply PreservesLow.set_gt_right _ (by decide))
    · intro addr ha
      simp only [Data.set_mem, Data.write_mem]
      have hlt : usedBase inst.n P + d.regs rI < addBase inst.n P :=
        usedBase_add_lt_addBase (by omega)
      rw [Function.update_of_ne (by omega)]
      exact hfr addr ha
    · intro a ha
      simp only [Data.set_mem, Data.write_mem]
      by_cases hEq : a = d.regs rI
      · subst hEq; rw [Function.update_self]
      · rw [Function.update_of_ne (by omega)]; exact hzero a (by omega)
  refine WP.exists_execWithin ?_
  unfold zeroUsedCode
  wram_exec *
  let d₀ := (x.set rI 0).set rT1 0
  have hd0_I : d₀.regs rI = 0 := by dsimp only [d₀]; wram_simp *
  have hinit : Inv 0 d₀ :=
    ⟨(PreservesLow.set_gt (by decide) _).trans (PreservesLow.set_gt (by decide) _),
      by wram_simp *, by wram_simp *, by wram_simp *, fun _ _ => rfl,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨y, hyExec, hyInv, _⟩ :=
    ExecWithin.loop_count Inv (fun d h => (h.1.hasLayout hL).P1_eq) hbody
      (by rw [hd0_I]; omega) (by rw [hd0_I]; exact hinit)
  refine WP.of_execWithin hyExec ?_
  obtain ⟨hPL, hWg, hVg, _, hfr, hzero⟩ := hyInv
  rw [hd0_I, Nat.sub_zero] at *
  exact ⟨by omega, hPL, hWg, hVg, hfr, fun a ha => hzero a (by omega)⟩

private lemma dpAddPass_exec {w a b : ℕ} (inst : R2Instance) (hw : logWidth 8 (sizeR2 inst) ≤ w)
    (hP : 1 ≤ pMaxR2 inst.p₁ inst.p₂)
    (ha1 : 1 ≤ a) (haP : a ≤ pMaxR2 inst.p₁ inst.p₂) (hbP : b ≤ pMaxR2 inst.p₁ inst.p₂)
    (f : ℕ → ℕ) (hf_le : ∀ u ≤ 2 * pMaxR2 inst.p₁ inst.p₂ * pMaxR2 inst.p₁ inst.p₂,
      f u ≤ 2 * pMaxR2 inst.p₁ inst.p₂ * pMaxR2 inst.p₁ inst.p₂ * pMaxR2 inst.p₁ inst.p₂)
    (x : Data 36) (hL : HasLayout inst x)
    (hA : x.regs rA = a) (hB : x.regs rBv = b)
    (hmem : ∀ u ≤ 2 * pMaxR2 inst.p₁ inst.p₂ * pMaxR2 inst.p₁ inst.p₂,
      x.mem (addBase inst.n (pMaxR2 inst.p₁ inst.p₂) + u) = f u) :
    let P := pMaxR2 inst.p₁ inst.p₂
    let B := 2 * P * P
    ∃ y, ExecWithin w dpAddPassCode x y (14 * B + 20) ∧
      PreservesLow x y ∧
      y.regs rOk = x.regs rOk ∧ y.regs rWg = x.regs rWg ∧ y.regs rVg = x.regs rVg ∧
      y.regs rI = x.regs rI ∧ y.regs rA = a ∧ y.regs rBv = b ∧ y.regs rCnt = x.regs rCnt ∧
      (∀ addr, addr < addBase inst.n P ∨ remBase inst.n P ≤ addr → y.mem addr = x.mem addr) ∧
      (∀ u ≤ B, y.mem (addBase inst.n P + u) = dpAddStep a b f u) := by
  dsimp only
  set P := pMaxR2 inst.p₁ inst.p₂
  set B := 2 * P * P
  have ha_le_B : a ≤ B := by dsimp only [B]; nlinarith
  have hPP : B = 2 * (P * P) := by dsimp [B]; ring
  have hPPP : 2 * P * P * P = 2 * (P * (P * P)) := by ring
  rw [sizeR2_eq] at hw
  have hF := fits_valBound hw
  obtain ⟨_, _, _, _, _, _, hFadd, _⟩ := fits_blocks hw
  let Inv (k : ℕ) (d : Data 36) : Prop :=
    PreservesLow x d ∧
    d.regs rOk = x.regs rOk ∧ d.regs rWg = x.regs rWg ∧ d.regs rVg = x.regs rVg ∧
    d.regs rI = x.regs rI ∧ d.regs rA = a ∧ d.regs rBv = b ∧ d.regs rCnt = x.regs rCnt ∧
    d.regs rStop = B - a + 1 ∧
    (∀ addr, addr < addBase inst.n P ∨ remBase inst.n P ≤ addr → d.mem addr = x.mem addr) ∧
    (∀ u, B - k < u → u ≤ B → d.mem (addBase inst.n P + u) = dpAddStep a b f u) ∧
    (∀ u, u ≤ B - k → d.mem (addBase inst.n P + u) = f u)
  have hbody : ∀ d, Inv (d.regs rJ) d → d.regs rJ < B - a + 1 →
      ∃ z, ExecWithin w dpAddPassBody d z 12 ∧ Inv (d.regs rJ + 1) z ∧
        z.regs rJ = d.regs rJ + 1 := by
    intro d hInv hk
    obtain ⟨hPL, hOk, hWg, hVg, hI, hAd, hBd, hCnt, hSt, hfr, hhi, hlo⟩ := hInv
    set j := d.regs rJ
    have hj_def : d.regs rJ = j := rfl
    have hdL : HasLayout inst d := hPL.hasLayout hL
    have hdB : d.regs rB = B := hdL.B_eq
    have hdAddB : d.regs rAddB = addBase inst.n P := hdL.addB_eq
    have hwa : a ≤ B - j := by omega
    have hwa_lt : B - j - a ≤ B - j := by omega
    have hread1 : d.mem (addBase inst.n P + (B - j - a)) = f (B - j - a) := hlo _ hwa_lt
    have hread2 : d.mem (addBase inst.n P + (B - j)) = f (B - j) := hlo _ le_rfl
    have hf1_le : f (B - j - a) ≤ 2 * (P * (P * P)) := hPPP ▸ hf_le _ (by omega)
    refine WP.exists_execWithin ?_
    unfold dpAddPassBody
    wram_exec * [hdL.one_eq, hdB, hdAddB, hAd, hBd, hj_def, hread1, hread2]
    · -- Branch 1: `f (B - j) < f (B - j - a) + b` (overwrite `dpAdd[B - j]`)
      refine ⟨⟨?_, by wram_simp * [hOk], by wram_simp * [hWg], by wram_simp * [hVg],
        by wram_simp * [hI], by wram_simp * [hAd], by wram_simp * [hBd],
        by wram_simp * [hCnt], by wram_simp * [hSt], ?_, ?_, ?_⟩, by wram_simp *⟩
      · repeat (first | exact hPL | apply PreservesLow.write_mem_right |
          apply PreservesLow.set_gt_right _ (by decide))
      · intro addr haddr
        simp only [Data.set_mem, Data.write_mem]
        have hlt_r : addBase inst.n P + (B - j) < remBase inst.n P :=
          addBase_add_lt_remBase (by dsimp only [B]; omega)
        rw [Function.update_of_ne (by omega)]
        exact hfr addr haddr
      · intro u hu_lo hu_hi
        simp only [Data.set_mem, Data.write_mem]
        by_cases hu_eq : u = B - j
        · subst hu_eq
          rw [Function.update_self, dpAddStep_eq]
          simp only [hwa, ↓reduceIte]; omega
        · rw [Function.update_of_ne (by omega)]
          exact hhi u (by omega) hu_hi
      · intro u hu
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by omega)]
        exact hlo u (by omega)
    · -- Branch 2: `f (B - j - a) + b ≤ f (B - j)` (no write)
      refine ⟨⟨?_, by wram_simp * [hOk], by wram_simp * [hWg], by wram_simp * [hVg],
        by wram_simp * [hI], by wram_simp * [hAd], by wram_simp * [hBd],
        by wram_simp * [hCnt], by wram_simp * [hSt], ?_, ?_, ?_⟩, by wram_simp *⟩
      · repeat (first | exact hPL | apply PreservesLow.set_gt_right _ (by decide))
      · exact hfr
      · intro u hu_lo hu_hi
        simp only [Data.set_mem]
        by_cases hu_eq : u = B - j
        · subst hu_eq
          rw [hlo _ le_rfl, dpAddStep_eq]
          simp only [hwa, ↓reduceIte]; omega
        · exact hhi u (by omega) hu_hi
      · intro u hu; exact hlo u (by omega)
  refine WP.exists_execWithin ?_
  unfold dpAddPassCode
  wram_exec * [hL.one_eq, show x.regs rB = B from hL.B_eq, hA]
  let d₀ := ((x.set rJ 0).set rT1 (B - a)).set rStop (B - a + 1)
  have hd0_J : d₀.regs rJ = 0 := by dsimp only [d₀]; wram_simp *
  have hPL₀ : PreservesLow x d₀ := by
    dsimp only [d₀]
    repeat (first | exact PreservesLow.refl _ | apply PreservesLow.set_gt_right _ (by decide))
  have hinit : Inv 0 d₀ :=
    ⟨hPL₀, by wram_simp *, by wram_simp *, by wram_simp *, by wram_simp *,
      by wram_simp * [hA], by wram_simp * [hB], by wram_simp *, by wram_simp *,
      fun _ _ => rfl, fun _ h1 h2 => by omega, fun u hu => hmem u (by omega)⟩
  obtain ⟨y, hyExec, hyInv, _⟩ :=
    ExecWithin.loop_count Inv (fun _ h => h.2.2.2.2.2.2.2.2.1) hbody
      (by rw [hd0_J]; omega) (by rw [hd0_J]; exact hinit)
  refine WP.of_execWithin hyExec ?_
  obtain ⟨hPL, hOk, hWg, hVg, hI, hAd, hBd, hCnt, _, hfr, hhi, hlo⟩ := hyInv
  rw [hd0_J, Nat.sub_zero] at *
  refine ⟨by omega, hPL, hOk, hWg, hVg, hI, hAd, hBd, hCnt, hfr, fun u hu => ?_⟩
  by_cases hua : a ≤ u
  · exact hhi u (by omega) hu
  · rw [dpAddStep_eq]; simp only [hua, ↓reduceIte]; exact hlo u (by omega)

private lemma dpAddRepeat_exec {w a b k : ℕ} (inst : R2Instance) (hw : logWidth 8 (sizeR2 inst) ≤ w)
    (hP : 1 ≤ pMaxR2 inst.p₁ inst.p₂)
    (ha1 : 1 ≤ a) (haP : a ≤ pMaxR2 inst.p₁ inst.p₂) (hbP : b ≤ pMaxR2 inst.p₁ inst.p₂)
    (hk_le : k ≤ 2 * pMaxR2 inst.p₁ inst.p₂)
    (items : List (ℕ × ℕ))
    (hsum_le : ((items ++ List.replicate k (a, b)).map Prod.snd).sum ≤
      2 * pMaxR2 inst.p₁ inst.p₂ * pMaxR2 inst.p₁ inst.p₂ * pMaxR2 inst.p₁ inst.p₂)
    (x : Data 36) (hL : HasLayout inst x)
    (hA : x.regs rA = a) (hB : x.regs rBv = b) (hCnt : x.regs rCnt = k)
    (hmem : HoldsAddDP inst.n (pMaxR2 inst.p₁ inst.p₂) items x.mem) :
    let P := pMaxR2 inst.p₁ inst.p₂
    let B := 2 * P * P
    ∃ y, ExecWithin w dpAddRepeatCode x y (k * (14 * B + 23) + 4) ∧
      PreservesLow x y ∧
      y.regs rWg = x.regs rWg ∧ y.regs rVg = x.regs rVg ∧ y.regs rI = x.regs rI ∧
      (∀ addr, addr < addBase inst.n P ∨ remBase inst.n P ≤ addr → y.mem addr = x.mem addr) ∧
      HoldsAddDP inst.n P (items ++ List.replicate k (a, b)) y.mem := by
  dsimp only
  set P := pMaxR2 inst.p₁ inst.p₂
  set B := 2 * P * P
  rw [sizeR2_eq] at hw
  have hF := fits_valBound hw
  let Inv (d : Data 36) : Prop :=
    PreservesLow x d ∧ d.regs rOk = 0 ∧ d.regs rCnt ≤ k ∧
    d.regs rWg = x.regs rWg ∧ d.regs rVg = x.regs rVg ∧
    d.regs rI = x.regs rI ∧ d.regs rA = a ∧ d.regs rBv = b ∧
    (∀ addr, addr < addBase inst.n P ∨ remBase inst.n P ≤ addr → d.mem addr = x.mem addr) ∧
    HoldsAddDP inst.n P (items ++ List.replicate (k - d.regs rCnt) (a, b)) d.mem
  have hbody : ∀ d, Inv d → (Cond.lt rOk rCnt).Holds d →
      ∃ z, ExecWithin w (ram[ ⟪dpAddPassCode⟫; rCnt ← rCnt - rOne ]) d z (14 * B + 21) ∧
        Inv z ∧ z.regs rCnt < d.regs rCnt := by
    intro d hInv hc
    obtain ⟨hPL, hOk, hle, hWg, hVg, hI, hAd, hBd, hfr, hdp⟩ := hInv
    have hpos_c : 0 < d.regs rCnt := by simp only [Cond.holds_lt, hOk] at hc; exact hc
    set done := k - d.regs rCnt
    have hsum_cur : ((items ++ List.replicate done (a, b)).map Prod.snd).sum ≤ 2 * P * P * P := by
      dsimp only [B] at hsum_le
      simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
        smul_eq_mul] at hsum_le ⊢
      have : done * b ≤ k * b := Nat.mul_le_mul_right b (by omega)
      omega
    have hf_le : ∀ u ≤ B, dpAdd (items ++ List.replicate done (a, b)) u ≤ 2 * P * P * P :=
      fun u _ => (dpAdd_le_sum_snd _ u).trans hsum_cur
    refine WP.exists_execWithin ?_
    wram_call (dpAddPass_exec inst (by rwa [sizeR2_eq]) hP ha1 haP hbP
        (dpAdd (items ++ List.replicate done (a, b))) hf_le d (hPL.hasLayout hL) hAd hBd hdp)
      with u ⟨huPL, huOk, huWg, huVg, huI, huA, huB, huCnt, hufr, hudp⟩
    wram_exec * [(huPL.hasLayout (hPL.hasLayout hL)).one_eq, huCnt]
    refine ⟨by dsimp only [B, P] at *; omega, ⟨hPL.trans (huPL.set_gt_right (by decide) _),
      by wram_simp * [huOk, hOk], by wram_simp *; omega,
      by wram_simp * [huWg, hWg], by wram_simp * [huVg, hVg],
      by wram_simp * [huI, hI], by wram_simp * [huA], by wram_simp * [huB],
      fun addr ha => (hufr addr ha).trans (hfr addr ha), ?_⟩,
      by wram_simp *; omega⟩
    intro u' hu'
    wram_simp *
    have hsub : k - (d.regs rCnt - 1) = done + 1 := by omega
    rw [hsub, List.replicate_succ', ← List.append_assoc, dpAdd_append_singleton]
    exact hudp u' hu'
  refine WP.exists_execWithin ?_
  unfold dpAddRepeatCode
  wram_exec *
  let d₀ := x.set rOk 0
  have hd0_cnt : d₀.regs rCnt = k := by dsimp only [d₀]; wram_simp * [hCnt]
  have hinit : Inv d₀ :=
    ⟨PreservesLow.set_gt (by decide) 0, by simp [d₀], by rw [hd0_cnt],
      by wram_simp *, by wram_simp *, by wram_simp *, by wram_simp * [hA],
      by wram_simp * [hB], fun _ _ => rfl, by rw [hd0_cnt, Nat.sub_self]; simpa [d₀] using hmem⟩
  obtain ⟨y, hyExec, hyInv, hstop⟩ :=
    ExecWithin.loop_invariant Inv (fun d => d.regs rCnt) hbody hinit
  refine WP.of_execWithin hyExec ?_
  obtain ⟨hPL, hOk, _, hWg, hVg, hI, _, _, hfr, hdp⟩ := hyInv
  have hcnt0 : y.regs rCnt = 0 := by simp only [Cond.holds_lt, hOk] at hstop; omega
  rw [hd0_cnt] at *
  have h23 : 14 * B + 21 + 2 = 14 * B + 23 := by omega
  rw [h23]
  refine ⟨by omega, hPL, hWg, hVg, hI, hfr, ?_⟩
  simpa [hcnt0] using hdp

private lemma zeroAdd_exec {w : ℕ} (inst : R2Instance) (hw : logWidth 8 (sizeR2 inst) ≤ w)
    (x : Data 36) (hL : HasLayout inst x) :
    let P := pMaxR2 inst.p₁ inst.p₂
    let B := 2 * P * P
    ∃ y, ExecWithin w zeroAddCode x y (7 * (B + 1) + 5) ∧
      PreservesLow x y ∧
      y.regs rWg = x.regs rWg ∧ y.regs rVg = x.regs rVg ∧
      (∀ addr, addr < addBase inst.n P ∨ remBase inst.n P ≤ addr → y.mem addr = x.mem addr) ∧
      HoldsAddDP inst.n P [] y.mem := by
  dsimp only
  set P := pMaxR2 inst.p₁ inst.p₂
  set B := 2 * P * P
  have hPP : B = 2 * (P * P) := by dsimp [B]; ring
  rw [sizeR2_eq] at hw
  have hF := fits_valBound hw
  obtain ⟨_, _, _, _, _, _, hFadd, _⟩ := fits_blocks hw
  let Inv (k : ℕ) (d : Data 36) : Prop :=
    PreservesLow x d ∧ d.regs rWg = x.regs rWg ∧ d.regs rVg = x.regs rVg ∧
    d.regs rT1 = 0 ∧ d.regs rStop = B + 1 ∧
    (∀ addr, addr < addBase inst.n P ∨ remBase inst.n P ≤ addr → d.mem addr = x.mem addr) ∧
    (∀ u < k, d.mem (addBase inst.n P + u) = 0)
  have hbody : ∀ d, Inv (d.regs rI) d → d.regs rI < B + 1 →
      ∃ z, ExecWithin w (ram[ rAddr ← rAddB + rI; *rAddr ← rT1; rI ← rI + rOne ]) d z 5 ∧
        Inv (d.regs rI + 1) z ∧ z.regs rI = d.regs rI + 1 := by
    intro d hInv hk
    obtain ⟨hPL, hWg, hVg, hT1, hSt, hfr, hzero⟩ := hInv
    have hdL := hPL.hasLayout hL
    have hdAB : d.regs rAddB = addBase inst.n P := hdL.addB_eq
    refine WP.exists_execWithin ?_
    wram_exec * [hdL.one_eq, hdAB, hT1]
    refine ⟨⟨?_, by wram_simp * [hWg], by wram_simp * [hVg], by wram_simp * [hT1],
      by wram_simp * [hSt], ?_, ?_⟩, by wram_simp *⟩
    · repeat (first | exact hPL | apply PreservesLow.write_mem_right |
        apply PreservesLow.set_gt_right _ (by decide))
    · intro addr ha
      simp only [Data.set_mem, Data.write_mem]
      have hlt : addBase inst.n P + d.regs rI < remBase inst.n P :=
        addBase_add_lt_remBase (by dsimp only [B] at hk; omega)
      rw [Function.update_of_ne (by omega)]
      exact hfr addr ha
    · intro u hu
      simp only [Data.set_mem, Data.write_mem]
      by_cases hEq : u = d.regs rI
      · subst hEq; rw [Function.update_self]
      · rw [Function.update_of_ne (by omega)]; exact hzero u (by omega)
  refine WP.exists_execWithin ?_
  unfold zeroAddCode
  wram_exec * [hL.one_eq, show x.regs rB = B from hL.B_eq]
  let d₀ := ((x.set rI 0).set rT1 0).set rStop (B + 1)
  have hd0_I : d₀.regs rI = 0 := by dsimp only [d₀]; wram_simp *
  have hPL₀ : PreservesLow x d₀ := by
    dsimp only [d₀]
    repeat (first | exact PreservesLow.refl _ | apply PreservesLow.set_gt_right _ (by decide))
  have hinit : Inv 0 d₀ :=
    ⟨hPL₀, by wram_simp *, by wram_simp *, by wram_simp *, by wram_simp *,
      fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨y, hyExec, hyInv, _⟩ :=
    ExecWithin.loop_count Inv (fun _ h => h.2.2.2.2.1) hbody
      (by rw [hd0_I]; omega) (by rw [hd0_I]; exact hinit)
  refine WP.of_execWithin hyExec ?_
  obtain ⟨hPL, hWg, hVg, _, _, hfr, hzero⟩ := hyInv
  rw [hd0_I, Nat.sub_zero] at *
  exact ⟨by omega, hPL, hWg, hVg, hfr, fun u hu => by rw [dpAdd_nil]; exact hzero u (by omega)⟩

private lemma dpAddSetup_exec {w i a b c g used : ℕ} (inst : R2Instance)
    (hw : logWidth 8 (sizeR2 inst) ≤ w) (d : Data 36) (hdL : HasLayout inst d)
    (hi : i < pMaxR2 inst.p₁ inst.p₂ * (pMaxR2 inst.p₁ inst.p₂ + 1))
    (haP : a ≤ pMaxR2 inst.p₁ inst.p₂) (hused_le : used ≤ 2 * pMaxR2 inst.p₁ inst.p₂)
    (hc_le : c ≤ inst.n) (hi_reg : d.regs rI = i)
    (ha_m : d.mem (aBase inst.n (pMaxR2 inst.p₁ inst.p₂) + i) = a)
    (hb_m : d.mem (bBase inst.n (pMaxR2 inst.p₁ inst.p₂) + i) = b)
    (hc_m : d.mem (cBase inst.n (pMaxR2 inst.p₁ inst.p₂) + i) = c)
    (hg_m : d.mem (gBase inst.n (pMaxR2 inst.p₁ inst.p₂) + i) = g)
    (hu_m : d.mem (usedBase inst.n (pMaxR2 inst.p₁ inst.p₂) + a) = used) :
    let P := pMaxR2 inst.p₁ inst.p₂
    let take := min (c - g) (2 * P - used)
    ∃ u, ExecWithin w dpAddSetupCode d u 20 ∧
      PreservesLow d u ∧
      u.regs rWg = d.regs rWg ∧ u.regs rVg = d.regs rVg ∧ u.regs rI = i ∧
      u.regs rA = a ∧ u.regs rBv = b ∧ u.regs rCnt = take ∧
      u.mem = Function.update d.mem (usedBase inst.n P + a) (used + take) := by
  dsimp only
  set P := pMaxR2 inst.p₁ inst.p₂
  set take := min (c - g) (2 * P - used)
  rw [sizeR2_eq] at hw
  have hF := fits_valBound hw
  obtain ⟨_, hFa, hFb, hFc, hFg, hFu, _, _⟩ := fits_blocks hw
  have hK_exp : P * (P + 1) = P * P + P := by ring
  have hdAB : d.regs rAB = aBase inst.n P := hdL.aB_eq
  have hdBB : d.regs rBB = bBase inst.n P := hdL.bB_eq
  have hdCB : d.regs rCB = cBase inst.n P := hdL.cB_eq
  have hdGB : d.regs rGB = gBase inst.n P := hdL.gB_eq
  have hdUB : d.regs rUsedB = usedBase inst.n P := hdL.usedB_eq
  have hdP : d.regs rP = P := hdL.P_eq
  refine WP.exists_execWithin ?_
  unfold dpAddSetupCode
  wram_exec * [hdL.two_eq, hdP, hdAB, hdBB, hdCB, hdGB, hdUB, hi_reg,
    ha_m, hb_m, hc_m, hg_m, hu_m]
  · refine ⟨?_, by wram_simp *, by wram_simp *, by wram_simp * [hi_reg],
      by wram_simp *, by wram_simp *, by wram_simp *; dsimp only [take]; omega, ?_⟩
    · repeat (first | exact PreservesLow.refl _ | apply PreservesLow.write_mem_right |
        apply PreservesLow.set_gt_right _ (by decide))
    · simp only [Data.set_mem, Data.write_mem]
      congr 1; dsimp only [take]; omega
  · refine ⟨?_, by wram_simp *, by wram_simp *, by wram_simp * [hi_reg],
      by wram_simp *, by wram_simp *, by wram_simp *; dsimp only [take]; omega, ?_⟩
    · repeat (first | exact PreservesLow.refl _ | apply PreservesLow.write_mem_right |
        apply PreservesLow.set_gt_right _ (by decide))
    · simp only [Data.set_mem, Data.write_mem]
      congr 1; dsimp only [take]; omega

theorem dpAddRun_exec {w C : ℕ} (inst : R2Instance) (hw : logWidth 8 (sizeR2 inst) ≤ w)
    (hP : 1 ≤ pMaxR2 inst.p₁ inst.p₂)
    {ts : List JobType} (hvalid : ValidTypeList inst.p₁ inst.p₂ (pMaxR2 inst.p₁ inst.p₂) ts)
    (x : Data 36) (hL : HasLayout inst x)
    (hT : HoldsTypes inst.n (pMaxR2 inst.p₁ inst.p₂) ts x.mem)
    (hG : HoldsGreedy inst.n (pMaxR2 inst.p₁ inst.p₂) C ts x.mem) :
    let P := pMaxR2 inst.p₁ inst.p₂
    ∃ y, ExecWithin w dpAddRunCode x y (70 * (P + 1) ^ 4 + 100) ∧
      PreservesLow x y ∧
      y.regs rWg = x.regs rWg ∧ y.regs rVg = x.regs rVg ∧
      (∀ addr < usedBase inst.n P, y.mem addr = x.mem addr) ∧
      HoldsAddDP inst.n P (addItems P ts C) y.mem := by
  dsimp only
  set P := pMaxR2 inst.p₁ inst.p₂
  set K := P * (P + 1)
  set B := 2 * P * P
  set avail := greedyRemList ts C
  have hK : ts.length = K := hT.len_eq
  have hK_exp : K = P * P + P := by dsimp [K]; ring
  have hav_len : avail.length = ts.length := length_greedyRemList ts C
  have hab : ∀ t ∈ ts, 1 ≤ t.a ∧ t.a ≤ P := fun t ht =>
    ⟨(hvalid.type_bounds t ht).1, (hvalid.type_bounds t ht).2.1⟩
  have htot_cap : (capForwardAux ts avail (2 * P) (fun _ => 0)).sum ≤ B := by
    have h := sum_capForwardAux_le ts avail (2 * P) hab; dsimp only [B]; nlinarith
  have htot_val : ((addItems P ts C).map Prod.snd).sum ≤ 2 * P * P * P :=
    addItems_val_sum_le ts C hvalid.type_bounds
  rw [sizeR2_eq] at hw
  have hF := fits_valBound hw
  obtain ⟨_, hFa, hFb, hFc, hFg, hFu, _, _⟩ := fits_blocks hw
  refine WP.exists_execWithin ?_
  unfold dpAddRunCode
  wram_call (zeroUsed_exec inst (by rwa [sizeR2_eq]) x hL)
    with u₁ ⟨hu1PL, hu1Wg, hu1Vg, hu1fr, hu1z⟩
  wram_call (zeroAdd_exec inst (by rwa [sizeR2_eq]) u₁ (hu1PL.hasLayout hL))
    with u₂ ⟨hu2PL, hu2Wg, hu2Vg, hu2fr, hu2dp⟩
  have hu2_lo : ∀ addr < usedBase inst.n P, u₂.mem addr = x.mem addr := fun addr ha => by
    have hlt_a : addr < addBase inst.n P := lt_of_lt_of_le ha (usedBase_le_addBase inst.n P)
    rw [hu2fr addr (Or.inl hlt_a), hu1fr addr (Or.inl ha)]
  have hu2_used : ∀ a ≤ P, u₂.mem (usedBase inst.n P + a) = 0 := fun a ha => by
    rw [hu2fr _ (Or.inl (usedBase_add_lt_addBase ha))]; exact hu1z a ha
  wram_exec *
  let prefUsed (i : ℕ) : ℕ → ℕ :=
    capStepUsed (ts.take i) (avail.take i) (2 * P) (fun _ => 0)
  let prefCap (i : ℕ) : List ℕ :=
    capForwardAux (ts.take i) (avail.take i) (2 * P) (fun _ => 0)
  let prefItems (i : ℕ) : List (ℕ × ℕ) := expandCap (ts.take i) (prefCap i)
  let remSum (i : ℕ) : ℕ :=
    (capForwardAux (ts.drop i) (avail.drop i) (2 * P) (prefUsed i)).sum
  let Inv (d : Data 36) : Prop :=
    PreservesLow x d ∧ d.regs rWg = x.regs rWg ∧ d.regs rVg = x.regs rVg ∧
    d.regs rI ≤ K ∧
    (∀ addr < usedBase inst.n P, d.mem addr = x.mem addr) ∧
    (∀ a ≤ P, d.mem (usedBase inst.n P + a) = prefUsed (d.regs rI) a) ∧
    HoldsAddDP inst.n P (prefItems (d.regs rI)) d.mem
  let pot (d : Data 36) : ℕ :=
    (K - d.regs rI) * 30 + remSum (d.regs rI) * (14 * B + 23)
  have hbody : ∀ d, Inv d → (Cond.lt rI rK).Holds d →
      ∃ z T, ExecWithin w dpAddOuterBody d z T ∧ Inv z ∧ T + 2 + pot z ≤ pot d := by
    intro d hInv hc
    obtain ⟨hPL, hWg, hVg, hi_le, hfr, hused_m, hdp⟩ := hInv
    have hdL := hPL.hasLayout hL
    have hi : d.regs rI < K := by simpa only [Cond.holds_lt, hdL.K_eq] using hc
    set i := d.regs rI
    have hi_def : d.regs rI = i := rfl
    have hi_lt : i < ts.length := hK.symm ▸ hi
    have hT_d : HoldsTypes inst.n P ts d.mem :=
      holdsTypes_of_mem_eq_lt_gBase hT fun a ha =>
        hfr a (lt_of_lt_of_le ha (gBase_le_usedBase inst.n P))
    have hG_d : HoldsGreedy inst.n P C ts d.mem :=
      holdsGreedy_of_mem_eq_lt_usedBase hK hG hfr
    have ha_m : d.mem (aBase inst.n P + i) = ts[i].a := hT_d.a_eq i hi_lt
    have hb_m : d.mem (bBase inst.n P + i) = ts[i].b := hT_d.b_eq i hi_lt
    have hc_m : d.mem (cBase inst.n P + i) = ts[i].c := hT_d.c_eq i hi_lt
    have hg_m : d.mem (gBase inst.n P + i) = greedyVec ts C ⟨i, hi_lt⟩ := hG_d i hi_lt
    have htb := hvalid.type_bounds ts[i] (List.getElem_mem hi_lt)
    have hu_m : d.mem (usedBase inst.n P + ts[i].a) = prefUsed i ts[i].a :=
      hused_m ts[i].a htb.2.1
    have hused_le : prefUsed i ts[i].a ≤ 2 * P :=
      capStepUsed_le _ _ (2 * P) (fun _ => 0) (fun _ => Nat.zero_le _) ts[i].a
    have htc_le : ts[i].c ≤ inst.n := sum_type_counts_le_n hvalid ⟨i, hi_lt⟩
    have hav_i : avail[i]'(by omega) = ts[i].c - greedyVec ts C ⟨i, hi_lt⟩ :=
      greedyRemList_getElem ts C i (by rw [length_greedyRemList]; exact hi_lt)
    set av := ts[i].c - greedyVec ts C ⟨i, hi_lt⟩
    set take := min av (2 * P - prefUsed i ts[i].a)
    have hlen_ti : (avail.take i).length = (ts.take i).length := by
      simp [List.length_take, hav_len]
    have hnext_used : prefUsed (i + 1) =
        Function.update (prefUsed i) ts[i].a (prefUsed i ts[i].a + take) := by
      dsimp only [prefUsed]
      rw [list_take_succ_eq ts hi_lt, list_take_succ_eq avail (by omega),
        capStepUsed_append _ _ _ _ hlen_ti, hav_i, capStepUsed_cons, capStepUsed_nil_left]
    have hnext_items :
        prefItems (i + 1) = prefItems i ++ List.replicate take (ts[i].a, ts[i].b) := by
      dsimp only [prefItems, prefCap]
      rw [list_take_succ_eq ts hi_lt, list_take_succ_eq avail (by omega),
        capForwardAux_append _ _ _ _ hlen_ti, hav_i]
      have hlen_c : (capForwardAux (ts.take i) (avail.take i) (2 * P) (fun _ => 0)).length =
          (ts.take i).length := length_capForwardAux _ _ _ _ hlen_ti
      rw [expandCap_append _ _ _ _ hlen_c, capForwardAux_cons, capForwardAux_nil_left,
        expandCap_cons, expandCap_nil_left, List.append_nil]
    have hrem_step : remSum i = take + remSum (i + 1) := by
      dsimp only [remSum]
      have hav_lt : i < avail.length := by omega
      rw [List.drop_eq_getElem_cons hi_lt, List.drop_eq_getElem_cons hav_lt, hav_i,
        capForwardAux_cons, List.sum_cons, hnext_used]
    have hval_le_next : ((prefItems i ++ List.replicate take (ts[i].a, ts[i].b)).map Prod.snd).sum ≤
        2 * P * P * P := by
      rw [← hnext_items]
      have hsub : List.Sublist (prefItems (i + 1)) (addItems P ts C) := by
        have hlen_ti1 : (avail.take (i + 1)).length = (ts.take (i + 1)).length := by
          simp [List.length_take, hav_len]
        have hlen_c1 : (prefCap (i + 1)).length = (ts.take (i + 1)).length :=
          length_capForwardAux _ _ _ _ hlen_ti1
        have hfull : addItems P ts C =
            prefItems (i + 1) ++ expandCap (ts.drop (i + 1))
              (capForwardAux (ts.drop (i + 1)) (avail.drop (i + 1)) (2 * P)
                (prefUsed (i + 1))) := by
          rw [addItems_eq]
          change expandCap ts (capForwardAux ts avail (2 * P) (fun _ => 0)) = _
          conv_lhs =>
            rw [← List.take_append_drop (i + 1) ts, ← List.take_append_drop (i + 1) avail]
          rw [capForwardAux_append _ _ _ _ hlen_ti1, expandCap_append _ _ _ _ hlen_c1]
        rw [hfull]; exact List.sublist_append_left _ _
      exact (sublist_sum_le_nat (hsub.map Prod.snd)).trans htot_val
    rw [exists_comm]
    refine ⟨take * (14 * B + 23) + 27, WP.exists_execWithin ?_⟩
    unfold dpAddOuterBody
    have htake_le_2P : take ≤ 2 * P := by dsimp only [take]; omega
    wram_call (dpAddSetup_exec inst (by rwa [sizeR2_eq]) d hdL hi htb.2.1 hused_le htc_le hi_def
        ha_m hb_m hc_m hg_m hu_m) with u ⟨huPL, huWg, huVg, huI, huA, huB, huCnt, humem⟩
    change u.mem = Function.update d.mem (usedBase inst.n P + ts[i].a) (prefUsed i ts[i].a + take)
      at humem
    wram_call (dpAddRepeat_exec inst (by rwa [sizeR2_eq]) hP htb.1 htb.2.1 htb.2.2 htake_le_2P
        (prefItems i) hval_le_next u (huPL.hasLayout hdL) huA huB huCnt (fun u' hu' => by
          rw [humem]
          have hlt_a : usedBase inst.n P + ts[i].a < addBase inst.n P :=
            usedBase_add_lt_addBase htb.2.1
          dsimp only [P] at hlt_a ⊢
          rw [Function.update_of_ne (by omega)]
          exact hdp u' hu')) with v ⟨hvPL, hvWg, hvVg, hvI, hvfr, hvdp⟩
    have hvL : HasLayout inst v := hvPL.hasLayout (huPL.hasLayout hdL)
    wram_exec * [hvL.one_eq, hvI.trans huI]
    refine ⟨by dsimp only [B, P] at *; omega,
      ⟨hPL.trans (huPL.trans (hvPL.set_gt_right (by decide) _)),
        by wram_simp * [hvWg, huWg, hWg], by wram_simp * [hvVg, huVg, hVg],
        by wram_simp *; omega, ?_, ?_, ?_⟩, ?_⟩
    · intro addr ha
      simp only [Data.set_mem]
      have hlt_a : addr < addBase inst.n P := lt_of_lt_of_le ha (usedBase_le_addBase inst.n P)
      rw [hvfr addr (Or.inl hlt_a), humem, Function.update_of_ne (by omega)]
      exact hfr addr ha
    · intro a haP
      wram_simp *
      have hlt_a : usedBase inst.n P + a < addBase inst.n P := usedBase_add_lt_addBase haP
      rw [hvfr _ (Or.inl hlt_a), humem, hnext_used]
      by_cases hEq : a = ts[i].a
      · subst hEq; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne hEq]
        exact hused_m a haP
    · wram_simp * [hnext_items]; exact hvdp
    · dsimp only [pot]; wram_simp *
      have hsubK : K - i = (K - (i + 1)) + 1 := by omega
      rw [hrem_step, Nat.add_mul, hsubK, Nat.add_mul]
      omega
  let d₀ := u₂.set rI 0
  have hinit : Inv d₀ :=
    ⟨hu1PL.trans (hu2PL.set_gt_right (by decide) 0),
      by wram_simp * [hu2Wg, hu1Wg], by wram_simp * [hu2Vg, hu1Vg],
      by simp [d₀], hu2_lo, fun a ha => by simpa [d₀, prefUsed, capStepUsed] using hu2_used a ha,
      by simpa [d₀, prefItems, prefCap, capForwardAux_nil_left, expandCap_nil_left] using hu2dp⟩
  obtain ⟨y, hyExec, hyInv, hstop⟩ :=
    ExecWithin.loop_potential Inv pot hbody hinit
  refine WP.of_execWithin hyExec ?_
  obtain ⟨hPL, hWg, hVg, hi_le, hfr, _, hdp⟩ := hyInv
  have hiK : y.regs rI = K := by
    have hKeq : pMaxR2 inst.p₁ inst.p₂ * (pMaxR2 inst.p₁ inst.p₂ + 1) = K := rfl
    simp only [Cond.holds_lt, (hPL.hasLayout hL).K_eq, hKeq] at hstop; omega
  have hpot0 : pot d₀ ≤ 30 * K + B * (14 * B + 23) := by
    dsimp only [pot, remSum, prefUsed]
    simp only [d₀, Data.set_regs_self, Nat.sub_zero, List.drop_zero, List.take_zero, capStepUsed]
    have h1 : (capForwardAux ts avail (2 * P) (fun _ => 0)).sum * (14 * B + 23) ≤
        B * (14 * B + 23) := Nat.mul_le_mul_right _ htot_cap
    omega
  have htime_le : 7 * (P + 1) + 4 + (7 * (B + 1) + 5) + 3 + pot d₀ ≤
      70 * (P + 1) ^ 4 + 100 := by
    have hB_eq : B = 2 * P * P := rfl
    have hK_eq : K = P * (P + 1) := rfl
    have hpow : (P + 1) ^ 4 = (P + 1) * (P + 1) * ((P + 1) * (P + 1)) := by ring
    nlinarith
  refine ⟨by dsimp only [B, P] at htime_le ⊢; omega, hPL, hWg, hVg, hfr, ?_⟩
  have hdp' : HoldsAddDP inst.n P (prefItems K) y.mem := hiK ▸ hdp
  have htsK : ts.take K = ts := List.take_of_length_le (by omega)
  have havK : avail.take K = avail := List.take_of_length_le (by omega)
  rw [addItems_eq]
  simpa [prefItems, prefCap, htsK, havK, avail] using hdp'

end Papers.arxiv_2602_06514
