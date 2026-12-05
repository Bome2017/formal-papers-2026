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

public import Papers.arxiv_2608_07272.CyclicDecompSpec
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Completeness Specification for Subgroup and Coset Extension

This module proves mixed-radix `Fin.snoc` lemmas and `extendHAndCosetsProg_complete`, showing that
`extendHAndCosetsProg` faithfully extends `PartialDecompLoaded` from `H_t` to `H_{t+1}` and
rebuilds the coset partition of `P / H_{t+1}` in `O(|P|)` time.

## Main results

* `Papers.arxiv_2608_07272.sylowLoaded_card`: `SylowLoaded base e q s` implies
  `Nat.card (torsionSubgroup α q) = q`.
* `Papers.arxiv_2608_07272.extendHAndCosetsProg_complete`: exact specification of
  `extendHAndCosetsProg` preserving `TableLoaded` and advancing `PartialDecompLoaded`.
-/

public section

namespace Papers.arxiv_2608_07272

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Cardinality from `SylowLoaded` and Mixed-Radix `Fin.snoc` Helpers -/

/-- `SylowLoaded base e q s` witnesses a bijection between `torsionSubgroup α q` and `Fin q`. -/
theorem sylowLoaded_card {n base q : ℕ} {α : Type} [AddCommGroup α] {e : α ≃ Fin n}
    {s : Memory.State} (hSyl : SylowLoaded base e q s) :
    Nat.card (torsionSubgroup α q) = q := by
  let f : torsionSubgroup α q → Fin q := fun y =>
    ⟨s.mem (idxInPBase base n + (e y.1).1), (hSyl.2.2.1 y).1⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro y₁ y₂ heq
      have hval : s.mem (idxInPBase base n + (e y₁.1).1) =
          s.mem (idxInPBase base n + (e y₂.1).1) := congrArg Fin.val heq
      have h1 := (hSyl.2.2.1 y₁).2
      have h2 := (hSyl.2.2.1 y₂).2
      rw [hval] at h1
      exact Subtype.ext (e.injective (Fin.ext (h1.symm.trans h2)))
    · intro i
      obtain ⟨y, hy⟩ := hSyl.2.1 i.1 i.2
      refine ⟨y, Fin.ext ?_⟩
      dsimp only [f]
      rw [← hy, hSyl.2.2.2 i.1 i.2]
  rw [Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem prefixProd_snoc_eq {t : ℕ} (d : Fin t → ℕ) (dLast : ℕ) :
    ∀ m, m ≤ t → prefixProd (Fin.snoc (α := fun _ => ℕ) d dLast) m = prefixProd d m := by
  intro m hm
  induction m with
  | zero => rw [prefixProd_zero, prefixProd_zero]
  | succ k ih =>
    rw [prefixProd_succ (Fin.snoc (α := fun _ => ℕ) d dLast) (by omega),
      prefixProd_succ d (by omega), ih (by omega)]
    have hsnoc : Fin.snoc (α := fun _ => ℕ) d dLast ⟨k, by omega⟩ = d ⟨k, by omega⟩ := by
      have : (⟨k, by omega⟩ : Fin (t + 1)) = (⟨k, by omega⟩ : Fin t).castSucc := rfl
      rw [this, Fin.snoc_castSucc]
    rw [hsnoc]

private theorem stride_snoc_castSucc {t : ℕ} (d : Fin t → ℕ) (dLast : ℕ) (i : Fin t) :
    stride (Fin.snoc (α := fun _ => ℕ) d dLast) i.castSucc = stride d i := by
  rw [stride_eq_prefixProd, stride_eq_prefixProd]
  exact prefixProd_snoc_eq d dLast i.1 (le_of_lt i.2)

private theorem stride_snoc_last {t : ℕ} (d : Fin t → ℕ) (dLast : ℕ) :
    stride (Fin.snoc (α := fun _ => ℕ) d dLast) (Fin.last t) = ∏ i : Fin t, d i := by
  rw [stride_eq_prefixProd, Fin.val_last, prefixProd_snoc_eq d dLast t le_rfl, prefixProd_full]

private theorem prod_snoc {t : ℕ} (d : Fin t → ℕ) (dLast : ℕ) :
    ∏ j : Fin (t + 1), Fin.snoc (α := fun _ => ℕ) d dLast j = (∏ i : Fin t, d i) * dLast := by
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private theorem pow_snoc_fun {t : ℕ} (p : ℕ) (exp : Fin t → ℕ) (at_exp : ℕ) :
    (fun j : Fin (t + 1) => p ^ Fin.snoc (α := fun _ => ℕ) exp at_exp j) =
      Fin.snoc (α := fun _ => ℕ) (fun i => p ^ exp i) (p ^ at_exp) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc]

private theorem stride_mul_dvd_prod {t : ℕ} (d : Fin t → ℕ) (i : Fin t) :
    stride d i * d i ∣ ∏ j : Fin t, d j := by
  rw [stride_eq_prefixProd, ← prefixProd_full]
  have hstep : prefixProd d i.1 * d i = prefixProd d (i.1 + 1) := by
    rw [prefixProd_succ d i.2]
  rw [hstep]
  have hdvd : ∀ m, i.1 + 1 ≤ m → m ≤ t → prefixProd d (i.1 + 1) ∣ prefixProd d m := by
    intro m h1 h2
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = i.1
      · subst hk; exact dvd_refl _
      · conv_rhs => rw [prefixProd_succ d (by omega)]
        exact dvd_mul_of_dvd_left (ih (by omega) (by omega)) _
  exact hdvd t (by omega) le_rfl

private def snocTuple {t : ℕ} {d : Fin t → ℕ} {dLast : ℕ}
    (c : TupleGroup d) (sIdx : ℕ) : TupleGroup (Fin.snoc (α := fun _ => ℕ) d dLast) :=
  fun j => Fin.lastCases
    (motive := fun j => ZMod (Fin.snoc (α := fun _ => ℕ) d dLast j))
    (sIdx : ZMod (Fin.snoc (α := fun _ => ℕ) d dLast (Fin.last t)))
    (fun i => ((c i).val : ZMod (Fin.snoc (α := fun _ => ℕ) d dLast i.castSucc))) j

private theorem snocTuple_last_val {t : ℕ} {d : Fin t → ℕ} {dLast : ℕ} (hdL : 0 < dLast)
    (c : TupleGroup d) {sIdx : ℕ} (hs : sIdx < dLast) :
    (snocTuple (dLast := dLast) c sIdx (Fin.last t)).val = sIdx := by
  have : NeZero (Fin.snoc (α := fun _ => ℕ) d dLast (Fin.last t)) := by
    rw [Fin.snoc_last]; exact ⟨hdL.ne'⟩
  simp only [snocTuple, Fin.lastCases_last, ZMod.val_natCast, Fin.snoc_last,
    Nat.mod_eq_of_lt hs]

private theorem snocTuple_castSucc_val {t : ℕ} {d : Fin t → ℕ} {dLast : ℕ}
    (hd : ∀ i, 0 < d i) (c : TupleGroup d) (sIdx : ℕ) (i : Fin t) :
    (snocTuple (dLast := dLast) c sIdx i.castSucc).val = (c i).val := by
  have hne : NeZero (d i) := ⟨(hd i).ne'⟩
  have hne' : NeZero (Fin.snoc (α := fun _ => ℕ) d dLast i.castSucc) := by
    rw [Fin.snoc_castSucc]; exact hne
  have hlt : (c i).val < Fin.snoc (α := fun _ => ℕ) d dLast i.castSucc := by
    rw [Fin.snoc_castSucc]; exact ZMod.val_lt (c i)
  simp only [snocTuple, Fin.lastCases_castSucc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private theorem evalSpan_snocTuple {P : Type*} [AddCommGroup P] {t : ℕ}
    {d : Fin t → ℕ} {dLast : ℕ} (hd : ∀ i, 0 < d i) (hdL : 0 < dLast)
    (g : Fin t → P) (gLast : P) (c : TupleGroup d) {sIdx : ℕ} (hs : sIdx < dLast) :
    evalSpan (d := Fin.snoc (α := fun _ => ℕ) d dLast) (Fin.snoc g gLast)
      (snocTuple (dLast := dLast) c sIdx) =
      evalSpan (d := d) g c + sIdx • gLast := by
  rw [evalSpan_snoc hd g gLast, snocTuple_last_val hdL c hs]
  congr 1
  congr 1
  funext i
  have : NeZero (d i) := ⟨(hd i).ne'⟩
  rw [snocTuple_castSucc_val hd c sIdx i, ZMod.natCast_zmod_val]

private theorem mixedRadixTuple_snoc_eq {t : ℕ} {d : Fin t → ℕ} {dLast : ℕ}
    (hd : ∀ i, 0 < d i) {sIdx r : ℕ}
    (hs : sIdx < dLast) (hr : r < ∏ i : Fin t, d i) :
    mixedRadixTuple (Fin.snoc (α := fun _ => ℕ) d dLast) (sIdx * (∏ i : Fin t, d i) + r) =
      snocTuple (dLast := dLast) (mixedRadixTuple d r) sIdx := by
  have hprod_pos : 0 < ∏ i : Fin t, d i := Finset.prod_pos fun i _ => hd i
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [mixedRadixTuple_apply, stride_snoc_last]
    have hdiv : (sIdx * (∏ i : Fin t, d i) + r) / (∏ i : Fin t, d i) = sIdx := by
      rw [mul_comm sIdx, Nat.mul_add_div hprod_pos, Nat.div_eq_of_lt hr, add_zero]
    simp only [snocTuple, Fin.lastCases_last, Fin.snoc_last, hdiv, Nat.mod_eq_of_lt hs]
  · rw [mixedRadixTuple_apply, stride_snoc_castSucc]
    simp only [snocTuple, Fin.lastCases_castSucc]
    obtain ⟨m, hm⟩ := stride_mul_dvd_prod d i
    have hsi_pos : 0 < stride d i := stride_pos hd i
    have hdiv : (sIdx * (∏ k : Fin t, d k) + r) / stride d i =
        sIdx * d i * m + r / stride d i := by
      have hmul : sIdx * (∏ k : Fin t, d k) = stride d i * (sIdx * d i * m) := by
        rw [hm]; ring
      rw [hmul, Nat.mul_add_div hsi_pos]
    have hmod : (sIdx * d i * m + r / stride d i) % d i = (r / stride d i) % d i := by
      have hmul : sIdx * d i * m = d i * (sIdx * m) := by ring
      rw [hmul, Nat.mul_add_mod]
    have hval : (mixedRadixTuple d r i).val = (r / stride d i) % d i := by
      have : NeZero (d i) := ⟨(hd i).ne'⟩
      rw [mixedRadixTuple_apply, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (hd i))]
    have hsnoc_eq : Fin.snoc (α := fun _ => ℕ) d dLast i.castSucc = d i := Fin.snoc_castSucc ..
    rw [hdiv, hval]
    congr 1
    rw [hsnoc_eq, hmod]

private theorem mixedRadixRank_snocTuple {t : ℕ} {d : Fin t → ℕ} {dLast : ℕ}
    (hd : ∀ i, 0 < d i) (hdL : 0 < dLast) (c : TupleGroup d) {sIdx : ℕ} (hs : sIdx < dLast) :
    mixedRadixRank (Fin.snoc (α := fun _ => ℕ) d dLast) (snocTuple (dLast := dLast) c sIdx) =
      sIdx * (∏ i : Fin t, d i) + mixedRadixRank d c := by
  have hd' : ∀ j : Fin (t + 1), 0 < Fin.snoc (α := fun _ => ℕ) d dLast j :=
    fun j => Fin.lastCases (by simpa [Fin.snoc_last] using hdL)
      (fun i => by simpa [Fin.snoc_castSucc] using hd i) j
  have hr_lt : mixedRadixRank d c < ∏ i : Fin t, d i := mixedRadixRank_lt hd c
  have htot_lt : sIdx * (∏ i : Fin t, d i) + mixedRadixRank d c <
      ∏ j : Fin (t + 1), Fin.snoc (α := fun _ => ℕ) d dLast j := by
    rw [prod_snoc]
    have h1 : (sIdx + 1) * (∏ i : Fin t, d i) ≤ dLast * (∏ i : Fin t, d i) :=
      Nat.mul_le_mul_right _ hs
    have h2 : (sIdx + 1) * (∏ i : Fin t, d i) = sIdx * (∏ i : Fin t, d i) + ∏ i : Fin t, d i := by
      ring
    have h3 : dLast * (∏ i : Fin t, d i) = (∏ i : Fin t, d i) * dLast := mul_comm _ _
    omega
  conv_lhs => rw [← mixedRadixTuple_mixedRadixRank hd c]
  rw [← mixedRadixTuple_snoc_eq hd hs hr_lt,
    mixedRadixRank_mixedRadixTuple hd' htot_lt]

private theorem mixedRadixRank_snoc_decomp {t : ℕ} {d : Fin t → ℕ} {dLast : ℕ}
    (hd : ∀ i, 0 < d i) (hdL : 0 < dLast)
    (c : TupleGroup (Fin.snoc (α := fun _ => ℕ) d dLast)) :
    let cPre : TupleGroup d := fun i => ((c i.castSucc).val : ZMod (d i))
    c = snocTuple (dLast := dLast) cPre (c (Fin.last t)).val := by
  intro cPre
  funext j
  have : ∀ i, NeZero (d i) := fun i => ⟨(hd i).ne'⟩
  have hneL : NeZero (Fin.snoc (α := fun _ => ℕ) d dLast (Fin.last t)) := by
    rw [Fin.snoc_last]; exact ⟨hdL.ne'⟩
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [snocTuple, Fin.lastCases_last]
    exact (ZMod.natCast_zmod_val (c (Fin.last t))).symm
  · have hneI : NeZero (Fin.snoc (α := fun _ => ℕ) d dLast i.castSucc) := by
      rw [Fin.snoc_castSucc]; exact this i
    simp only [snocTuple, Fin.lastCases_castSucc, cPre]
    have hlt : (c i.castSucc).val < d i := by
      have h := ZMod.val_lt (c i.castSucc)
      simpa only [Fin.snoc_castSucc] using h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val]

/-! ### Dependent Transport Helpers Across `d₁ = d₂`, `g₁ = g₂` -/

private theorem evalSpan_injective_congr {P : Type*} [AddCommGroup P] {k : ℕ}
    {d₁ d₂ : Fin k → ℕ} {g₁ g₂ : Fin k → P} (hd : d₁ = d₂) (hg : g₁ = g₂)
    (hinj : Function.Injective (evalSpan (d := d₁) g₁)) :
    Function.Injective (evalSpan (d := d₂) g₂) := by
  subst hd; subst hg; exact hinj

private theorem exists_evalSpan_congr {P : Type*} [AddCommGroup P] {k : ℕ}
    {d₁ d₂ : Fin k → ℕ} {g₁ g₂ : Fin k → P} (hd : d₁ = d₂) (hg : g₁ = g₂) (y : P) :
    (∃ c : TupleGroup d₁, evalSpan (d := d₁) g₁ c = y) ↔
      (∃ c : TupleGroup d₂, evalSpan (d := d₂) g₂ c = y) := by
  subst hd; subst hg; exact Iff.rfl

private theorem elemOfH_congr {n base k : ℕ} {α : Type} [AddCommGroup α] (e : α ≃ Fin n)
    {q : ℕ} {d₁ d₂ : Fin k → ℕ} {g₁ g₂ : Fin k → torsionSubgroup α q}
    (hd : d₁ = d₂) (hg : g₁ = g₂) {s : Memory.State}
    (h : ∀ r < ∏ j : Fin k, d₂ j,
      s.mem (elemOfHBase base n + r) = (e (evalSpan (d := d₂) g₂ (mixedRadixTuple d₂ r)).1).1) :
    ∀ r < ∏ j : Fin k, d₁ j,
      s.mem (elemOfHBase base n + r) = (e (evalSpan (d := d₁) g₁ (mixedRadixTuple d₁ r)).1).1 := by
  subst hd; subst hg; exact h

private theorem hRank_congr {n base k : ℕ} {α : Type} [AddCommGroup α] (e : α ≃ Fin n)
    {q : ℕ} {d₁ d₂ : Fin k → ℕ} {g₁ g₂ : Fin k → torsionSubgroup α q}
    (hd : d₁ = d₂) (hg : g₁ = g₂) {s : Memory.State}
    (h : ∀ c : TupleGroup d₂,
      s.mem (hRankBase base n + s.mem (idxInPBase base n + (e (evalSpan (d := d₂) g₂ c).1).1)) =
        mixedRadixRank d₂ c) :
    ∀ c : TupleGroup d₁,
      s.mem (hRankBase base n + s.mem (idxInPBase base n + (e (evalSpan (d := d₁) g₁ c).1).1)) =
        mixedRadixRank d₁ c := by
  subst hd; subst hg; exact h

theorem sylowLoaded_of_preserves {n base q : ℕ} {α : Type} [AddCommGroup α]
    {e : α ≃ Fin n} {s s' : Memory.State} (hSyl : SylowLoaded base e q s)
    (hq : q ≤ n) (hpres : ∀ a, a < elemOfHBase base n → s'.mem a = s.mem a) :
    SylowLoaded base e q s' := by
  rcases hSyl with ⟨h1, h2, h3, h4⟩
  have hp_inP : ∀ i < n, s'.mem (inPBase base n + i) = s.mem (inPBase base n + i) := fun i hi =>
    hpres _ (by grind)
  have hp_elem : ∀ i < q, s'.mem (elemOfPBase base n + i) = s.mem (elemOfPBase base n + i) :=
    fun i hi => hpres _ (by grind)
  have hp_idx : ∀ i < n, s'.mem (idxInPBase base n + i) = s.mem (idxInPBase base n + i) :=
    fun i hi => hpres _ (by grind)
  refine ⟨fun x => by rw [hp_inP _ (e x).2]; exact h1 x,
    fun i hi => by rw [hp_elem i hi]; exact h2 i hi,
    fun y => by rw [hp_idx _ (e y.1).2, hp_elem _ (h3 y).1]; exact h3 y,
    fun i hi => by
      obtain ⟨y, hy⟩ := h2 i hi
      rw [hp_elem i hi, hy, hp_idx _ (e y.1).2, ← hy]; exact h4 i hi⟩

/-! ### Phase A: Subgroup Extension (`extendHOuterStep` + `extendHInnerStep`) -/

private theorem extendHOuter_complete
    {n base p e_exp t_len : ℕ} {A : Fin n → Fin n → Fin n} {α : Type} [AddCommGroup α]
    (e : α ≃ Fin n) (hA : ∀ x y : α, A (e x) (e y) = e (x + y))
    (hbase : 2 + n * n ≤ base) (hq_le : p ^ e_exp ≤ n)
    {d : Fin t_len → ℕ} {bestOrd : ℕ}
    (hd_pos : ∀ i, 0 < d i) (hbest_pos : 0 < bestOrd)
    (hhSize'_le_q : (∏ i : Fin t_len, d i) * bestOrd ≤ p ^ e_exp)
    {g : Fin t_len → torsionSubgroup α (p ^ e_exp)} {g_new : torsionSubgroup α (p ^ e_exp)}
    (hd'_inj : Function.Injective
      (evalSpan (d := Fin.snoc (α := fun _ => ℕ) d bestOrd) (Fin.snoc g g_new)))
    {s1 : Memory.State} (hL1 : TableLoaded A s1) (hSyl1 : SylowLoaded base e (p ^ e_exp) s1)
    (helemH1 : ∀ r < ∏ i : Fin t_len, d i,
      s1.mem (elemOfHBase base n + r) = (e (evalSpan (d := d) g (mixedRadixTuple d r)).1).1)
    (hhRank1 : ∀ c : TupleGroup d,
      s1.mem (hRankBase base n + s1.mem (idxInPBase base n + (e (evalSpan (d := d) g c).1).1)) =
        mixedRadixRank d c) :
    let q := p ^ e_exp
    let hSize := ∏ i : Fin t_len, d i
    let d' := Fin.snoc (α := fun _ => ℕ) d bestOrd
    let prog := iterate extendHOuterStep
      (((base, n), (q, hSize)), (bestOrd, (e g_new.1).1)) (bestOrd - 1) (1, (1, (e g_new.1).1))
    let s2 := (Memory.spec 0).clientState s1 prog
    ((Memory.spec 0).clientResult s1 prog).2.1 = 1 ∧
    (∀ a, a < elemOfHBase base n ∨ cosetIDBase base n ≤ a → s2.mem a = s1.mem a) ∧
    (∀ r < hSize * bestOrd,
      s2.mem (elemOfHBase base n + r) =
        (e (evalSpan (d := d') (Fin.snoc g g_new) (mixedRadixTuple d' r)).1).1) ∧
    (∀ c' : TupleGroup d',
      s2.mem (hRankBase base n +
        s2.mem (idxInPBase base n + (e (evalSpan (d := d') (Fin.snoc g g_new) c').1).1)) =
        mixedRadixRank d' c') := by
  let q := p ^ e_exp
  let hSize := ∏ i : Fin t_len, d i
  let d' := Fin.snoc (α := fun _ => ℕ) d bestOrd
  have hhSize_pos : 1 ≤ hSize := Finset.prod_pos fun i _ => hd_pos i
  have hhSize_le_q : hSize ≤ q := le_trans (Nat.le_mul_of_pos_right _ hbest_pos) hhSize'_le_q
  let InvOut (rem : ℕ) (st : ℕ × (ℕ × ℕ)) (u : Memory.State) : Prop :=
    st.1 + rem = bestOrd ∧ 1 ≤ st.1 ∧ st.2.1 = 1 ∧
    (st.1 < bestOrd → st.2.2 = (e (st.1 • g_new).1).1) ∧
    (∀ a, a < elemOfHBase base n ∨ cosetIDBase base n ≤ a → u.mem a = s1.mem a) ∧
    (∀ s' < st.1, ∀ r < hSize,
      u.mem (elemOfHBase base n + (s' * hSize + r)) =
        (e (evalSpan (d := d') (Fin.snoc g g_new) (mixedRadixTuple d' (s' * hSize + r))).1).1) ∧
    (∀ c' : TupleGroup d', (c' (Fin.last t_len)).val < st.1 →
      u.mem (hRankBase base n +
        s1.mem (idxInPBase base n + (e (evalSpan (d := d') (Fin.snoc g g_new) c').1).1)) =
        mixedRadixRank d' c')
  have hstepOut : ∀ rem st u, InvOut (rem + 1) st u →
      InvOut rem ((Memory.spec 0).clientResult u
        (extendHOuterStep ((((base, n), (q, hSize)), (bestOrd, (e g_new.1).1)), st)))
        ((Memory.spec 0).clientState u
          (extendHOuterStep ((((base, n), (q, hSize)), (bestOrd, (e g_new.1).1)), st))) := by
    rintro rem ⟨sIdx, ok, cur⟩ u ⟨hsum, hs1, hok, hcur, hpres_u, helemH, hhRank⟩
    dsimp only at hsum hs1 hok hcur hpres_u helemH hhRank ⊢
    have hsIdx_lt : sIdx < bestOrd := by omega
    have hcur_eq : cur = (e (sIdx • g_new).1).1 := hcur hsIdx_lt
    have hLu : TableLoaded A u :=
      tableLoaded_of_preserves hL1 fun a ha =>
        hpres_u a (Or.inl (by grind))
    subst hok
    have hc_out : 1 = 1 ∧ 1 ≤ sIdx ∧ sIdx < bestOrd ∧ cur < n ∧ (e g_new.1).1 < n :=
      ⟨rfl, hs1, hsIdx_lt, by rw [hcur_eq]; exact (e _).2, (e g_new.1).2⟩
    have hout := extendHOuterStep_of_ok (base := base) (q := q) (hSize := hSize) (u := u) hc_out
    rw [hout.1, hout.2]
    let InvIn (remR : ℕ) (stR : ℕ × ℕ) (v : Memory.State) : Prop :=
      stR.1 + remR = hSize ∧ stR.2 = 1 ∧
      (∀ a, a < elemOfHBase base n ∨ cosetIDBase base n ≤ a → v.mem a = s1.mem a) ∧
      (∀ s' < sIdx, ∀ r < hSize,
        v.mem (elemOfHBase base n + (s' * hSize + r)) =
          (e (evalSpan (d := d') (Fin.snoc g g_new) (mixedRadixTuple d' (s' * hSize + r))).1).1) ∧
      (∀ r < stR.1,
        v.mem (elemOfHBase base n + (sIdx * hSize + r)) =
          (e (evalSpan (d := d') (Fin.snoc g g_new) (mixedRadixTuple d' (sIdx * hSize + r))).1).1) ∧
      (∀ c' : TupleGroup d',
        ((c' (Fin.last t_len)).val < sIdx ∨
          ((c' (Fin.last t_len)).val = sIdx ∧
            mixedRadixRank d (fun i => ((c' i.castSucc).val : ZMod (d i))) < stR.1)) →
        v.mem (hRankBase base n +
          s1.mem (idxInPBase base n + (e (evalSpan (d := d') (Fin.snoc g g_new) c').1).1)) =
          mixedRadixRank d' c')
    have hstepIn : ∀ remR stR v, InvIn (remR + 1) stR v →
        InvIn remR ((Memory.spec 0).clientResult v
          (extendHInnerStep ((((base, n), (q, hSize)), (sIdx, cur)), stR)))
          ((Memory.spec 0).clientState v
            (extendHInnerStep ((((base, n), (q, hSize)), (sIdx, cur)), stR))) := by
      rintro remR ⟨r, okR⟩ v ⟨hsumR, hokR, hpres_v, helem_prev, helem_cur, hhRank_v⟩
      dsimp only at hsumR hokR helem_prev helem_cur hhRank_v ⊢
      have hr_lt : r < hSize := by omega
      have hLv : TableLoaded A v :=
        tableLoaded_of_preserves hL1 fun a ha =>
          hpres_v a (Or.inl (by grind))
      have hhr_eq : v.mem (elemOfHBase base n + r) =
          (e (evalSpan (d := d) g (mixedRadixTuple d r)).1).1 := by
        have h0 := helem_prev 0 (by omega) r hr_lt
        simp only [zero_mul, zero_add] at h0
        have hmt := mixedRadixTuple_snoc_eq hd_pos (sIdx := 0) (r := r) hbest_pos hr_lt
        have hev := evalSpan_snocTuple hd_pos hbest_pos g g_new (mixedRadixTuple d r)
          (sIdx := 0) hbest_pos
        simp only [zero_mul, zero_add, zero_smul, add_zero] at hmt hev
        rw [h0]; dsimp only [d']; rw [hmt, hev]
      let cNew : TupleGroup d' := snocTuple (dLast := bestOrd) (mixedRadixTuple d r) sIdx
      let yNew : torsionSubgroup α q := evalSpan (d := d') (Fin.snoc g g_new) cNew
      have hyNew_eq : yNew = evalSpan (d := d) g (mixedRadixTuple d r) + sIdx • g_new :=
        evalSpan_snocTuple hd_pos hbest_pos g g_new (mixedRadixTuple d r) hsIdx_lt
      have hrk_cNew : mixedRadixRank d' cNew = sIdx * hSize + r := by
        rw [mixedRadixRank_snocTuple hd_pos hbest_pos _ hsIdx_lt,
          mixedRadixRank_mixedRadixTuple hd_pos hr_lt]
      have hmt_cNew : mixedRadixTuple d' (sIdx * hSize + r) = cNew :=
        mixedRadixTuple_snoc_eq hd_pos hsIdx_lt hr_lt
      have hadd_y : v.mem (addAddr n (v.mem (elemOfHBase base n + r)) cur) = (e yNew.1).1 := by
        rw [hhr_eq, hcur_eq, hyNew_eq]; exact tableAdd_eq e hA hLv _ _
      have hy_inP : v.mem (inPBase base n + (e yNew.1).1) = 1 := by
        rw [hpres_v _ (Or.inl (by grind))]
        exact (hSyl1.1 yNew.1).1 yNew.2
      have hy_idx_eq : v.mem (idxInPBase base n + (e yNew.1).1) =
          s1.mem (idxInPBase base n + (e yNew.1).1) :=
        hpres_v _ (Or.inl (by grind))
      have hy_idx_lt : s1.mem (idxInPBase base n + (e yNew.1).1) < q := (hSyl1.2.2.1 yNew).1
      have hpos_lt : sIdx * hSize + r < q := by
        have h1 : (sIdx + 1) * hSize ≤ bestOrd * hSize := Nat.mul_le_mul_right hSize hsIdx_lt
        have h2 : (sIdx + 1) * hSize = sIdx * hSize + hSize := by ring
        have h3 : bestOrd * hSize = hSize * bestOrd := mul_comm _ _
        dsimp only [hSize, q] at h1 h2 h3 ⊢
        omega
      subst hokR
      have hc2 : v.mem (elemOfHBase base n + r) < n ∧ cur < n :=
        ⟨by rw [hhr_eq]; exact (e _).2, by rw [hcur_eq]; exact (e _).2⟩
      have hin := extendHInnerStep_of_ok rfl hc2 hadd_y (e yNew.1).2 hy_inP hy_idx_eq
        ⟨hy_idx_lt, hpos_lt⟩
      rw [hin.1, hin.2]
      set v' : Memory.State :=
        ⟨Function.update
          (Function.update v.mem (elemOfHBase base n + (sIdx * hSize + r)) (e yNew.1).1)
          (hRankBase base n + s1.mem (idxInPBase base n + (e yNew.1).1)) (sIdx * hSize + r),
          v.frontier⟩
      refine ⟨by omega, rfl, ?_, ?_, ?_, ?_⟩
      · intro a ha
        dsimp only [v']
        rw [Function.update_of_ne (by
              grind),
          Function.update_of_ne (by
              grind)]
        exact hpres_v a ha
      · intro s' hs' r' hr'
        dsimp only [v']
        have hne_pos : elemOfHBase base n + (s' * hSize + r') ≠
            elemOfHBase base n + (sIdx * hSize + r) := by
          have : (s' + 1) * hSize ≤ sIdx * hSize := Nat.mul_le_mul_right hSize hs'
          have : (s' + 1) * hSize = s' * hSize + hSize := by ring
          omega
        rw [Function.update_of_ne (by
              have : s' * hSize + r' < q := by
                have h1 : (s' + 1) * hSize ≤ bestOrd * hSize :=
                  Nat.mul_le_mul_right hSize (by omega)
                have h2 : (s' + 1) * hSize = s' * hSize + hSize := by ring
                have h3 : bestOrd * hSize = hSize * bestOrd := mul_comm _ _
                dsimp only [hSize, q] at h1 h2 h3 ⊢
                omega
              grind),
          Function.update_of_ne hne_pos]
        exact helem_prev s' hs' r' hr'
      · intro r' hr'
        dsimp only at hr' ⊢
        dsimp only [v']
        have hlt_q : sIdx * hSize + r' < q := by omega
        rw [Function.update_of_ne (by grind)]
        by_cases hrr : r' = r
        · subst hrr; rw [Function.update_self, hmt_cNew]
        · rw [Function.update_of_ne (by omega)]; exact helem_cur r' (by omega)
      · intro c' hc'
        dsimp only at hc' ⊢
        by_cases hce : c' = cNew
        · subst hce
          dsimp only [v']; rw [Function.update_self, hrk_cNew]
        · have hy_ne : evalSpan (d := d') (Fin.snoc g g_new) c' ≠ yNew :=
            fun h => hce (hd'_inj h)
          have hidx_ne : s1.mem (idxInPBase base n +
              (e (evalSpan (d := d') (Fin.snoc g g_new) c').1).1) ≠
              s1.mem (idxInPBase base n + (e yNew.1).1) := by
            intro h
            have h1 := (hSyl1.2.2.1 (evalSpan (d := d') (Fin.snoc g g_new) c')).2
            have h2 := (hSyl1.2.2.1 yNew).2
            rw [h] at h1
            exact hy_ne (Subtype.ext (e.injective (Fin.ext (h1.symm.trans h2))))
          have hc'_prev : (c' (Fin.last t_len)).val < sIdx ∨
              ((c' (Fin.last t_len)).val = sIdx ∧
                mixedRadixRank d (fun i => ((c' i.castSucc).val : ZMod (d i))) < r) := by
            rcases hc' with hlt | ⟨heq_s, hlt_r⟩
            · exact Or.inl hlt
            · refine Or.inr ⟨heq_s, ?_⟩
              by_cases hrr : mixedRadixRank d (fun i => ((c' i.castSucc).val : ZMod (d i))) = r
              · exfalso; apply hce
                rw [mixedRadixRank_snoc_decomp hd_pos hbest_pos c', heq_s]
                dsimp only [cNew]; congr 1
                rw [← hrr, mixedRadixTuple_mixedRadixRank hd_pos]
              · omega
          dsimp only [v']
          rw [Function.update_of_ne (by omega),
            Function.update_of_ne (by
              have := (hSyl1.2.2.1 (evalSpan (d := d') (Fin.snoc g g_new) c')).1
              grind)]
          exact hhRank_v c' hc'_prev
    have hinitIn : InvIn hSize (0, 1) u :=
      ⟨Nat.zero_add _, rfl, hpres_u, helemH,
        fun _ h => absurd h (Nat.not_lt_zero _),
        fun c' hc' => hhRank c' (hc'.elim id fun h => absurd h.2 (Nat.not_lt_zero _))⟩
    have hendIn := iterate_invariant_of extendHInnerStep (((base, n), (q, hSize)), (sIdx, cur))
      InvIn hstepIn (n := hSize) (a := (0, 1)) (s := u) hinitIn
    rcases hendIn with ⟨hsumR, hokR, hpres_v, helem_prev, helem_cur, hhRank_v⟩
    set stR := (Memory.spec 0).clientResult u
      (iterate extendHInnerStep (((base, n), (q, hSize)), (sIdx, cur)) hSize (0, 1))
    set v := (Memory.spec 0).clientState u
      (iterate extendHInnerStep (((base, n), (q, hSize)), (sIdx, cur)) hSize (0, 1))
    have hstR1 : stR.1 = hSize := by omega
    rw [ite_eq_left hokR]
    have helem_next : ∀ s' < sIdx + 1, ∀ r < hSize,
        v.mem (elemOfHBase base n + (s' * hSize + r)) =
          (e (evalSpan (d := d') (Fin.snoc g g_new)
            (mixedRadixTuple d' (s' * hSize + r))).1).1 := by
      intro s' hs' r hr
      by_cases hss : s' = sIdx
      · subst hss; exact helem_cur r (hstR1.symm ▸ hr)
      · exact helem_prev s' (by omega) r hr
    have hhRank_next : ∀ c' : TupleGroup d', (c' (Fin.last t_len)).val < sIdx + 1 →
        v.mem (hRankBase base n +
          s1.mem (idxInPBase base n + (e (evalSpan (d := d') (Fin.snoc g g_new) c').1).1)) =
          mixedRadixRank d' c' := by
      intro c' hc'
      by_cases hss : (c' (Fin.last t_len)).val = sIdx
      · exact hhRank_v c' (Or.inr ⟨hss, hstR1.symm ▸ mixedRadixRank_lt hd_pos _⟩)
      · exact hhRank_v c' (Or.inl (by omega))
    have hLv : TableLoaded A v :=
      tableLoaded_of_preserves hL1 fun a ha =>
        hpres_v a (Or.inl (by grind))
    by_cases hnext : sIdx + 1 < bestOrd
    · rw [ite_eq_left hnext]
      have hread_nxt : v.mem (addAddr n cur (e g_new.1).1) = (e ((sIdx + 1) • g_new).1).1 := by
        rw [hcur_eq, tableAdd_eq e hA hLv (sIdx • g_new).1 g_new.1, ← AddSubgroup.coe_add,
          ← succ_nsmul]
      rw [hread_nxt, ite_eq_left (e _).2]
      exact ⟨by omega, by dsimp only; omega, rfl, fun _ => rfl, hpres_v, helem_next, hhRank_next⟩
    · rw [ite_eq_right hnext]
      exact ⟨by omega, by dsimp only; omega, rfl, fun h => by dsimp only at h; omega,
        hpres_v, helem_next, hhRank_next⟩
  have hinitOut : InvOut (bestOrd - 1) (1, (1, (e g_new.1).1)) s1 := by
    refine ⟨by omega, le_rfl, rfl, fun _ => by simp, fun _ _ => rfl, ?_, ?_⟩
    · intro s' hs' r hr
      have hs0 : s' = 0 := by omega
      subst hs0
      simp only [zero_mul, zero_add]
      rw [helemH1 r hr]
      have hmt := mixedRadixTuple_snoc_eq hd_pos (sIdx := 0) (r := r) hbest_pos hr
      have hev := evalSpan_snocTuple hd_pos hbest_pos g g_new (mixedRadixTuple d r)
        (sIdx := 0) hbest_pos
      simp only [zero_mul, zero_add, zero_smul, add_zero] at hmt hev
      dsimp only [d']; rw [hmt, hev]
    · intro c' hc'
      have hcl : (c' (Fin.last t_len)).val = 0 := by omega
      let cPre : TupleGroup d := fun i => ((c' i.castSucc).val : ZMod (d i))
      have hc'eq : c' = snocTuple (dLast := bestOrd) cPre 0 := by
        have := mixedRadixRank_snoc_decomp hd_pos hbest_pos c'
        rw [hcl] at this; exact this
      have hev : evalSpan (d := d') (Fin.snoc g g_new) c' = evalSpan (d := d) g cPre := by
        rw [hc'eq, evalSpan_snocTuple hd_pos hbest_pos g g_new cPre hbest_pos, zero_smul, add_zero]
      have hrk : mixedRadixRank d' c' = mixedRadixRank d cPre := by
        rw [hc'eq, mixedRadixRank_snocTuple hd_pos hbest_pos cPre hbest_pos, zero_mul, zero_add]
      rw [hev, hrk]; exact hhRank1 cPre
  have hendOut := iterate_invariant_of extendHOuterStep
    (((base, n), (q, hSize)), (bestOrd, (e g_new.1).1)) InvOut hstepOut
    (n := bestOrd - 1) (a := (1, (1, (e g_new.1).1))) (s := s1) hinitOut
  rcases hendOut with ⟨hsumO, _, hokO, _, hpres2, helemH2, hhRank2⟩
  set stH := (Memory.spec 0).clientResult s1
    (iterate extendHOuterStep (((base, n), (q, hSize)), (bestOrd, (e g_new.1).1))
      (bestOrd - 1) (1, (1, (e g_new.1).1)))
  set s2 := (Memory.spec 0).clientState s1
    (iterate extendHOuterStep (((base, n), (q, hSize)), (bestOrd, (e g_new.1).1))
      (bestOrd - 1) (1, (1, (e g_new.1).1)))
  have hstH1 : stH.1 = bestOrd := by omega
  refine ⟨hokO, hpres2, ?_, ?_⟩
  · intro r hr
    have hdiv_lt : r / hSize < bestOrd :=
      (Nat.div_lt_iff_lt_mul hhSize_pos).mpr (by rw [mul_comm]; exact hr)
    have hmod_lt : r % hSize < hSize := Nat.mod_lt r hhSize_pos
    have hdecomp : (r / hSize) * hSize + r % hSize = r := by
      rw [mul_comm]; exact Nat.div_add_mod r hSize
    have h := helemH2 (r / hSize) (hstH1.symm ▸ hdiv_lt) (r % hSize) hmod_lt
    rwa [hdecomp] at h
  · intro c'
    have hne : NeZero (d' (Fin.last t_len)) := by
      dsimp only [d']; rw [Fin.snoc_last]; exact ⟨hbest_pos.ne'⟩
    have hlt : (c' (Fin.last t_len)).val < bestOrd := by
      simpa [d', Fin.snoc_last] using ZMod.val_lt (c' (Fin.last t_len))
    have hidx : s2.mem (idxInPBase base n + (e (evalSpan (d := d') (Fin.snoc g g_new) c').1).1) =
        s1.mem (idxInPBase base n + (e (evalSpan (d := d') (Fin.snoc g g_new) c').1).1) :=
      hpres2 _ (Or.inl (by grind))
    change s2.mem (hRankBase base n +
      s2.mem (idxInPBase base n + (e (evalSpan (d := d') (Fin.snoc g g_new) c').1).1)) = _
    rw [hidx]
    exact hhRank2 c' (hstH1.symm ▸ hlt)

/-! ### Phase B: Coset Partition Rebuild (`rebuildCosetsStep` + `markCosetStep`) -/

private theorem rebuildCosets_complete
    {n base p e_exp k : ℕ} {A : Fin n → Fin n → Fin n} {α : Type} [AddCommGroup α]
    (e : α ≃ Fin n) (hA : ∀ x y : α, A (e x) (e y) = e (x + y))
    (hp : Nat.Prime p) (hbase : 2 + n * n ≤ base) (hq_le : p ^ e_exp ≤ n)
    {D' : PGroupPartialDecomp (P := torsionSubgroup α (p ^ e_exp)) p e_exp k}
    {s3 : Memory.State} (hL3 : TableLoaded A s3) (hSyl3 : SylowLoaded base e (p ^ e_exp) s3)
    (helemH3 : ∀ r < ∏ j : Fin k, p ^ D'.exp j,
      s3.mem (elemOfHBase base n + r) =
        (e (evalSpan D'.gen (mixedRadixTuple (fun j => p ^ D'.exp j) r)).1).1)
    (hcoset_init : ∀ j < p ^ e_exp, s3.mem (cosetIDBase base n + j) = p ^ e_exp) :
    let q := p ^ e_exp
    let hSize' := ∏ j : Fin k, p ^ D'.exp j
    let maxCosets := q / hSize'
    let prog := iterate rebuildCosetsStep (((base, n), (q, hSize')), maxCosets) q (0, (1, 0))
    let stC := (Memory.spec 0).clientResult s3 prog
    let s4 := (Memory.spec 0).clientState s3 prog
    stC.2.1 = 1 ∧ stC.2.2 ≤ maxCosets ∧ stC.2.2 * hSize' = q ∧
    (∀ a, a < cosetIDBase base n ∨ localGBase base n ≤ a → s4.mem a = s3.mem a) ∧
    (∀ i < q, s4.mem (cosetIDBase base n + i) < stC.2.2) ∧
    (∀ u < stC.2.2, ∃ x : torsionSubgroup α q,
      s4.mem (repBase base n + u) = (e x.1).1 ∧
      s4.mem (cosetIDBase base n + s4.mem (idxInPBase base n + (e x.1).1)) = u) ∧
    (∀ x y : torsionSubgroup α q,
      s4.mem (cosetIDBase base n + s4.mem (idxInPBase base n + (e x.1).1)) =
        s4.mem (cosetIDBase base n + s4.mem (idxInPBase base n + (e y.1).1)) ↔
      x - y ∈ D'.subgroup hp.pos) := by
  let _ : Finite α := Finite.of_equiv (Fin n) e.symm
  let q := p ^ e_exp
  let d' : Fin k → ℕ := fun j => p ^ D'.exp j
  let hSize' := ∏ j : Fin k, d' j
  let maxCosets := q / hSize'
  have hd'_pos : ∀ j : Fin k, 0 < d' j := fun j => pow_pos hp.pos _
  have hcardP : Nat.card (torsionSubgroup α q) = q := sylowLoaded_card hSyl3
  have hhSize'_dvd : hSize' ∣ q := by
    have := AddSubgroup.index_mul_card (D'.subgroup hp.pos)
    rw [hcardP, D'.card_subgroup hp.pos] at this
    exact ⟨(D'.subgroup hp.pos).index, by rw [mul_comm]; exact this.symm⟩
  have hmem_D' : ∀ y : torsionSubgroup α q,
      y ∈ D'.subgroup hp.pos ↔ ∃ c : TupleGroup d', evalSpan D'.gen c = y :=
    D'.mem_subgroup_iff hp.pos
  have hinP_cid : inPBase base n + n ≤ cosetIDBase base n := by grind
  have hidx_cid : idxInPBase base n + n ≤ cosetIDBase base n := by grind
  have hep_cid : elemOfPBase base n + n ≤ cosetIDBase base n := by grind
  have heh_cid : elemOfHBase base n + n ≤ cosetIDBase base n := by grind
  have hcid_rep : cosetIDBase base n + n ≤ repBase base n := by grind
  have hrep_lg : repBase base n + n ≤ localGBase base n := by grind
  let InvC (rem : ℕ) (st : ℕ × (ℕ × ℕ)) (u : Memory.State) : Prop :=
    st.1 + rem = q ∧ st.2.1 = 1 ∧ st.2.2 ≤ maxCosets ∧
    (∀ a, a < cosetIDBase base n ∨ localGBase base n ≤ a → u.mem a = s3.mem a) ∧
    (∀ j < st.1, u.mem (cosetIDBase base n + j) < st.2.2) ∧
    (∀ j < q, u.mem (cosetIDBase base n + j) = q ∨ u.mem (cosetIDBase base n + j) < st.2.2) ∧
    (∀ v < st.2.2, ∃ xv : torsionSubgroup α q,
      u.mem (repBase base n + v) = (e xv.1).1 ∧
      u.mem (cosetIDBase base n + s3.mem (idxInPBase base n + (e xv.1).1)) = v) ∧
    (∀ v < st.2.2, ∀ xv : torsionSubgroup α q, u.mem (repBase base n + v) = (e xv.1).1 →
      ∀ y : torsionSubgroup α q,
        u.mem (cosetIDBase base n + s3.mem (idxInPBase base n + (e y.1).1)) = v ↔
          y - xv ∈ D'.subgroup hp.pos)
  have hstepC : ∀ rem st u, InvC (rem + 1) st u →
      InvC rem ((Memory.spec 0).clientResult u
        (rebuildCosetsStep ((((base, n), (q, hSize')), maxCosets), st)))
        ((Memory.spec 0).clientState u
          (rebuildCosetsStep ((((base, n), (q, hSize')), maxCosets), st))) := by
    rintro rem ⟨i, ok, nc⟩ u ⟨hsum, hok, hnc_le, hpres_u, hprev, hrange, hreps, hchar⟩
    dsimp only at hsum hok hnc_le hprev hrange hreps hchar ⊢
    have hilt : i < q := by omega
    by_cases hcid_q : u.mem (cosetIDBase base n + i) = q
    · obtain ⟨xi, hxi_eq⟩ := hSyl3.2.1 i hilt
      have hxi_idx : s3.mem (idxInPBase base n + (e xi.1).1) = i := by
        rw [← hxi_eq]; exact hSyl3.2.2.2 i hilt
      have hxi_new : ∀ v < nc, ∀ xv : torsionSubgroup α q,
          u.mem (repBase base n + v) = (e xv.1).1 → xi - xv ∉ D'.subgroup hp.pos := by
        intro v hv xv hxv hmem
        have hcid_v := (hchar v hv xv hxv xi).mpr hmem
        rw [hxi_idx, hcid_q] at hcid_v
        have hnc_le_q : nc ≤ q := le_trans hnc_le (Nat.div_le_self _ _)
        omega
      have hnc_lt : nc < maxCosets := by
        let repFn : Fin (nc + 1) → torsionSubgroup α q := fun v =>
          if hv : v.1 < nc then Classical.choose (hreps v.1 hv) else xi
        let φ : Fin (nc + 1) × TupleGroup d' → torsionSubgroup α q := fun ⟨v, c⟩ =>
          repFn v + evalSpan D'.gen c
        have hφ_inj : Function.Injective φ := by
          rintro ⟨v₁, c₁⟩ ⟨v₂, c₂⟩ heq
          dsimp only [φ] at heq
          have hveq : v₁ = v₂ := by
            by_cases h1 : v₁.1 < nc <;> by_cases h2 : v₂.1 < nc
            · have hr1 := (Classical.choose_spec (hreps v₁.1 h1)).1
              have hr2 := (Classical.choose_spec (hreps v₂.1 h2)).1
              have hc1 := (Classical.choose_spec (hreps v₁.1 h1)).2
              have hdiff : Classical.choose (hreps v₁.1 h1) - Classical.choose (hreps v₂.1 h2) ∈
                  D'.subgroup hp.pos := by
                have hd_eq : Classical.choose (hreps v₁.1 h1) - Classical.choose (hreps v₂.1 h2) =
                    evalSpan D'.gen c₂ - evalSpan D'.gen c₁ := by
                  simp only [repFn, h1, h2, ↓reduceDIte] at heq
                  exact sub_eq_sub_iff_add_eq_add.mpr
                    (by rw [add_comm (evalSpan D'.gen c₂)]; exact heq)
                rw [hd_eq]
                exact (D'.subgroup hp.pos).sub_mem ((hmem_D' _).mpr ⟨c₂, rfl⟩)
                  ((hmem_D' _).mpr ⟨c₁, rfl⟩)
              have hcid_eq := (hchar v₂.1 h2 _ hr2 _).mpr hdiff
              rw [hc1] at hcid_eq
              exact Fin.ext hcid_eq
            · exfalso
              have hr1 := (Classical.choose_spec (hreps v₁.1 h1)).1
              have hdiff : xi - Classical.choose (hreps v₁.1 h1) ∈ D'.subgroup hp.pos := by
                have hd_eq : xi - Classical.choose (hreps v₁.1 h1) =
                    evalSpan D'.gen c₁ - evalSpan D'.gen c₂ := by
                  simp only [repFn, h1, h2, ↓reduceDIte] at heq
                  exact sub_eq_sub_iff_add_eq_add.mpr
                    (by rw [add_comm (evalSpan D'.gen c₁)]; exact heq.symm)
                rw [hd_eq]
                exact (D'.subgroup hp.pos).sub_mem ((hmem_D' _).mpr ⟨c₁, rfl⟩)
                  ((hmem_D' _).mpr ⟨c₂, rfl⟩)
              exact hxi_new v₁.1 h1 _ hr1 hdiff
            · exfalso
              have hr2 := (Classical.choose_spec (hreps v₂.1 h2)).1
              have hdiff : xi - Classical.choose (hreps v₂.1 h2) ∈ D'.subgroup hp.pos := by
                have hd_eq : xi - Classical.choose (hreps v₂.1 h2) =
                    evalSpan D'.gen c₂ - evalSpan D'.gen c₁ := by
                  simp only [repFn, h1, h2, ↓reduceDIte] at heq
                  exact sub_eq_sub_iff_add_eq_add.mpr
                    (by rw [add_comm (evalSpan D'.gen c₂)]; exact heq)
                rw [hd_eq]
                exact (D'.subgroup hp.pos).sub_mem ((hmem_D' _).mpr ⟨c₂, rfl⟩)
                  ((hmem_D' _).mpr ⟨c₁, rfl⟩)
              exact hxi_new v₂.1 h2 _ hr2 hdiff
            · exact Fin.ext (by omega)
          subst hveq
          exact Prod.ext rfl (D'.eval_injective (add_left_cancel heq))
        have : ∀ j, NeZero (d' j) := fun j => ⟨(hd'_pos j).ne'⟩
        have hcard_le : Fintype.card (Fin (nc + 1) × TupleGroup d') ≤
            Nat.card (torsionSubgroup α q) := by
          rw [← Nat.card_eq_fintype_card]
          exact Nat.card_le_card_of_injective φ hφ_inj
        rw [Fintype.card_prod, Fintype.card_fin, hcardP] at hcard_le
        have hcard_T : Fintype.card (TupleGroup d') = hSize' := by
          change Fintype.card (∀ j : Fin k, ZMod (d' j)) = hSize'
          rw [Fintype.card_pi]; simp_rw [ZMod.card]; rfl
        rw [hcard_T] at hcard_le
        exact (Nat.lt_div_iff_mul_lt' hhSize'_dvd nc).mpr (by
          have h1 : (nc + 1) * hSize' = hSize' * nc + hSize' := by ring
          have hhSize'_pos : 0 < hSize' := Finset.prod_pos fun j _ => hd'_pos j
          omega)
      have hxi_read : u.mem (elemOfPBase base n + i) = (e xi.1).1 := by
        rw [hpres_u _ (Or.inl (by omega))]; exact hxi_eq
      subst hok
      have hrb_step := rebuildCosetsStep_of_unmarked (hSize' := hSize') hcid_q hnc_lt hxi_read
        (e xi.1).2
      rw [hrb_step.1, hrb_step.2]
      set u1 : Memory.State := ⟨Function.update u.mem (repBase base n + nc) (e xi.1).1, u.frontier⟩
      have hu1_pres : ∀ a, a ≠ repBase base n + nc → u1.mem a = u.mem a :=
        fun a ha => Function.update_of_ne ha _ _
      let InvM (remR : ℕ) (stR : ℕ × ℕ) (v : Memory.State) : Prop :=
        stR.1 + remR = hSize' ∧ stR.2 = 1 ∧
        (∀ a, a < cosetIDBase base n ∨ repBase base n ≤ a → v.mem a = u1.mem a) ∧
        (∀ j < q, v.mem (cosetIDBase base n + j) = q ∨ v.mem (cosetIDBase base n + j) < nc + 1) ∧
        (∀ y : torsionSubgroup α q,
          (v.mem (cosetIDBase base n + s3.mem (idxInPBase base n + (e y.1).1)) = nc ↔
            ∃ r < stR.1, y = xi + evalSpan D'.gen (mixedRadixTuple d' r)) ∧
          (∀ v0 < nc,
            v.mem (cosetIDBase base n + s3.mem (idxInPBase base n + (e y.1).1)) = v0 ↔
              u.mem (cosetIDBase base n + s3.mem (idxInPBase base n + (e y.1).1)) = v0))
      have hstepM : ∀ remR stR v, InvM (remR + 1) stR v →
          InvM remR ((Memory.spec 0).clientResult v
            (markCosetStep ((((base, n), (q, hSize')), ((e xi.1).1, nc)), stR)))
            ((Memory.spec 0).clientState v
              (markCosetStep ((((base, n), (q, hSize')), ((e xi.1).1, nc)), stR))) := by
        rintro remR ⟨r, okR⟩ v ⟨hsumR, hokR, hv_pres, hv_rng, hv_char⟩
        dsimp only at hsumR hokR hv_rng hv_char ⊢
        have hr_lt : r < hSize' := by omega
        let hrElem : torsionSubgroup α q := evalSpan D'.gen (mixedRadixTuple d' r)
        let yR : torsionSubgroup α q := xi + hrElem
        have hpres_s3 : ∀ a, a < cosetIDBase base n → v.mem a = s3.mem a := fun a ha =>
          (hv_pres a (Or.inl ha)).trans <|
            (hu1_pres a (by omega)).trans (hpres_u a (Or.inl ha))
        have hhr_read : v.mem (elemOfHBase base n + r) = (e hrElem.1).1 := by
          rw [hpres_s3 _ (by
            have : hSize' ≤ q := Nat.le_of_dvd (pow_pos hp.pos _) hhSize'_dvd
            omega)]
          exact helemH3 r hr_lt
        have hadd_read : v.mem (addAddr n (e xi.1).1 (e hrElem.1).1) = (e yR.1).1 := by
          rw [hpres_s3 _ (by
            have := (e xi.1).2; have := (e hrElem.1).2
            nlinarith)]
          exact tableAdd_eq e hA hL3 xi.1 hrElem.1
        have hyR_inP : v.mem (inPBase base n + (e yR.1).1) = 1 := by
          rw [hpres_s3 _ (by have := (e yR.1).2; omega)]
          exact (hSyl3.1 yR.1).1 yR.2
        have hyR_idx_eq : v.mem (idxInPBase base n + (e yR.1).1) =
            s3.mem (idxInPBase base n + (e yR.1).1) :=
          hpres_s3 _ (by have := (e yR.1).2; omega)
        have hyR_idx_lt : s3.mem (idxInPBase base n + (e yR.1).1) < q := (hSyl3.2.2.1 yR).1
        subst hokR
        have hmk := markCosetStep_of_ok (hSize' := hSize') (cid := nc) hhr_read
          ⟨(e hrElem.1).2, (e xi.1).2⟩ hadd_read (e yR.1).2 hyR_inP hyR_idx_eq hyR_idx_lt
        rw [hmk.1, hmk.2]
        set v' : Memory.State :=
          ⟨Function.update v.mem (cosetIDBase base n + s3.mem (idxInPBase base n + (e yR.1).1)) nc,
            v.frontier⟩
        refine ⟨by omega, rfl, ?_, ?_, ?_⟩
        · intro a ha
          dsimp only [v']
          rw [Function.update_of_ne (by omega)]
          exact hv_pres a ha
        · intro j hj
          dsimp only [v']
          by_cases hjeq : j = s3.mem (idxInPBase base n + (e yR.1).1)
          · subst hjeq; rw [Function.update_self]; exact Or.inr (by omega)
          · rw [Function.update_of_ne (by omega)]; exact hv_rng j hj
        · intro y
          have hy_idx_eq : s3.mem (idxInPBase base n + (e y.1).1) =
              s3.mem (idxInPBase base n + (e yR.1).1) ↔ y = yR := by
            constructor
            · intro h
              have h1 := (hSyl3.2.2.1 y).2
              have h2 := (hSyl3.2.2.1 yR).2
              rw [h] at h1
              exact Subtype.ext (e.injective (Fin.ext (h1.symm.trans h2)))
            · rintro rfl; rfl
          constructor
          · dsimp only [v']
            by_cases hyy : y = yR
            · subst hyy
              rw [Function.update_self]
              exact ⟨fun _ => ⟨r, by omega, rfl⟩, fun _ => rfl⟩
            · rw [Function.update_of_ne (fun h => hyy (hy_idx_eq.mp (by omega))), (hv_char y).1]
              constructor
              · rintro ⟨r', hr', hy'⟩; exact ⟨r', by omega, hy'⟩
              · rintro ⟨r', hr', hy'⟩
                by_cases hrr' : r' = r
                · subst hrr'; exact absurd hy' hyy
                · exact ⟨r', by omega, hy'⟩
          · intro v0 hv0
            dsimp only [v']
            by_cases hyy : y = yR
            · subst hyy
              rw [Function.update_self]
              constructor
              · intro h; omega
              · intro hu_v0
                obtain ⟨xv0, hxv0_rep, _⟩ := hreps v0 hv0
                have hmem_yR := (hchar v0 hv0 xv0 hxv0_rep yR).mp hu_v0
                have hmem_xi : xi - xv0 ∈ D'.subgroup hp.pos := by
                  have hsub : xi - xv0 = (yR - xv0) - hrElem := by dsimp only [yR]; abel
                  rw [hsub]
                  exact (D'.subgroup hp.pos).sub_mem hmem_yR ((hmem_D' _).mpr ⟨_, rfl⟩)
                exact absurd hmem_xi (hxi_new v0 hv0 xv0 hxv0_rep)
            · rw [Function.update_of_ne (fun h => hyy (hy_idx_eq.mp (by omega)))]
              exact (hv_char y).2 v0 hv0
      have hinitM : InvM hSize' (0, 1) u1 := by
        refine ⟨Nat.zero_add _, rfl, fun _ _ => rfl, ?_, ?_⟩
        · intro j hj
          rw [hu1_pres _ (by omega)]
          exact (hrange j hj).imp id (by omega)
        · intro y
          have hy_pres : u1.mem (cosetIDBase base n + s3.mem (idxInPBase base n + (e y.1).1)) =
              u.mem (cosetIDBase base n + s3.mem (idxInPBase base n + (e y.1).1)) :=
            hu1_pres _ (by have hlt_q := (hSyl3.2.2.1 y).1; omega)
          rw [hy_pres]
          refine ⟨⟨fun h => ?_, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩, fun _ _ => Iff.rfl⟩
          have h1 := hrange _ (hSyl3.2.2.1 y).1
          have hnc_lt_q : nc < q := lt_of_lt_of_le hnc_lt (Nat.div_le_self _ _)
          omega
      have hendM := iterate_invariant_of markCosetStep
        (((base, n), (q, hSize')), ((e xi.1).1, nc)) InvM hstepM
        (n := hSize') (a := (0, 1)) (s := u1) hinitM
      rcases hendM with ⟨hsumM, hokM, hv_pres, hv_rng, hv_char⟩
      set stM := (Memory.spec 0).clientResult u1
        (iterate markCosetStep (((base, n), (q, hSize')), ((e xi.1).1, nc)) hSize' (0, 1))
      set u2 := (Memory.spec 0).clientState u1
        (iterate markCosetStep (((base, n), (q, hSize')), ((e xi.1).1, nc)) hSize' (0, 1))
      have hstM1 : stM.1 = hSize' := by omega
      rw [ite_eq_left hokM]
      have hu2_pres_s3 : ∀ a, a < cosetIDBase base n ∨ localGBase base n ≤ a →
          u2.mem a = s3.mem a := fun a ha =>
        (hv_pres a (ha.imp id fun h => by omega)).trans <|
          (hu1_pres a (by
            have : nc < q := lt_of_lt_of_le hnc_lt (Nat.div_le_self _ _)
            omega)).trans
            (hpres_u a ha)
      have hchar_nc : ∀ y : torsionSubgroup α q,
          u2.mem (cosetIDBase base n + s3.mem (idxInPBase base n + (e y.1).1)) = nc ↔
            y - xi ∈ D'.subgroup hp.pos := fun y => by
        rw [(hv_char y).1, hstM1, hmem_D']
        constructor
        · rintro ⟨r, _, hy⟩
          exact ⟨mixedRadixTuple d' r, by rw [hy, add_sub_cancel_left]⟩
        · rintro ⟨c', hc'⟩
          refine ⟨mixedRadixRank d' c', mixedRadixRank_lt hd'_pos c', ?_⟩
          rw [mixedRadixTuple_mixedRadixRank hd'_pos c', hc', add_sub_cancel]
      refine ⟨by omega, rfl, by dsimp only; omega, hu2_pres_s3, ?_, hv_rng, ?_, ?_⟩
      · intro j hj
        dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji
          rw [← hxi_idx, (hchar_nc xi).mpr (by rw [sub_self]; exact (D'.subgroup hp.pos).zero_mem)]
          omega
        · obtain ⟨yj, hyj⟩ := hSyl3.2.1 j (by omega)
          have hyj_idx : s3.mem (idxInPBase base n + (e yj.1).1) = j := by
            rw [← hyj]; exact hSyl3.2.2.2 j (by omega)
          have hlt_j : u.mem (cosetIDBase base n + j) < nc := hprev j (by omega)
          have hpres_j := ((hv_char yj).2 (u.mem (cosetIDBase base n + j)) hlt_j).mpr
            (by rw [hyj_idx])
          rw [hyj_idx] at hpres_j
          omega
      · intro v hv
        dsimp only at hv ⊢
        by_cases hvnc : v = nc
        · subst hvnc
          refine ⟨xi, ?_, ?_⟩
          · rw [hv_pres _ (Or.inr (Nat.le_add_right _ _))]
            dsimp only [u1]; rw [Function.update_self]
          · exact (hchar_nc xi).mpr (by rw [sub_self]; exact (D'.subgroup hp.pos).zero_mem)
        · obtain ⟨xv, hxv_rep, hxv_cid⟩ := hreps v (by omega)
          refine ⟨xv, ?_, ?_⟩
          · rw [hv_pres _ (Or.inr (Nat.le_add_right _ _)), hu1_pres _ (by omega)]
            exact hxv_rep
          · exact ((hv_char xv).2 v (by omega)).mpr hxv_cid
      · intro v hv xv hxv_rep y
        dsimp only at hv ⊢
        by_cases hvnc : v = nc
        · subst hvnc
          rw [hv_pres _ (Or.inr (Nat.le_add_right _ _))] at hxv_rep
          dsimp only [u1] at hxv_rep; rw [Function.update_self] at hxv_rep
          have hxeq : xv = xi := Subtype.ext (e.injective (Fin.ext hxv_rep.symm))
          subst hxeq; exact hchar_nc y
        · rw [hv_pres _ (Or.inr (Nat.le_add_right _ _)), hu1_pres _ (by omega)] at hxv_rep
          rw [(hv_char y).2 v (by omega)]
          exact hchar v (by omega) xv hxv_rep y
    · have hmk_skip := rebuildCosetsStep_of_marked (base := base) (n := n) (q := q)
        (hSize' := hSize') (maxCosets := maxCosets) (i := i) (ok := ok) (numCosets := nc) hcid_q
      rw [hmk_skip.1, hmk_skip.2]
      have hilt_nc : u.mem (cosetIDBase base n + i) < nc := (hrange i hilt).resolve_left hcid_q
      refine ⟨by omega, hok, hnc_le, hpres_u, ?_, hrange, hreps, hchar⟩
      intro j hj
      dsimp only at hj ⊢
      by_cases hji : j = i
      · subst hji; exact hilt_nc
      · exact hprev j (by omega)
  have hinitC : InvC q (0, (1, 0)) s3 :=
    ⟨Nat.zero_add _, rfl, Nat.zero_le _, fun _ _ => rfl,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun j hj => Or.inl (hcoset_init j hj),
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hendC := iterate_invariant_of rebuildCosetsStep
    (((base, n), (q, hSize')), maxCosets) InvC hstepC (n := q) (a := (0, (1, 0))) (s := s3) hinitC
  rcases hendC with ⟨hsumC, hokC, hnc_le, hpres4, hprev4, _, hreps4, hchar4⟩
  set stC := (Memory.spec 0).clientResult s3
    (iterate rebuildCosetsStep (((base, n), (q, hSize')), maxCosets) q (0, (1, 0)))
  set s4 := (Memory.spec 0).clientState s3
    (iterate rebuildCosetsStep (((base, n), (q, hSize')), maxCosets) q (0, (1, 0)))
  have hstC1 : stC.1 = q := by omega
  have hcid_lt4 : ∀ j < q, s4.mem (cosetIDBase base n + j) < stC.2.2 := fun j hj =>
    hprev4 j (hstC1.symm ▸ hj)
  have hs4_idx : ∀ y : torsionSubgroup α q,
      s4.mem (idxInPBase base n + (e y.1).1) = s3.mem (idxInPBase base n + (e y.1).1) := fun y =>
    hpres4 _ (Or.inl (by grind))
  have hcid_iff4 : ∀ x y : torsionSubgroup α q,
      s4.mem (cosetIDBase base n + s4.mem (idxInPBase base n + (e x.1).1)) =
        s4.mem (cosetIDBase base n + s4.mem (idxInPBase base n + (e y.1).1)) ↔
      x - y ∈ D'.subgroup hp.pos := by
    intro x y
    rw [hs4_idx x, hs4_idx y]
    set vx := s4.mem (cosetIDBase base n + s3.mem (idxInPBase base n + (e x.1).1))
    have hvx : vx < stC.2.2 := hcid_lt4 _ (hSyl3.2.2.1 x).1
    obtain ⟨xv, hxv_rep, _⟩ := hreps4 vx hvx
    have hx_mem : x - xv ∈ D'.subgroup hp.pos := (hchar4 vx hvx xv hxv_rep x).mp rfl
    constructor
    · intro h
      have hy_mem : y - xv ∈ D'.subgroup hp.pos := (hchar4 vx hvx xv hxv_rep y).mp h.symm
      have hsub : x - y = (x - xv) - (y - xv) := by abel
      rw [hsub]; exact (D'.subgroup hp.pos).sub_mem hx_mem hy_mem
    · intro hxy
      have hy_mem : y - xv ∈ D'.subgroup hp.pos := by
        have hsub : y - xv = (x - xv) - (x - y) := by abel
        rw [hsub]; exact (D'.subgroup hp.pos).sub_mem hx_mem hxy
      exact ((hchar4 vx hvx xv hxv_rep y).mpr hy_mem).symm
  have hnc_mul : stC.2.2 * hSize' = q := by
    let repFn : Fin stC.2.2 → torsionSubgroup α q := fun v => Classical.choose (hreps4 v.1 v.2)
    let ψ : Fin stC.2.2 × TupleGroup d' → torsionSubgroup α q := fun ⟨v, c⟩ =>
      repFn v + evalSpan D'.gen c
    have hψ_bij : Function.Bijective ψ := by
      constructor
      · rintro ⟨v₁, c₁⟩ ⟨v₂, c₂⟩ heq
        dsimp only [ψ] at heq
        have hc1 := (Classical.choose_spec (hreps4 v₁.1 v₁.2)).2
        have hr2 := (Classical.choose_spec (hreps4 v₂.1 v₂.2)).1
        have hdiff : repFn v₁ - repFn v₂ ∈ D'.subgroup hp.pos := by
          have hd_eq : repFn v₁ - repFn v₂ = evalSpan D'.gen c₂ - evalSpan D'.gen c₁ :=
            sub_eq_sub_iff_add_eq_add.mpr
              (by rw [add_comm (evalSpan D'.gen c₂)]; exact heq)
          rw [hd_eq]
          exact (D'.subgroup hp.pos).sub_mem ((hmem_D' _).mpr ⟨c₂, rfl⟩)
            ((hmem_D' _).mpr ⟨c₁, rfl⟩)
        have hv_eq : v₁ = v₂ :=
          Fin.ext ((hchar4 v₂.1 v₂.2 _ hr2 _).mpr hdiff |>.symm.trans hc1).symm
        subst hv_eq
        exact Prod.ext rfl (D'.eval_injective (add_left_cancel heq))
      · intro y
        set vy := s4.mem (cosetIDBase base n + s3.mem (idxInPBase base n + (e y.1).1))
        have hvy : vy < stC.2.2 := hcid_lt4 _ (hSyl3.2.2.1 y).1
        have hr := (Classical.choose_spec (hreps4 vy hvy)).1
        have hmem := (hchar4 vy hvy _ hr y).mp rfl
        obtain ⟨c', hc'⟩ := (hmem_D' (y - repFn ⟨vy, hvy⟩)).mp hmem
        refine ⟨(⟨vy, hvy⟩, c'), ?_⟩
        dsimp only [ψ]; rw [hc', add_sub_cancel]
    have : ∀ j, NeZero (d' j) := fun j => ⟨(hd'_pos j).ne'⟩
    have hcard_eq := Nat.card_congr (Equiv.ofBijective ψ hψ_bij)
    rw [hcardP, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] at hcard_eq
    have hcard_T : Fintype.card (TupleGroup d') = hSize' := by
      change Fintype.card (∀ j : Fin k, ZMod (d' j)) = hSize'
      rw [Fintype.card_pi]; simp_rw [ZMod.card]; rfl
    rw [hcard_T] at hcard_eq
    exact hcard_eq
  refine ⟨hokC, hnc_le, hnc_mul, hpres4, hcid_lt4, ?_, hcid_iff4⟩
  intro u hu
  obtain ⟨x, hx_rep, hx_cid⟩ := hreps4 u hu
  exact ⟨x, hx_rep, by rw [hs4_idx x]; exact hx_cid⟩

/-! ### Complete Specification of `extendHAndCosetsProg` -/

/-- Exact specification of `extendHAndCosetsProg`: given a valid `PartialDecompLoaded` for `D` and
a lifted extension `D'` with `D'.exp = Fin.snoc D.exp at_exp` and `D'.gen = Fin.snoc D.gen g_new`,
`extendHAndCosetsProg` returns `((1, hSize * p ^ at_exp), (numCosets', zeroCoset'))`, preserves
`TableLoaded A`, and establishes `PartialDecompLoaded` for `D'`. -/
theorem extendHAndCosetsProg_complete
    {n base p e_exp t_len numCosets zeroCoset at_exp : ℕ}
    {A : Fin n → Fin n → Fin n} {α : Type} [AddCommGroup α] (e : α ≃ Fin n)
    (hA : ∀ x y : α, A (e x) (e y) = e (x + y))
    (hp : Nat.Prime p) (hbase : 2 + n * n ≤ base) (hq_le : p ^ e_exp ≤ n)
    {D : PGroupPartialDecomp (P := torsionSubgroup α (p ^ e_exp)) p e_exp t_len}
    {D' : PGroupPartialDecomp (P := torsionSubgroup α (p ^ e_exp)) p e_exp (t_len + 1)}
    {g_new : torsionSubgroup α (p ^ e_exp)}
    (hD'exp : D'.exp = Fin.snoc D.exp at_exp)
    (hD'gen : D'.gen = Fin.snoc D.gen g_new)
    {s : Memory.State} (hL : TableLoaded A s)
    (hP : PartialDecompLoaded base e hp D numCosets zeroCoset s) :
    let q := p ^ e_exp
    let hSize := ∏ j : Fin t_len, p ^ D.exp j
    let bestOrd := p ^ at_exp
    let prog := extendHAndCosetsProg
      (((base, n), ((e 0).1, q)), ((hSize, t_len), (bestOrd, (e g_new.1).1)))
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    res.1.1 = 1 ∧ res.1.2 = hSize * bestOrd ∧
    res.2.1 * res.1.2 = q ∧ res.2.1 ≤ q ∧
    TableLoaded A s' ∧
    PartialDecompLoaded base e hp D' res.2.1 res.2.2 s' := by
  let q := p ^ e_exp
  let hSize := ∏ j : Fin t_len, p ^ D.exp j
  let bestOrd := p ^ at_exp
  let hSize' := hSize * bestOrd
  let d : Fin t_len → ℕ := fun j => p ^ D.exp j
  let d' : Fin (t_len + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) d bestOrd
  have hd'_eq : (fun j : Fin (t_len + 1) => p ^ D'.exp j) = d' := by
    rw [hD'exp]; exact pow_snoc_fun p D.exp at_exp
  have hd_pos : ∀ i : Fin t_len, 0 < d i := fun i => pow_pos hp.pos _
  have hbest_pos : 0 < bestOrd := pow_pos hp.pos _
  have hhSize_pos : 1 ≤ hSize := Finset.prod_pos fun i _ => hd_pos i
  have hhSize'_eq : ∏ j : Fin (t_len + 1), p ^ D'.exp j = hSize' := by
    rw [hd'_eq]; exact prod_snoc d bestOrd
  have hcardP : Nat.card (torsionSubgroup α q) = q := sylowLoaded_card hP.1
  have hhSize'_dvd : hSize' ∣ q := by
    have := AddSubgroup.index_mul_card (D'.subgroup hp.pos)
    rw [hcardP, D'.card_subgroup hp.pos, hhSize'_eq] at this
    exact ⟨(D'.subgroup hp.pos).index, by rw [mul_comm]; exact this.symm⟩
  have hhSize'_le_q : hSize' ≤ q := Nat.le_of_dvd (pow_pos hp.pos _) hhSize'_dvd
  have hbest_le_div : bestOrd ≤ q / hSize :=
    (Nat.le_div_iff_mul_le hhSize_pos).mpr (by rw [mul_comm]; exact hhSize'_le_q)
  have ht_lt_q : t_len < q := by
    have hd2 : ∀ i : Fin t_len, 2 ≤ p ^ D.exp i := fun i => by
      have h1 : p ^ 1 ≤ p ^ D.exp i := Nat.pow_le_pow_right hp.pos (D.exp_pos i)
      have := hp.two_le; simp only [pow_one] at h1; omega
    have h2t : 2 ^ t_len ≤ hSize := by
      have := two_pow_le_prefixProd hd2 le_rfl
      rwa [prefixProd_full] at this
    have ht_lt : t_len < 2 ^ t_len := Nat.lt_two_pow_self
    have hhSize_le_q : hSize ≤ q := le_trans (Nat.le_mul_of_pos_right _ hbest_pos) hhSize'_le_q
    omega
  have hc_top : 1 ≤ hSize ∧ 1 ≤ bestOrd ∧ bestOrd ≤ q / hSize ∧ t_len < q ∧
      (e g_new.1).1 < n ∧ (e 0).1 < n :=
    ⟨hhSize_pos, hbest_pos, hbest_le_div, ht_lt_q, (e g_new.1).2, (e 0).2⟩
  set s1 : Memory.State :=
    ⟨Function.update
      (Function.update s.mem (localGBase base n + t_len) (e g_new.1).1)
      (localDBase base n + t_len) bestOrd, s.frontier⟩
  have hs1_pres : ∀ a, a < localGBase base n ∨ outGBase base n ≤ a → s1.mem a = s.mem a := by
    intro a ha; dsimp only [s1]
    rw [Function.update_of_ne (by grind),
      Function.update_of_ne (by grind)]
  have hL1 : TableLoaded A s1 :=
    tableLoaded_of_preserves hL fun a ha => hs1_pres a (Or.inl (by grind))
  have hSyl1 : SylowLoaded base e q s1 :=
    sylowLoaded_of_preserves hP.1 hq_le fun a ha =>
      hs1_pres a (Or.inl (by grind))
  have hlocD1 : ∀ j : Fin (t_len + 1), s1.mem (localDBase base n + j.1) = p ^ D'.exp j := by
    intro j; rw [hD'exp]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.val_last, Fin.snoc_last, s1, Function.update_self]; rfl
    · simp only [Fin.val_castSucc, Fin.snoc_castSucc, s1]
      rw [Function.update_of_ne (by omega),
        Function.update_of_ne (by grind)]
      exact hP.2.1 i
  have hlocG1 : ∀ j : Fin (t_len + 1), s1.mem (localGBase base n + j.1) = (e (D'.gen j).1).1 := by
    intro j; rw [hD'gen]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.val_last, Fin.snoc_last, s1]
      rw [Function.update_of_ne (by grind),
        Function.update_self]
    · simp only [Fin.val_castSucc, Fin.snoc_castSucc, s1]
      rw [Function.update_of_ne (by grind),
        Function.update_of_ne (by omega)]
      exact hP.2.2.1 i
  have helemH1 : ∀ r < hSize,
      s1.mem (elemOfHBase base n + r) = (e (evalSpan (d := d) D.gen (mixedRadixTuple d r)).1).1 :=
    fun r hr => by
      have hhSize_le_q : hSize ≤ q := le_trans (Nat.le_mul_of_pos_right _ hbest_pos) hhSize'_le_q
      rw [hs1_pres _ (Or.inl (by grind))]
      exact hP.2.2.2.1 r hr
  have hhRank1 : ∀ c : TupleGroup d,
      s1.mem (hRankBase base n + s1.mem (idxInPBase base n + (e (evalSpan (d := d) D.gen c).1).1)) =
        mixedRadixRank d c := fun c => by
    have hidx_eq : s1.mem (idxInPBase base n + (e (evalSpan (d := d) D.gen c).1).1) =
        s.mem (idxInPBase base n + (e (evalSpan (d := d) D.gen c).1).1) :=
      hs1_pres _ (Or.inl (by grind))
    have hidx_lt : s.mem (idxInPBase base n + (e (evalSpan (d := d) D.gen c).1).1) < q :=
      (hP.1.2.2.1 (evalSpan D.gen c)).1
    rw [hidx_eq, hs1_pres _ (Or.inl (by grind))]
    exact hP.2.2.2.2.1 c
  have hd'_inj : Function.Injective (evalSpan (d := d') (Fin.snoc D.gen g_new)) :=
    evalSpan_injective_congr hd'_eq hD'gen D'.eval_injective
  -- Phase A
  obtain ⟨hokO, hpres2, helemH2, hhRank2⟩ := extendHOuter_complete e hA hbase hq_le
    hd_pos hbest_pos hhSize'_le_q hd'_inj hL1 hSyl1 helemH1 hhRank1
  set s2 := (Memory.spec 0).clientState s1
    (iterate extendHOuterStep (((base, n), (q, hSize)), (bestOrd, (e g_new.1).1))
      (bestOrd - 1) (1, (1, (e g_new.1).1)))
  -- Fill `cosetID`
  have hfill := fillRange_spec (cosetIDBase base n) q q s2
  set s3 := (Memory.spec 0).clientState s2 (fillRange ((cosetIDBase base n, q), q))
  have hs3_pres2 : ∀ a, a < cosetIDBase base n ∨ repBase base n ≤ a → s3.mem a = s2.mem a :=
    fun a ha => hfill.2.1 a (by grind)
  have hL3 : TableLoaded A s3 :=
    tableLoaded_of_preserves hL1 fun a ha =>
      (hs3_pres2 a (Or.inl (by grind))).trans
        (hpres2 a (Or.inl (by grind)))
  have hSyl3 : SylowLoaded base e q s3 :=
    sylowLoaded_of_preserves hSyl1 hq_le fun a ha =>
      (hs3_pres2 a (Or.inl (by grind))).trans
        (hpres2 a (Or.inl ha))
  have helemH3_d' : ∀ r < ∏ j : Fin (t_len + 1), d' j,
      s3.mem (elemOfHBase base n + r) =
        (e (evalSpan (d := d') (Fin.snoc D.gen g_new) (mixedRadixTuple d' r)).1).1 := by
    intro r hr
    have hr' : r < hSize' := by rwa [prod_snoc d bestOrd] at hr
    rw [hs3_pres2 _ (Or.inl (by grind))]
    exact helemH2 r hr'
  have helemH3 : ∀ r < ∏ j : Fin (t_len + 1), p ^ D'.exp j,
      s3.mem (elemOfHBase base n + r) =
        (e (evalSpan D'.gen (mixedRadixTuple (fun j => p ^ D'.exp j) r)).1).1 :=
    elemOfH_congr e hd'_eq hD'gen helemH3_d'
  -- Phase B
  have hrb := rebuildCosets_complete e hA hp hbase hq_le (D' := D') hL3 hSyl3 helemH3 hfill.1
  dsimp only at hrb
  rw [hhSize'_eq] at hrb
  rcases hrb with ⟨hokC, hnc_le, hnc_mul, hpres4, hcid_lt4, hreps4, hcid_iff4⟩
  set stC := (Memory.spec 0).clientResult s3
    (iterate rebuildCosetsStep (((base, n), (q, hSize')), q / hSize') q (0, (1, 0)))
  set s4 := (Memory.spec 0).clientState s3
    (iterate rebuildCosetsStep (((base, n), (q, hSize')), q / hSize') q (0, (1, 0)))
  have hs4_pres1 : ∀ a, a < elemOfHBase base n ∨ localGBase base n ≤ a → s4.mem a = s1.mem a :=
    fun a ha =>
      (hpres4 a (ha.imp (fun h => by grind) id)).trans
        ((hs3_pres2 a (ha.imp (fun h => by grind)
          (fun h => by grind))).trans
          (hpres2 a (ha.imp id (fun h => by grind))))
  have hL4 : TableLoaded A s4 :=
    tableLoaded_of_preserves hL1 fun a ha =>
      hs4_pres1 a (Or.inl (by grind))
  have hSyl4 : SylowLoaded base e q s4 :=
    sylowLoaded_of_preserves hSyl1 hq_le fun a ha => hs4_pres1 a (Or.inl ha)
  have hzIdx_lt : s4.mem (idxInPBase base n + (e 0).1) < q := by
    have := (hSyl4.2.2.1 0).1; simpa only [AddSubgroup.coe_zero] using this
  have hzc_lt : s4.mem (cosetIDBase base n + s4.mem (idxInPBase base n + (e 0).1)) < stC.2.2 :=
    hcid_lt4 _ hzIdx_lt
  have hext_run := extendHAndCosetsProg_of_ok hc_top hokO ⟨hokC, hnc_le⟩ hzIdx_lt hzc_lt
  dsimp only
  rw [hext_run.1, hext_run.2]
  have hhRank4_d' : ∀ c' : TupleGroup d',
      s4.mem (hRankBase base n +
        s4.mem (idxInPBase base n + (e (evalSpan (d := d') (Fin.snoc D.gen g_new) c').1).1)) =
        mixedRadixRank d' c' := fun c' => by
    let yVal := (e (evalSpan (d := d') (Fin.snoc D.gen g_new) c').1).1
    have hyVal_lt : yVal < n := (e _).2
    have hidx : s4.mem (idxInPBase base n + yVal) = s2.mem (idxInPBase base n + yVal) :=
      (hpres4 _ (Or.inl (by grind))).trans (hs3_pres2 _ (Or.inl (by grind)))
    have hidx_lt : s2.mem (idxInPBase base n + yVal) < q := by
      rw [hpres2 _ (Or.inl (by grind))]
      exact (hSyl1.2.2.1 _).1
    change s4.mem (hRankBase base n + s4.mem (idxInPBase base n + yVal)) = mixedRadixRank d' c'
    rw [hidx,
      hpres4 _ (Or.inl (by grind)),
      hs3_pres2 _ (Or.inl (by grind))]
    exact hhRank2 c'
  refine ⟨rfl, rfl, hnc_mul, le_trans hnc_le (Nat.div_le_self _ _), hL4,
    hSyl4,
    fun j => by
      rw [hs4_pres1 _ (Or.inr (by grind))]; exact hlocD1 j,
    fun j => by
      rw [hs4_pres1 _ (Or.inr (by grind))]; exact hlocG1 j,
    fun r hr => by
      have hr' : r < hSize' := hhSize'_eq ▸ hr
      rw [hpres4 _ (Or.inl (by grind))]
      exact helemH3 r hr,
    hRank_congr e hd'_eq hD'gen hhRank4_d',
    by rw [hhSize'_eq]; exact hnc_mul,
    hcid_lt4, hreps4, hcid_iff4, rfl⟩

end Papers.arxiv_2608_07272
