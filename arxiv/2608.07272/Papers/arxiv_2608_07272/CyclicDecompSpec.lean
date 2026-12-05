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

public import Papers.arxiv_2608_07272.AbelianMath
public import Papers.arxiv_2608_07272.CyclicDecompCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Completeness Specifications for Cyclic-Decomposition Subroutines

This module proves completeness specifications on valid finite abelian group tables for the
Word-RAM subroutines in `CyclicDecompProg`:

* `Papers.arxiv_2608_07272.nsmulAProg_spec_equiv`: binary doubling computes `m • x`.
* `Papers.arxiv_2608_07272.findZeroProg_complete`: unique idempotent search finds `0`.
* `Papers.arxiv_2608_07272.SylowLoaded` and `Papers.arxiv_2608_07272.extractSylowProg_complete`:
  projection onto `torsionSubgroup α (p ^ e)` populates a dense bijection in `inP`/`elemOfP`/
  `idxInP`.
* `Papers.arxiv_2608_07272.PartialDecompLoaded`,
  `Papers.arxiv_2608_07272.cosetOrderProg_complete`,
  `Papers.arxiv_2608_07272.findMaxOrderCosetProg_complete`,
  `Papers.arxiv_2608_07272.liftGeneratorProg_complete`: exact quotient-order computation,
  maximal-order selection, and generator lifting matching `pgroup_lift_extends`.
-/

public section

namespace Papers.arxiv_2608_07272

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Group-Equivalence Bridge for Table Operations -/

/-- Pull back an `AddCommGroup` along an equivalence `e : α ≃ Fin n` matching `A`. -/
theorem tableAdd_eq {n : ℕ} {A : Fin n → Fin n → Fin n} {α : Type} [AddCommGroup α]
    (e : α ≃ Fin n) (hA : ∀ x y : α, A (e x) (e y) = e (x + y))
    {s : Memory.State} (hL : TableLoaded A s) (x y : α) :
    s.mem (addAddr n (e x).1 (e y).1) = (e (x + y)).1 := by
  rw [hL.2 (e x) (e y), hA x y]

/-- `nsmulAProg` computes `m • x` for any abelian group `α` transported along `e : α ≃ Fin n`. -/
theorem nsmulAProg_spec_equiv {n : ℕ} {A : Fin n → Fin n → Fin n} {α : Type} [AddCommGroup α]
    (e : α ≃ Fin n) (hA : ∀ x y : α, A (e x) (e y) = e (x + y))
    {s : Memory.State} (hL : TableLoaded A s) (x : α) (m : ℕ) :
    (Memory.spec 0).clientResult s (nsmulAProg ((n, (e 0).1), ((e x).1, m))) =
      (1, (e (m • x)).1) := by
  let G : AddCommGroup (Fin n) :=
    { add := A
      zero := e 0
      neg := fun a => e (-(e.symm a))
      sub := fun a b => e (e.symm a - e.symm b)
      sub_eq_add_neg := fun a b => by
        change e (e.symm a - e.symm b) = A a (e (-e.symm b))
        rw [← e.apply_symm_apply a, hA, e.symm_apply_apply, sub_eq_add_neg]
      add_assoc := fun a b c => by
        change A (A a b) c = A a (A b c)
        rw [← e.apply_symm_apply a, ← e.apply_symm_apply b, ← e.apply_symm_apply c,
          hA, hA, hA, hA, add_assoc]
      zero_add := fun a => by
        change A (e 0) a = a
        rw [← e.apply_symm_apply a, hA, zero_add]
      add_zero := fun a => by
        change A a (e 0) = a
        rw [← e.apply_symm_apply a, hA, add_zero]
      add_comm := fun a b => by
        change A a b = A b a
        rw [← e.apply_symm_apply a, ← e.apply_symm_apply b, hA, hA, add_comm]
      neg_add_cancel := fun a => by
        change A (e (-e.symm a)) a = e 0
        rw [← e.apply_symm_apply a, hA, e.symm_apply_apply, neg_add_cancel]
      nsmul := fun k a => e (k • e.symm a)
      nsmul_zero := fun a => by
        change e (0 • e.symm a) = e 0
        rw [zero_smul]
      nsmul_succ := fun k a => by
        change e ((k + 1) • e.symm a) = A (e (k • e.symm a)) a
        rw [← e.apply_symm_apply a, hA, e.symm_apply_apply, succ_nsmul]
      zsmul := fun k a => e (k • e.symm a)
      zsmul_zero' := fun a => by
        change e ((0 : ℤ) • e.symm a) = e 0
        rw [zero_smul]
      zsmul_succ' := fun k a => by
        change e (((k.succ : ℕ) : ℤ) • e.symm a) = A (e ((k : ℤ) • e.symm a)) a
        rw [← e.apply_symm_apply a, hA, e.symm_apply_apply, Nat.succ_eq_add_one,
          Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
      zsmul_neg' := fun k a => by
        change e (Int.negSucc k • e.symm a) = e (-e.symm (e (((k.succ : ℕ) : ℤ) • e.symm a)))
        rw [e.symm_apply_apply, Int.negSucc_eq, neg_zsmul, Nat.succ_eq_add_one,
          Nat.cast_add, Nat.cast_one] }
  have hspec := nsmulAProg_spec hL G (fun _ _ => rfl) (e x) m
  have hns : G.nsmul m (e x) = e (m • x) := by
    change e (m • e.symm (e x)) = e (m • x)
    rw [e.symm_apply_apply]
  change (Memory.spec 0).clientResult s (nsmulAProg ((n, (e 0).1), ((e x).1, m))) =
    (1, (G.nsmul m (e x)).1) at hspec
  rw [hns] at hspec
  exact hspec

/-- `findZeroProg` locates the unique identity `e 0` on any valid abelian group table. -/
theorem findZeroProg_complete {n : ℕ} {A : Fin n → Fin n → Fin n} {α : Type} [AddCommGroup α]
    (e : α ≃ Fin n) (hA : ∀ x y : α, A (e x) (e y) = e (x + y))
    {s : Memory.State} (hL : TableLoaded A s) (hn : 0 < n) :
    (Memory.spec 0).clientResult s (findZeroProg n) = (1, (e 0).1) := by
  have hidem : ∀ x : Fin n, A x x = x ↔ x = e 0 := by
    intro x
    constructor
    · intro hx
      have h1 : e (e.symm x + e.symm x) = e (e.symm x) := by
        rw [← hA, e.apply_symm_apply, hx]
      have h2 : e.symm x + e.symm x = e.symm x := e.injective h1
      have h3 : e.symm x = 0 := by
        have := add_right_cancel (b := e.symm x) (by simpa [zero_add] using h2)
        exact this
      rw [← e.apply_symm_apply x, h3]
    · rintro rfl; rw [hA, add_zero]
  rw [clientResult_findZeroProg_pos hn]
  have hinv := iterate_invariant_of findZeroStep n
    (fun rem (st : ℕ × (ℕ × ℕ)) t =>
      t = s ∧ st.1 + rem = n ∧
      (st.1 ≤ (e 0).1 → st.2.1 = 0) ∧
      ((e 0).1 < st.1 → st.2.1 = 1 ∧ st.2.2 = (e 0).1))
    (fun rem ⟨x, cnt, z⟩ t ⟨ht, hsum, hle, hgt⟩ => by
      subst t
      dsimp only at hsum hle hgt
      rw [clientResult_findZeroStep, clientState_findZeroStep]
      have hxlt : x < n := by omega
      have hread : s.mem (addAddr n x x) = (A ⟨x, hxlt⟩ ⟨x, hxlt⟩).1 := hL.2 ⟨x, hxlt⟩ ⟨x, hxlt⟩
      rw [hread]
      by_cases heq : (A ⟨x, hxlt⟩ ⟨x, hxlt⟩).1 = x
      · rw [ite_eq_left heq]
        have hx0 : (⟨x, hxlt⟩ : Fin n) = e 0 := (hidem ⟨x, hxlt⟩).mp (Fin.ext heq)
        have hxe : x = (e 0).1 := congrArg Fin.val hx0
        have hcnt0 : cnt = 0 := hle (by omega)
        exact ⟨rfl, by omega, fun h => by dsimp only at h; omega,
          fun _ => ⟨by dsimp only; omega, hxe⟩⟩
      · rw [ite_eq_right heq]
        have hxne : x ≠ (e 0).1 := fun h => by
          have : (⟨x, hxlt⟩ : Fin n) = e 0 := Fin.ext h
          exact heq (congrArg Fin.val ((hidem ⟨x, hxlt⟩).mpr this))
        refine ⟨rfl, by omega, fun h => hle (by omega), fun h => hgt (by omega)⟩)
    (n := n) (a := (0, (0, 0))) (s := s)
    ⟨rfl, Nat.zero_add _, fun _ => rfl, fun h => absurd h (Nat.not_lt_zero _)⟩
  rcases hinv with ⟨_, hsum, _, hgt⟩
  have hlt : (e 0).1 <
      ((Memory.spec 0).clientResult s (iterate findZeroStep n n (0, (0, 0)))).1 := by
    have := (e 0).2; omega
  obtain ⟨hcnt1, hz⟩ := hgt hlt
  dsimp only
  rw [ite_eq_left hcnt1, hz]

/-! ### Sylow Subgroup Extraction Completeness (`extractSylowProg_complete`) -/

/-- Memory invariant describing the Sylow `p`-subgroup `P = torsionSubgroup α q` stored densely
in `inP`/`elemOfP`/`idxInP`. -/
@[expose] def SylowLoaded {n : ℕ} {α : Type} [AddCommGroup α] (base : ℕ) (e : α ≃ Fin n)
    (q : ℕ) (s : Memory.State) : Prop :=
  (∀ x : α, (x ∈ torsionSubgroup α q → s.mem (inPBase base n + (e x).1) = 1) ∧
    (x ∉ torsionSubgroup α q → s.mem (inPBase base n + (e x).1) = 0)) ∧
  (∀ i < q, ∃ y : torsionSubgroup α q, s.mem (elemOfPBase base n + i) = (e y.1).1) ∧
  (∀ y : torsionSubgroup α q,
    s.mem (idxInPBase base n + (e y.1).1) < q ∧
    s.mem (elemOfPBase base n + s.mem (idxInPBase base n + (e y.1).1)) = (e y.1).1) ∧
  (∀ i < q, s.mem (idxInPBase base n + s.mem (elemOfPBase base n + i)) = i)

theorem extractSylowProg_complete {n base p e_exp m : ℕ} {A : Fin n → Fin n → Fin n}
    {α : Type} [AddCommGroup α] (e : α ≃ Fin n)
    (hA : ∀ x y : α, A (e x) (e y) = e (x + y))
    (hp : Nat.Prime p) (hpm : ¬ p ∣ m) (hqm : p ^ e_exp * m = n)
    (hbase : 2 + n * n ≤ base) {s : Memory.State} (hL : TableLoaded A s) :
    let q := p ^ e_exp
    (Memory.spec 0).clientResult s (extractSylowProg (((base, n), ((e 0).1, q)), m)) = 1 ∧
    TableLoaded A ((Memory.spec 0).clientState s
      (extractSylowProg (((base, n), ((e 0).1, q)), m))) ∧
    SylowLoaded base e q ((Memory.spec 0).clientState s
      (extractSylowProg (((base, n), ((e 0).1, q)), m))) := by
  let _ : Fintype α := Fintype.ofEquiv (Fin n) e.symm
  let q := p ^ e_exp
  have hcardα : Fintype.card α = n := by rw [Fintype.card_congr e, Fintype.card_fin]
  have hqm' : q * m = Fintype.card α := hqm.trans hcardα.symm
  have hcop : Nat.Coprime q m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left e_exp
  have hcardP : Nat.card (torsionSubgroup α q) = q :=
    card_torsionSubgroup_eq_prime_pow hp hpm hqm'
  have hq_le_n : q ≤ n := by
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h => hpm (h ▸ dvd_zero p)
    nlinarith
  have hmem_iff : ∀ y : α, y ∈ torsionSubgroup α q ↔ ∃ x : α, m • x = y :=
    mem_torsionSubgroup_iff_exists_nsmul hqm' hcop
  have hfill := fillRange_spec (inPBase base n) 0 n s
  set s1 := (Memory.spec 0).clientState s (fillRange ((inPBase base n, 0), n))
  have hL1 : TableLoaded A s1 :=
    tableLoaded_of_preserves hL fun a ha => hfill.2.1 a (by grind)
  let Inv (rem : ℕ) (st : ℕ × (ℕ × ℕ)) (t : Memory.State) : Prop :=
    st.1 + rem = n ∧ st.2.1 = 1 ∧ st.2.2 ≤ q ∧ TableLoaded A t ∧
    (∀ y : α, ((∃ j : Fin n, j.1 < st.1 ∧ m • e.symm j = y) →
        t.mem (inPBase base n + (e y).1) = 1) ∧
      (¬(∃ j : Fin n, j.1 < st.1 ∧ m • e.symm j = y) →
        t.mem (inPBase base n + (e y).1) = 0)) ∧
    (∀ i < st.2.2, ∃ y : α, (∃ j : Fin n, j.1 < st.1 ∧ m • e.symm j = y) ∧
      t.mem (elemOfPBase base n + i) = (e y).1) ∧
    (∀ y : α, (∃ j : Fin n, j.1 < st.1 ∧ m • e.symm j = y) →
      t.mem (idxInPBase base n + (e y).1) < st.2.2 ∧
      t.mem (elemOfPBase base n + t.mem (idxInPBase base n + (e y).1)) = (e y).1) ∧
    (∀ i < st.2.2, t.mem (idxInPBase base n + t.mem (elemOfPBase base n + i)) = i)
  have hstep : ∀ rem st t, Inv (rem + 1) st t →
      Inv rem ((Memory.spec 0).clientResult t
        (extractSylowStep ((((base, n), ((e 0).1, q)), m), st)))
        ((Memory.spec 0).clientState t
          (extractSylowStep ((((base, n), ((e 0).1, q)), m), st))) := by
    rintro rem ⟨x, ok, cnt⟩ t ⟨hsum, hok, hcnt_le, hLt, hinP, helem, hidx, hinv_i⟩
    dsimp only at hsum hok hcnt_le hinP helem hidx hinv_i
    have hxlt : x < n := by omega
    let xF : Fin n := ⟨x, hxlt⟩
    let y : α := m • e.symm xF
    have hyP : y ∈ torsionSubgroup α q := (hmem_iff y).mpr ⟨e.symm xF, rfl⟩
    have hns : (Memory.spec 0).clientResult t (nsmulAProg ((n, (e 0).1), (x, m))) =
        (1, (e y).1) := by
      have := nsmulAProg_spec_equiv e hA hLt (e.symm xF) m
      simpa only [e.apply_symm_apply] using this
    subst hok
    have hstep_run := extractSylowStep_of_ok (base := base) (q := q) (cnt := cnt) hns (e y).2
    have hres_eq : (Memory.spec 0).clientResult t
        (extractSylowStep ((((base, n), ((e 0).1, q)), m), (x, (1, cnt)))) =
        (if t.mem (inPBase base n + (e y).1) = 0 then
          if cnt < q then (x + 1, (1, cnt + 1)) else (x + 1, (0, cnt))
        else (x + 1, (1, cnt))) := by
      have := congrArg Prod.fst hstep_run; dsimp only at this
      rw [this]; split_ifs <;> rfl
    have hst_eq : (Memory.spec 0).clientState t
        (extractSylowStep ((((base, n), ((e 0).1, q)), m), (x, (1, cnt)))) =
        (if t.mem (inPBase base n + (e y).1) = 0 then
          if cnt < q then
            ⟨Function.update (Function.update (Function.update t.mem (inPBase base n + (e y).1) 1)
              (elemOfPBase base n + cnt) (e y).1) (idxInPBase base n + (e y).1) cnt, t.frontier⟩
          else t
        else t) := by
      have := congrArg Prod.snd hstep_run; dsimp only at this
      rw [this]; split_ifs <;> rfl
    rw [hres_eq, hst_eq]
    have hy_inP := hinP y
    by_cases hseen : ∃ j : Fin n, j.1 < x ∧ m • e.symm j = y
    · have h1 : t.mem (inPBase base n + (e y).1) = 1 := hy_inP.1 hseen
      rw [ite_eq_right (by omega : ¬ t.mem (inPBase base n + (e y).1) = 0),
        ite_eq_right (by omega : ¬ t.mem (inPBase base n + (e y).1) = 0)]
      have hiff : ∀ z : α, (∃ j : Fin n, j.1 < x + 1 ∧ m • e.symm j = z) ↔
          (∃ j : Fin n, j.1 < x ∧ m • e.symm j = z) := fun z => by
        constructor
        · rintro ⟨j, hj, rfl⟩
          by_cases hjx : j.1 = x
          · have hjeq : j = xF := Fin.ext hjx
            subst hjeq; exact hseen
          · exact ⟨j, by omega, rfl⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
      refine ⟨by omega, rfl, hcnt_le, hLt, fun z => ?_, fun i hi => ?_, fun z hz => ?_, hinv_i⟩
      · exact ⟨fun h => (hinP z).1 ((hiff z).mp h),
          fun h => (hinP z).2 (fun h' => h ((hiff z).mpr h'))⟩
      · obtain ⟨w, hw, hwe⟩ := helem i hi; exact ⟨w, (hiff w).mpr hw, hwe⟩
      · exact hidx z ((hiff z).mp hz)
    · have h0 : t.mem (inPBase base n + (e y).1) = 0 := hy_inP.2 hseen
      have hcnt_lt : cnt < q := by
        let f : Fin (cnt + 1) → torsionSubgroup α q := fun k =>
          if hk : k.1 < cnt then
            let w := Classical.choose (helem k.1 hk)
            ⟨w, (hmem_iff w).mpr (let ⟨j, _, hj⟩ := (Classical.choose_spec (helem k.1 hk)).1;
              ⟨e.symm j, hj⟩)⟩
          else ⟨y, hyP⟩
        have hfinj : Function.Injective f := by
          intro a b hab
          by_cases ha : a.1 < cnt <;> by_cases hb : b.1 < cnt
          · simp only [f, ha, hb, ↓reduceDIte, Subtype.mk.injEq] at hab
            have hsa := (Classical.choose_spec (helem a.1 ha)).2
            have hsb := (Classical.choose_spec (helem b.1 hb)).2
            have heq : t.mem (elemOfPBase base n + a.1) = t.mem (elemOfPBase base n + b.1) := by
              rw [hsa, hsb, hab]
            have hia := hinv_i a.1 ha
            have hib := hinv_i b.1 hb
            rw [heq, hib] at hia
            exact Fin.ext hia.symm
          · simp only [f, ha, hb, ↓reduceDIte, Subtype.mk.injEq] at hab
            have hw := (Classical.choose_spec (helem a.1 ha)).1
            rw [hab] at hw; exact absurd hw hseen
          · simp only [f, ha, hb, ↓reduceDIte, Subtype.mk.injEq] at hab
            have hw := (Classical.choose_spec (helem b.1 hb)).1
            rw [← hab] at hw; exact absurd hw hseen
          · exact Fin.ext (by omega)
        have hcard_le : Fintype.card (Fin (cnt + 1)) ≤ Nat.card (torsionSubgroup α q) := by
          rw [← Nat.card_eq_fintype_card]
          exact Nat.card_le_card_of_injective f hfinj
        rw [Fintype.card_fin, hcardP] at hcard_le
        omega
      rw [ite_eq_left h0, ite_eq_left hcnt_lt, ite_eq_left h0, ite_eq_left hcnt_lt]
      set t' : Memory.State :=
        ⟨Function.update
          (Function.update
            (Function.update t.mem (inPBase base n + (e y).1) 1)
            (elemOfPBase base n + cnt) (e y).1)
          (idxInPBase base n + (e y).1) cnt, t.frontier⟩
      have hiff : ∀ z : α, (∃ j : Fin n, j.1 < x + 1 ∧ m • e.symm j = z) ↔
          z = y ∨ (∃ j : Fin n, j.1 < x ∧ m • e.symm j = z) := fun z => by
        constructor
        · rintro ⟨j, hj, rfl⟩
          by_cases hjx : j.1 = x
          · exact Or.inl (by have : j = xF := Fin.ext hjx; subst this; rfl)
          · exact Or.inr ⟨j, by omega, rfl⟩
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨xF, by dsimp only [xF]; omega, rfl⟩
          · exact ⟨j, by omega, rfl⟩
      refine ⟨by omega, rfl, by dsimp only; omega, ?_, ?_, ?_, ?_, ?_⟩
      · exact tableLoaded_of_preserves hLt fun a ha => by
          dsimp only [t']
          rw [Function.update_of_ne (by grind),
            Function.update_of_ne (by grind),
            Function.update_of_ne (by grind)]
      · intro z
        have ht'z : t'.mem (inPBase base n + (e z).1) =
            Function.update t.mem (inPBase base n + (e y).1) 1 (inPBase base n + (e z).1) := by
          dsimp only [t']
          rw [Function.update_of_ne (by grind),
            Function.update_of_ne (by grind)]
        rw [ht'z]
        by_cases hzy : z = y
        · subst hzy
          rw [Function.update_self]
          exact ⟨fun _ => rfl, fun h => absurd ((hiff y).mpr (Or.inl rfl)) h⟩
        · have hne : inPBase base n + (e z).1 ≠ inPBase base n + (e y).1 := fun h =>
            hzy (e.injective (Fin.ext (by omega)))
          rw [Function.update_of_ne hne]
          exact ⟨fun h => (hinP z).1 (((hiff z).mp h).resolve_left hzy),
            fun h => (hinP z).2 (fun h' => h ((hiff z).mpr (Or.inr h')))⟩
      · intro i hi
        dsimp only at hi ⊢
        dsimp only [t']
        rw [Function.update_of_ne (by grind)]
        by_cases hic : i = cnt
        · subst hic
          rw [Function.update_self]
          exact ⟨y, (hiff y).mpr (Or.inl rfl), rfl⟩
        · rw [Function.update_of_ne (by omega),
            Function.update_of_ne (by grind)]
          obtain ⟨w, hw, hwe⟩ := helem i (by omega)
          exact ⟨w, (hiff w).mpr (Or.inr hw), hwe⟩
      · intro z hz
        dsimp only at hz ⊢
        dsimp only [t']
        by_cases hzy : z = y
        · subst hzy
          rw [Function.update_self]
          refine ⟨by omega, ?_⟩
          rw [Function.update_of_ne (by grind),
            Function.update_self]
        · have hne : idxInPBase base n + (e z).1 ≠ idxInPBase base n + (e y).1 := fun h =>
            hzy (e.injective (Fin.ext (by omega)))
          rw [Function.update_of_ne hne,
            Function.update_of_ne (by grind),
            Function.update_of_ne (by grind)]
          have hz' : ∃ j : Fin n, j.1 < x ∧ m • e.symm j = z :=
            ((hiff z).mp hz).resolve_left hzy
          obtain ⟨hlt, heq⟩ := hidx z hz'
          refine ⟨by omega, ?_⟩
          rw [Function.update_of_ne (by grind),
            Function.update_of_ne (by grind),
            Function.update_of_ne (by grind)]
          exact heq
      · intro i hi
        dsimp only at hi ⊢
        by_cases hic : i = cnt
        · subst hic
          have helem_i : t'.mem (elemOfPBase base n + i) = (e y).1 := by
            dsimp only [t']
            rw [Function.update_of_ne (by grind),
              Function.update_self]
          rw [helem_i]
          dsimp only [t']
          rw [Function.update_self]
        · have helem_i : t'.mem (elemOfPBase base n + i) = t.mem (elemOfPBase base n + i) := by
            dsimp only [t']
            rw [Function.update_of_ne (by grind),
              Function.update_of_ne (by omega),
              Function.update_of_ne (by grind)]
          rw [helem_i]
          obtain ⟨w, hw, hwe⟩ := helem i (by omega)
          have hwy : w ≠ y := fun h => hseen (h ▸ hw)
          have hne : idxInPBase base n + t.mem (elemOfPBase base n + i) ≠
              idxInPBase base n + (e y).1 := by
            rw [hwe]; intro h; exact hwy (e.injective (Fin.ext (by omega)))
          dsimp only [t']
          rw [Function.update_of_ne hne,
            Function.update_of_ne (by grind),
            Function.update_of_ne (by grind)]
          exact hinv_i i (by omega)
  have hinit : Inv n (0, (1, 0)) s1 := by
    refine ⟨Nat.zero_add _, rfl, Nat.zero_le _, hL1, fun y => ?_,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
    exact ⟨fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _),
      fun _ => hfill.1 (e y).1 (e y).2⟩
  have hend := iterate_invariant_of extractSylowStep (((base, n), ((e 0).1, q)), m)
    Inv hstep (n := n) (a := (0, (1, 0))) (s := s1) hinit
  rcases hend with ⟨hsum, hok, hcnt_le, hL2, hinP2, helem2, hidx2, hinv2⟩
  set st := (Memory.spec 0).clientResult s1
    (iterate extractSylowStep (((base, n), ((e 0).1, q)), m) n (0, (1, 0)))
  set s2 := (Memory.spec 0).clientState s1
    (iterate extractSylowStep (((base, n), ((e 0).1, q)), m) n (0, (1, 0)))
  have hst1 : st.1 = n := by omega
  have hall_iff : ∀ y : α, (∃ j : Fin n, j.1 < st.1 ∧ m • e.symm j = y) ↔
      y ∈ torsionSubgroup α q := fun y => by
    rw [hst1, hmem_iff]
    constructor
    · rintro ⟨j, _, rfl⟩; exact ⟨e.symm j, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨e x, (e x).2, by rw [e.symm_apply_apply]⟩
  have hcnt_eq : st.2.2 = q := by
    apply le_antisymm hcnt_le
    let g : torsionSubgroup α q → Fin st.2.2 := fun y =>
      ⟨s2.mem (idxInPBase base n + (e y.1).1), (hidx2 y.1 ((hall_iff y.1).mpr y.2)).1⟩
    have hginj : Function.Injective g := by
      intro y₁ y₂ heq
      have hval : s2.mem (idxInPBase base n + (e y₁.1).1) =
          s2.mem (idxInPBase base n + (e y₂.1).1) := congrArg Fin.val heq
      have h1 := (hidx2 y₁.1 ((hall_iff y₁.1).mpr y₁.2)).2
      have h2 := (hidx2 y₂.1 ((hall_iff y₂.1).mpr y₂.2)).2
      rw [hval] at h1
      exact Subtype.ext (e.injective (Fin.ext (h1.symm.trans h2)))
    have hcard_le : Nat.card (torsionSubgroup α q) ≤ Fintype.card (Fin st.2.2) := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective g hginj
    rw [Fintype.card_fin, hcardP] at hcard_le
    exact hcard_le
  have hc_end : st.2.1 = 1 ∧ st.2.2 = q ∧ (e 0).1 < n := ⟨hok, hcnt_eq, (e 0).2⟩
  have hz_inP : s2.mem (inPBase base n + (e 0).1) = 1 :=
    (hinP2 0).1 ((hall_iff 0).mpr (torsionSubgroup α q).zero_mem)
  have hrun := extractSylowProg_run base n (e 0).1 q m s
  dsimp only
  rw [hrun.1, hrun.2, ite_eq_left hc_end, ite_eq_left hz_inP]
  refine ⟨rfl, hL2, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨fun h => (hinP2 x).1 ((hall_iff x).mpr h),
      fun h => (hinP2 x).2 (fun h' => h ((hall_iff x).mp h'))⟩
  · intro i hi
    obtain ⟨y, hy, hye⟩ := helem2 i (hcnt_eq ▸ hi)
    exact ⟨⟨y, (hall_iff y).mp hy⟩, hye⟩
  · intro y
    have ⟨hlt, heq⟩ := hidx2 y.1 ((hall_iff y.1).mpr y.2)
    change s2.mem (idxInPBase base n + (e y.1).1) < q ∧
      s2.mem (elemOfPBase base n + s2.mem (idxInPBase base n + (e y.1).1)) = (e y.1).1
    rw [← hcnt_eq]
    exact ⟨hlt, heq⟩
  · intro i hi; exact hinv2 i (hcnt_eq ▸ hi)

/-! ### Partial `p`-Group Decomposition Memory Invariant & Read-Only Subroutines -/

/-- Memory invariant for the partial decomposition `D` of the Sylow `p`-subgroup
`P = torsionSubgroup α q` (`q = p ^ e_exp`) and its quotient coset table `P / H_t`. -/
@[expose] def PartialDecompLoaded {n : ℕ} {α : Type} [AddCommGroup α] (base : ℕ) (e : α ≃ Fin n)
    {p e_exp q t_len : ℕ} (hp : Nat.Prime p)
    (D : PGroupPartialDecomp (P := torsionSubgroup α q) p e_exp t_len)
    (numCosets zeroCoset : ℕ) (s : Memory.State) : Prop :=
  SylowLoaded base e q s ∧
  (∀ j : Fin t_len, s.mem (localDBase base n + j.1) = p ^ D.exp j) ∧
  (∀ j : Fin t_len, s.mem (localGBase base n + j.1) = (e (D.gen j).1).1) ∧
  (∀ r < ∏ j : Fin t_len, p ^ D.exp j,
    s.mem (elemOfHBase base n + r) =
      (e (evalSpan D.gen (mixedRadixTuple (fun j => p ^ D.exp j) r)).1).1) ∧
  (∀ c : TupleGroup (fun j => p ^ D.exp j),
    s.mem (hRankBase base n + s.mem (idxInPBase base n + (e (evalSpan D.gen c).1).1)) =
      mixedRadixRank (fun j => p ^ D.exp j) c) ∧
  numCosets * (∏ j : Fin t_len, p ^ D.exp j) = q ∧
  (∀ i < q, s.mem (cosetIDBase base n + i) < numCosets) ∧
  (∀ u < numCosets, ∃ x : torsionSubgroup α q,
    s.mem (repBase base n + u) = (e x.1).1 ∧
    s.mem (cosetIDBase base n + s.mem (idxInPBase base n + (e x.1).1)) = u) ∧
  (∀ x y : torsionSubgroup α q,
    s.mem (cosetIDBase base n + s.mem (idxInPBase base n + (e x.1).1)) =
      s.mem (cosetIDBase base n + s.mem (idxInPBase base n + (e y.1).1)) ↔
    x - y ∈ D.subgroup hp.pos) ∧
  zeroCoset = s.mem (cosetIDBase base n + s.mem (idxInPBase base n + (e 0).1))

/-- `cosetOrderProg` computes the exact minimal `p`-power order `p ^ a` of coset `u` in
`P / H_t`. -/
theorem cosetOrderProg_complete {n base p e_exp t_len numCosets zeroCoset u : ℕ}
    {A : Fin n → Fin n → Fin n} {α : Type} [AddCommGroup α] (e : α ≃ Fin n)
    (hA : ∀ x y : α, A (e x) (e y) = e (x + y))
    (hp : Nat.Prime p)
    {D : PGroupPartialDecomp (P := torsionSubgroup α (p ^ e_exp)) p e_exp t_len}
    {s : Memory.State} (hL : TableLoaded A s)
    (hP : PartialDecompLoaded base e hp D numCosets zeroCoset s)
    (hu : u < numCosets) :
    let q := p ^ e_exp
    let res := (Memory.spec 0).clientResult s
      (cosetOrderProg (((base, n), ((e 0).1, p)), ((q, e_exp), ((numCosets, zeroCoset), u))))
    ∃ x : torsionSubgroup α q,
      s.mem (repBase base n + u) = (e x.1).1 ∧
      res.1.1 = 1 ∧ res.1.2 ≤ e_exp ∧ res.2 = p ^ res.1.2 ∧
      p ^ res.1.2 • x ∈ D.subgroup hp.pos ∧
      ∀ b < res.1.2, p ^ b • x ∉ D.subgroup hp.pos := by
  let q := p ^ e_exp
  rcases hP with ⟨hSyl, _, _, _, _, _, hcid_lt, hrep, hcid_iff, hzc⟩
  obtain ⟨x, hx_rep, hx_cid⟩ := hrep u hu
  refine ⟨x, hx_rep, ?_⟩
  have hmem_iff_zc : ∀ y : torsionSubgroup α q,
      s.mem (cosetIDBase base n + s.mem (idxInPBase base n + (e y.1).1)) = zeroCoset ↔
      y ∈ D.subgroup hp.pos := fun y => by
    rw [hzc]
    have h0 := hcid_iff y 0
    simpa only [AddSubgroup.coe_zero, sub_zero] using h0
  by_cases huz : u = zeroCoset
  · subst huz; rw [clientResult_cosetOrderProg_eq]
    have hxH : x ∈ D.subgroup hp.pos := (hmem_iff_zc x).mp hx_cid
    exact ⟨rfl, Nat.zero_le _, rfl, by simpa using hxH, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rw [clientResult_cosetOrderProg_ne huz]
    have hxnotH : x ∉ D.subgroup hp.pos := fun h =>
      huz (hx_cid.symm.trans ((hmem_iff_zc x).mpr h))
    have hxe : p ^ e_exp • x = 0 := Subtype.ext (mem_torsionSubgroup_iff.mp x.2)
    obtain ⟨aMin, haMin_le, haMin_mem, haMin_min⟩ :=
      exists_min_quot_exp (D.subgroup hp.pos) x hxe
    have haMin_pos : 1 ≤ aMin := by
      by_contra h0
      have : aMin = 0 := by omega
      subst this; exact hxnotH (by simpa using haMin_mem)
    let Inv (st : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) (t : Memory.State) : Prop :=
      t = s ∧ st.1.1 = 1 ∧ st.2.1.1 ≤ aMin ∧ st.2.1.2 = p ^ st.2.1.1 ∧
      st.1.2 < numCosets ∧
      s.mem (cosetIDBase base n + s.mem (idxInPBase base n + (e (p ^ st.2.1.1 • x).1).1)) =
        st.1.2 ∧
      (st.2.2 = 0 ↔ st.2.1.1 = aMin)
    have hbw := boundedWhile_spec_and_cost (fun _ st => st.2.2 ≠ 0) cosetOrderStep
      (((base, n), ((e 0).1, p)), ((q, e_exp), (numCosets, zeroCoset)))
      Inv (fun st _ => aMin - st.2.1.1) (3 * (Nat.log 2 p + 1) + 5)
      (fun st _ ⟨_, _, hle, _, _, _, hstop⟩ h0 => by
        exact not_not.mpr (hstop.mpr (by omega)))
      (fun ⟨⟨ok, cur⟩, ⟨⟨a, ord⟩, cont⟩⟩ t
          ⟨ht, hok, hale, hord, hcur_lt, hcur_cid, hstop⟩ hcont => by
        subst t
        dsimp only at hok hale hord hcur_lt hcur_cid hstop hcont ⊢
        have halt : a < aMin := by
          have hne : a ≠ aMin := fun h => hcont (hstop.mpr h)
          omega
        have hae : a < e_exp := lt_of_lt_of_le halt haMin_le
        have hord_div : ord ≤ q / p := by
          rw [hord]
          refine (Nat.le_div_iff_mul_le hp.pos).mpr ?_
          rw [← pow_succ]
          exact Nat.pow_le_pow_right hp.pos (by omega)
        have hcost : memoryCost (cosetOrderStep
            (((((base, n), ((e 0).1, p)), ((q, e_exp), (numCosets, zeroCoset)))),
              ((ok, cur), ((a, ord), cont)))) s ≤ 3 * (Nat.log 2 p + 1) + 5 :=
          memoryCost_cosetOrderStep_le s
        obtain ⟨rElem, hr_eq, hr_cid⟩ := hrep cur hcur_lt
        have hr_diff : rElem - p ^ a • x ∈ D.subgroup hp.pos :=
          (hcid_iff rElem (p ^ a • x)).mp (hr_cid.trans hcur_cid.symm)
        have hpr_diff : p • rElem - p ^ (a + 1) • x ∈ D.subgroup hp.pos := by
          have : p • rElem - p ^ (a + 1) • x = p • (rElem - p ^ a • x) := by
            rw [smul_sub, ← mul_nsmul', pow_succ']
          rw [this]; exact (D.subgroup hp.pos).nsmul_mem hr_diff p
        have hns : (Memory.spec 0).clientResult s
            (nsmulAProg ((n, (e 0).1), ((e rElem.1).1, p))) = (1, (e (p • rElem).1).1) := by
          simpa only [AddSubgroup.coe_nsmul] using nsmulAProg_spec_equiv e hA hL rElem.1 p
        have hpr_inP : s.mem (inPBase base n + (e (p • rElem).1).1) = 1 :=
          (hSyl.1 (p • rElem).1).1 (p • rElem).2
        have hpr_idx_lt : s.mem (idxInPBase base n + (e (p • rElem).1).1) < q :=
          (hSyl.2.2.1 (p • rElem)).1
        set nxt := s.mem (cosetIDBase base n + s.mem (idxInPBase base n + (e (p • rElem).1).1))
        have hnxt_eq : nxt = s.mem (cosetIDBase base n +
            s.mem (idxInPBase base n + (e (p ^ (a + 1) • x).1).1)) :=
          (hcid_iff (p • rElem) (p ^ (a + 1) • x)).mpr hpr_diff
        have hnxt_lt : nxt < numCosets := hcid_lt _ hpr_idx_lt
        subst hok
        have hc1 : 1 = 1 ∧ a < e_exp ∧ cur < numCosets ∧ 2 ≤ p ∧ ord ≤ q / p :=
          ⟨rfl, hae, hcur_lt, hp.two_le, hord_div⟩
        have hstep_eval : (Memory.spec 0).clientResult s (cosetOrderStep
            (((((base, n), ((e 0).1, p)), ((q, e_exp), (numCosets, zeroCoset)))),
              ((1, cur), ((a, ord), cont)))) =
            if nxt = zeroCoset then ((1, nxt), ((a + 1, ord * p), 0))
            else if a + 1 < e_exp then ((1, nxt), ((a + 1, ord * p), 1))
            else ((0, zeroCoset), ((a + 1, ord * p), 0)) :=
          clientResult_cosetOrderStep_of_ok hc1 hr_eq (e rElem.1).2 hns (e (p • rElem).1).2
            hpr_inP rfl hpr_idx_lt rfl hnxt_lt
        have hst_pres : (Memory.spec 0).clientState s (cosetOrderStep
            (((((base, n), ((e 0).1, p)), ((q, e_exp), (numCosets, zeroCoset)))),
              ((1, cur), ((a, ord), cont)))) = s :=
          clientState_cosetOrderStep _ s
        refine ⟨hcost, ?_, ?_⟩
        · rw [hst_pres, hstep_eval]
          by_cases hdone : a + 1 = aMin
          · have hnxt_zc : nxt = zeroCoset := by
              rw [hnxt_eq, hmem_iff_zc, hdone]; exact haMin_mem
            rw [ite_eq_left hnxt_zc]
            exact ⟨rfl, rfl, by dsimp only; omega, by rw [hord, pow_succ], hnxt_lt, hnxt_eq.symm,
              by simp [hdone]⟩
          · have hlt' : a + 1 < aMin := by omega
            have hnxt_ne : nxt ≠ zeroCoset := by
              rw [hnxt_eq, ne_eq, hmem_iff_zc]; exact haMin_min (a + 1) hlt'
            have hae' : a + 1 < e_exp := lt_of_lt_of_le hlt' haMin_le
            rw [ite_eq_right hnxt_ne, ite_eq_left hae']
            exact ⟨rfl, rfl, by dsimp only; omega, by rw [hord, pow_succ], hnxt_lt, hnxt_eq.symm,
              by simp [hdone]⟩
        · rw [hstep_eval]
          split_ifs <;> dsimp only <;> omega)
      e_exp ((1, u), ((0, 1), 1)) s
      ⟨rfl, rfl, Nat.zero_le _, rfl, hu, by simpa using hx_cid,
        ⟨fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega⟩⟩
      (by dsimp only; omega)
    rcases hbw with ⟨_, ⟨_, hok_end, hale_end, hord_end, _, _, hstop_iff⟩, hstop⟩
    have ha_eq : ((Memory.spec 0).clientResult s (boundedWhile (fun _ st => st.2.2 ≠ 0)
        cosetOrderStep (((base, n), ((e 0).1, p)), ((q, e_exp), (numCosets, zeroCoset)))
        e_exp ((1, u), ((0, 1), 1)))).2.1.1 = aMin :=
      hstop_iff.mp (not_not.mp hstop)
    dsimp only
    dsimp only [q] at hale_end ha_eq hord_end hok_end
    refine ⟨hok_end, by omega, hord_end, ?_, ?_⟩
    · rw [ha_eq]; exact haMin_mem
    · rw [ha_eq]; exact haMin_min

/-- `findMaxOrderCosetProg` finds a coset of maximal quotient order `p ^ bestExp ≥ p` whenever
`H_t` is a proper subgroup of `P` (`hSize < q`). -/
theorem findMaxOrderCosetProg_complete {n base p e_exp t_len numCosets zeroCoset : ℕ}
    {A : Fin n → Fin n → Fin n} {α : Type} [AddCommGroup α] (e : α ≃ Fin n)
    (hA : ∀ x y : α, A (e x) (e y) = e (x + y))
    (hp : Nat.Prime p)
    {D : PGroupPartialDecomp (P := torsionSubgroup α (p ^ e_exp)) p e_exp t_len}
    {s : Memory.State} (hL : TableLoaded A s)
    (hP : PartialDecompLoaded base e hp D numCosets zeroCoset s)
    (hproper : ∏ j : Fin t_len, p ^ D.exp j < p ^ e_exp) :
    let q := p ^ e_exp
    let res := (Memory.spec 0).clientResult s
      (findMaxOrderCosetProg (((base, n), ((e 0).1, p)), ((q, e_exp), (numCosets, zeroCoset))))
    res.1.1 = 1 ∧ res.1.2 < numCosets ∧ 1 ≤ res.2.1 ∧ res.2.1 ≤ e_exp ∧
    res.2.2 = p ^ res.2.1 ∧
    (∀ y : torsionSubgroup α q, p ^ res.2.1 • y ∈ D.subgroup hp.pos) ∧
    ∃ x : torsionSubgroup α q,
      s.mem (repBase base n + res.1.2) = (e x.1).1 ∧
      p ^ res.2.1 • x ∈ D.subgroup hp.pos ∧
      ∀ b < res.2.1, p ^ b • x ∉ D.subgroup hp.pos := by
  let q := p ^ e_exp
  have hnc_ge2 : 2 ≤ numCosets := by
    have hmul := hP.2.2.2.2.2.1
    by_contra hlt
    have hle1 : numCosets ≤ 1 := by omega
    have hpos : 0 < ∏ j : Fin t_len, p ^ D.exp j :=
      Finset.prod_pos fun j _ => pow_pos hp.pos (D.exp j)
    nlinarith
  dsimp only
  rw [clientResult_findMaxOrderCosetProg]
  let Inv (rem : ℕ) (st : ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) (t : Memory.State) : Prop :=
    t = s ∧ st.1 + rem = numCosets ∧ st.2.1.1 = 1 ∧
    st.2.1.2 < numCosets ∧ st.2.2.1 ≤ e_exp ∧ st.2.2.2 = p ^ st.2.2.1 ∧
    (st.1 = 0 → st.2.1.2 = 0 ∧ st.2.2.1 = 0) ∧
    (∀ u < st.1, ∀ x : torsionSubgroup α q,
      s.mem (repBase base n + u) = (e x.1).1 → p ^ st.2.2.1 • x ∈ D.subgroup hp.pos) ∧
    (0 < st.1 → ∃ x : torsionSubgroup α q,
      s.mem (repBase base n + st.2.1.2) = (e x.1).1 ∧
      p ^ st.2.2.1 • x ∈ D.subgroup hp.pos ∧
      ∀ b < st.2.2.1, p ^ b • x ∉ D.subgroup hp.pos)
  have hinv := iterate_invariant_of findMaxOrderStep
    (((base, n), ((e 0).1, p)), ((q, e_exp), (numCosets, zeroCoset))) Inv
    (fun rem ⟨u, ⟨ok, bestU⟩, ⟨bestExp, bestOrd⟩⟩ t
        ⟨ht, hsum, hok, hbu_lt, hbe_le, hbo_eq, hu0_init, hall_u, hex_b⟩ => by
      subst t
      dsimp only at hsum hok hbu_lt hbe_le hbo_eq hu0_init hall_u hex_b ⊢
      have hult : u < numCosets := by omega
      obtain ⟨xu, hxu_rep, hok_u, ha_le, hord_u, hxu_mem, hxu_min⟩ :=
        cosetOrderProg_complete e hA hp hL hP hult
      set resU := (Memory.spec 0).clientResult s
        (cosetOrderProg (((base, n), ((e 0).1, p)), ((q, e_exp), ((numCosets, zeroCoset), u))))
      subst hok
      have hfm := findMaxOrderStep_of_ok (bestU := bestU) (bestExp := bestExp) (bestOrd := bestOrd)
        hok_u
      rw [hfm.1, hfm.2]
      by_cases hlt : bestExp < resU.1.2
      · rw [ite_eq_left hlt]
        refine ⟨rfl, by omega, rfl, hult, ha_le, hord_u, fun h => by dsimp only at h; omega,
          fun u' hu' y hy => ?_, fun _ => ⟨xu, hxu_rep, hxu_mem, hxu_min⟩⟩
        by_cases hu'eq : u' = u
        · subst hu'eq
          have hyx : y = xu := Subtype.ext (e.injective (Fin.ext (hy.symm.trans hxu_rep)))
          subst hyx; exact hxu_mem
        · have hy_b := hall_u u' (by dsimp only at hu'; omega) y hy
          have hpow : p ^ resU.1.2 = p ^ (resU.1.2 - bestExp) * p ^ bestExp := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
          rw [hpow, mul_nsmul']
          exact (D.subgroup hp.pos).nsmul_mem hy_b _
      · rw [ite_eq_right hlt]
        refine ⟨rfl, by omega, rfl, hbu_lt, hbe_le, hbo_eq, fun h => by dsimp only at h; omega,
          fun u' hu' y hy => ?_, fun _ => ?_⟩
        · by_cases hu'eq : u' = u
          · subst hu'eq
            have hyx : y = xu := Subtype.ext (e.injective (Fin.ext (hy.symm.trans hxu_rep)))
            subst hyx
            have hpow : p ^ bestExp = p ^ (bestExp - resU.1.2) * p ^ resU.1.2 := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            rw [hpow, mul_nsmul']
            exact (D.subgroup hp.pos).nsmul_mem hxu_mem _
          · exact hall_u u' (by dsimp only at hu'; omega) y hy
        · by_cases hu0 : u = 0
          · obtain ⟨hbu0, hbe0⟩ := hu0_init hu0
            subst hu0 hbu0 hbe0
            have h0 : resU.1.2 = 0 := by omega
            exact ⟨xu, hxu_rep, by rw [h0] at hxu_mem; exact hxu_mem,
              fun _ hb => absurd hb (Nat.not_lt_zero _)⟩
          · exact hex_b (by omega))
    (n := numCosets) (a := (0, ((1, 0), (0, 1)))) (s := s)
    ⟨rfl, Nat.zero_add _, rfl, by dsimp only; omega, Nat.zero_le _, rfl,
      fun _ => ⟨rfl, rfl⟩,
      fun _ h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.lt_irrefl _)⟩
  rcases hinv with ⟨_, hsum, hok, hbu_lt, hbe_le, hbo_eq, _, hall_u, hex_b⟩
  set st := (Memory.spec 0).clientResult s
    (iterate findMaxOrderStep (((base, n), ((e 0).1, p)), ((q, e_exp), (numCosets, zeroCoset)))
      numCosets (0, ((1, 0), (0, 1))))
  have hst1 : st.1 = numCosets := by omega
  have hall_P : ∀ y : torsionSubgroup α q, p ^ st.2.2.1 • y ∈ D.subgroup hp.pos := by
    intro y
    set uy := s.mem (cosetIDBase base n + s.mem (idxInPBase base n + (e y.1).1))
    have huy_lt : uy < numCosets := hP.2.2.2.2.2.2.1 _ (hP.1.2.2.1 y).1
    obtain ⟨ry, hry_rep, hry_cid⟩ := hP.2.2.2.2.2.2.2.1 uy huy_lt
    have hry_mem := hall_u uy (hst1 ▸ huy_lt) ry hry_rep
    have hdiff : y - ry ∈ D.subgroup hp.pos :=
      (hP.2.2.2.2.2.2.2.2.1 y ry).mp hry_cid.symm
    have hsum_eq : p ^ st.2.2.1 • y = p ^ st.2.2.1 • (y - ry) + p ^ st.2.2.1 • ry := by
      rw [smul_sub, sub_add_cancel]
    rw [hsum_eq]
    exact (D.subgroup hp.pos).add_mem ((D.subgroup hp.pos).nsmul_mem hdiff _) hry_mem
  have hbe_pos : 1 ≤ st.2.2.1 := by
    by_contra h0
    have hbe0 : st.2.2.1 = 0 := by omega
    have hall_mem : ∀ y : torsionSubgroup α q, y ∈ D.subgroup hp.pos := fun y => by
      simpa [hbe0] using hall_P y
    -- Since `numCosets ≥ 2`, there exists `u1 ≠ zeroCoset`, whose rep is NOT in `D.subgroup`.
    have hne_ex : ∃ u1 < numCosets, u1 ≠ zeroCoset := by
      by_cases hz0 : zeroCoset = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, Ne.symm hz0⟩
    obtain ⟨u1, hu1_lt, hu1_ne⟩ := hne_ex
    obtain ⟨x1, _, hx1_cid⟩ := hP.2.2.2.2.2.2.2.1 u1 hu1_lt
    have hx1_eq_zc : u1 = zeroCoset := by
      rw [← hx1_cid, hP.2.2.2.2.2.2.2.2.2]
      have h0 := (hP.2.2.2.2.2.2.2.2.1 x1 0).mpr (by simpa using hall_mem x1)
      simpa only [AddSubgroup.coe_zero] using h0
    exact hu1_ne hx1_eq_zc
  exact ⟨hok, hbu_lt, hbe_pos, hbe_le, hbo_eq, hall_P, hex_b (by omega)⟩

/-- Helper lemma: dividing `mixedRadixRank d c` by `prefixProd d j` and taking `% d j` recovers
`(c j).val`, matching the iterative `remRk % d_j`, `remRk / d_j` decoding in `liftGenStep`. -/
private theorem mixedRadixRank_div_prefixProd_mod {k : ℕ} {d : Fin k → ℕ}
    (hd : ∀ j, 0 < d j) (c : TupleGroup d) (j : Fin k) :
    (mixedRadixRank d c / prefixProd d j.1) % d j = (c j).val := by
  have : ∀ i, NeZero (d i) := fun i => ⟨(hd i).ne'⟩
  have hlt := ZMod.val_lt (c j)
  have h := congrArg (fun f => (f j).val) (mixedRadixTuple_mixedRadixRank hd c)
  rw [mixedRadixTuple_apply, stride_eq_prefixProd, ZMod.val_natCast,
    Nat.mod_eq_of_lt (Nat.mod_lt _ (hd j))] at h
  exact h

/-- `liftGeneratorProg` returns `(1, (e g_new.1).1)` where `g_new` is the exact lifted generator
from `pgroup_lift_extends`. -/
theorem liftGeneratorProg_complete {n base p e_exp t_len numCosets zeroCoset at_exp : ℕ}
    {A : Fin n → Fin n → Fin n} {α : Type} [AddCommGroup α] (e : α ≃ Fin n)
    (hA : ∀ x y : α, A (e x) (e y) = e (x + y))
    (hp : Nat.Prime p)
    {D : PGroupPartialDecomp (P := torsionSubgroup α (p ^ e_exp)) p e_exp t_len}
    {s : Memory.State} (hL : TableLoaded A s)
    (hP : PartialDecompLoaded base e hp D numCosets zeroCoset s)
    {x : torsionSubgroup α (p ^ e_exp)}
    (hx_min : ∀ b < at_exp, p ^ b • x ∉ D.subgroup hp.pos)
    {c : TupleGroup (fun j => p ^ D.exp j)}
    (hx_eq : p ^ at_exp • x = evalSpan D.gen c) :
    let q := p ^ e_exp
    let hSize := ∏ j : Fin t_len, p ^ D.exp j
    let g_new : torsionSubgroup α q :=
      x + ∑ j : Fin t_len, ((p ^ D.exp j - (c j).val / p ^ at_exp) % p ^ D.exp j) • D.gen j
    (Memory.spec 0).clientResult s
      (liftGeneratorProg (((base, n), ((e 0).1, q)), ((hSize, t_len), (p ^ at_exp, (e x.1).1)))) =
      (1, (e g_new.1).1) := by
  let q := p ^ e_exp
  let hSize := ∏ j : Fin t_len, p ^ D.exp j
  let d : Fin t_len → ℕ := fun j => p ^ D.exp j
  have hd_pos : ∀ j, 0 < d j := fun j => pow_pos hp.pos _
  have hd_le_q : ∀ j, d j ≤ q := fun j => by
    have h1 : d j ∣ hSize := Finset.dvd_prod_of_mem d (Finset.mem_univ j)
    have h2 : hSize ∣ q := ⟨numCosets, by rw [mul_comm]; exact hP.2.2.2.2.2.1.symm⟩
    exact Nat.le_of_dvd (pow_pos hp.pos _) (dvd_trans h1 h2)
  have hat_le : ∀ j : Fin t_len, at_exp ≤ D.exp j := by
    intro j; by_contra hlt
    obtain ⟨c', _, hc'⟩ := D.prefix_exponent j x
    exact hx_min (D.exp j) (by omega) ((D.mem_subgroup_iff hp.pos _).mpr ⟨c', hc'.symm⟩)
  have hdiv : ∀ j : Fin t_len, p ^ at_exp ∣ (c j).val :=
    pgroup_lift_divisible hp D hat_le hx_eq
  have hbest_pos : 1 ≤ p ^ at_exp := Nat.one_le_pow _ _ hp.pos
  have hns1 : (Memory.spec 0).clientResult s
      (nsmulAProg ((n, (e 0).1), ((e x.1).1, p ^ at_exp))) =
      (1, (e (evalSpan D.gen c).1).1) := by
    rw [← hx_eq]
    simpa only [AddSubgroup.coe_nsmul] using nsmulAProg_spec_equiv e hA hL x.1 (p ^ at_exp)
  set w := evalSpan D.gen c
  have hw_inP : s.mem (inPBase base n + (e w.1).1) = 1 :=
    (hP.1.1 w.1).1 w.2
  have hw_idx_lt : s.mem (idxInPBase base n + (e w.1).1) < q := (hP.1.2.2.1 w).1
  have hw_rk : s.mem (hRankBase base n + s.mem (idxInPBase base n + (e w.1).1)) =
      mixedRadixRank d c := hP.2.2.2.2.1 c
  have hrk_lt : mixedRadixRank d c < hSize := mixedRadixRank_lt hd_pos c
  have helem_rk : s.mem (elemOfHBase base n + mixedRadixRank d c) = (e w.1).1 := by
    rw [hP.2.2.2.1 _ hrk_lt, mixedRadixTuple_mixedRadixRank hd_pos c]
  dsimp only
  rw [clientResult_liftGeneratorProg_of_ok hns1 (e w.1).2 (e x.1).2 hw_inP rfl hw_idx_lt hw_rk
    hrk_lt helem_rk]
  let Inv (rem : ℕ) (st : ℕ × ((ℕ × ℕ) × ℕ)) (t : Memory.State) : Prop :=
    t = s ∧ st.1 + rem = t_len ∧ st.2.1.1 = 1 ∧
    st.2.2 = mixedRadixRank d c / prefixProd d st.1 ∧
    st.2.1.2 = (e (x + ∑ i ∈ Finset.univ.filter (fun i : Fin t_len => i.1 < st.1),
      ((d i - (c i).val / p ^ at_exp) % d i) • D.gen i).1).1
  have hinv := iterate_invariant_of liftGenStep (((base, n), ((e 0).1, q)), p ^ at_exp) Inv
    (fun rem ⟨j, ⟨ok, curX⟩, remRk⟩ t ⟨ht, hsum, hok, hrem_eq, hcur_eq⟩ => by
      subst t
      dsimp only at hsum hok hrem_eq hcur_eq ⊢
      have hjlt : j < t_len := by omega
      let jF : Fin t_len := ⟨j, hjlt⟩
      have hdj : s.mem (localDBase base n + j) = d jF := hP.2.1 jF
      have hgj : s.mem (localGBase base n + j) = (e (D.gen jF).1).1 := hP.2.2.1 jF
      have hmod_eq : remRk % d jF = (c jF).val := by
        rw [hrem_eq]; exact mixedRadixRank_div_prefixProd_mod hd_pos c jF
      have hdiv0 : remRk % d jF % p ^ at_exp = 0 := by
        rw [hmod_eq]; exact Nat.mod_eq_zero_of_dvd (hdiv jF)
      set curElem : torsionSubgroup α q :=
        x + ∑ i ∈ Finset.univ.filter (fun i : Fin t_len => i.1 < j),
          ((d i - (c i).val / p ^ at_exp) % d i) • D.gen i
      have hcur_lt : curX < n := by rw [hcur_eq]; exact (e curElem.1).2
      have hc2 : 1 ≤ d jF ∧ d jF ≤ q ∧ (e (D.gen jF).1).1 < n ∧ 1 ≤ p ^ at_exp ∧ curX < n :=
        ⟨hd_pos jF, hd_le_q jF, (e (D.gen jF).1).2, hbest_pos, hcur_lt⟩
      set coeff := (d jF - (c jF).val / p ^ at_exp) % d jF
      have hns2 : (Memory.spec 0).clientResult s
          (nsmulAProg ((n, (e 0).1), ((e (D.gen jF).1).1, coeff))) =
          (1, (e (coeff • D.gen jF).1).1) := by
        simpa only [AddSubgroup.coe_nsmul] using
          nsmulAProg_spec_equiv e hA hL (D.gen jF).1 coeff
      have hadd_read : s.mem (addAddr n curX (e (coeff • D.gen jF).1).1) =
          (e (curElem + coeff • D.gen jF).1).1 := by
        rw [hcur_eq]; exact tableAdd_eq e hA hL curElem.1 (coeff • D.gen jF).1
      subst hok
      have hlg := liftGenStep_of_ok hdj hgj hc2 hdiv0
        (by simpa only [hmod_eq] using hns2) (e (coeff • D.gen jF).1).2
        hadd_read (e (curElem + coeff • D.gen jF).1).2
      rw [hlg.1, hlg.2]
      refine ⟨rfl, by omega, rfl, ?_, ?_⟩
      · dsimp only
        rw [hrem_eq, Nat.div_div_eq_div_mul, prefixProd_succ d hjlt]
      · dsimp only
        have hset : Finset.univ.filter (fun i : Fin t_len => i.1 < j + 1) =
            insert jF (Finset.univ.filter (fun i : Fin t_len => i.1 < j)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, jF]
          omega
        have hnotmem : jF ∉ Finset.univ.filter (fun i : Fin t_len => i.1 < j) := by
          simp [jF]
        rw [hset, Finset.sum_insert hnotmem, add_comm (coeff • D.gen jF), ← add_assoc])
    (n := t_len) (a := (0, ((1, (e x.1).1), mixedRadixRank d c))) (s := s)
    ⟨rfl, Nat.zero_add _, rfl, by simp, by simp⟩
  rcases hinv with ⟨_, hsum, hok_end, _, hcur_end⟩
  set st := (Memory.spec 0).clientResult s
    (iterate liftGenStep (((base, n), ((e 0).1, q)), p ^ at_exp) t_len
      (0, ((1, (e x.1).1), mixedRadixRank d c)))
  have hst1 : st.1 = t_len := by omega
  have hfilt : Finset.univ.filter (fun i : Fin t_len => i.1 < st.1) = Finset.univ := by
    ext i; simp [hst1]
  rw [hfilt] at hcur_end
  have hcond : st.2.1.1 = 1 ∧ st.2.1.2 < n := ⟨hok_end, by rw [hcur_end]; exact (e _).2⟩
  rw [ite_eq_left hcond, hcur_end]

end Papers.arxiv_2608_07272
