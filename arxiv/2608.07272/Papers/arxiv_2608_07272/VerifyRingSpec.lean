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

public import Papers.arxiv_2608_07272.VerifyRingRowsProg
public import Papers.arxiv_2608_07272.VerifyAbelian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Ring Verification: Correctness Specifications (Algorithms 2 & 3)

This module proves exact functional correctness for every Word-RAM subroutine of Algorithm 2
(`alg:bilinear`, `main.tex:521-548`) and Algorithm 3 (`alg:main`, `main.tex:627-641`) in
Youlong Ding, *"Linear-Time Verification of Rings and Fields"* (`arXiv:2608.07272`), given
`RingTablesLoaded A M` and a certified abelian coordinate system `AbelianCertLoaded base A`.

## Main results

* `Papers.arxiv_2608_07272.computeStructConstsProg_spec`: correctness of structure-constant
  computation and order verification (`d_i · c_{ij} = 0` and `d_j · c_{ij} = 0`).
* `Papers.arxiv_2608_07272.buildPhiRowsProg_spec`: correctness of `k`-row odometer generator
  reconstruction `φ_i[ry] = M̃(g_i, τ(ry))`.
* `Papers.arxiv_2608_07272.checkDistRowsProg_spec`: correctness of the `O(n²)` odometer row sweep
  comparing `M` against `M̃`.
* `Papers.arxiv_2608_07272.verifyDistributiveProg_spec`: Algorithm 2 accepts iff
  `IsBiadditive A M`.
* `Papers.arxiv_2608_07272.checkGenAssocProg_spec`: Algorithm 3's `O(k³)` loop accepts iff `M`
  is associative on all generator triples `(g_i, g_j, g_l)`.
-/

public section

namespace Papers.arxiv_2608_07272

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### 1. Algebraic Bridges Between `Fin n` and `TupleGroup d` -/

private theorem d_le_prod {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 2 ≤ d i) (i : Fin k) :
    d i ≤ ∏ j : Fin k, d j :=
  Nat.le_of_dvd (Finset.prod_pos fun j _ => by have := hd j; omega)
    (Finset.dvd_prod_of_mem d (Finset.mem_univ i))

private theorem eq_of_equiv_add {n k : ℕ} {A : Fin n → Fin n → Fin n}
    {d : Fin k → ℕ} (σ : Fin n ≃ TupleGroup d)
    (hhom : ∀ x y : Fin n, σ (A x y) = σ x + σ y) (a b : TupleGroup d) :
    A (σ.symm a) (σ.symm b) = σ.symm (a + b) := by
  apply σ.injective
  rw [hhom, σ.apply_symm_apply, σ.apply_symm_apply, σ.apply_symm_apply]

private theorem nsmulAProg_tuple {n k z : ℕ} {A : Fin n → Fin n → Fin n}
    {d : Fin k → ℕ} (σ : Fin n ≃ TupleGroup d)
    (hhom : ∀ x y : Fin n, σ (A x y) = σ x + σ y) (h0 : (σ.symm 0).1 = z)
    {s : Memory.State} (hA : TableLoaded A s) (a : TupleGroup d) (m : ℕ) :
    (Memory.spec 0).clientResult s (nsmulAProg ((n, z), ((σ.symm a).1, m))) =
      (1, (σ.symm (m • a)).1) := by
  let G : AddCommGroup (Fin n) := Equiv.addCommGroup σ
  have hG_add : ∀ x y : Fin n, G.add x y = A x y := fun x y => by
    apply σ.injective
    rw [hhom]
    exact Equiv.apply_symm_apply σ (σ x + σ y)
  have hG_zero : G.zero = σ.symm 0 := rfl
  have hG_nsmul : ∀ m' : ℕ, G.nsmul m' (σ.symm a) = σ.symm (m' • a) := fun m' => by
    induction m' with
    | zero =>
      rw [zero_smul]
      exact (G.nsmul_zero (σ.symm a)).trans hG_zero
    | succ m' ih =>
      rw [succ_nsmul]
      have hsucc : G.nsmul (m' + 1) (σ.symm a) = G.add (G.nsmul m' (σ.symm a)) (σ.symm a) :=
        G.nsmul_succ m' (σ.symm a)
      rw [hsucc, ih, hG_add]
      exact eq_of_equiv_add σ hhom (m' • a) a
  have hspec := nsmulAProg_spec hA G hG_add (σ.symm a) m
  rw [hG_zero, h0, hG_nsmul] at hspec
  exact hspec

private theorem rebuiltMul_zero_right {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)]
    (c : Fin k → Fin k → TupleGroup d) (hcR : ∀ i j : Fin k, d j • c i j = 0)
    (x : TupleGroup d) :
    rebuiltMul (AddEquiv.refl (TupleGroup d)) c x 0 = 0 := by
  have h := rebuiltMul_add_right (AddEquiv.refl (TupleGroup d)) c hcR x 0 0
  rw [zero_add] at h
  exact add_right_cancel (by simpa using h.symm :
    rebuiltMul (AddEquiv.refl (TupleGroup d)) c x 0 +
      rebuiltMul (AddEquiv.refl (TupleGroup d)) c x 0 =
    0 + rebuiltMul (AddEquiv.refl (TupleGroup d)) c x 0)

private theorem rebuiltMul_zero_left {k : ℕ} {d : Fin k → ℕ} [∀ i, NeZero (d i)]
    (c : Fin k → Fin k → TupleGroup d) (hcL : ∀ i j : Fin k, d i • c i j = 0)
    (y : TupleGroup d) :
    rebuiltMul (AddEquiv.refl (TupleGroup d)) c 0 y = 0 := by
  have h := rebuiltMul_add_left (AddEquiv.refl (TupleGroup d)) c hcL y 0 0
  rw [zero_add] at h
  exact add_right_cancel (by simpa using h.symm :
    rebuiltMul (AddEquiv.refl (TupleGroup d)) c 0 y +
      rebuiltMul (AddEquiv.refl (TupleGroup d)) c 0 y =
    0 + rebuiltMul (AddEquiv.refl (TupleGroup d)) c 0 y)

private theorem rebuiltMul_unitVec {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 2 ≤ d i)
    (c : Fin k → Fin k → TupleGroup d) (i j : Fin k) :
    rebuiltMul (AddEquiv.refl (TupleGroup d)) c (unitVec d i) (unitVec d j) = c i j := by
  have hgen := rebuiltMul_generator_left hd (AddEquiv.refl (TupleGroup d)) c i (unitVec d j)
  dsimp only [AddEquiv.refl_symm, AddEquiv.refl_apply] at hgen
  rw [hgen]
  have hsingle : ∀ l : Fin k,
      (unitVec d j l).val • c i l = if l = j then c i j else 0 := fun l => by
    by_cases h : l = j
    · subst h
      simp only [↓reduceIte, unitVec_apply]
      have : Fact (1 < d l) := ⟨by have := hd l; omega⟩
      rw [ZMod.val_one, one_smul]
    · simp only [h, ↓reduceIte, unitVec_apply, ZMod.val_zero, zero_smul]
  simp [hsingle]

private theorem isBiadditive_iff_tupleGroup {n k : ℕ} {A M : Fin n → Fin n → Fin n}
    {d : Fin k → ℕ} (σ : Fin n ≃ TupleGroup d)
    (hhom : ∀ x y : Fin n, σ (A x y) = σ x + σ y) :
    IsBiadditive A M ↔
      IsBiadditive (· + ·) (fun a b : TupleGroup d => σ (M (σ.symm a) (σ.symm b))) := by
  rw [isBiadditive_iff, isBiadditive_iff]
  constructor
  · rintro ⟨hL, hR⟩
    refine ⟨fun a b c => ?_, fun a b c => ?_⟩
    · rw [← eq_of_equiv_add σ hhom b c, hL, hhom]
    · rw [← eq_of_equiv_add σ hhom b c, hR, hhom]
  · rintro ⟨hL, hR⟩
    refine ⟨fun x y z => ?_, fun x y z => ?_⟩
    · apply σ.injective
      have hyz : A y z = σ.symm (σ y + σ z) := by
        apply σ.injective; rw [hhom, σ.apply_symm_apply]
      rw [hhom, hyz]
      simpa only [σ.symm_apply_apply] using hL (σ x) (σ y) (σ z)
    · apply σ.injective
      have hyz : A y z = σ.symm (σ y + σ z) := by
        apply σ.injective; rw [hhom, σ.apply_symm_apply]
      rw [hhom, hyz]
      simpa only [σ.symm_apply_apply] using hR (σ x) (σ y) (σ z)

/-! ### 2. Structure Constants Spec (`computeStructConstsProg_spec`) -/

/-- Exact functional specification of `computeStructConstsProg`: under `RingTablesLoaded A M` and
a certified abelian decomposition `σ : Fin n ≃ TupleGroup d`, returns a `0`/`1` bit equal to `1`
iff `d_i · c_{ij} = 0` and `d_j · c_{ij} = 0` for all `i, j < k`, and on acceptance stores
`cArr[i * n + j] = M(g_i, g_j)` for all `i, j < k`. -/
theorem computeStructConstsProg_spec {n base k z : ℕ} {A M : Fin n → Fin n → Fin n}
    {d : Fin k → ℕ} (hbase : 2 + 2 * (n * n) ≤ base)
    (hc : 1 ≤ n ∧ k ≤ n ∧ z < n)
    (σ : Fin n ≃ TupleGroup d) (hhom : ∀ x y : Fin n, σ (A x y) = σ x + σ y)
    (h0 : (σ.symm 0).1 = z)
    {s : Memory.State} (hR : RingTablesLoaded A M s)
    (hord : OrdersAndStridesLoaded base n d s)
    (hgen : ∀ i : Fin k, s.mem (outGBase base n + i.1) = (σ.symm (unitVec d i)).1) :
    let prog := computeStructConstsProg ((base, n), (k, z))
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    let cT : Fin k → Fin k → TupleGroup d :=
      fun i j => σ (M (σ.symm (unitVec d i)) (σ.symm (unitVec d j)))
    res ≤ 1 ∧
    (res = 1 ↔ ∀ i j : Fin k, d i • cT i j = 0 ∧ d j • cT i j = 0) ∧
    (res = 1 → ∀ i j : Fin k,
      s'.mem (cArrBase base n + i.1 * n + j.1) = (σ.symm (cT i j)).1) := by
  let cT : Fin k → Fin k → TupleGroup d :=
    fun i j => σ (M (σ.symm (unitVec d i)) (σ.symm (unitVec d j)))
  have hgi_lt : ∀ i : Fin k, (σ.symm (unitVec d i)).1 < n := fun i => (σ.symm _).2
  have hdi_le : ∀ i : Fin k, d i ≤ n := fun i => hord.2.1 ▸ d_le_prod hord.1 i
  have hinner : ∀ (i : Fin k) (u : Memory.State),
      RingTablesLoaded A M u → OrdersAndStridesLoaded base n d u →
      (∀ l : Fin k, u.mem (outGBase base n + l.1) = (σ.symm (unitVec d l)).1) →
      let st := (Memory.spec 0).clientResult u
        (iterate computeStructConstsInner (((base, n), (k, z)), i.1) k (0, 1))
      let u' := (Memory.spec 0).clientState u
        (iterate computeStructConstsInner (((base, n), (k, z)), i.1) k (0, 1))
      st.2 ≤ 1 ∧
      (st.2 = 1 ↔ ∀ j : Fin k, d i • cT i j = 0 ∧ d j • cT i j = 0) ∧
      (st.2 = 1 → ∀ j : Fin k,
        u'.mem (cArrBase base n + i.1 * n + j.1) = (σ.symm (cT i j)).1) ∧
      (∀ a, a < cArrBase base n + i.1 * n ∨ cArrBase base n + i.1 * n + k ≤ a →
        u'.mem a = u.mem a) := by
    intro i u huR huord hugen
    let InvJ (rem : ℕ) (st : ℕ × ℕ) (t : Memory.State) : Prop :=
      st.1 + rem = k ∧ st.2 ≤ 1 ∧
      (∀ a, a < cArrBase base n + i.1 * n ∨ cArrBase base n + i.1 * n + k ≤ a →
        t.mem a = u.mem a) ∧
      (st.2 = 1 ↔ ∀ j : Fin k, j.1 < st.1 → d i • cT i j = 0 ∧ d j • cT i j = 0) ∧
      (st.2 = 1 → ∀ j : Fin k, j.1 < st.1 →
        t.mem (cArrBase base n + i.1 * n + j.1) = (σ.symm (cT i j)).1)
    have hinvJ := iterate_invariant_of computeStructConstsInner (((base, n), (k, z)), i.1) InvJ
      (fun rem ⟨j, ok'⟩ t ⟨hsum, hok_le, hpres, hiff, hmem⟩ => by
        dsimp only at hsum hok_le hiff hmem
        have hj_lt : j < k := by omega
        let jF : Fin k := ⟨j, hj_lt⟩
        have htR : RingTablesLoaded A M t :=
          ringTablesLoaded_of_preserves huR fun a ha =>
            hpres a (Or.inl (by grind))
        have htord : OrdersAndStridesLoaded base n d t :=
          ordersAndStridesLoaded_of_preserves huord fun a _ ha2 =>
            hpres a (Or.inl (by grind))
        have htgen : ∀ l : Fin k, t.mem (outGBase base n + l.1) = (σ.symm (unitVec d l)).1 :=
          fun l => (hpres _ (Or.inl (by
            grind))).trans (hugen l)
        by_cases hok1 : ok' = 1
        · subst hok1
          have hmul_val : t.mem (mulAddr n (σ.symm (unitVec d i)).1 (σ.symm (unitVec d jF)).1) =
              (σ.symm (cT i jF)).1 := by
            rw [htR.2 (σ.symm (unitVec d i)) (σ.symm (unitVec d jF))]
            dsimp only [cT]; rw [σ.symm_apply_apply]
          have htgen_j : t.mem (outGBase base n + j) = (σ.symm (unitVec d jF)).1 := htgen jF
          have htd_j : t.mem (outDBase base n + j) = d jF := htord.2.2.1 jF
          have hcs := computeStructConstsInner_of_ok (k := k) (z := z) (htgen i) htgen_j
            (htord.2.2.1 i) htd_j ⟨hgi_lt i, hgi_lt jF, hdi_le i, hdi_le jF⟩
            hmul_val (σ.symm (cT i jF)).2
          rw [hcs.1, hcs.2]
          let t1 : Memory.State :=
            ⟨Function.update t.mem (cArrBase base n + i.1 * n + j) (σ.symm (cT i jF)).1,
              t.frontier⟩
          have ht1A : TableLoaded A t1 :=
            tableLoaded_of_preserves htR.1 fun a ha => by
              dsimp only [t1]
              exact Function.update_of_ne (by grind) _ _
          have hr1 := nsmulAProg_tuple σ hhom h0 ht1A (cT i jF) (d i)
          have hr2 := nsmulAProg_tuple σ hhom h0 ht1A (cT i jF) (d jF)
          dsimp only [t1] at hr1 hr2
          rw [hr1]
          have hpres1 : ∀ a, a < cArrBase base n + i.1 * n ∨
              cArrBase base n + i.1 * n + k ≤ a → t1.mem a = u.mem a := fun a ha => by
            dsimp only [t1]
            rw [Function.update_of_ne (by omega)]
            exact hpres a ha
          have hmem1 : ∀ j' : Fin k, j'.1 < j + 1 →
              t1.mem (cArrBase base n + i.1 * n + j'.1) = (σ.symm (cT i j')).1 := fun j' hj' => by
            dsimp only [t1]
            by_cases hjeq : j'.1 = j
            · have hj'eq : j' = jF := Fin.ext hjeq
              subst hj'eq; rw [Function.update_self]
            · rw [Function.update_of_ne (by omega)]
              exact hmem rfl j' (by omega)
          have hzero_iff : ∀ a : TupleGroup d, (σ.symm a).1 = z ↔ a = 0 := fun a => by
            constructor
            · intro h; apply σ.symm.injective; exact Fin.ext (h.trans h0.symm)
            · intro h; subst h; exact h0
          by_cases hc1 : (1 : ℕ) = 1 ∧ (σ.symm (d i • cT i jF)).1 = z
          · rw [ite_eq_left hc1, hr2]
            have hci : d i • cT i jF = 0 := (hzero_iff _).mp hc1.2
            by_cases hc2 : (1 : ℕ) = 1 ∧ (σ.symm (d jF • cT i jF)).1 = z
            · rw [ite_eq_left hc2]
              have hcj : d jF • cT i jF = 0 := (hzero_iff _).mp hc2.2
              refine ⟨by dsimp only; omega, le_rfl, hpres1, ⟨fun _ j' hj' => ?_, fun _ => rfl⟩,
                fun _ => hmem1⟩
              by_cases hjeq : j'.1 = j
              · have hj'eq : j' = jF := Fin.ext hjeq; subst hj'eq; exact ⟨hci, hcj⟩
              · exact hiff.mp rfl j' (by omega)
            · rw [ite_eq_right hc2]
              refine ⟨by dsimp only; omega, Nat.zero_le 1, hpres1,
                ⟨fun h => absurd h Nat.zero_ne_one, fun hall => ?_⟩,
                fun h => absurd h Nat.zero_ne_one⟩
              exact absurd ⟨rfl, (hzero_iff _).mpr (hall jF (Nat.lt_succ_self j)).2⟩ hc2
          · rw [ite_eq_right hc1]
            refine ⟨by dsimp only; omega, Nat.zero_le 1, hpres1,
              ⟨fun h => absurd h Nat.zero_ne_one, fun hall => ?_⟩,
              fun h => absurd h Nat.zero_ne_one⟩
            exact absurd ⟨rfl, (hzero_iff _).mpr (hall jF (Nat.lt_succ_self j)).1⟩ hc1
        · have hne := computeStructConstsInner_of_ne (base := base) (n := n) (k := k) (z := z)
            (i := i.1) (j := j) hok1 t
          rw [hne.1, hne.2]
          refine ⟨by dsimp only; omega, Nat.zero_le 1, hpres,
            ⟨fun h => absurd h Nat.zero_ne_one, fun hall => ?_⟩,
            fun h => absurd h Nat.zero_ne_one⟩
          exact absurd (hiff.mpr fun j' hj' => hall j' (by omega)) hok1)
      (n := k) (a := (0, 1)) (s := u)
      ⟨Nat.zero_add _, le_rfl, fun _ _ => rfl, ⟨fun _ j hj => by omega, fun _ => rfl⟩,
        fun _ j hj => by omega⟩
    rcases hinvJ with ⟨hsum0, hok_le, hpres, hiff, hmem⟩
    have hfst : ((Memory.spec 0).clientResult u
        (iterate computeStructConstsInner (((base, n), (k, z)), i.1) k (0, 1))).1 = k := by omega
    refine ⟨hok_le, ?_, ?_, hpres⟩
    · rw [hiff, hfst]; exact ⟨fun h j => h j j.2, fun h j _ => h j⟩
    · intro h j; exact hmem h j (by omega)
  have hcp := computeStructConstsProg_of_ok (base := base) hc s
  dsimp only; rw [hcp.1, hcp.2]
  let InvI (rem : ℕ) (st : ℕ × ℕ) (u : Memory.State) : Prop :=
    st.1 + rem = k ∧ st.2 ≤ 1 ∧
    RingTablesLoaded A M u ∧ OrdersAndStridesLoaded base n d u ∧
    (∀ l : Fin k, u.mem (outGBase base n + l.1) = (σ.symm (unitVec d l)).1) ∧
    (st.2 = 1 ↔ ∀ i : Fin k, i.1 < st.1 → ∀ j : Fin k, d i • cT i j = 0 ∧ d j • cT i j = 0) ∧
    (st.2 = 1 → ∀ i : Fin k, i.1 < st.1 → ∀ j : Fin k,
      u.mem (cArrBase base n + i.1 * n + j.1) = (σ.symm (cT i j)).1)
  have hinvI := iterate_invariant_of computeStructConstsOuter ((base, n), (k, z)) InvI
    (fun rem ⟨i, ok⟩ u ⟨hsum, _, huR, huord, hugen, hiff, hmem⟩ => by
      dsimp only at hsum hiff hmem
      have hi_lt : i < k := by omega
      let iF : Fin k := ⟨i, hi_lt⟩
      have hco := computeStructConstsOuter_run base n k z i ok u
      rw [hco.1, hco.2]
      by_cases hok1 : ok = 1
      · rw [ite_eq_left hok1, ite_eq_left hok1]
        have hi := hinner iF u huR huord hugen
        dsimp only at hi
        rcases hi with ⟨hok_le', hiff', hmem', hpres'⟩
        refine ⟨by dsimp only; omega, hok_le',
          ringTablesLoaded_of_preserves huR fun a ha =>
            hpres' a (Or.inl (by grind)),
          ordersAndStridesLoaded_of_preserves huord fun a _ ha2 =>
            hpres' a (Or.inl (by grind)),
          fun l => (hpres' _ (Or.inl (by
            grind))).trans (hugen l),
          ?_, ?_⟩
        · dsimp only; rw [hiff']
          constructor
          · intro hj i' hi' j
            by_cases hieq : i'.1 = i
            · have hi'eq : i' = iF := Fin.ext hieq; subst hi'eq; exact hj j
            · exact hiff.mp hok1 i' (by omega) j
          · intro hall j; exact hall iF (Nat.lt_succ_self i) j
        · intro h1 i' hi' j
          by_cases hieq : i'.1 = i
          · have hi'eq : i' = iF := Fin.ext hieq; subst hi'eq; exact hmem' h1 j
          · have hlt_addr : cArrBase base n + i'.1 * n + j.1 < cArrBase base n + i * n := by
              have h1' : i'.1 + 1 ≤ i := by omega
              have hmul : (i'.1 + 1) * n ≤ i * n := Nat.mul_le_mul_right n h1'
              have hmul' : i'.1 * n + n ≤ i * n := by
                linarith [hmul, show (i'.1 + 1) * n = i'.1 * n + n by ring]
              omega
            exact (hpres' _ (Or.inl hlt_addr)).trans (hmem hok1 i' (by omega) j)
      · rw [ite_eq_right hok1, ite_eq_right hok1]
        refine ⟨by dsimp only; omega, Nat.zero_le 1, huR, huord, hugen,
          ⟨fun h => absurd h Nat.zero_ne_one, fun hall => ?_⟩,
          fun h => absurd h Nat.zero_ne_one⟩
        exact absurd (hiff.mpr fun i' hi' j => hall i' (by omega) j) hok1)
    (n := k) (a := (0, 1)) (s := s)
    ⟨Nat.zero_add _, le_rfl, hR, hord, hgen, ⟨fun _ i hi => by omega, fun _ => rfl⟩,
      fun _ i hi => by omega⟩
  rcases hinvI with ⟨hsum0, hok_le, _, _, _, hiff, hmem⟩
  have hfst : ((Memory.spec 0).clientResult s
      (iterate computeStructConstsOuter ((base, n), (k, z)) k (0, 1))).1 = k := by omega
  refine ⟨hok_le, ?_, ?_⟩
  · rw [hiff, hfst]; exact ⟨fun h i j => h i i.2 j, fun h i _ j => h i j⟩
  · intro h i j; exact hmem h i (by omega) j

/-! ### 3. Generator Rows Spec (`buildPhiRowsProg_spec`) -/

/-- Exact functional specification of `buildPhiRowsProg`: given `cArr[i * n + j] = (σ⁻¹(cT i j)).1`
and the right order conditions `d_j · cT_{ij} = 0`, returns `1` and writes
`phiArr[i * n + ry] = (σ⁻¹(M̃(g_i, τ(ry)))).1` for all `i < k` and `ry < n`. -/
theorem buildPhiRowsProg_spec {n base k z : ℕ} {A : Fin n → Fin n → Fin n}
    {d : Fin k → ℕ} [∀ i, NeZero (d i)] (hbase : 2 + 2 * (n * n) ≤ base)
    (hc : 1 ≤ n ∧ k ≤ n ∧ z < n)
    (σ : Fin n ≃ TupleGroup d) (hhom : ∀ x y : Fin n, σ (A x y) = σ x + σ y)
    (h0 : (σ.symm 0).1 = z)
    (cT : Fin k → Fin k → TupleGroup d) (hcR : ∀ i j : Fin k, d j • cT i j = 0)
    {s : Memory.State} (hA : TableLoaded A s)
    (hord : OrdersAndStridesLoaded base n d s)
    (hcArr : ∀ i j : Fin k, s.mem (cArrBase base n + i.1 * n + j.1) = (σ.symm (cT i j)).1) :
    let prog := buildPhiRowsProg ((base, n), (k, z))
    let s' := (Memory.spec 0).clientState s prog
    (Memory.spec 0).clientResult s prog = 1 ∧
    ∀ (i : Fin k) (ry : ℕ), ry < n →
      s'.mem (phiArrBase base n + i.1 * n + ry) =
        (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (unitVec d i)
          (mixedRadixTuple d ry))).1 := by
  have hbp := buildPhiRowsProg_of_ok (base := base) hc s
  dsimp only; rw [hbp.1, hbp.2]
  let Inv (rem : ℕ) (st : ℕ × ℕ) (u : Memory.State) : Prop :=
    st.1 + rem = k ∧ st.2 = 1 ∧
    TableLoaded A u ∧ OrdersAndStridesLoaded base n d u ∧
    (∀ i j : Fin k, u.mem (cArrBase base n + i.1 * n + j.1) = (σ.symm (cT i j)).1) ∧
    (∀ i : Fin k, i.1 < st.1 → ∀ ry < n,
      u.mem (phiArrBase base n + i.1 * n + ry) =
        (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (unitVec d i)
          (mixedRadixTuple d ry))).1)
  have hinv := iterate_invariant_of buildPhiRowStep ((base, n), (k, z)) Inv
    (fun rem ⟨i, ok⟩ u ⟨hsum, hok1, huA, huord, huc, huphi⟩ => by
      dsimp only at hsum hok1 huphi
      have hi_lt : i < k := by omega
      let iF : Fin k := ⟨i, hi_lt⟩
      subst hok1
      have hbr := buildPhiRowStep_of_ok base n k z i u
      rw [hbr.1, hbr.2]
      let f : TupleGroup d → Fin n :=
        fun t => σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (unitVec d iF) t)
      have hf0 : (f 0).1 = z := by
        dsimp only [f]; rw [rebuiltMul_zero_right cT hcR]; exact h0
      have hfstep : ∀ (t : TupleGroup d) (j : Fin k),
          f (t + unitVec d j) = A (f t) (σ.symm (cT iF j)) := fun t j => by
        dsimp only [f]
        rw [rebuiltMul_add_right _ _ hcR, rebuiltMul_unitVec huord.1 cT iF j,
          eq_of_equiv_add σ hhom]
      have hbot := buildOdometerTableProg_spec (base := base) (n := n)
        (digBase := bDigBase base n) (elemBase := cArrBase base n + i * n)
        (dstBase := phiArrBase base n + i * n) (k := k) (z := z) (A := A) (d := d)
        hc.1
        (Or.inl (by grind))
        (Or.inr (by grind))
        (Or.inr (by grind))
        (Or.inr (by grind))
        (Or.inr (by grind))
        (Or.inr (by
          have hi1 : i + 1 ≤ n := by omega
          have hmul : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi1
          have hmul' : i * n + n ≤ n * n := by
            linarith [hmul, show (i + 1) * n = i * n + n by ring]
          grind))
        (Or.inl (by grind))
        (by grind)
        (by grind)
        (fun j => σ.symm (cT iF j)) f hf0 (fun t j => (hfstep t j).symm) huA huord
          (fun j => huc iF j)
      dsimp only at hbot
      have hpres : ∀ a, (a < bDigBase base n ∨ bDigBase base n + k ≤ a) →
          (a < phiArrBase base n + i * n ∨ phiArrBase base n + i * n + n ≤ a) →
          ((Memory.spec 0).clientState u (buildOdometerTableProg
            (((base, n), (bDigBase base n, cArrBase base n + i * n)),
              (phiArrBase base n + i * n, (k, z))))).mem a = u.mem a :=
        fun a ha1 ha2 => preservesAt_buildOdometerTableProg ha1 ha2 u
      refine ⟨by dsimp only; omega, hbot.1,
        tableLoaded_of_preserves huA fun a ha =>
          hpres a (Or.inl (by grind))
            (Or.inl (by grind)),
        ordersAndStridesLoaded_of_preserves huord fun a _ ha2 =>
          hpres a (Or.inl (by grind))
            (Or.inl (by grind)),
        fun i' j' => (hpres _
          (Or.inr (by grind))
          (Or.inl (by
            have hi'1 : i'.1 + 1 ≤ n := by omega
            have hmul : (i'.1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi'1
            have hmul' : i'.1 * n + n ≤ n * n := by
              linarith [hmul, show (i'.1 + 1) * n = i'.1 * n + n by ring]
            grind))).trans (huc i' j'),
        fun i' hi' ry hry => ?_⟩
      by_cases hieq : i'.1 = i
      · have hi'eq : i' = iF := Fin.ext hieq; subst hi'eq
        exact hbot.2 ry hry
      · have hlt_phi : phiArrBase base n + i'.1 * n + ry < phiArrBase base n + i * n := by
          have h1' : i'.1 + 1 ≤ i := by omega
          have hmul : (i'.1 + 1) * n ≤ i * n := Nat.mul_le_mul_right n h1'
          have hmul' : i'.1 * n + n ≤ i * n := by
            linarith [hmul, show (i'.1 + 1) * n = i'.1 * n + n by ring]
          omega
        exact (hpres _
          (Or.inr (by grind))
          (Or.inl hlt_phi)).trans (huphi i' (by omega) ry hry))
    (n := k) (a := (0, 1)) (s := s)
    ⟨Nat.zero_add _, rfl, hA, hord, hcArr, fun i hi => by omega⟩
  rcases hinv with ⟨hsum0, hok1, _, _, _, hphi⟩
  have hfst : ((Memory.spec 0).clientResult s
      (iterate buildPhiRowStep ((base, n), (k, z)) k (0, 1))).1 = k := by omega
  exact ⟨hok1, fun i ry hry => hphi i (by omega) ry hry⟩

/-! ### 4. Odometer Row-Sweep Spec (`checkDistRowsProg_spec`) -/

private theorem addPhiRow_spec {n base k : ℕ} {A : Fin n → Fin n → Fin n}
    {d : Fin k → ℕ} [∀ i, NeZero (d i)] (hbase : 2 + 2 * (n * n) ≤ base)
    (σ : Fin n ≃ TupleGroup d) (hhom : ∀ x y : Fin n, σ (A x y) = σ x + σ y)
    (cT : Fin k → Fin k → TupleGroup d) (hcL : ∀ i j : Fin k, d i • cT i j = 0)
    (i : Fin k) (x : TupleGroup d) {s : Memory.State}
    (hA : TableLoaded A s)
    (hphi : ∀ ry < n, s.mem (phiArrBase base n + i.1 * n + ry) =
      (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (unitVec d i)
        (mixedRadixTuple d ry))).1)
    (hrow : ∀ ry < n, s.mem (rowRBase base n + ry) =
      (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT x (mixedRadixTuple d ry))).1) :
    let prog := iterate addPhiRowStep ((base, n), i.1) n (0, 1)
    ((Memory.spec 0).clientResult s prog).2 = 1 ∧
    ∀ ry < n, ((Memory.spec 0).clientState s prog).mem (rowRBase base n + ry) =
      (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (x + unitVec d i)
        (mixedRadixTuple d ry))).1 := by
  let Inv (rem : ℕ) (st : ℕ × ℕ) (u : Memory.State) : Prop :=
    st.1 + rem = n ∧ st.2 = 1 ∧
    (∀ a, a < rowRBase base n ∨ metaBase base n ≤ a → u.mem a = s.mem a) ∧
    (∀ ry < n, u.mem (rowRBase base n + ry) =
      if ry < st.1 then
        (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (x + unitVec d i)
          (mixedRadixTuple d ry))).1
      else
        (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT x (mixedRadixTuple d ry))).1)
  have hinv := iterate_invariant_of addPhiRowStep ((base, n), i.1) Inv
    (fun rem ⟨ry, ok⟩ u ⟨hsum, hok1, hpres, hmem⟩ => by
      dsimp only at hsum hok1 hmem
      have hry : ry < n := by omega
      have huA : TableLoaded A u :=
        tableLoaded_of_preserves hA fun a ha =>
          hpres a (Or.inl (by grind))
      have hcur : u.mem (rowRBase base n + ry) =
          (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT x (mixedRadixTuple d ry))).1 := by
        simpa [Nat.lt_irrefl] using hmem ry hry
      have hp : u.mem (phiArrBase base n + i.1 * n + ry) =
          (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (unitVec d i)
            (mixedRadixTuple d ry))).1 :=
        (hpres _ (Or.inr (by grind))).trans
          (hphi ry hry)
      have hsum_val : u.mem (addAddr n
          (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT x (mixedRadixTuple d ry))).1
          (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (unitVec d i)
            (mixedRadixTuple d ry))).1) =
          (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (x + unitVec d i)
            (mixedRadixTuple d ry))).1 := by
        rw [huA.2, eq_of_equiv_add σ hhom, ← rebuiltMul_add_left _ _ hcL]
      subst hok1
      have hst := addPhiRowStep_of_ok hcur hp ⟨(σ.symm _).2, (σ.symm _).2⟩ hsum_val (σ.symm _).2
      rw [hst.1, hst.2]
      refine ⟨by dsimp only; omega, rfl, fun a ha => ?_, fun ry' hry' => ?_⟩
      · dsimp only
        rw [Function.update_of_ne (by grind)]
        exact hpres a ha
      · dsimp only
        by_cases heq : ry' = ry
        · subst heq; rw [Function.update_self]; simp
        · rw [Function.update_of_ne (by omega), hmem ry' hry']
          by_cases hlt : ry' < ry
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · have hnot : ¬ ry' < ry + 1 := by omega
            simp [hlt, hnot])
    (n := n) (a := (0, 1)) (s := s)
    ⟨Nat.zero_add _, rfl, fun _ _ => rfl, fun ry hry => by simp [hrow ry hry]⟩
  rcases hinv with ⟨hsum0, hok1, _, hmem⟩
  have hfst : ((Memory.spec 0).clientResult s
      (iterate addPhiRowStep ((base, n), i.1) n (0, 1))).1 = n := by omega
  exact ⟨hok1, fun ry hry => by simpa [hfst, hry] using hmem ry hry⟩

private theorem odometerRowStep_spec {n base k m : ℕ} {A : Fin n → Fin n → Fin n}
    {d : Fin k → ℕ} [∀ i, NeZero (d i)] (hbase : 2 + 2 * (n * n) ≤ base)
    (hm : m + 1 < n) (σ : Fin n ≃ TupleGroup d)
    (hhom : ∀ x y : Fin n, σ (A x y) = σ x + σ y)
    (cT : Fin k → Fin k → TupleGroup d) (hcL : ∀ i j : Fin k, d i • cT i j = 0)
    {s : Memory.State} (hA : TableLoaded A s)
    (hord : OrdersAndStridesLoaded base n d s)
    (hdig : TupleDigitsAt (aDigBase base n) (mixedRadixTuple d m) s)
    (hphi : ∀ (i : Fin k) (ry : ℕ), ry < n →
      s.mem (phiArrBase base n + i.1 * n + ry) =
        (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (unitVec d i)
          (mixedRadixTuple d ry))).1)
    (hrow : ∀ ry < n, s.mem (rowRBase base n + ry) =
      (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (mixedRadixTuple d m)
        (mixedRadixTuple d ry))).1) :
    let prog := odometerRowStep (((base, n), k), 1)
    let s' := (Memory.spec 0).clientState s prog
    (Memory.spec 0).clientResult s prog = 1 ∧
    TupleDigitsAt (aDigBase base n) (mixedRadixTuple d (m + 1)) s' ∧
    ∀ ry < n, s'.mem (rowRBase base n + ry) =
      (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (mixedRadixTuple d (m + 1))
        (mixedRadixTuple d ry))).1 := by
  have hd_pos : ∀ i, 0 < d i := fun i => by have := hord.1 i; omega
  have hm_prod : m + 1 < ∏ i : Fin k, d i := hord.2.1.symm ▸ hm
  have hr_lt : carryCount d m < k := carryCount_lt hd_pos hm_prod
  have hk_le : k ≤ n :=
    le_trans (length_le_log_of_two_le hord.1 hord.2.1) (Nat.log_le_self 2 n)
  have hod_eq : outDBase base n = base + 10 * (n + 1) := rfl
  have had_eq : aDigBase base n = base + 12 * (n + 1) := rfl
  have hbd_eq : bDigBase base n = base + 13 * (n + 1) := rfl
  have hrow_eq : rowRBase base n = base + 18 * (n + 1) := rfl
  have hmet_eq : metaBase base n = base + 19 * (n + 1) := rfl
  have hphi_eq : phiArrBase base n = base + 20 * (n + 1) + n * n := rfl
  let r := carryCount d m
  let carryPrefix (j : ℕ) : TupleGroup d :=
    fun i : Fin k => if i.1 < j then (1 : ZMod (d i)) else 0
  have hcp0 : carryPrefix 0 = 0 := funext fun i => by simp [carryPrefix]
  have hcp_succ : ∀ j (hj : j < k),
      carryPrefix (j + 1) = carryPrefix j + unitVec d ⟨j, hj⟩ := fun j hj => by
    funext i
    simp only [carryPrefix, Pi.add_apply, unitVec_apply]
    by_cases hij : i.1 = j
    · have hi_eq : i = ⟨j, hj⟩ := Fin.ext hij
      subst hi_eq; simp
    · have hne : i ≠ ⟨j, hj⟩ := fun h => hij (congrArg Fin.val h)
      by_cases hlt : i.1 < j
      · simp [hlt, Nat.lt_succ_of_lt hlt, hne]
      · have hnot : ¬ i.1 < j + 1 := by omega
        simp [hlt, hnot, hne]
  have hcp_done : mixedRadixTuple d m + carryPrefix (r + 1) = mixedRadixTuple d (m + 1) :=
    mixedRadixTuple_add_carry_eq hd_pos hm_prod
  let Inv (st : ℕ × (ℕ × ℕ)) (u : Memory.State) : Prop :=
    st.1 = 1 ∧
    (∀ a, a < aDigBase base n ∨ (bDigBase base n ≤ a ∧ a < rowRBase base n) ∨
      metaBase base n ≤ a → u.mem a = s.mem a) ∧
    (st.2.2 ≠ 0 → st.2.1 ≤ r ∧
      (∀ i : Fin k, u.mem (aDigBase base n + i.1) =
        if i.1 < st.2.1 then 0 else (mixedRadixTuple d m i).val) ∧
      (∀ ry < n, u.mem (rowRBase base n + ry) =
        (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT
          (mixedRadixTuple d m + carryPrefix st.2.1) (mixedRadixTuple d ry))).1)) ∧
    (st.2.2 = 0 →
      TupleDigitsAt (aDigBase base n) (mixedRadixTuple d (m + 1)) u ∧
      ∀ ry < n, u.mem (rowRBase base n + ry) =
        (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (mixedRadixTuple d (m + 1))
          (mixedRadixTuple d ry))).1)
  let rank (st : ℕ × (ℕ × ℕ)) (_ : Memory.State) : ℕ :=
    if st.2.2 = 0 then 0 else r + 1 - st.2.1
  have hbw := boundedWhile_spec_and_cost (fun _ st => st.2.2 ≠ 0) odometerRowCarryStep
    ((base, n), k) Inv rank (5 * n + 4)
    (fun st _ ⟨_, _, hlive, _⟩ h0 => by
      by_cases hc : st.2.2 = 0
      · exact not_not.mpr hc
      · have hle := (hlive hc).1; simp only [rank, hc, ↓reduceIte] at h0; omega)
    (fun ⟨ok', ⟨j, cont⟩⟩ u ⟨hok1, hpres, hlive, _⟩ hcont => by
      obtain ⟨hj_le, hudig, hurow⟩ := hlive hcont
      dsimp only at hok1 hj_le hudig hurow hcont
      have hj_lt : j < k := lt_of_le_of_lt hj_le hr_lt
      let jF : Fin k := ⟨j, hj_lt⟩
      have hd_j : u.mem (outDBase base n + j) = d jF :=
        (hpres _ (Or.inl (by omega))).trans (hord.2.2.1 jF)
      have hdj2 : 2 ≤ d jF := hord.1 jF
      have hdig_j : u.mem (aDigBase base n + j) = (mixedRadixTuple d m jF).val := by
        simpa [jF, Nat.lt_irrefl] using hudig jF
      have hlt_dj : (mixedRadixTuple d m jF).val < d jF := by
        rw [mixedRadixTuple_val_eq hd_pos]; exact Nat.mod_lt _ (hd_pos _)
      have huA : TableLoaded A u :=
        tableLoaded_of_preserves hA fun a ha =>
          hpres a (Or.inl (by omega))
      have huphi : ∀ ry < n, u.mem (phiArrBase base n + j * n + ry) =
          (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (unitVec d jF)
            (mixedRadixTuple d ry))).1 := fun ry hry =>
        (hpres _ (Or.inr (Or.inr (by omega)))).trans (hphi jF ry hry)
      have hadd := addPhiRow_spec hbase σ hhom cT hcL jF
        (mixedRadixTuple d m + carryPrefix j) huA huphi hurow
      dsimp only at hadd
      refine ⟨memoryCost_odometerRowCarryStep_le base n k ok' j cont u, ?_⟩
      subst hok1
      have hoc := odometerRowCarryStep_of_ok ⟨rfl, hcont, hj_lt⟩ hd_j hdig_j ⟨hdj2, hlt_dj⟩ hadd.1
      rw [hoc.1, hoc.2]
      let u1 := (Memory.spec 0).clientState u (iterate addPhiRowStep ((base, n), j) n (0, 1))
      have hpres1 : ∀ a, a < rowRBase base n ∨ metaBase base n ≤ a → u1.mem a = u.mem a :=
        fun a ha => preservesAt_addPhiRow ha u
      have hrow1 : ∀ ry < n, u1.mem (rowRBase base n + ry) =
          (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT
            (mixedRadixTuple d m + carryPrefix (j + 1)) (mixedRadixTuple d ry))).1 := by
        intro ry hry
        rw [hadd.2 ry hry, hcp_succ j hj_lt, add_assoc]
      by_cases hlt_r : j < r
      · have hmax : (mixedRadixTuple d m jF).val + 1 = d jF := by
          rw [mixedRadixTuple_val_eq hd_pos]
          exact digit_eq_sub_one_of_lt_carryCount d m (j := jF) hlt_r
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        refine ⟨⟨rfl, fun a ha => by
            dsimp only
            rw [Function.update_of_ne (by rcases ha with h | ⟨_, _⟩ | h <;> omega),
              hpres1 a (by rcases ha with h | ⟨_, h⟩ | h
                           · exact Or.inl (by omega)
                           · exact Or.inl h
                           · exact Or.inr h)]
            exact hpres a ha,
          fun _ => ⟨by dsimp only; omega, fun i => ?_, fun ry hry => ?_⟩,
          fun h => absurd h Nat.one_ne_zero⟩, ?_⟩
        · dsimp only
          by_cases hij : i.1 = j
          · rw [hij, Function.update_self]; simp
          · rw [Function.update_of_ne (by omega),
              hpres1 _ (Or.inl (by omega)), hudig i]
            by_cases hil : i.1 < j
            · simp [hil, Nat.lt_succ_of_lt hil]
            · have : ¬ i.1 < j + 1 := by omega
              simp [hil, this]
        · dsimp only
          rw [Function.update_of_ne (by omega)]
          exact hrow1 ry hry
        · simp only [rank, Nat.one_ne_zero, ↓reduceIte, hcont]; omega
      · have hjeq : j = r := by omega
        have hdig_lt : (mixedRadixTuple d m jF).val + 1 < d jF := by
          rw [mixedRadixTuple_val_eq hd_pos]
          have h := digit_add_one_lt_of_eq_carryCount hd_pos m hr_lt
          have hj' : (⟨r, hr_lt⟩ : Fin k) = jF := Fin.ext hjeq.symm
          dsimp only [r, jF] at hjeq hj' ⊢
          simpa only [hj', hjeq] using h
        rw [ite_eq_left hdig_lt, ite_eq_left hdig_lt]
        refine ⟨⟨rfl, fun a ha => by
            dsimp only
            rw [Function.update_of_ne (by rcases ha with h | ⟨_, _⟩ | h <;> omega),
              hpres1 a (by rcases ha with h | ⟨_, h⟩ | h
                           · exact Or.inl (by omega)
                           · exact Or.inl h
                           · exact Or.inr h)]
            exact hpres a ha,
          fun h => absurd rfl h, fun _ => ⟨fun i => ?_, fun ry hry => ?_⟩⟩, ?_⟩
        · dsimp only
          rw [mixedRadixTuple_succ_val hord.1 hm_prod i]
          by_cases hij : i.1 = j
          · have hi_eq : i = jF := Fin.ext hij
            subst hi_eq; rw [Function.update_self]; dsimp only [r, jF] at hjeq ⊢; simp [hjeq]
          · rw [Function.update_of_ne (by omega),
              hpres1 _ (Or.inl (by omega)), hudig i]
            by_cases hil : i.1 < j
            · have : i.1 < carryCount d m := by omega
              simp [hil, this]
            · have h1 : ¬ i.1 < carryCount d m := by omega
              have h2 : i.1 ≠ carryCount d m := by omega
              simp [hil, h1, h2]
        · dsimp only
          rw [Function.update_of_ne (by omega),
            hrow1 ry hry, hjeq, hcp_done]
        · simp only [rank, ↓reduceIte, hcont]; omega)
    (k + 1) (1, (0, 1)) s
    ⟨rfl, fun _ _ => rfl, fun _ => ⟨Nat.zero_le _, fun i => by simp [hdig i],
      fun ry hry => by simpa [hcp0] using hrow ry hry⟩,
      fun h => absurd h Nat.one_ne_zero⟩
    (by simp only [rank, Nat.one_ne_zero, ↓reduceIte, Nat.sub_zero]; omega)
  have hor := odometerRowStep_run base n k 1 s
  dsimp only; rw [hor.1, hor.2]
  rcases hbw with ⟨_, ⟨hok1, _, _, hdone⟩, hstop⟩
  obtain ⟨hdig', hrow'⟩ := hdone (not_not.mp hstop)
  exact ⟨hok1, hdig', hrow'⟩

private theorem checkRowEq_spec {n base k rx : ℕ} {A M : Fin n → Fin n → Fin n}
    {d : Fin k → ℕ} (hrx : rx < n)
    (σ : Fin n ≃ TupleGroup d) (cT : Fin k → Fin k → TupleGroup d)
    {s : Memory.State} (hR : RingTablesLoaded A M s)
    (hord : OrdersAndStridesLoaded base n d s)
    (hτ : ∀ r < n, s.mem (tauBase base n + r) = (σ.symm (mixedRadixTuple d r)).1)
    (hrow : ∀ ry < n, s.mem (rowRBase base n + ry) =
      (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (mixedRadixTuple d rx)
        (mixedRadixTuple d ry))).1) :
    let res := ((Memory.spec 0).clientResult s (iterate checkRowEqStep ((base, n), rx) n (0, 1))).2
    res ≤ 1 ∧
    (res = 1 ↔ ∀ ry < n,
      σ (M (σ.symm (mixedRadixTuple d rx)) (σ.symm (mixedRadixTuple d ry))) =
        rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (mixedRadixTuple d rx)
          (mixedRadixTuple d ry)) := by
  let Inv (rem : ℕ) (st : ℕ × ℕ) (u : Memory.State) : Prop :=
    st.1 + rem = n ∧ st.2 ≤ 1 ∧ u = s ∧
    (st.2 = 1 ↔ ∀ ry < st.1,
      σ (M (σ.symm (mixedRadixTuple d rx)) (σ.symm (mixedRadixTuple d ry))) =
        rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (mixedRadixTuple d rx)
          (mixedRadixTuple d ry))
  have hinv := iterate_invariant_of checkRowEqStep ((base, n), rx) Inv
    (fun rem ⟨ry, ok⟩ u ⟨hsum, _, hu, hiff⟩ => by
      dsimp only at hsum hu hiff
      obtain rfl := hu
      have hry : ry < n := by omega
      by_cases hok1 : ok = 1
      · subst hok1
        have hcr := checkRowEqStep_of_ok (hτ rx hrx) (hτ ry hry) (hrow ry hry)
          ⟨(σ.symm _).2, (σ.symm _).2⟩ (hR.2 _ _)
        rw [hcr.1, hcr.2]
        have heq_iff : (M (σ.symm (mixedRadixTuple d rx)) (σ.symm (mixedRadixTuple d ry))).1 =
            (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (mixedRadixTuple d rx)
              (mixedRadixTuple d ry))).1 ↔
            σ (M (σ.symm (mixedRadixTuple d rx)) (σ.symm (mixedRadixTuple d ry))) =
              rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (mixedRadixTuple d rx)
                (mixedRadixTuple d ry) := by
          constructor
          · intro h
            have hfin := Fin.ext h
            have := congrArg σ hfin
            rwa [σ.apply_symm_apply] at this
          · intro h
            rw [← h, σ.symm_apply_apply]
        by_cases hm : (M (σ.symm (mixedRadixTuple d rx)) (σ.symm (mixedRadixTuple d ry))).1 =
            (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (mixedRadixTuple d rx)
              (mixedRadixTuple d ry))).1
        · rw [ite_eq_left hm]
          refine ⟨by dsimp only; omega, le_rfl, rfl, ⟨fun _ ry' hry' => ?_, fun _ => rfl⟩⟩
          by_cases heq : ry' = ry
          · subst heq; exact heq_iff.mp hm
          · exact hiff.mp rfl ry' (by omega)
        · rw [ite_eq_right hm]
          refine ⟨by dsimp only; omega, Nat.zero_le 1, rfl,
            ⟨fun h => absurd h Nat.zero_ne_one, fun hall => ?_⟩⟩
          exact absurd (heq_iff.mpr (hall ry (by omega))) hm
      · have hne := checkRowEqStep_of_ne (base := base) (n := n) (rx := rx) (ry := ry) hok1 u
        rw [hne.1, hne.2]
        refine ⟨by dsimp only; omega, Nat.zero_le 1, rfl,
          ⟨fun h => absurd h Nat.zero_ne_one, fun hall => ?_⟩⟩
        exact absurd (hiff.mpr fun ry' hry' => hall ry' (by omega)) hok1)
    (n := n) (a := (0, 1)) (s := s)
    ⟨Nat.zero_add _, le_rfl, rfl, ⟨fun _ ry hry => by omega, fun _ => rfl⟩⟩
  rcases hinv with ⟨hsum0, hok_le, _, hiff⟩
  have hfst : ((Memory.spec 0).clientResult s
      (iterate checkRowEqStep ((base, n), rx) n (0, 1))).1 = n := by omega
  rw [hfst] at hiff
  exact ⟨hok_le, hiff⟩

/-- Exact functional specification of `checkDistRowsProg`: given `phiArr[i * n + ry] =
M̃(g_i, τ(ry))` and `d_i · c_{ij} = 0`, returns a `0`/`1` bit equal to `1` iff
`M = rebuiltMul σ c` on all pairs `(x, y)`. -/
theorem checkDistRowsProg_spec {n base k z : ℕ} {A M : Fin n → Fin n → Fin n}
    {d : Fin k → ℕ} [∀ i, NeZero (d i)] (hbase : 2 + 2 * (n * n) ≤ base)
    (hc : 1 ≤ n ∧ k ≤ n ∧ z < n)
    (σ : Fin n ≃ TupleGroup d) (hhom : ∀ x y : Fin n, σ (A x y) = σ x + σ y)
    (h0 : (σ.symm 0).1 = z)
    (cT : Fin k → Fin k → TupleGroup d) (hcL : ∀ i j : Fin k, d i • cT i j = 0)
    {s : Memory.State} (hR : RingTablesLoaded A M s)
    (hord : OrdersAndStridesLoaded base n d s)
    (hτ : ∀ a : TupleGroup d, s.mem (tauBase base n + mixedRadixRank d a) = (σ.symm a).1)
    (hphi : ∀ (i : Fin k) (ry : ℕ), ry < n →
      s.mem (phiArrBase base n + i.1 * n + ry) =
        (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (unitVec d i)
          (mixedRadixTuple d ry))).1) :
    let res := (Memory.spec 0).clientResult s (checkDistRowsProg ((base, n), (k, z)))
    res ≤ 1 ∧
    (res = 1 ↔ ∀ a b : TupleGroup d,
      σ (M (σ.symm a) (σ.symm b)) = rebuiltMul (AddEquiv.refl (TupleGroup d)) cT a b) := by
  have hd_pos : ∀ i, 0 < d i := fun i => by have := hord.1 i; omega
  have hτ_r : ∀ r < n, s.mem (tauBase base n + r) = (σ.symm (mixedRadixTuple d r)).1 :=
    fun r hr => by
      have hrk := mixedRadixRank_mixedRadixTuple hd_pos (lt_of_lt_of_eq hr hord.2.1.symm)
      simpa only [hrk] using hτ (mixedRadixTuple d r)
  dsimp only
  rw [clientResult_checkDistRowsProg_of_ok hc s]
  let s1 := (Memory.spec 0).clientState s (fillRange ((rowRBase base n, z), n))
  have hs1 := fillRange_spec (rowRBase base n) z n s
  let s2 := (Memory.spec 0).clientState s1 (fillRange ((aDigBase base n, 0), k))
  have hs2 := fillRange_spec (aDigBase base n) 0 k s1
  have hpres2 : ∀ a, (a < aDigBase base n ∨ aDigBase base n + k ≤ a) →
      (a < rowRBase base n ∨ rowRBase base n + n ≤ a) → s2.mem a = s.mem a := fun a ha1 ha2 =>
    (hs2.2.1 a ha1).trans (hs1.2.1 a ha2)
  have hR2 : RingTablesLoaded A M s2 :=
    ringTablesLoaded_of_preserves hR fun a ha =>
      hpres2 a (Or.inl (by grind)) (Or.inl (by grind))
  have hord2 : OrdersAndStridesLoaded base n d s2 :=
    ordersAndStridesLoaded_of_preserves hord fun a _ ha2 =>
      hpres2 a (Or.inl ha2) (Or.inl (by grind))
  have hτ2 : ∀ r < n, s2.mem (tauBase base n + r) = (σ.symm (mixedRadixTuple d r)).1 :=
    fun r hr => (hpres2 _
      (Or.inr (by grind))
      (Or.inl (by grind))).trans (hτ_r r hr)
  have hphi2 : ∀ (i : Fin k) (ry : ℕ), ry < n →
      s2.mem (phiArrBase base n + i.1 * n + ry) =
        (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (unitVec d i)
          (mixedRadixTuple d ry))).1 := fun i ry hry =>
    (hpres2 _ (Or.inr (by grind))
      (Or.inr (by grind))).trans (hphi i ry hry)
  have hdig2 : TupleDigitsAt (aDigBase base n) (mixedRadixTuple d 0) s2 := fun j => by
    rw [mixedRadixTuple_val_eq hd_pos, Nat.zero_div, Nat.zero_mod, hs2.1 j.1 j.2]
  have hrow2 : ∀ ry < n, s2.mem (rowRBase base n + ry) =
      (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (mixedRadixTuple d 0)
        (mixedRadixTuple d ry))).1 := fun ry hry => by
    rw [mixedRadixTuple_zero d, rebuiltMul_zero_left cT hcL, h0]
    exact (hs2.2.1 _ (Or.inr (by grind))).trans (hs1.1 ry hry)
  let Inv (rem : ℕ) (st : ℕ × ℕ) (u : Memory.State) : Prop :=
    st.1 + rem = n ∧ st.2 ≤ 1 ∧
    RingTablesLoaded A M u ∧ OrdersAndStridesLoaded base n d u ∧
    (∀ r < n, u.mem (tauBase base n + r) = (σ.symm (mixedRadixTuple d r)).1) ∧
    (∀ (i : Fin k) (ry : ℕ), ry < n →
      u.mem (phiArrBase base n + i.1 * n + ry) =
        (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (unitVec d i)
          (mixedRadixTuple d ry))).1) ∧
    (st.2 = 1 → st.1 < n →
      TupleDigitsAt (aDigBase base n) (mixedRadixTuple d st.1) u ∧
      ∀ ry < n, u.mem (rowRBase base n + ry) =
        (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (mixedRadixTuple d st.1)
          (mixedRadixTuple d ry))).1) ∧
    (st.2 = 1 ↔ ∀ rx < st.1, ∀ ry < n,
      σ (M (σ.symm (mixedRadixTuple d rx)) (σ.symm (mixedRadixTuple d ry))) =
        rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (mixedRadixTuple d rx)
          (mixedRadixTuple d ry))
  have hinv := iterate_invariant_of checkDistOuterStep ((base, n), k) Inv
    (fun rem ⟨rx, ok⟩ u ⟨hsum, _, huR, huord, huτ, huphi, hust, hiff⟩ => by
      dsimp only at hsum hust hiff
      have hrx : rx < n := by omega
      have hrun := checkDistOuterStep_run base n k rx ok u
      by_cases hok1 : ok = 1
      · have hok_run := hrun.1 hok1
        obtain ⟨hudig, hurow⟩ := hust hok1 hrx
        have hchk := checkRowEq_spec hrx σ cT huR huord huτ hurow
        dsimp only at hchk
        let u1 := (Memory.spec 0).clientState u (iterate checkRowEqStep ((base, n), rx) n (0, 1))
        have hpr1 : ∀ a, u1.mem a = u.mem a := fun a => preservesAt_checkRowEq u
        have hu1R : RingTablesLoaded A M u1 := ringTablesLoaded_of_preserves huR fun a _ => hpr1 a
        have hu1ord : OrdersAndStridesLoaded base n d u1 :=
          ordersAndStridesLoaded_of_preserves huord fun a _ _ => hpr1 a
        have hu1τ : ∀ r < n, u1.mem (tauBase base n + r) = (σ.symm (mixedRadixTuple d r)).1 :=
          fun r hr => (hpr1 _).trans (huτ r hr)
        have hu1phi : ∀ (i : Fin k) (ry : ℕ), ry < n →
            u1.mem (phiArrBase base n + i.1 * n + ry) =
              (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (unitVec d i)
                (mixedRadixTuple d ry))).1 := fun i ry hry => (hpr1 _).trans (huphi i ry hry)
        have hu1dig : TupleDigitsAt (aDigBase base n) (mixedRadixTuple d rx) u1 :=
          fun j => (hpr1 _).trans (hudig j)
        have hu1row : ∀ ry < n, u1.mem (rowRBase base n + ry) =
            (σ.symm (rebuiltMul (AddEquiv.refl (TupleGroup d)) cT (mixedRadixTuple d rx)
              (mixedRadixTuple d ry))).1 := fun ry hry => (hpr1 _).trans (hurow ry hry)
        by_cases hstC : ((Memory.spec 0).clientResult u
            (iterate checkRowEqStep ((base, n), rx) n (0, 1))).2 = 1
        · have hrow_ok := hchk.2.mp hstC
          by_cases hrx1 : rx + 1 < n
          · have hr1 := hok_run.1 hstC hrx1
            rw [hr1.1, hr1.2]
            have hodo := odometerRowStep_spec hbase hrx1 σ hhom cT hcL hu1R.1 hu1ord
              hu1dig hu1phi hu1row
            dsimp only at hodo
            have hpr2 : ∀ a, (a < aDigBase base n ∨ bDigBase base n ≤ a) →
                (a < rowRBase base n ∨ metaBase base n ≤ a) →
                ((Memory.spec 0).clientState u1 (odometerRowStep (((base, n), k), 1))).mem a =
                  u1.mem a := fun a ha1 ha2 => preservesAt_odometerRowStep ha1 ha2 hc.2.1 u1
            refine ⟨by dsimp only; omega, by dsimp only; rw [hodo.1],
              ringTablesLoaded_of_preserves hu1R fun a ha =>
                hpr2 a (Or.inl (by grind))
                  (Or.inl (by grind)),
              ordersAndStridesLoaded_of_preserves hu1ord fun a _ ha2 =>
                hpr2 a (Or.inl ha2) (Or.inl (by grind)),
              fun r hr => (hpr2 _ (Or.inr (by grind))
                (Or.inl (by grind))).trans (hu1τ r hr),
              fun i ry hry => (hpr2 _
                (Or.inr (by grind))
                (Or.inr (by grind))).trans
                (hu1phi i ry hry),
              fun _ _ => ⟨hodo.2.1, hodo.2.2⟩,
              ⟨fun _ rx' hrx' ry hry => ?_, fun _ => hodo.1⟩⟩
            by_cases heq : rx' = rx
            · subst heq; exact hrow_ok ry hry
            · exact hiff.mp hok1 rx' (by omega) ry hry
          · have hr2 := hok_run.2.1 hstC hrx1
            rw [hr2.1, hr2.2]
            refine ⟨by dsimp only; omega, le_rfl, hu1R, hu1ord, hu1τ, hu1phi,
              fun _ hlt => by omega, ⟨fun _ rx' hrx' ry hry => ?_, fun _ => rfl⟩⟩
            by_cases heq : rx' = rx
            · subst heq; exact hrow_ok ry hry
            · exact hiff.mp hok1 rx' (by omega) ry hry
        · have hr3 := hok_run.2.2 hstC
          rw [hr3.1, hr3.2]
          refine ⟨by dsimp only; omega, Nat.zero_le 1, hu1R, hu1ord, hu1τ, hu1phi,
            fun h => absurd h Nat.zero_ne_one,
            ⟨fun h => absurd h Nat.zero_ne_one, fun hall => ?_⟩⟩
          exact absurd (hchk.2.mpr fun ry hry => hall rx (by omega) ry hry) hstC
      · have hr4 := hrun.2 hok1
        rw [hr4.1, hr4.2]
        refine ⟨by dsimp only; omega, Nat.zero_le 1, huR, huord, huτ, huphi,
          fun h => absurd h Nat.zero_ne_one,
          ⟨fun h => absurd h Nat.zero_ne_one, fun hall => ?_⟩⟩
        exact absurd (hiff.mpr fun rx' hrx' ry hry => hall rx' (by omega) ry hry) hok1)
    (n := n) (a := (0, 1)) (s := s2)
    ⟨Nat.zero_add _, le_rfl, hR2, hord2, hτ2, hphi2, fun _ _ => ⟨hdig2, hrow2⟩,
      ⟨fun _ rx hrx => by omega, fun _ => rfl⟩⟩
  rcases hinv with ⟨hsum0, hok_le, _, _, _, _, _, hiff⟩
  have hfst : ((Memory.spec 0).clientResult s2
      (iterate checkDistOuterStep ((base, n), k) n (0, 1))).1 = n := by omega
  rw [hfst] at hiff
  refine ⟨hok_le, hiff.trans ⟨fun hall a b => ?_, fun hall rx hrx ry hry => hall _ _⟩⟩
  have ha_lt : mixedRadixRank d a < n := lt_of_lt_of_eq (mixedRadixRank_lt hd_pos a) hord.2.1
  have hb_lt : mixedRadixRank d b < n := lt_of_lt_of_eq (mixedRadixRank_lt hd_pos b) hord.2.1
  simpa only [mixedRadixTuple_mixedRadixRank hd_pos] using hall _ ha_lt _ hb_lt

/-! ### 5. Complete Algorithm 2 & Generator-Associativity Specs -/

/-- **Correctness of Algorithm 2 (`verifyDistributiveProg`, `alg:bilinear`)**: given
`RingTablesLoaded A M s` and `AbelianCertLoaded base A s` (with `k = meta[0]`, `z = meta[1]`),
`verifyDistributiveProg ((base, n), (k, z))` returns a `0`/`1` bit equal to `1` iff
`IsBiadditive A M`. -/
theorem verifyDistributiveProg_spec {n base : ℕ} {A M : Fin n → Fin n → Fin n}
    (hbase : 2 + 2 * (n * n) ≤ base) {s : Memory.State}
    (hR : RingTablesLoaded A M s) (hCert : AbelianCertLoaded base A s) :
    let k := s.mem (metaBase base n + 0)
    let z := s.mem (metaBase base n + 1)
    let res := (Memory.spec 0).clientResult s (verifyDistributiveProg ((base, n), (k, z)))
    res ≤ 1 ∧ (res = 1 ↔ IsBiadditive A M) := by
  set k := s.mem (metaBase base n + 0)
  set z := s.mem (metaBase base n + 1)
  set d : Fin k → ℕ := fun i => s.mem (outDBase base n + i.1)
  obtain ⟨hn, hk_log, hz_lt, hord, _, _, _, instNe, σ, _, hτ, h0, hgen, hhom⟩ :=
    hCert.unpack rfl rfl
  have hk_le : k ≤ n := le_trans hk_log (Nat.log_le_self 2 n)
  have hd_pos : ∀ i : Fin k, 0 < d i := fun i => by
    have hdi := hord.1 i; dsimp only [d] at hdi ⊢; omega
  let M_T : TupleGroup d → TupleGroup d → TupleGroup d :=
    fun a b => σ (M (σ.symm a) (σ.symm b))
  let cT : Fin k → Fin k → TupleGroup d := fun i j => M_T (unitVec d i) (unitVec d j)
  have hbi_iff : IsBiadditive A M ↔
      (∀ i j : Fin k, d i • cT i j = 0 ∧ d j • cT i j = 0) ∧
      ∀ a b : TupleGroup d, M_T a b = rebuiltMul (AddEquiv.refl (TupleGroup d)) cT a b := by
    rw [isBiadditive_iff_tupleGroup σ hhom]
    simpa only [AddEquiv.refl_symm, AddEquiv.refl_apply] using
      biadditive_iff_rebuilt (AddEquiv.refl (TupleGroup d)) M_T
  dsimp only
  rw [clientResult_verifyDistributiveProg base n k z s]
  have hC := computeStructConstsProg_spec hbase ⟨hn, hk_le, hz_lt⟩ σ hhom h0 hR hord
    (fun i => (hgen i).symm)
  dsimp only at hC
  let s1 := (Memory.spec 0).clientState s (computeStructConstsProg ((base, n), (k, z)))
  by_cases hokC : (Memory.spec 0).clientResult s (computeStructConstsProg ((base, n), (k, z))) = 1
  · rw [ite_eq_left hokC]
    have hord_c := hC.2.1.mp hokC
    have hcArr1 := hC.2.2 hokC
    have hpres1 : ∀ a < cArrBase base n, s1.mem a = s.mem a := fun a ha =>
      preservesAt_computeStructConstsProg (Or.inl ha) s
    have hR1 : RingTablesLoaded A M s1 :=
      ringTablesLoaded_of_preserves hR fun a ha =>
        hpres1 a (by grind)
    have hord1 : OrdersAndStridesLoaded base n d s1 :=
      ordersAndStridesLoaded_of_preserves hord fun a _ ha2 =>
        hpres1 a (by grind)
    have hτ1 : ∀ a : TupleGroup d, s1.mem (tauBase base n + mixedRadixRank d a) = (σ.symm a).1 :=
      fun a => (hpres1 _ (by
        have hlt := lt_of_lt_of_eq (mixedRadixRank_lt hd_pos a) hord.2.1
        grind)).trans (hτ a)
    have hP := buildPhiRowsProg_spec hbase ⟨hn, hk_le, hz_lt⟩ σ hhom h0 cT
      (fun i j => (hord_c i j).2) hR1.1 hord1 hcArr1
    dsimp only at hP
    rw [hP.1, ite_eq_left rfl]
    let s2 := (Memory.spec 0).clientState s1 (buildPhiRowsProg ((base, n), (k, z)))
    have hpres2 : ∀ a, (a < bDigBase base n ∨ zDigBase base n ≤ a) →
        a < phiArrBase base n → s2.mem a = s1.mem a := fun a ha1 ha2 =>
      preservesAt_buildPhiRowsProg ha1 ha2 s1
    have hR2 : RingTablesLoaded A M s2 :=
      ringTablesLoaded_of_preserves hR1 fun a ha =>
        hpres2 a (Or.inl (by grind))
          (by grind)
    have hord2 : OrdersAndStridesLoaded base n d s2 :=
      ordersAndStridesLoaded_of_preserves hord1 fun a _ ha2 =>
        hpres2 a (Or.inl (by grind))
          (by grind)
    have hτ2 : ∀ a : TupleGroup d, s2.mem (tauBase base n + mixedRadixRank d a) = (σ.symm a).1 :=
      fun a => (hpres2 _
        (Or.inr (by grind))
        (by
          have hlt := lt_of_lt_of_eq (mixedRadixRank_lt hd_pos a) hord.2.1
          grind)).trans (hτ1 a)
    have hD := checkDistRowsProg_spec hbase ⟨hn, hk_le, hz_lt⟩ σ hhom h0 cT
      (fun i j => (hord_c i j).1) hR2 hord2 hτ2 hP.2
    dsimp only at hD
    refine ⟨hD.1, hD.2.trans ?_⟩
    rw [hbi_iff]
    exact ⟨fun h => ⟨hord_c, h⟩, fun h => h.2⟩
  · rw [ite_eq_right hokC]
    refine ⟨Nat.zero_le 1, ⟨fun h => absurd h Nat.zero_ne_one, fun hbi => ?_⟩⟩
    exact absurd (hC.2.1.mpr (hbi_iff.mp hbi).1) hokC

/-- **Correctness of Algorithm 3 lines 4–6 (`checkGenAssocProg`)**: under `RingTablesLoaded A M`
and `AbelianCertLoaded base A`, returns a `0`/`1` bit equal to `1` iff `M` is associative on all
triples of additive generators `(g_i, g_j, g_l)`. -/
theorem checkGenAssocProg_spec {n base k : ℕ} {A M : Fin n → Fin n → Fin n}
    (hc : 1 ≤ n ∧ k ≤ n) (g : Fin k → Fin n) {s : Memory.State}
    (hR : RingTablesLoaded A M s)
    (hgen : ∀ i : Fin k, s.mem (outGBase base n + i.1) = (g i).1) :
    let res := (Memory.spec 0).clientResult s (checkGenAssocProg ((base, n), k))
    res ≤ 1 ∧
    (res = 1 ↔ ∀ i j l : Fin k, M (M (g i) (g j)) (g l) = M (g i) (M (g j) (g l))) := by
  have hL : ∀ (i j : Fin k),
      let resL := ((Memory.spec 0).clientResult s
        (iterate checkGenAssocL (((base, n), k), (i.1, j.1)) k (0, 1))).2
      resL ≤ 1 ∧
      (resL = 1 ↔ ∀ l : Fin k, M (M (g i) (g j)) (g l) = M (g i) (M (g j) (g l))) := by
    intro i j
    let InvL (rem : ℕ) (st : ℕ × ℕ) (u : Memory.State) : Prop :=
      st.1 + rem = k ∧ st.2 ≤ 1 ∧ u = s ∧
      (st.2 = 1 ↔ ∀ l : Fin k, l.1 < st.1 →
        M (M (g i) (g j)) (g l) = M (g i) (M (g j) (g l)))
    have hinvL := iterate_invariant_of checkGenAssocL (((base, n), k), (i.1, j.1)) InvL
      (fun rem ⟨l, ok⟩ u ⟨hsum, _, hu, hiff⟩ => by
        dsimp only at hsum hu hiff; obtain rfl := hu
        have hl : l < k := by omega
        let lF : Fin k := ⟨l, hl⟩
        rw [clientState_checkGenAssocL]
        by_cases hok1 : ok = 1
        · subst hok1
          have hgl : u.mem (outGBase base n + l) = (g lF).1 := hgen lF
          rw [checkGenAssocL_of_ok (hgen i) (hgen j) hgl ⟨(g i).2, (g j).2, (g lF).2⟩
            (hR.2 (g i) (g j)) (hR.2 (g j) (g lF)) ⟨(M (g i) (g j)).2, (M (g j) (g lF)).2⟩
            (hR.2 (M (g i) (g j)) (g lF)) (hR.2 (g i) (M (g j) (g lF)))]
          by_cases heq : (M (M (g i) (g j)) (g lF)).1 = (M (g i) (M (g j) (g lF))).1
          · rw [ite_eq_left heq]
            refine ⟨by dsimp only; omega, le_rfl, rfl, ⟨fun _ l' hl' => ?_, fun _ => rfl⟩⟩
            by_cases hle : l'.1 = l
            · have hle' : l' = lF := Fin.ext hle; subst hle'; exact Fin.ext heq
            · exact hiff.mp rfl l' (by omega)
          · rw [ite_eq_right heq]
            refine ⟨by dsimp only; omega, Nat.zero_le 1, rfl,
              ⟨fun h => absurd h Nat.zero_ne_one, fun hall => ?_⟩⟩
            exact absurd (congrArg Fin.val (hall lF (Nat.lt_succ_self l))) heq
        · rw [checkGenAssocL_of_ne hok1]
          refine ⟨by dsimp only; omega, Nat.zero_le 1, rfl,
            ⟨fun h => absurd h Nat.zero_ne_one, fun hall => ?_⟩⟩
          exact absurd (hiff.mpr fun l' hl' => hall l' (by omega)) hok1)
      (n := k) (a := (0, 1)) (s := s)
      ⟨Nat.zero_add _, le_rfl, rfl, ⟨fun _ l hl => by omega, fun _ => rfl⟩⟩
    rcases hinvL with ⟨hsum0, hok_le, _, hiff⟩
    have hfst : ((Memory.spec 0).clientResult s
        (iterate checkGenAssocL (((base, n), k), (i.1, j.1)) k (0, 1))).1 = k := by omega
    rw [hfst] at hiff
    exact ⟨hok_le, hiff.trans ⟨fun h l => h l l.2, fun h l _ => h l⟩⟩
  have hJ : ∀ (i : Fin k),
      let resJ := ((Memory.spec 0).clientResult s
        (iterate checkGenAssocJ (((base, n), k), i.1) k (0, 1))).2
      resJ ≤ 1 ∧
      (resJ = 1 ↔ ∀ j l : Fin k, M (M (g i) (g j)) (g l) = M (g i) (M (g j) (g l))) := by
    intro i
    let InvJ (rem : ℕ) (st : ℕ × ℕ) (u : Memory.State) : Prop :=
      st.1 + rem = k ∧ st.2 ≤ 1 ∧ u = s ∧
      (st.2 = 1 ↔ ∀ j : Fin k, j.1 < st.1 → ∀ l : Fin k,
        M (M (g i) (g j)) (g l) = M (g i) (M (g j) (g l)))
    have hinvJ := iterate_invariant_of checkGenAssocJ (((base, n), k), i.1) InvJ
      (fun rem ⟨j, ok⟩ u ⟨hsum, _, hu, hiff⟩ => by
        dsimp only at hsum hu hiff; subst u
        have hj : j < k := by omega
        let jF : Fin k := ⟨j, hj⟩
        rw [checkGenAssocJ_run, clientState_checkGenAssocJ]
        by_cases hok1 : ok = 1
        · rw [ite_eq_left hok1]
          have hLi := hL i jF
          dsimp only at hLi
          refine ⟨by dsimp only; omega, hLi.1, rfl, ?_⟩
          dsimp only; rw [hLi.2]
          constructor
          · intro hl j' hj' l
            by_cases hje : j'.1 = j
            · have hje' : j' = jF := Fin.ext hje; subst hje'; exact hl l
            · exact hiff.mp hok1 j' (by omega) l
          · intro hall l; exact hall jF (Nat.lt_succ_self j) l
        · rw [ite_eq_right hok1]
          refine ⟨by dsimp only; omega, Nat.zero_le 1, rfl,
            ⟨fun h => absurd h Nat.zero_ne_one, fun hall => ?_⟩⟩
          exact absurd (hiff.mpr fun j' hj' l => hall j' (by omega) l) hok1)
      (n := k) (a := (0, 1)) (s := s)
      ⟨Nat.zero_add _, le_rfl, rfl, ⟨fun _ j hj => by omega, fun _ => rfl⟩⟩
    rcases hinvJ with ⟨hsum0, hok_le, _, hiff⟩
    have hfst : ((Memory.spec 0).clientResult s
        (iterate checkGenAssocJ (((base, n), k), i.1) k (0, 1))).1 = k := by omega
    rw [hfst] at hiff
    exact ⟨hok_le, hiff.trans ⟨fun h j l => h j j.2 l, fun h j _ l => h j l⟩⟩
  dsimp only
  rw [clientResult_checkGenAssocProg_of_ok hc s]
  let InvI (rem : ℕ) (st : ℕ × ℕ) (u : Memory.State) : Prop :=
    st.1 + rem = k ∧ st.2 ≤ 1 ∧ u = s ∧
    (st.2 = 1 ↔ ∀ i : Fin k, i.1 < st.1 → ∀ j l : Fin k,
      M (M (g i) (g j)) (g l) = M (g i) (M (g j) (g l)))
  have hinvI := iterate_invariant_of checkGenAssocI ((base, n), k) InvI
    (fun rem ⟨i, ok⟩ u ⟨hsum, _, hu, hiff⟩ => by
      dsimp only at hsum hu hiff; subst u
      have hi : i < k := by omega
      let iF : Fin k := ⟨i, hi⟩
      have hci := checkGenAssocI_run base n k i ok s
      rw [hci.1, hci.2]
      by_cases hok1 : ok = 1
      · rw [ite_eq_left hok1]
        have hJi := hJ iF
        dsimp only at hJi
        refine ⟨by dsimp only; omega, hJi.1, rfl, ?_⟩
        dsimp only; rw [hJi.2]
        constructor
        · intro hjl i' hi' j l
          by_cases hie : i'.1 = i
          · have hie' : i' = iF := Fin.ext hie; subst hie'; exact hjl j l
          · exact hiff.mp hok1 i' (by omega) j l
        · intro hall j l; exact hall iF (Nat.lt_succ_self i) j l
      · rw [ite_eq_right hok1]
        refine ⟨by dsimp only; omega, Nat.zero_le 1, rfl,
          ⟨fun h => absurd h Nat.zero_ne_one, fun hall => ?_⟩⟩
        exact absurd (hiff.mpr fun i' hi' j l => hall i' (by omega) j l) hok1)
    (n := k) (a := (0, 1)) (s := s)
    ⟨Nat.zero_add _, le_rfl, rfl, ⟨fun _ i hi => by omega, fun _ => rfl⟩⟩
  rcases hinvI with ⟨hsum0, hok_le, _, hiff⟩
  have hfst : ((Memory.spec 0).clientResult s
      (iterate checkGenAssocI ((base, n), k) k (0, 1))).1 = k := by omega
  rw [hfst] at hiff
  exact ⟨hok_le, hiff.trans ⟨fun h i j l => h i i.2 j l, fun h i _ j l => h i j l⟩⟩

end Papers.arxiv_2608_07272
