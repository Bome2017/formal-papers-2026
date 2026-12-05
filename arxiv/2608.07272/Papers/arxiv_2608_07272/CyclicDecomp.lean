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

public import Papers.arxiv_2608_07272.ExtendCosetsSpec
public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic Decomposition of Finite Abelian Groups (Lemma 3.4)

This module completes the end-to-end correctness proof of the deterministic
`O((n + 1) (log n + 1)²)` cyclic-decomposition algorithm (`decomposePGroupProg`,
`cyclicDecompCore`, and `cyclicDecompProg`) and exports Lemma 3.4 (`lem:abelian-decomposition`,
`main.tex:351-370`) of Youlong Ding, *"Linear-Time Verification of Rings and Fields"*
(`arXiv:2608.07272`) as a flat, width-blind, rand-free `Program .standard r`.

## Main results

* `Papers.arxiv_2608_07272.decomposePGroupProg_complete`: complete cyclic decomposition of any
  Sylow `p`-subgroup `P = torsionSubgroup α (p ^ e)`.
* `Papers.arxiv_2608_07272.cyclicDecompCore_complete`: full cyclic decomposition of any finite
  abelian group table, populating `outG`, `outD`, and `meta`.
* `Papers.arxiv_2608_07272.lem_abelian_decomposition`: Lemma 3.4 (`lem:abelian-decomposition`,
  `main.tex:351-370`), flat width-blind rand-free Word-RAM program running in
  `O((n + 1) (log n + 1)²)` instructions.
-/

public section

namespace Papers.arxiv_2608_07272

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Width Independence of `Memory.spec` Client Execution -/

/-- `Memory.spec w` executes the same transition function `Memory.step` at every word size `w`,
so `runClient` is independent of `w`. -/
theorem memory_runClient_width_indep {α : Type} (w : ℕ) (s : Memory.State) (p : Memory.Prog α) :
    (Memory.spec w).runClient s p = (Memory.spec 0).runClient s p := by
  induction p generalizing s with
  | pure a => rfl
  | liftBind o k ih =>
    simp only [StateTransitionSpec.runClient]
    rw [ih]

/-- `clientResult` under `Memory.spec w` is independent of the word size `w`. -/
theorem memory_clientResult_width_indep {α : Type} (w : ℕ) (s : Memory.State) (p : Memory.Prog α) :
    (Memory.spec w).clientResult s p = (Memory.spec 0).clientResult s p :=
  congrArg Prod.fst (memory_runClient_width_indep w s p)

/-- `clientState` under `Memory.spec w` is independent of the word size `w`. -/
theorem memory_clientState_width_indep {α : Type} (w : ℕ) (s : Memory.State) (p : Memory.Prog α) :
    (Memory.spec w).clientState s p = (Memory.spec 0).clientState s p :=
  congrArg (fun t => t.2.1) (memory_runClient_width_indep w s p)

/-! ### Cost-Free `boundedWhile` Termination Combinator -/

/-- Termination and invariant preservation for `boundedWhile` via a strictly decreasing rank
function (without re-deriving a step cost bound). -/
theorem boundedWhile_spec {δ σ : Type}
    (guard : δ → σ → Prop) [∀ d a, Decidable (guard d a)]
    (body : δ × σ → Memory.Prog σ) (d : δ)
    (I : σ → Memory.State → Prop) (rank : σ → Memory.State → ℕ)
    (hzero : ∀ a s, I a s → rank a s = 0 → ¬guard d a)
    (hstep : ∀ a s, I a s → guard d a →
      I ((Memory.spec 0).clientResult s (body (d, a)))
        ((Memory.spec 0).clientState s (body (d, a))) ∧
      rank ((Memory.spec 0).clientResult s (body (d, a)))
        ((Memory.spec 0).clientState s (body (d, a))) < rank a s) :
    ∀ m a s, I a s → rank a s ≤ m →
      I ((Memory.spec 0).clientResult s (boundedWhile guard body d m a))
        ((Memory.spec 0).clientState s (boundedWhile guard body d m a)) ∧
      ¬guard d ((Memory.spec 0).clientResult s (boundedWhile guard body d m a))
  | 0, a, s, hi, hr =>
    ⟨by simp only [boundedWhile]; exact hi,
     by simp only [boundedWhile]; exact hzero a s hi (by omega)⟩
  | m + 1, a, s, hi, hr => by
    by_cases hg : guard d a
    · obtain ⟨hi1, hr1⟩ := hstep a s hi hg
      obtain ⟨him, hstop⟩ := boundedWhile_spec guard body d I rank hzero hstep m _ _ hi1 (by omega)
      have hbw : boundedWhile guard body d (m + 1) a =
          (body (d, a) >>= boundedWhile guard body d m) := by
        simp [boundedWhile, hg]
      rw [hbw, clientResult_bind, clientState_bind]
      exact ⟨him, hstop⟩
    · have hbw : boundedWhile guard body d (m + 1) a = pure a := by
        simp [boundedWhile, hg]
      rw [hbw, clientResult_pure, clientState_pure]
      exact ⟨hi, hg⟩

/-! ### Completeness of `decomposePGroupProg` -/

private theorem initCosets_complete {n base p e_exp : ℕ} {A : Fin n → Fin n → Fin n}
    {α : Type} [AddCommGroup α] (e : α ≃ Fin n)
    (hp : Nat.Prime p) (hbase : 2 + n * n ≤ base) (hq_le : p ^ e_exp ≤ n)
    {s : Memory.State} (hL : TableLoaded A s) (hSyl : SylowLoaded base e (p ^ e_exp) s) :
    let q := p ^ e_exp
    let zIdx := s.mem (idxInPBase base n + (e 0).1)
    let s0 : Memory.State :=
      ⟨Function.update
        (Function.update s.mem (elemOfHBase base n + 0) (e 0).1)
        (hRankBase base n + zIdx) 0, s.frontier⟩
    let s1 := (Memory.spec 0).clientState s0 (iterate initCosetsStep (base, n) q 0)
    TableLoaded A s1 ∧
    (∀ a, a < elemOfHBase base n ∨ localGBase base n ≤ a → s1.mem a = s.mem a) ∧
    PartialDecompLoaded base e hp
      (emptyPGroupPartialDecomp (P := torsionSubgroup α q) p e_exp) q zIdx s1 := by
  let q := p ^ e_exp
  let zIdx := s.mem (idxInPBase base n + (e 0).1)
  have hzIdx_lt : zIdx < q := by
    have := (hSyl.2.2.1 0).1; simpa only [AddSubgroup.coe_zero] using this
  let s0 : Memory.State :=
    ⟨Function.update
      (Function.update s.mem (elemOfHBase base n + 0) (e 0).1)
      (hRankBase base n + zIdx) 0, s.frontier⟩
  have hs0_pres : ∀ a, a < elemOfHBase base n ∨ cosetIDBase base n ≤ a → s0.mem a = s.mem a := by
    intro a ha; dsimp only [s0]
    rw [Function.update_of_ne (by grind),
      Function.update_of_ne (by grind)]
  have hq_pos : 0 < q := pow_pos hp.pos _
  let Inv (rem : ℕ) (i : ℕ) (u : Memory.State) : Prop :=
    i + rem = q ∧
    (∀ a, a < cosetIDBase base n ∨ localGBase base n ≤ a → u.mem a = s0.mem a) ∧
    (∀ j < i, u.mem (cosetIDBase base n + j) = j ∧
      u.mem (repBase base n + j) = s.mem (elemOfPBase base n + j))
  have hstep : ∀ rem i u, Inv (rem + 1) i u →
      Inv rem ((Memory.spec 0).clientResult u (initCosetsStep ((base, n), i)))
        ((Memory.spec 0).clientState u (initCosetsStep ((base, n), i))) := by
    rintro rem i u ⟨hsum, hpres, hdone⟩
    have hilt : i < q := by omega
    have hrun := initCosetsStep_run base n i u
    rw [hrun.1, hrun.2]
    have hread : u.mem (elemOfPBase base n + i) = s.mem (elemOfPBase base n + i) :=
      (hpres _ (Or.inl (by grind))).trans
        (hs0_pres _ (Or.inl (by grind)))
    refine ⟨by omega, ?_, ?_⟩
    · intro a ha
      dsimp only
      rw [Function.update_of_ne (by grind),
        Function.update_of_ne (by grind)]
      exact hpres a ha
    · intro j hj
      dsimp only
      by_cases hji : j = i
      · subst hji
        rw [Function.update_of_ne (by grind),
          Function.update_self, Function.update_self, hread]
        exact ⟨rfl, rfl⟩
      · rw [Function.update_of_ne (by grind),
          Function.update_of_ne (by omega),
          Function.update_of_ne (by omega),
          Function.update_of_ne (by grind)]
        exact hdone j (by omega)
  have hend := iterate_invariant_of initCosetsStep (base, n) Inv hstep (n := q) (a := 0) (s := s0)
    ⟨Nat.zero_add _, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  rcases hend with ⟨hsum, hpres1, hdone1⟩
  set iEnd := (Memory.spec 0).clientResult s0 (iterate initCosetsStep (base, n) q 0)
  set s1 := (Memory.spec 0).clientState s0 (iterate initCosetsStep (base, n) q 0)
  have hiEnd : iEnd = q := by omega
  have hs1_pres : ∀ a, a < elemOfHBase base n ∨ localGBase base n ≤ a → s1.mem a = s.mem a :=
    fun a ha =>
      (hpres1 a (ha.imp (fun h => by grind) id)).trans
        (hs0_pres a (ha.imp id (fun h => by grind)))
  have hL1 : TableLoaded A s1 :=
    tableLoaded_of_preserves hL fun a ha => hs1_pres a (Or.inl (by grind))
  have hSyl1 : SylowLoaded base e q s1 :=
    sylowLoaded_of_preserves hSyl hq_le fun a ha => hs1_pres a (Or.inl ha)
  have hs1_idx : ∀ y : torsionSubgroup α q,
      s1.mem (idxInPBase base n + (e y.1).1) = s.mem (idxInPBase base n + (e y.1).1) := fun y =>
    hs1_pres _ (Or.inl (by grind))
  refine ⟨hL1, hs1_pres, hSyl1, fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_, ?_,
    by simp, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at hr
    have hr0 : r = 0 := by omega
    subst hr0
    rw [hpres1 _ (Or.inl (by grind))]
    dsimp only [s0]
    rw [Function.update_of_ne (by grind),
      Function.update_self, evalSpan_zero_len, AddSubgroup.coe_zero]
  · intro c
    have hz_s1 : s1.mem (idxInPBase base n + (e 0).1) = zIdx :=
      hs1_pres _ (Or.inl (by grind))
    rw [evalSpan_zero_len, AddSubgroup.coe_zero, hz_s1,
      hpres1 _ (Or.inl (by grind))]
    dsimp only [s0]
    rw [Function.update_self]
    have hlt := mixedRadixRank_lt
      (d := fun j : Fin 0 =>
        p ^ (emptyPGroupPartialDecomp (P := torsionSubgroup α q) p e_exp).exp j)
      (fun j => Fin.elim0 j) c
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at hlt
    omega
  · intro i hi; rw [(hdone1 i (hiEnd.symm ▸ hi)).1]; exact hi
  · intro u hu
    obtain ⟨x, hx⟩ := hSyl.2.1 u hu
    refine ⟨x, (hdone1 u (hiEnd.symm ▸ hu)).2.trans hx, ?_⟩
    rw [hs1_idx x, ← hx, hSyl.2.2.2 u hu, (hdone1 u (hiEnd.symm ▸ hu)).1]
  · intro x y
    rw [hs1_idx x, hs1_idx y,
      (hdone1 _ (hiEnd.symm ▸ (hSyl.2.2.1 x).1)).1,
      (hdone1 _ (hiEnd.symm ▸ (hSyl.2.2.1 y).1)).1,
      (emptyPGroupPartialDecomp (P := torsionSubgroup α q) p e_exp).mem_subgroup_iff hp.pos]
    constructor
    · intro h
      have h1 := (hSyl.2.2.1 x).2
      have h2 := (hSyl.2.2.1 y).2
      rw [h] at h1
      have hxy : x = y := Subtype.ext (e.injective (Fin.ext (h1.symm.trans h2)))
      subst hxy
      exact ⟨fun j => Fin.elim0 j, by rw [evalSpan_zero_len, sub_self]⟩
    · rintro ⟨c, hc⟩
      rw [evalSpan_zero_len] at hc
      have hxy : x = y := sub_eq_zero.mp hc.symm
      subst hxy; rfl
  · have hz_s1 : s1.mem (idxInPBase base n + (e 0).1) = zIdx :=
      hs1_pres _ (Or.inl (by grind))
    rw [hz_s1, (hdone1 zIdx (hiEnd.symm ▸ hzIdx_lt)).1]

/-- Complete specification of `decomposePGroupProg`: on a loaded Sylow `p`-subgroup
`P = torsionSubgroup α (p ^ e_exp)` with `1 ≤ e_exp` and `kOut + e_exp ≤ n`, it returns
`(1, kOut + t)` with `t ≤ e_exp`, writes cyclic direct-sum generators `g_j` and orders `d_j ≥ 2`
(`∏ d_j = p ^ e_exp`) into `outG[kOut..kOut+t-1]` and `outD[kOut..kOut+t-1]`, and preserves
`TableLoaded A` and all previously written `outG`/`outD` entries `< kOut`. -/
theorem decomposePGroupProg_complete
    {n base p e_exp kOut : ℕ} {A : Fin n → Fin n → Fin n}
    {α : Type} [AddCommGroup α] (e : α ≃ Fin n)
    (hA : ∀ x y : α, A (e x) (e y) = e (x + y))
    (hp : Nat.Prime p) (he1 : 1 ≤ e_exp) (hq_le : p ^ e_exp ≤ n) (hkOut : kOut + e_exp ≤ n)
    (hbase : 2 + n * n ≤ base)
    {s : Memory.State} (hL : TableLoaded A s) (hSyl : SylowLoaded base e (p ^ e_exp) s) :
    let q := p ^ e_exp
    let prog := decomposePGroupProg (((base, n), ((e 0).1, p)), ((q, e_exp), kOut))
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    res.1 = 1 ∧ TableLoaded A s' ∧
    ∃ (t : ℕ) (d : Fin t → ℕ) (g : Fin t → torsionSubgroup α q),
      res.2 = kOut + t ∧ t ≤ e_exp ∧
      (∀ j, 2 ≤ d j) ∧ (∏ j, d j = q) ∧ (∀ j, d j • g j = 0) ∧
      Function.Injective (evalSpan (d := d) g) ∧
      (∀ j : Fin t, s'.mem (outGBase base n + (kOut + j.1)) = (e (g j).1).1) ∧
      (∀ j : Fin t, s'.mem (outDBase base n + (kOut + j.1)) = d j) ∧
      (∀ j < kOut, s'.mem (outGBase base n + j) = s.mem (outGBase base n + j) ∧
        s'.mem (outDBase base n + j) = s.mem (outDBase base n + j)) := by
  let q := p ^ e_exp
  have hq_pos : 1 ≤ q := Nat.one_le_pow _ _ hp.pos
  have hq_ge2 : 2 ≤ q := by
    have h1 : p ^ 1 ≤ p ^ e_exp := Nat.pow_le_pow_right hp.pos he1
    have := hp.two_le; simp only [pow_one] at h1; omega
  have he_lt_q : e_exp < q := by
    have h1 : e_exp < 2 ^ e_exp := Nat.lt_two_pow_self
    have h2 : 2 ^ e_exp ≤ p ^ e_exp := Nat.pow_le_pow_left hp.two_le e_exp
    omega
  have hc_top : 2 ≤ p ∧ 1 ≤ q ∧ q ≤ n ∧ 1 ≤ e_exp ∧ e_exp ≤ n ∧ (e 0).1 < n ∧ kOut ≤ n :=
    ⟨hp.two_le, hq_pos, hq_le, he1, by omega, (e 0).2, by omega⟩
  have hzIdx_lt : s.mem (idxInPBase base n + (e 0).1) < q := by
    have := (hSyl.2.2.1 0).1; simpa only [AddSubgroup.coe_zero] using this
  obtain ⟨hL1, hs1_pres, hP1⟩ := initCosets_complete e hp hbase hq_le hL hSyl
  set zIdx := s.mem (idxInPBase base n + (e 0).1)
  set s0 : Memory.State :=
    ⟨Function.update
      (Function.update s.mem (elemOfHBase base n + 0) (e 0).1)
      (hRankBase base n + zIdx) 0, s.frontier⟩
  set s1 := (Memory.spec 0).clientState s0 (iterate initCosetsStep (base, n) q 0)
  let Inv (st : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) (u : Memory.State) : Prop :=
    st.1.1 = 1 ∧ 1 ≤ st.1.2.1 ∧ st.1.2.1 ≤ q ∧ st.1.2.2 ≤ e_exp ∧
    st.2.1.1 ≤ q ∧ TableLoaded A u ∧
    (∀ a, a < elemOfHBase base n ∨ outGBase base n ≤ a → u.mem a = s.mem a) ∧
    (st.2.2 = 0 ↔ st.1.2.1 = q) ∧
    ∃ (D : PGroupPartialDecomp (P := torsionSubgroup α q) p e_exp st.1.2.2),
      st.1.2.1 = ∏ j : Fin st.1.2.2, p ^ D.exp j ∧
      PartialDecompLoaded base e hp D st.2.1.1 st.2.1.2 u
  let rank (st : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) (_ : Memory.State) : ℕ :=
    if st.2.2 = 0 then 0 else bitLenCore (q / st.1.2.1)
  have hbw := boundedWhile_spec (fun _ st => st.2.2 ≠ 0) decomposePGroupStep
    (((base, n), ((e 0).1, p)), (q, e_exp)) Inv rank
    (fun st _ ⟨_, hpos, hle, _, _, _, _, _, _⟩ h0 => by
      by_cases hc : st.2.2 = 0
      · exact not_not.mpr hc
      · exfalso
        have hqdiv : 0 < q / st.1.2.1 := Nat.div_pos hle hpos
        simp only [rank, hc, ↓reduceIte] at h0
        have := bitLenCore_pos hqdiv.ne'; omega)
    (fun ⟨⟨ok, ⟨hSize, t⟩⟩, ⟨⟨nc, zc⟩, cont⟩⟩ u
        ⟨hok, hhPos, hhLe, htLe, hncLe, hLu, hpres_u, hstop_iff, D, hhEq, hPu⟩ hcont => by
      dsimp only at hok hhPos hhLe htLe hncLe hpres_u hstop_iff hhEq hcont ⊢
      have hhLt : hSize < q := by
        have hne : hSize ≠ q := fun h => hcont (hstop_iff.mpr h)
        omega
      have htLt : t < q := by
        have h1 : t ≤ e_exp := htLe
        omega
      have hproper : ∏ j : Fin t, p ^ D.exp j < p ^ e_exp := hhEq ▸ hhLt
      have hmax := findMaxOrderCosetProg_complete e hA hp hLu hPu hproper
      dsimp only at hmax
      rcases hmax with ⟨hokM, hbu_lt, hbe_pos, hbe_le, hbo_eq, hall_P, x, hx_rep, hx_mem, hx_min⟩
      set resMax := (Memory.spec 0).clientResult u
        (findMaxOrderCosetProg (((base, n), ((e 0).1, p)), ((q, e_exp), (nc, zc))))
      obtain ⟨c, hc⟩ := (D.mem_subgroup_iff hp.pos _).mp hx_mem
      have hlift := liftGeneratorProg_complete e hA hp hLu hPu hx_min hc.symm
      dsimp only at hlift
      rw [← hhEq, ← hbo_eq] at hlift
      obtain ⟨_, _, D', hD'exp, hD'gen⟩ := pgroup_lift_extends hp D hbe_pos hall_P hx_min hc.symm
      set g_new : torsionSubgroup α q :=
        x + ∑ j : Fin t, ((p ^ D.exp j - (c j).val / p ^ resMax.2.1) % p ^ D.exp j) • D.gen j
      have hext := extendHAndCosetsProg_complete e hA hp hbase hq_le (D := D) (D' := D')
        (g_new := g_new) hD'exp hD'gen hLu hPu
      dsimp only at hext
      rw [← hhEq, ← hbo_eq] at hext
      rcases hext with ⟨hokE, hhSize'Eq, hnc'Mul, hnc'Le, hLu', hPu'⟩
      set resExt := (Memory.spec 0).clientResult u
        (extendHAndCosetsProg
          (((base, n), ((e 0).1, q)), ((hSize, t), (resMax.2.2, (e g_new.1).1))))
      set u' := (Memory.spec 0).clientState u
        (extendHAndCosetsProg
          (((base, n), ((e 0).1, q)), ((hSize, t), (resMax.2.2, (e g_new.1).1))))
      have hhSize'_eq_prod : resExt.1.2 = ∏ j : Fin (t + 1), p ^ D'.exp j := by
        rw [hhSize'Eq, hhEq, hbo_eq, hD'exp, Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hhSize'_le_q : resExt.1.2 ≤ q := by
        have hnc'_pos : 1 ≤ resExt.2.1 := Nat.pos_of_ne_zero fun h => by
          rw [h, zero_mul] at hnc'Mul; exact (pow_pos hp.pos _).ne' hnc'Mul.symm
        dsimp only [q] at *
        nlinarith
      have hbo_ge2 : 2 ≤ resMax.2.2 := by
        rw [hbo_eq]
        have h1 : p ^ 1 ≤ p ^ resMax.2.1 := Nat.pow_le_pow_right hp.pos hbe_pos
        have := hp.two_le; simp only [pow_one] at h1; omega
      have hbo_le_div : resMax.2.2 ≤ q / hSize :=
        (Nat.le_div_iff_mul_le hhPos).mpr (by rw [mul_comm, ← hhSize'Eq]; exact hhSize'_le_q)
      have ht'_le : t + 1 ≤ e_exp := by
        have hpt : p ^ (t + 1) ≤ ∏ j : Fin (t + 1), p ^ D'.exp j := by
          calc p ^ (t + 1) = ∏ _j : Fin (t + 1), p ^ 1 := by simp
            _ ≤ ∏ j : Fin (t + 1), p ^ D'.exp j :=
              Finset.prod_le_prod fun j _ => Nat.pow_le_pow_right hp.pos (D'.exp_pos j)
        have hle_pow : p ^ (t + 1) ≤ p ^ e_exp := le_trans hpt (hhSize'_eq_prod ▸ hhSize'_le_q)
        exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle_pow
      have hpres_u' : ∀ a, a < elemOfHBase base n ∨ outGBase base n ≤ a → u'.mem a = s.mem a :=
        fun a ha => (preservesAt_extendHAndCosetsProg ha hq_le u).trans (hpres_u a ha)
      subst hok
      have hc1 : 1 = 1 ∧ 1 ≤ hSize ∧ hSize < q ∧ t < q ∧ nc ≤ q ∧ q ≤ n :=
        ⟨rfl, hhPos, hhLt, htLt, hncLe, hq_le⟩
      have hc2 : resMax.1.1 = 1 ∧ 2 ≤ resMax.2.2 ∧ resMax.2.2 ≤ q / hSize ∧ resMax.1.2 < nc :=
        ⟨hokM, hbo_ge2, hbo_le_div, hbu_lt⟩
      have hc5 : resExt.1.1 = 1 ∧ resExt.1.2 = hSize * resMax.2.2 ∧
          resExt.1.2 ≤ q ∧ resExt.2.1 ≤ q := ⟨hokE, hhSize'Eq, hhSize'_le_q, hnc'Le⟩
      have hlift' : (Memory.spec 0).clientResult u
          (liftGeneratorProg (((base, n), ((e 0).1, q)),
            ((hSize, t), (resMax.2.2, (e x.1).1)))) = (1, (e g_new.1).1) := by
        simpa only [g_new, hbo_eq] using hlift
      have hstep_run := decomposePGroupStep_of_ok (cont := cont) hc1 hc2 hx_rep (e x.1).2 hlift'
        (e g_new.1).2 hc5
      rw [hstep_run.1, hstep_run.2]
      have hqdiv_pos : 0 < q / hSize := Nat.div_pos hhLe hhPos
      have hhSize'_pos : 1 ≤ resExt.1.2 := by
        rw [hhSize'Eq]; exact Nat.mul_pos hhPos (by omega)
      by_cases hdone : resExt.1.2 < q
      · rw [ite_eq_left hdone]
        refine ⟨⟨rfl, hhSize'_pos, hhSize'_le_q, ht'_le, hnc'Le, hLu', hpres_u',
          ⟨fun h => absurd h Nat.one_ne_zero, fun h => by exfalso; exact hdone.ne h⟩,
          D', hhSize'_eq_prod, hPu'⟩, ?_⟩
        simp only [rank, Nat.one_ne_zero, ↓reduceIte, hcont]
        change bitLenCore (q / resExt.1.2) < bitLenCore (q / hSize)
        rw [hhSize'Eq, ← Nat.div_div_eq_div_mul]
        exact bitLenCore_div_lt hqdiv_pos.ne' hbo_ge2
      · rw [ite_eq_right hdone]
        have heq_q : resExt.1.2 = q := by omega
        refine ⟨⟨rfl, hhSize'_pos, hhSize'_le_q, ht'_le, hnc'Le, hLu', hpres_u',
          ⟨fun _ => heq_q, fun _ => rfl⟩, D', hhSize'_eq_prod, hPu'⟩, ?_⟩
        simp only [rank, ↓reduceIte, hcont]
        exact bitLenCore_pos hqdiv_pos.ne')
    (Nat.log 2 q + 1) ((1, (1, 0)), ((q, zIdx), 1)) s1
    ⟨rfl, le_rfl, hq_pos, Nat.zero_le _, le_rfl, hL1,
      fun a ha => hs1_pres a
        (ha.imp id fun h => by grind),
      ⟨fun h => by dsimp only at h ⊢; omega, fun h => by dsimp only at h ⊢; omega⟩,
      emptyPGroupPartialDecomp p e_exp, by simp, hP1⟩
    (by
      dsimp only [rank]
      simp only [Nat.one_ne_zero, ↓reduceIte, Nat.div_one]
      exact bitLenCore_le_log_succ q)
  let st := (Memory.spec 0).clientResult s1
    (boundedWhile (fun _ st => st.2.2 ≠ 0) decomposePGroupStep
      (((base, n), ((e 0).1, p)), (q, e_exp)) (Nat.log 2 q + 1) ((1, (1, 0)), ((q, zIdx), 1)))
  let s2 := (Memory.spec 0).clientState s1
    (boundedWhile (fun _ st => st.2.2 ≠ 0) decomposePGroupStep
      (((base, n), ((e 0).1, p)), (q, e_exp)) (Nat.log 2 q + 1) ((1, (1, 0)), ((q, zIdx), 1)))
  rcases hbw with ⟨⟨hokE, _, _, htLe, _, hL2, hpres2, hstop_iff, D, hhEq, hP2⟩, hstop⟩
  have hhEq_q : st.1.2.1 = q := hstop_iff.mp (not_not.mp hstop)
  have htLe' : st.1.2.2 ≤ e_exp := htLe
  have hc_copy : st.1.1 = 1 ∧ st.1.2.1 = q ∧ st.1.2.2 ≤ q ∧ kOut + st.1.2.2 ≤ n :=
    ⟨hokE, hhEq_q, by omega, by omega⟩
  have hdec_run := decomposePGroupProg_of_ok hc_top rfl hzIdx_lt hc_copy
  dsimp only
  rw [hdec_run.1, hdec_run.2]
  have hlg_eq : localGBase base n = base + 7 * (n + 1) := rfl
  have hld_eq : localDBase base n = base + 8 * (n + 1) := rfl
  have hog_eq : outGBase base n = base + 9 * (n + 1) := rfl
  have hod_eq : outDBase base n = base + 10 * (n + 1) := rfl
  have hcopyG := copyRange_spec (src := localGBase base n) (dst := outGBase base n + kOut)
    (len := st.1.2.2) (Or.inl (by omega)) s2
  let s3 := (Memory.spec 0).clientState s2
    (copyRange ((localGBase base n, outGBase base n + kOut), st.1.2.2))
  have hcopyD := copyRange_spec (src := localDBase base n) (dst := outDBase base n + kOut)
    (len := st.1.2.2) (Or.inl (by omega)) s3
  let s4 := (Memory.spec 0).clientState s3
    (copyRange ((localDBase base n, outDBase base n + kOut), st.1.2.2))
  have hs4_pres : ∀ a, a < outGBase base n ∨
      (outGBase base n ≤ a ∧ a < outGBase base n + kOut) ∨
      (outDBase base n ≤ a ∧ a < outDBase base n + kOut) → s4.mem a = s2.mem a := by
    intro a ha
    have hD_p : s4.mem a = s3.mem a := hcopyD.2.1 a (Or.inl (by
      rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega))
    have hG_p : s3.mem a = s2.mem a := hcopyG.2.1 a (by
      rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr (by omega))
    exact hD_p.trans hG_p
  refine ⟨rfl,
    tableLoaded_of_preserves hL2 fun a ha =>
      hs4_pres a (Or.inl (by omega)),
    st.1.2.2, (fun j => p ^ D.exp j), D.gen, rfl, htLe, ?_, hhEq.symm.trans hhEq_q,
    D.gen_order, D.eval_injective, ?_, ?_, ?_⟩
  · intro j
    dsimp only
    have h1 : p ^ 1 ≤ p ^ D.exp j := Nat.pow_le_pow_right hp.pos (D.exp_pos j)
    have := hp.two_le; simp only [pow_one] at h1; omega
  · intro j
    rw [hcopyD.2.1 _ (Or.inl (by omega)),
      ← Nat.add_assoc, hcopyG.1 j.1 j.2, hP2.2.2.1 j]
  · intro j
    rw [← Nat.add_assoc, hcopyD.1 j.1 j.2,
      hcopyG.2.1 _ (Or.inl (by omega)), hP2.2.1 j]
  · intro j hj
    exact ⟨(hs4_pres _ (Or.inr (Or.inl ⟨by omega, by omega⟩))).trans
        (hpres2 _ (Or.inr (by omega))),
      (hs4_pres _ (Or.inr (Or.inr ⟨by omega, by omega⟩))).trans
        (hpres2 _ (Or.inr (by omega)))⟩

/-! ### Completeness of `cyclicDecompCore` -/

/-- Helper: appending a Sylow block `(d₂, g₂)` of order `q` to an existing coprime decomposition
`(d₁, g₁)` of order `done` extends all decomposition invariants to `done * q`. -/
private theorem append_sylow_block {n base k₁ t done q : ℕ} {α : Type} [AddCommGroup α]
    (e : α ≃ Fin n) {d₁ : Fin k₁ → ℕ} {g₁ : Fin k₁ → α}
    {d₂ : Fin t → ℕ} {g₂ : Fin t → torsionSubgroup α q}
    {u : Memory.State}
    (hcop : Nat.Coprime done q)
    (hd1_ge2 : ∀ j, 2 ≤ d₁ j) (hprod1 : ∏ j, d₁ j = done)
    (hord1 : ∀ j, d₁ j • g₁ j = 0) (hkill1 : ∀ j, done • g₁ j = 0)
    (hinj1 : Function.Injective (evalSpan (d := d₁) g₁))
    (hG1 : ∀ j : Fin k₁, u.mem (outGBase base n + j.1) = (e (g₁ j)).1)
    (hD1 : ∀ j : Fin k₁, u.mem (outDBase base n + j.1) = d₁ j)
    (hd2_ge2 : ∀ j, 2 ≤ d₂ j) (hprod2 : ∏ j, d₂ j = q)
    (hord2 : ∀ j, d₂ j • g₂ j = 0)
    (hinj2 : Function.Injective (evalSpan (d := d₂) g₂))
    (hG2 : ∀ j : Fin t, u.mem (outGBase base n + (k₁ + j.1)) = (e (g₂ j).1).1)
    (hD2 : ∀ j : Fin t, u.mem (outDBase base n + (k₁ + j.1)) = d₂ j) :
    ∃ (d : Fin (k₁ + t) → ℕ) (g : Fin (k₁ + t) → α),
      (∀ j, 2 ≤ d j) ∧ (∏ j, d j = done * q) ∧ (∀ j, d j • g j = 0) ∧
      (∀ j, (done * q) • g j = 0) ∧ Function.Injective (evalSpan (d := d) g) ∧
      (∀ j : Fin (k₁ + t), u.mem (outGBase base n + j.1) = (e (g j)).1) ∧
      (∀ j : Fin (k₁ + t), u.mem (outDBase base n + j.1) = d j) := by
  let g₂' : Fin t → α := fun j => (g₂ j).1
  have hord2' : ∀ j, d₂ j • g₂' j = 0 := fun j => congrArg Subtype.val (hord2 j)
  have hkill2' : ∀ j, q • g₂' j = 0 := fun j => mem_torsionSubgroup_iff.mp (g₂ j).2
  have hinj2' : Function.Injective (evalSpan (d := d₂) g₂') := by
    intro c₁ c₂ heq
    apply hinj2
    apply Subtype.ext
    have hcoe : ∀ c : TupleGroup d₂, (evalSpan (d := d₂) g₂ c).1 = evalSpan (d := d₂) g₂' c := by
      intro c
      have : ∀ j, NeZero (d₂ j) := fun j => ⟨by have := hd2_ge2 j; omega⟩
      have hev1 : evalSpan (d := d₂) g₂ c = ∑ j : Fin t, (c j).val • g₂ j := by
        rw [← evalSpanHom_apply g₂ hord2]
        conv_lhs => rw [tupleGroup_eq_sum_unitVec d₂ c]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_nsmul, evalSpanHom_apply, evalSpan_unitVec hd2_ge2 g₂ j]
      have hev2 : evalSpan (d := d₂) g₂' c = ∑ j : Fin t, (c j).val • g₂' j := by
        rw [← evalSpanHom_apply g₂' hord2']
        conv_lhs => rw [tupleGroup_eq_sum_unitVec d₂ c]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_nsmul, evalSpanHom_apply, evalSpan_unitVec hd2_ge2 g₂' j]
      rw [hev1, hev2]
      have hsum : ∀ (S : Finset (Fin t)),
          (∑ j ∈ S, (c j).val • g₂ j).1 = ∑ j ∈ S, (c j).val • g₂' j := fun S => by
        classical
        induction S using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, AddSubgroup.coe_add,
            AddSubgroup.coe_nsmul, ih]
      exact hsum Finset.univ
    rw [hcoe c₁, hcoe c₂]; exact heq
  have : ∀ j, NeZero (d₁ j) := fun j => ⟨by have := hd1_ge2 j; omega⟩
  have : ∀ j, NeZero (d₂ j) := fun j => ⟨by have := hd2_ge2 j; omega⟩
  refine ⟨Fin.append d₁ d₂, Fin.append g₁ g₂', ?_, ?_, ?_, ?_,
    evalSpan_append_injective hcop hkill1 hkill2' hinj1 hinj2', ?_, ?_⟩
  · intro j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [Fin.append_left] using hd1_ge2 i
    · simpa [Fin.append_right] using hd2_ge2 i
  · rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, hprod1, hprod2]
  · intro j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [Fin.append_left] using hord1 i
    · simpa [Fin.append_right] using hord2' i
  · intro j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]
      rw [mul_comm, mul_nsmul', hkill1 i, smul_zero]
    · simp only [Fin.append_right]
      rw [mul_nsmul', hkill2' i, smul_zero]
  · intro j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [Fin.append_left] using hG1 i
    · simpa [Fin.append_right] using hG2 i
  · intro j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [Fin.append_left] using hD1 i
    · simpa [Fin.append_right] using hD2 i

/-- Helper: trial-division `factorStep` loop invariant and termination for `cyclicDecompCore`. -/
private theorem factorLoop_complete
    {n base : ℕ} {A : Fin n → Fin n → Fin n}
    {α : Type} [AddCommGroup α] (e : α ≃ Fin n)
    (hA : ∀ x y : α, A (e x) (e y) = e (x + y))
    (hn2 : 2 ≤ n) (hbase : 2 + n * n ≤ base)
    {s : Memory.State} (hL : TableLoaded A s) :
    let prog := boundedWhile (fun _ st => st.2.2 ≠ 0) factorStep ((base, n), (e 0).1) (n + 1)
      ((1, 0), ((n, 2), 1))
    let st := (Memory.spec 0).clientResult s prog
    let s1 := (Memory.spec 0).clientState s prog
    st.1.1 = 1 ∧ 1 ≤ st.2.1.1 ∧ st.2.1.1 ∣ n ∧ 2 ≤ st.2.1.2 ∧ st.2.1.2 ≤ n ∧
    (∀ r, Nat.Prime r → r ∣ st.2.1.1 → st.2.1.2 ≤ r) ∧
    Nat.Coprime (n / st.2.1.1) st.2.1.1 ∧
    st.1.2 ≤ Nat.log 2 (n / st.2.1.1) ∧ TableLoaded A s1 ∧
    ¬ (st.2.1.2 ≤ st.2.1.1 / st.2.1.2) ∧
    ∃ (d : Fin st.1.2 → ℕ) (g : Fin st.1.2 → α),
      (∀ j, 2 ≤ d j) ∧ (∏ j, d j = n / st.2.1.1) ∧ (∀ j, d j • g j = 0) ∧
      (∀ j, (n / st.2.1.1) • g j = 0) ∧ Function.Injective (evalSpan (d := d) g) ∧
      (∀ j : Fin st.1.2, s1.mem (outGBase base n + j.1) = (e (g j)).1) ∧
      (∀ j : Fin st.1.2, s1.mem (outDBase base n + j.1) = d j) := by
  let Inv (st : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) (u : Memory.State) : Prop :=
    st.1.1 = 1 ∧ 1 ≤ st.2.1.1 ∧ st.2.1.1 ∣ n ∧ 2 ≤ st.2.1.2 ∧ st.2.1.2 ≤ n ∧
    (∀ r, Nat.Prime r → r ∣ st.2.1.1 → st.2.1.2 ≤ r) ∧
    Nat.Coprime (n / st.2.1.1) st.2.1.1 ∧
    st.1.2 ≤ Nat.log 2 (n / st.2.1.1) ∧ TableLoaded A u ∧
    (st.2.2 = 0 → ¬ (st.2.1.2 ≤ st.2.1.1 / st.2.1.2)) ∧
    ∃ (d : Fin st.1.2 → ℕ) (g : Fin st.1.2 → α),
      (∀ j, 2 ≤ d j) ∧ (∏ j, d j = n / st.2.1.1) ∧ (∀ j, d j • g j = 0) ∧
      (∀ j, (n / st.2.1.1) • g j = 0) ∧ Function.Injective (evalSpan (d := d) g) ∧
      (∀ j : Fin st.1.2, u.mem (outGBase base n + j.1) = (e (g j)).1) ∧
      (∀ j : Fin st.1.2, u.mem (outDBase base n + j.1) = d j)
  let rank (st : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) (_ : Memory.State) : ℕ :=
    if st.2.2 = 0 then 0 else n + 1 - st.2.1.2
  have hbw := boundedWhile_spec (fun _ st => st.2.2 ≠ 0) factorStep ((base, n), (e 0).1)
    Inv rank
    (fun st _ ⟨_, _, _, _, hp_le, _, _, _, _, _, _⟩ h0 => by
      by_cases hc : st.2.2 = 0
      · exact not_not.mpr hc
      · simp only [rank, hc, ↓reduceIte] at h0; omega)
    (fun ⟨⟨ok, kOut⟩, ⟨⟨rem, p⟩, cont⟩⟩ u
        ⟨hok, hrem1, hrem_dvd, hp2, hp_le, hminp, hcop, hkOut_log, hLu, _,
          d₁, g₁, hd1_ge2, hprod1, hord1, hkill1, hinj1, hG1, hD1⟩ hcont => by
      dsimp only at hok hrem1 hrem_dvd hp2 hp_le hminp hcop hkOut_log hcont ⊢
      have hrem_le : rem ≤ n := Nat.le_of_dvd (by omega) hrem_dvd
      have hkOut_le : kOut ≤ n := le_trans hkOut_log
        (le_trans (Nat.log_mono_right (Nat.div_le_self _ _)) (Nat.log_le_self 2 n))
      by_cases hpr : p ≤ rem / p
      · subst hok
        have hc1 : 1 = 1 ∧ 2 ≤ p ∧ p ≤ rem / p ∧ rem ≤ n ∧ kOut ≤ n :=
          ⟨rfl, hp2, hpr, hrem_le, hkOut_le⟩
        by_cases hdvd : rem % p = 0
        · have hp_prime : Nat.Prime p := by
            have hmf_p : Nat.Prime p.minFac := Nat.minFac_prime (by omega)
            have hmf_dvd : p.minFac ∣ rem :=
              dvd_trans (Nat.minFac_dvd p) (Nat.dvd_of_mod_eq_zero hdvd)
            have h1 : p ≤ p.minFac := hminp p.minFac hmf_p hmf_dvd
            have h2 : p.minFac ≤ p := Nat.minFac_le (by omega)
            have heq : p = p.minFac := by omega
            rw [heq]; exact hmf_p
          have hdiv := divPrimePowerProg_spec hp2 hrem1 hdvd u
          dsimp only at hdiv
          rcases hdiv with ⟨hq_pow, he1, hq2, hq_le_rem, he_le_rem, hrem'1, _, hmul_rem, hndvd'⟩
          set resDiv := (Memory.spec 0).clientResult u (divPrimePowerProg (rem, p))
          have hq_le_n : resDiv.1 ≤ n := le_trans hq_le_rem hrem_le
          have he_le_n : resDiv.2.1 ≤ n := le_trans he_le_rem hrem_le
          have hrem'_lt : resDiv.2.2 < rem := by nlinarith
          have hc3 : 2 ≤ resDiv.1 ∧ resDiv.1 ≤ n ∧ 1 ≤ resDiv.2.1 ∧ resDiv.2.1 ≤ n ∧
              1 ≤ resDiv.2.2 ∧ resDiv.2.2 < rem :=
            ⟨hq2, hq_le_n, he1, he_le_n, hrem'1, hrem'_lt⟩
          have hdone_mul : (n / rem) * rem = n := Nat.div_mul_cancel hrem_dvd
          have hq_dvd_n : resDiv.1 ∣ n := dvd_trans ⟨resDiv.2.2, hmul_rem.symm⟩ hrem_dvd
          have hq_mul_div : resDiv.1 * (n / resDiv.1) = n := Nat.mul_div_cancel' hq_dvd_n
          have hndiv_eq : n / resDiv.1 = (n / rem) * resDiv.2.2 := by
            have h1 : resDiv.1 * (n / resDiv.1) = resDiv.1 * ((n / rem) * resDiv.2.2) := by
              calc resDiv.1 * (n / resDiv.1) = n := hq_mul_div
                _ = (n / rem) * rem := hdone_mul.symm
                _ = (n / rem) * (resDiv.1 * resDiv.2.2) := by rw [hmul_rem]
                _ = resDiv.1 * ((n / rem) * resDiv.2.2) := by ring
            exact Nat.eq_of_mul_eq_mul_left (by omega) h1
          have hp_ndvd_done : ¬ p ∣ (n / rem) := by
            intro hpd
            have hp_rem : p ∣ rem := Nat.dvd_of_mod_eq_zero hdvd
            have h1 : p ∣ Nat.gcd (n / rem) rem := Nat.dvd_gcd hpd hp_rem
            rw [hcop.gcd_eq_one] at h1
            exact hp_prime.not_dvd_one h1
          have hp_ndvd_m : ¬ p ∣ (n / resDiv.1) := by
            rw [hndiv_eq]
            intro hpm
            rcases hp_prime.dvd_mul.mp hpm with h1 | h2
            · exact hp_ndvd_done h1
            · exact hndvd' (Nat.mod_eq_zero_of_dvd h2)
          have hSyl_spec := extractSylowProg_complete e hA hp_prime hp_ndvd_m
            (by rw [← hq_pow]; exact hq_mul_div) hbase hLu
          dsimp only at hSyl_spec
          rw [← hq_pow] at hSyl_spec
          rcases hSyl_spec with ⟨hokS, hLu1, hSyl1⟩
          set u1 := (Memory.spec 0).clientState u
            (extractSylowProg (((base, n), ((e 0).1, resDiv.1)), n / resDiv.1))
          have hu1_G : ∀ j : Fin kOut, u1.mem (outGBase base n + j.1) = (e (g₁ j)).1 := fun j =>
            (preservesAt_extractSylowProg hq_le_n
              (Or.inr (by grind)) u).trans (hG1 j)
          have hu1_D : ∀ j : Fin kOut, u1.mem (outDBase base n + j.1) = d₁ j := fun j =>
            (preservesAt_extractSylowProg hq_le_n
              (Or.inr (by grind)) u).trans (hD1 j)
          have hrem'_dvd_n : resDiv.2.2 ∣ n :=
            dvd_trans ⟨resDiv.1, by rw [mul_comm]; exact hmul_rem.symm⟩ hrem_dvd
          have hdone'_eq : n / resDiv.2.2 = (n / rem) * resDiv.1 := by
            have h1 : resDiv.2.2 * (n / resDiv.2.2) = resDiv.2.2 * ((n / rem) * resDiv.1) := by
              calc resDiv.2.2 * (n / resDiv.2.2) = n := Nat.mul_div_cancel' hrem'_dvd_n
                _ = (n / rem) * rem := hdone_mul.symm
                _ = (n / rem) * (resDiv.1 * resDiv.2.2) := by rw [hmul_rem]
                _ = resDiv.2.2 * ((n / rem) * resDiv.1) := by ring
            exact Nat.eq_of_mul_eq_mul_left (by omega) h1
          have hkOut_e_le : kOut + resDiv.2.1 ≤ n := by
            have hpow1 : 2 ^ kOut ≤ n / rem := by
              rw [← hprod1, ← prefixProd_full]; exact two_pow_le_prefixProd hd1_ge2 le_rfl
            have hpow2 : 2 ^ resDiv.2.1 ≤ resDiv.1 := by
              rw [hq_pow]; exact Nat.pow_le_pow_left hp2 _
            have hpow : 2 ^ (kOut + resDiv.2.1) ≤ n := by
              calc 2 ^ (kOut + resDiv.2.1) = 2 ^ kOut * 2 ^ resDiv.2.1 := pow_add _ _ _
                _ ≤ (n / rem) * resDiv.1 := Nat.mul_le_mul hpow1 hpow2
                _ = n / resDiv.2.2 := hdone'_eq.symm
                _ ≤ n := Nat.div_le_self _ _
            have hlt : kOut + resDiv.2.1 < 2 ^ (kOut + resDiv.2.1) := Nat.lt_two_pow_self
            omega
          have hdp := decomposePGroupProg_complete e hA hp_prime he1 (hq_pow ▸ hq_le_n)
            hkOut_e_le hbase hLu1 (hq_pow ▸ hSyl1)
          dsimp only at hdp
          rw [← hq_pow] at hdp
          rcases hdp with ⟨hokP, hLu2, t, d₂, g₂, hk2_eq, ht_le, hd2_ge2, hprod2, hord2,
            hinj2, hG2, hD2, hpres_out⟩
          set resP := (Memory.spec 0).clientResult u1
            (decomposePGroupProg (((base, n), ((e 0).1, p)), ((resDiv.1, resDiv.2.1), kOut)))
          set u2 := (Memory.spec 0).clientState u1
            (decomposePGroupProg (((base, n), ((e 0).1, p)), ((resDiv.1, resDiv.2.1), kOut)))
          have hcop_dq : Nat.Coprime (n / rem) resDiv.1 :=
            hcop.coprime_dvd_right ⟨resDiv.2.2, hmul_rem.symm⟩
          have hcop' : Nat.Coprime (n / resDiv.2.2) resDiv.2.2 := by
            rw [hdone'_eq]
            refine Nat.Coprime.mul_left ?_ ?_
            · exact hcop.coprime_dvd_right ⟨resDiv.1, by rw [mul_comm]; exact hmul_rem.symm⟩
            · rw [hq_pow]
              exact (hp_prime.coprime_iff_not_dvd.mpr fun h =>
                hndvd' (Nat.mod_eq_zero_of_dvd h)).pow_left _
          have hminp' : ∀ r, Nat.Prime r → r ∣ resDiv.2.2 → p + 1 ≤ r := by
            intro r hr hrdvd
            have hr_rem : r ∣ rem :=
              dvd_trans hrdvd ⟨resDiv.1, by rw [mul_comm]; exact hmul_rem.symm⟩
            have hpr' : p ≤ r := hminp r hr hr_rem
            have hrne : r ≠ p := fun h => hndvd' (Nat.mod_eq_zero_of_dvd (h ▸ hrdvd))
            omega
          obtain ⟨d', g', hd'_ge2, hprod', hord', hkill', hinj', hG', hD'⟩ :=
            append_sylow_block e hcop_dq hd1_ge2 hprod1 hord1 hkill1 hinj1
              (fun j => (hpres_out j.1 j.2).1.trans (hu1_G j))
              (fun j => (hpres_out j.1 j.2).2.trans (hu1_D j))
              hd2_ge2 hprod2 hord2 hinj2 hG2 hD2
          have hk'_log : kOut + t ≤ Nat.log 2 (n / resDiv.2.2) :=
            length_le_log_of_two_le hd'_ge2 (hprod'.trans hdone'_eq.symm)
          have hk'_le_n : resP.2 ≤ n := by
            have : kOut + t ≤ kOut + resDiv.2.1 := by omega
            omega
          have hresP_eq : resP = (1, resP.2) := Prod.ext hokP rfl
          have hf_run := factorStep_of_dvd (cont := cont) hc1 hdvd rfl hc3 hokS hresP_eq hk'_le_n
          rw [hf_run.1, hf_run.2]
          by_cases hcont' : p + 1 ≤ resDiv.2.2 / (p + 1)
          · rw [ite_eq_left hcont']
            have hp'_le : p + 1 ≤ n :=
              le_trans hcont' (le_trans (Nat.div_le_self _ _) (by omega))
            refine ⟨⟨rfl, hrem'1, hrem'_dvd_n, by dsimp only; omega, hp'_le, hminp', hcop',
              hk2_eq.symm ▸ hk'_log, hLu2, fun h => absurd h Nat.one_ne_zero, ?_⟩, ?_⟩
            · dsimp only
              rw [hk2_eq]; exact ⟨d', g', hd'_ge2, hprod'.trans hdone'_eq.symm, hord',
                hdone'_eq.symm ▸ hkill', hinj', hG', hD'⟩
            · simp only [rank, Nat.one_ne_zero, ↓reduceIte, hcont]; omega
          · rw [ite_eq_right hcont']
            have hp'_le : p + 1 ≤ n := by
              have hle2 : rem / p ≤ n / 2 :=
                le_trans (Nat.div_le_div_right hrem_le) (Nat.div_le_div_left hp2 (by decide))
              omega
            refine ⟨⟨rfl, hrem'1, hrem'_dvd_n, by dsimp only; omega, hp'_le, hminp', hcop',
              hk2_eq.symm ▸ hk'_log, hLu2, fun _ => hcont', ?_⟩, ?_⟩
            · dsimp only
              rw [hk2_eq]; exact ⟨d', g', hd'_ge2, hprod'.trans hdone'_eq.symm, hord',
                hdone'_eq.symm ▸ hkill', hinj', hG', hD'⟩
            · simp only [rank, ↓reduceIte, hcont]; omega
        · have hf_run := factorStep_of_not_dvd (base := base) (z := (e 0).1) (cont := cont)
            (u := u) hc1 hdvd
          rw [hf_run.1, hf_run.2]
          have hminp' : ∀ r, Nat.Prime r → r ∣ rem → p + 1 ≤ r := by
            intro r hr hrdvd
            have hpr' : p ≤ r := hminp r hr hrdvd
            have hrne : r ≠ p := fun h => hdvd (Nat.mod_eq_zero_of_dvd (h ▸ hrdvd))
            omega
          by_cases hcont' : p + 1 ≤ rem / (p + 1)
          · rw [ite_eq_left hcont']
            have hp'_le : p + 1 ≤ n :=
              le_trans hcont' (le_trans (Nat.div_le_self _ _) hrem_le)
            refine ⟨⟨rfl, hrem1, hrem_dvd, by dsimp only; omega, hp'_le, hminp', hcop, hkOut_log,
              hLu, fun h => absurd h Nat.one_ne_zero,
              d₁, g₁, hd1_ge2, hprod1, hord1, hkill1, hinj1, hG1, hD1⟩, ?_⟩
            simp only [rank, Nat.one_ne_zero, ↓reduceIte, hcont]; omega
          · rw [ite_eq_right hcont']
            have hp'_le : p + 1 ≤ n := by
              have hle2 : rem / p ≤ n / 2 :=
                le_trans (Nat.div_le_div_right hrem_le) (Nat.div_le_div_left hp2 (by decide))
              omega
            refine ⟨⟨rfl, hrem1, hrem_dvd, by dsimp only; omega, hp'_le, hminp', hcop, hkOut_log,
              hLu, fun _ => hcont',
              d₁, g₁, hd1_ge2, hprod1, hord1, hkill1, hinj1, hG1, hD1⟩, ?_⟩
            simp only [rank, ↓reduceIte, hcont]; omega
      · have hf_run := factorStep_of_done (base := base) (n := n) (z := (e 0).1)
          (ok := ok) (kOut := kOut) (cont := cont) (u := u) hpr
        rw [hf_run.1, hf_run.2]
        refine ⟨⟨hok, hrem1, hrem_dvd, hp2, hp_le, hminp, hcop, hkOut_log, hLu,
          fun _ => hpr, d₁, g₁, hd1_ge2, hprod1, hord1, hkill1, hinj1, hG1, hD1⟩, ?_⟩
        simp only [rank, ↓reduceIte, hcont]; omega)
    (n + 1) ((1, 0), ((n, 2), 1)) s
    ⟨rfl, by dsimp only; omega, dvd_refl n, le_rfl, hn2, fun r hr _ => hr.two_le,
      by rw [Nat.div_self (by omega)]; exact Nat.coprime_one_left n,
      by simp, hL, fun h => absurd h Nat.one_ne_zero,
      Fin.elim0, Fin.elim0, fun j => Fin.elim0 j,
      by rw [Nat.div_self (by omega)]; simp,
      fun j => Fin.elim0 j, fun j => Fin.elim0 j,
      fun _ _ _ => funext fun j => Fin.elim0 j,
      fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    (by dsimp only [rank]; simp only [Nat.one_ne_zero, ↓reduceIte]; omega)
  rcases hbw with
    ⟨⟨hok, hrem1, hrem_dvd, hp2, hp_le, hminp, hcop, hkOut_log, hL1, hstop_p, hdg⟩, hstop⟩
  exact ⟨hok, hrem1, hrem_dvd, hp2, hp_le, hminp, hcop, hkOut_log, hL1,
    hstop_p (not_not.mp hstop), hdg⟩

private theorem exists_decomp_of_eq {n base k₁ k₂ : ℕ} {α : Type} [AddCommGroup α]
    (e : α ≃ Fin n) {mem : ℕ → ℕ} (hk : k₁ = k₂)
    {d' : Fin k₂ → ℕ} {g' : Fin k₂ → α}
    (hd'_ge2 : ∀ j, 2 ≤ d' j) (hprod_n : ∏ j, d' j = n) (hord' : ∀ j, d' j • g' j = 0)
    (hinj' : Function.Injective (evalSpan (d := d') g'))
    (hG' : ∀ j : Fin k₂, mem (outGBase base n + j.1) = (e (g' j)).1)
    (hD' : ∀ j : Fin k₂, mem (outDBase base n + j.1) = d' j) :
    ∃ (d : Fin k₁ → ℕ) (g : Fin k₁ → α),
      (∀ j, 2 ≤ d j) ∧ (∏ j, d j = n) ∧ (∀ j, d j • g j = 0) ∧
      Function.Injective (evalSpan (d := d) g) ∧
      (∀ j : Fin k₁, mem (outGBase base n + j.1) = (e (g j)).1) ∧
      (∀ j : Fin k₁, mem (outDBase base n + j.1) = d j) := by
  subst hk
  exact ⟨d', g', hd'_ge2, hprod_n, hord', hinj', hG', hD'⟩

private theorem cyclicDecompCore_finish
    {n base : ℕ} {A : Fin n → Fin n → Fin n}
    {α : Type} [AddCommGroup α] (e : α ≃ Fin n)
    (hA : ∀ x y : α, A (e x) (e y) = e (x + y))
    (hn2 : 2 ≤ n) (hbase : 2 + n * n ≤ base) {s : Memory.State}
    (hZ : (Memory.spec 0).clientResult s (findZeroProg n) = (1, (e 0).1))
    (st : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) (s1 : Memory.State)
    (hst_eq : st = (Memory.spec 0).clientResult s (boundedWhile (fun _ st => st.2.2 ≠ 0)
      factorStep ((base, n), (e 0).1) (n + 1) ((1, 0), ((n, 2), 1))))
    (hs1_eq : s1 = (Memory.spec 0).clientState s (boundedWhile (fun _ st => st.2.2 ≠ 0)
      factorStep ((base, n), (e 0).1) (n + 1) ((1, 0), ((n, 2), 1))))
    (hok : st.1.1 = 1) (hrem1 : 1 ≤ st.2.1.1) (hrem_dvd : st.2.1.1 ∣ n)
    (hp2 : 2 ≤ st.2.1.2)
    (hminp : ∀ r, Nat.Prime r → r ∣ st.2.1.1 → st.2.1.2 ≤ r)
    (hcop : Nat.Coprime (n / st.2.1.1) st.2.1.1)
    (hkOut_log : st.1.2 ≤ Nat.log 2 (n / st.2.1.1)) (hL1 : TableLoaded A s1)
    (hnot_pr : ¬ (st.2.1.2 ≤ st.2.1.1 / st.2.1.2))
    {d₁ : Fin st.1.2 → ℕ} {g₁ : Fin st.1.2 → α}
    (hd1_ge2 : ∀ j, 2 ≤ d₁ j) (hprod1 : ∏ j, d₁ j = n / st.2.1.1)
    (hord1 : ∀ j, d₁ j • g₁ j = 0) (hkill1 : ∀ j, (n / st.2.1.1) • g₁ j = 0)
    (hinj1 : Function.Injective (evalSpan (d := d₁) g₁))
    (hG1 : ∀ j : Fin st.1.2, s1.mem (outGBase base n + j.1) = (e (g₁ j)).1)
    (hD1 : ∀ j : Fin st.1.2, s1.mem (outDBase base n + j.1) = d₁ j) :
    let res := (Memory.spec 0).clientResult s (cyclicDecompCore (base, n))
    let s' := (Memory.spec 0).clientState s (cyclicDecompCore (base, n))
    res.1 = 1 ∧ res.2.1 ≤ Nat.log 2 n ∧ res.2.2 = (e 0).1 ∧
    s'.mem (metaBase base n + 0) = res.2.1 ∧
    s'.mem (metaBase base n + 1) = (e 0).1 ∧
    TableLoaded A s' ∧
    ∃ (d : Fin res.2.1 → ℕ) (g : Fin res.2.1 → α),
      (∀ j, 2 ≤ d j) ∧ (∏ j, d j = n) ∧ (∀ j, d j • g j = 0) ∧
      Function.Injective (evalSpan (d := d) g) ∧
      (∀ j : Fin res.2.1, s'.mem (outGBase base n + j.1) = (e (g j)).1) ∧
      (∀ j : Fin res.2.1, s'.mem (outDBase base n + j.1) = d j) := by
  have hge2 := cyclicDecompCore_ge2 (base := base) hn2 hZ (e 0).2
  dsimp only at hge2 ⊢
  rw [← hst_eq, ← hs1_eq] at hge2
  have hrem_le : st.2.1.1 ≤ n := Nat.le_of_dvd (by omega) hrem_dvd
  have hkOut_le : st.1.2 ≤ n := le_trans hkOut_log
    (le_trans (Nat.log_mono_right (Nat.div_le_self _ _)) (Nat.log_le_self 2 n))
  by_cases hrem_gt1 : 1 < st.2.1.1
  · have hrem_prime : Nat.Prime st.2.1.1 := by
      set r := st.2.1.1.minFac
      have hr_p : Nat.Prime r := Nat.minFac_prime (by omega)
      have hr_dvd : r ∣ st.2.1.1 := Nat.minFac_dvd st.2.1.1
      have hpr' : st.2.1.2 ≤ r := hminp r hr_p hr_dvd
      have hreq : r = st.2.1.1 := by
        by_contra hne
        have hsq : r * r ≤ st.2.1.1 := by
          simpa [sq] using Nat.minFac_sq_le_self (by omega)
            (fun hp' => hne (Nat.Prime.minFac_eq hp'))
        have hpsq : st.2.1.2 * st.2.1.2 ≤ st.2.1.1 := le_trans (Nat.mul_le_mul hpr' hpr') hsq
        exact hnot_pr ((Nat.le_div_iff_mul_le (by omega)).mpr hpsq)
      rw [← hreq]; exact hr_p
    have hrem_ndvd_done : ¬ st.2.1.1 ∣ (n / st.2.1.1) := by
      intro hd
      have h1 : st.2.1.1 ∣ Nat.gcd (n / st.2.1.1) st.2.1.1 := Nat.dvd_gcd hd (dvd_refl _)
      rw [hcop.gcd_eq_one] at h1
      exact hrem_prime.not_dvd_one h1
    have hrem_pow1 : st.2.1.1 ^ 1 = st.2.1.1 := pow_one _
    let s2 := (Memory.spec 0).clientState s1
      (extractSylowProg (((base, n), ((e 0).1, st.2.1.1)), n / st.2.1.1))
    have hSyl_spec := extractSylowProg_complete e hA hrem_prime hrem_ndvd_done
      (by rw [hrem_pow1]; exact Nat.mul_div_cancel' hrem_dvd) hbase hL1
    dsimp only at hSyl_spec
    rw [hrem_pow1] at hSyl_spec
    rcases hSyl_spec with ⟨hokS, hL2, hSyl2⟩
    have hs2_G : ∀ j : Fin st.1.2, s2.mem (outGBase base n + j.1) = (e (g₁ j)).1 := fun j =>
      (preservesAt_extractSylowProg hrem_le
        (Or.inr (by grind)) s1).trans (hG1 j)
    have hs2_D : ∀ j : Fin st.1.2, s2.mem (outDBase base n + j.1) = d₁ j := fun j =>
      (preservesAt_extractSylowProg hrem_le
        (Or.inr (by grind)) s1).trans (hD1 j)
    have hkOut1_le : st.1.2 + 1 ≤ n := by
      have hpow1 : 2 ^ st.1.2 ≤ n / st.2.1.1 := by
        rw [← hprod1, ← prefixProd_full]; exact two_pow_le_prefixProd hd1_ge2 le_rfl
      have hpow : 2 ^ (st.1.2 + 1) ≤ n := by
        calc 2 ^ (st.1.2 + 1) = 2 ^ st.1.2 * 2 := pow_succ _ _
          _ ≤ (n / st.2.1.1) * st.2.1.1 := Nat.mul_le_mul hpow1 (by omega)
          _ = n := Nat.div_mul_cancel hrem_dvd
      have hlt : st.1.2 + 1 < 2 ^ (st.1.2 + 1) := Nat.lt_two_pow_self
      omega
    let resP := (Memory.spec 0).clientResult s2
      (decomposePGroupProg (((base, n), ((e 0).1, st.2.1.1)), ((st.2.1.1, 1), st.1.2)))
    let s3 := (Memory.spec 0).clientState s2
      (decomposePGroupProg (((base, n), ((e 0).1, st.2.1.1)), ((st.2.1.1, 1), st.1.2)))
    have hdp := decomposePGroupProg_complete e hA hrem_prime le_rfl (hrem_pow1.symm ▸ hrem_le)
      hkOut1_le hbase hL2 (hrem_pow1.symm ▸ hSyl2)
    dsimp only at hdp
    rw [hrem_pow1] at hdp
    rcases hdp with ⟨hokP, hL3, t, d₂, g₂, hk_eq, ht_le, hd2_ge2, hprod2, hord2,
      hinj2, hG2, hD2, hpres_out⟩
    obtain ⟨d', g', hd'_ge2, hprod', hord', _, hinj', hG', hD'⟩ :=
      append_sylow_block e hcop hd1_ge2 hprod1 hord1 hkill1 hinj1
        (fun j => (hpres_out j.1 j.2).1.trans (hs2_G j))
        (fun j => (hpres_out j.1 j.2).2.trans (hs2_D j))
        hd2_ge2 hprod2 hord2 hinj2 hG2 hD2
    have hprod_n : ∏ j, d' j = n := hprod'.trans (Nat.div_mul_cancel hrem_dvd)
    have hk'_log : st.1.2 + t ≤ Nat.log 2 n := length_le_log_of_two_le hd'_ge2 hprod_n
    have hk'_le_n : resP.2 ≤ n := by
      rw [hk_eq]; exact le_trans hk'_log (Nat.log_le_self 2 n)
    have hrun := hge2.2 resP.2 hok hrem_gt1 hrem_le hkOut_le hokS (Prod.ext hokP rfl) hk'_le_n
    rw [hrun.1, hrun.2]
    let s4 : Memory.State :=
      ⟨Function.update
        (Function.update s3.mem (metaBase base n + 0) resP.2)
        (metaBase base n + 1) (e 0).1, s3.frontier⟩
    have hs4_pres : ∀ a, a < metaBase base n → s4.mem a = s3.mem a := fun a ha => by
      dsimp only [s4]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    refine ⟨rfl, hk_eq.symm ▸ hk'_log, rfl, ?_, ?_, ?_, ?_⟩
    · dsimp only [s4]; rw [Function.update_of_ne (by omega), Function.update_self]
    · dsimp only [s4]; rw [Function.update_self]
    · exact tableLoaded_of_preserves hL3 fun a ha =>
        hs4_pres a (by grind)
    · exact exists_decomp_of_eq e hk_eq hd'_ge2 hprod_n hord' hinj'
        (fun j => (hs4_pres _ (by
          have hj_lt : j.1 < n := lt_of_lt_of_le j.2 (le_trans hk'_log (Nat.log_le_self 2 n))
          grind)).trans (hG' j))
        (fun j => (hs4_pres _ (by
          have hj_lt : j.1 < n := lt_of_lt_of_le j.2 (le_trans hk'_log (Nat.log_le_self 2 n))
          grind)).trans (hD' j))
  · have hrem_eq1 : st.2.1.1 = 1 := by omega
    have hrun := hge2.1 ⟨hok, hrem_eq1, hkOut_le⟩
    rw [hrun.1, hrun.2]
    rw [hrem_eq1, Nat.div_one] at hkOut_log hprod1 hkill1
    let s4 : Memory.State :=
      ⟨Function.update
        (Function.update s1.mem (metaBase base n + 0) st.1.2)
        (metaBase base n + 1) (e 0).1, s1.frontier⟩
    have hs4_pres : ∀ a, a < metaBase base n → s4.mem a = s1.mem a := fun a ha => by
      dsimp only [s4]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    dsimp only
    refine ⟨rfl, hkOut_log, rfl, ?_, ?_, ?_,
      d₁, g₁, hd1_ge2, hprod1, hord1, hinj1, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_self]
    · rw [Function.update_self]
    · exact tableLoaded_of_preserves hL1 fun a ha =>
        hs4_pres a (by grind)
    · intro j
      exact (hs4_pres _ (by
        have : j.1 < n := lt_of_lt_of_le j.2 hkOut_le
        grind)).trans (hG1 j)
    · intro j
      exact (hs4_pres _ (by
        have : j.1 < n := lt_of_lt_of_le j.2 hkOut_le
        grind)).trans (hD1 j)

/-- Complete specification of `cyclicDecompCore` on any valid finite abelian group table `A`
(`1 ≤ n`, `2 + n * n ≤ base`). Writes `outG[0..k-1]`, `outD[0..k-1]`, `meta[0] := k`,
`meta[1] := (e 0).1`, returns `(1, (k, (e 0).1))`, and witnesses `TupleGroup d ≃+ α` sending
`unitVec d i ↦ g i`. -/
theorem cyclicDecompCore_complete
    {n base : ℕ} {A : Fin n → Fin n → Fin n}
    {α : Type} [AddCommGroup α] (e : α ≃ Fin n)
    (hA : ∀ x y : α, A (e x) (e y) = e (x + y))
    (hn : 1 ≤ n) (hbase : 2 + n * n ≤ base)
    {s : Memory.State} (hL : TableLoaded A s) :
    let res := (Memory.spec 0).clientResult s (cyclicDecompCore (base, n))
    let s' := (Memory.spec 0).clientState s (cyclicDecompCore (base, n))
    res.1 = 1 ∧ res.2.1 ≤ Nat.log 2 n ∧ res.2.2 = (e 0).1 ∧
    s'.mem (metaBase base n + 0) = res.2.1 ∧
    s'.mem (metaBase base n + 1) = (e 0).1 ∧
    TableLoaded A s' ∧
    ∃ (d : Fin res.2.1 → ℕ) (g : Fin res.2.1 → α),
      (∀ j, 2 ≤ d j) ∧ (∏ j, d j = n) ∧ (∀ j, d j • g j = 0) ∧
      Function.Injective (evalSpan (d := d) g) ∧
      (∀ j : Fin res.2.1, s'.mem (outGBase base n + j.1) = (e (g j)).1) ∧
      (∀ j : Fin res.2.1, s'.mem (outDBase base n + j.1) = d j) := by
  let _ : Fintype α := Fintype.ofEquiv (Fin n) e.symm
  by_cases hn1 : n = 1
  · subst hn1
    have he0 : (e 0).1 = 0 := by have := (e 0).2; omega
    have hA00 : s.mem (addAddr 1 0 0) = 0 := by
      have h0 := hL.2 ⟨0, by decide⟩ ⟨0, by decide⟩
      dsimp only at h0
      have hlt := (A ⟨0, by decide⟩ ⟨0, by decide⟩).2
      omega
    have hrun := cyclicDecompCore_one (base := base) hA00
    dsimp only
    rw [hrun.1, hrun.2]
    set s' : Memory.State :=
      ⟨Function.update
        (Function.update s.mem (metaBase base 1 + 0) 0)
        (metaBase base 1 + 1) 0, s.frontier⟩
    refine ⟨rfl, Nat.zero_le _, he0.symm, ?_, ?_, ?_,
      Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, by simp, fun j => Fin.elim0 j,
      fun _ _ _ => funext fun j => Fin.elim0 j,
      fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    · dsimp only [s']; rw [Function.update_of_ne (by omega), Function.update_self]
    · dsimp only [s']; rw [Function.update_self, he0]
    · exact tableLoaded_of_preserves hL fun a ha => by
        dsimp only [s']
        rw [Function.update_of_ne (by grind),
          Function.update_of_ne (by grind)]
  · have hn2 : 2 ≤ n := by omega
    have hZ := findZeroProg_complete e hA hL (by omega)
    rcases factorLoop_complete e hA hn2 hbase hL with
      ⟨hok, hrem1, hrem_dvd, hp2, _, hminp, hcop, hkOut_log, hL1, hnot_pr,
        d₁, g₁, hd1_ge2, hprod1, hord1, hkill1, hinj1, hG1, hD1⟩
    exact cyclicDecompCore_finish e hA hn2 hbase hZ _ _ rfl rfl hok hrem1 hrem_dvd hp2 hminp
      hcop hkOut_log hL1 hnot_pr hd1_ge2 hprod1 hord1 hkill1 hinj1 hG1 hD1

/-! ### Lemma 3.4 (`lem:abelian-decomposition`, `main.tex:351-370`) -/

private theorem abelian_decomp_transport_aux {n : ℕ} {A : Fin n → Fin n → Fin n}
    {k₁ z₁ : ℕ} {d₁ d₂ g₁ g₂ : Fin k₁ → ℕ}
    (hd : d₁ = d₂) (hg : g₁ = g₂)
    (hk_log : k₁ ≤ Nat.log 2 n) (hz_lt : z₁ < n)
    (hd_ge2 : ∀ i, 2 ≤ d₂ i) (hprod : ∏ i, d₂ i = n) (hg_lt : ∀ i, g₂ i < n)
    (hd_ne : ∀ i, NeZero (d₂ i)) (φ : TupleGroup d₂ ≃ Fin n)
    (hφ0 : (φ 0).1 = z₁) (hφu : ∀ i, (φ (unitVec d₂ i)).1 = g₂ i)
    (hφA : ∀ a b : TupleGroup d₂, A (φ a) (φ b) = φ (a + b)) :
    k₁ ≤ Nat.log 2 n ∧ z₁ < n ∧ (∀ i, 2 ≤ d₁ i) ∧ (∏ i, d₁ i = n) ∧ (∀ i, g₁ i < n) ∧
    ∃ (_ : ∀ i, NeZero (d₁ i)) (φ' : TupleGroup d₁ ≃ Fin n),
      (φ' 0).1 = z₁ ∧
      (∀ i, (φ' (unitVec d₁ i)).1 = g₁ i) ∧
      (∀ a b : TupleGroup d₁, A (φ' a) (φ' b) = φ' (a + b)) := by
  subst hd; subst hg
  exact ⟨hk_log, hz_lt, hd_ge2, hprod, hg_lt, hd_ne, φ, hφ0, hφu, hφA⟩

private theorem abelian_decomp_transport {n base : ℕ} {A : Fin n → Fin n → Fin n}
    {mem : ℕ → ℕ} {k₁ k₂ z₁ z₂ : ℕ} (hk : k₁ = k₂) (hz : z₁ = z₂)
    (hk_log : k₂ ≤ Nat.log 2 n) (hz_lt : z₂ < n)
    {d : Fin k₂ → ℕ} {g : Fin k₂ → Fin n}
    (hd_eq : ∀ i : Fin k₂, mem (outDBase base n + i.1) = d i)
    (hg_eq : ∀ i : Fin k₂, mem (outGBase base n + i.1) = (g i).1)
    (hd_ge2 : ∀ i, 2 ≤ d i) (hprod : ∏ i, d i = n)
    (hd_ne : ∀ i, NeZero (d i)) (φ : TupleGroup d ≃ Fin n)
    (hφ0 : (φ 0).1 = z₂) (hφu : ∀ i, (φ (unitVec d i)).1 = (g i).1)
    (hφA : ∀ a b : TupleGroup d, A (φ a) (φ b) = φ (a + b)) :
    let d' : Fin k₁ → ℕ := fun i => mem (outDBase base n + i.1)
    let g' : Fin k₁ → ℕ := fun i => mem (outGBase base n + i.1)
    k₁ ≤ Nat.log 2 n ∧ z₁ < n ∧ (∀ i, 2 ≤ d' i) ∧ (∏ i, d' i = n) ∧ (∀ i, g' i < n) ∧
    ∃ (_ : ∀ i, NeZero (d' i)) (φ' : TupleGroup d' ≃ Fin n),
      (φ' 0).1 = z₁ ∧
      (∀ i, (φ' (unitVec d' i)).1 = g' i) ∧
      (∀ a b : TupleGroup d', A (φ' a) (φ' b) = φ' (a + b)) := by
  subst hk; subst hz
  exact abelian_decomp_transport_aux (funext hd_eq) (funext hg_eq)
    hk_log hz_lt hd_ge2 hprod (fun i => (g i).2) hd_ne φ hφ0 hφu hφA

private theorem cyclicDecompCore_iso {n base : ℕ} {A : Fin n → Fin n → Fin n}
    {α : Type} [AddCommGroup α] (e : α ≃ Fin n)
    (hA : ∀ x y : α, A (e x) (e y) = e (x + y))
    (hn : 1 ≤ n) (hbase : 2 + n * n ≤ base)
    {s : Memory.State} (hL : TableLoaded A s) :
    let res := (Memory.spec 0).clientResult s (cyclicDecompCore (base, n))
    let s' := (Memory.spec 0).clientState s (cyclicDecompCore (base, n))
    let k := s'.mem (metaBase base n + 0)
    let z := s'.mem (metaBase base n + 1)
    let d : Fin k → ℕ := fun i => s'.mem (outDBase base n + i.1)
    let g : Fin k → ℕ := fun i => s'.mem (outGBase base n + i.1)
    res.1 = 1 ∧
    k ≤ Nat.log 2 n ∧ z < n ∧ (∀ i, 2 ≤ d i) ∧ (∏ i, d i = n) ∧ (∀ i, g i < n) ∧
    ∃ (_ : ∀ i, NeZero (d i)) (φ : TupleGroup d ≃ Fin n),
      (φ 0).1 = z ∧
      (∀ i, (φ (unitVec d i)).1 = g i) ∧
      (∀ a b : TupleGroup d, A (φ a) (φ b) = φ (a + b)) := by
  let _ : Fintype α := Fintype.ofEquiv (Fin n) e.symm
  have hcomp := cyclicDecompCore_complete e hA hn hbase hL
  dsimp only at hcomp
  rcases hcomp with
    ⟨hok, hk_log, _, hmeta0, hmeta1, _, d, g, hd_ge2, hprod, hord, hinj, hG_mem, hD_mem⟩
  have hcard_α : Fintype.card α = n := (Fintype.card_congr e).trans (Fintype.card_fin n)
  have hd_ne : ∀ i, NeZero (d i) := fun i => ⟨by have := hd_ge2 i; omega⟩
  let φ0 : TupleGroup d ≃+ α := AddEquiv.ofBijective (evalSpanHom g hord) <| by
    refine (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun c₁ c₂ h => hinj (by simpa only [evalSpanHom_apply] using h), ?_⟩
    change Fintype.card (∀ j : Fin _, ZMod (d j)) = Fintype.card α
    rw [Fintype.card_pi]; simp_rw [ZMod.card]; exact hprod.trans hcard_α.symm
  let φ : TupleGroup d ≃ Fin n := φ0.toEquiv.trans e
  refine ⟨hok, ?_⟩
  exact abelian_decomp_transport hmeta0 hmeta1 hk_log (e 0).2 hD_mem hG_mem
    hd_ge2 hprod hd_ne φ
    (congrArg (fun x => (e x).1) φ0.map_zero)
    (fun i => by
      change (e (evalSpanHom g hord (unitVec d i))).1 = (e (g i)).1
      rw [evalSpanHom_apply, evalSpan_unitVec hd_ge2 g i])
    (fun a b => by
      change A (e (φ0 a)) (e (φ0 b)) = e (φ0 (a + b))
      rw [hA, φ0.map_add])

/-- **Lemma 3.4 (`lem:abelian-decomposition`, `main.tex:351-370`)**:
There exists a fixed, width-blind (`¬prog.ReadsWidth`), rand-free (`prog.IsRandFree`),
deterministic standard-basis Word-RAM program `prog : Program .standard r` and constant `C` such
that on every Cayley table `A` of a finite abelian group of order `n ≥ 1` (`IsAbelianGroupTable A`)
at every word size `w` fitting the workspace (`Fits w (abelianWorkspace n)`), `prog` runs in at
most `C * ((n + 1) * (Nat.log 2 n + 1) ^ 2 + 1)` instructions, halts with `1`, and materializes
in scratch memory (`base = 2 + n * n`):
* `k = mem (metaBase base n + 0) ≤ Nat.log 2 n`,
* orders `d_i = mem (outDBase base n + i) ≥ 2` with `∏ i, d_i = n`,
* generators `g_i = mem (outGBase base n + i) < n`, and identity `z = mem (metaBase base n + 1)`,
together with an explicit group isomorphism `φ : TupleGroup d ≃ Fin n` satisfying
`(φ 0).1 = z`, `(φ (unitVec d i)).1 = g_i`, and `A (φ a) (φ b) = φ (a + b)` for all `a, b`
(yielding the unique representation `x = ∑ i, (φ.symm x i).val • g_i` for every `x : Fin n`). -/
theorem lem_abelian_decomposition :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r,
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∃ frontier : Fin r,
      ∀ {n : ℕ} (A : Fin n → Fin n → Fin n), 1 ≤ n →
        IsAbelianGroupTable A →
        ∀ w : ℕ, Fits w (abelianWorkspace n) →
          ∃ y steps,
            Runs w prog (State.init (encodeAbelianInput A)) ⟨pc, y⟩ steps ∧
            step w prog ⟨pc, y⟩ = .halt 1 ∧
            steps + 1 ≤ C * ((n + 1) * (Nat.log 2 n + 1) ^ 2 + 1) ∧
            let base := 2 + n * n
            let mem := (memoryState frontier y).mem
            let k := mem (metaBase base n + 0)
            let z := mem (metaBase base n + 1)
            let d : Fin k → ℕ := fun i => mem (outDBase base n + i.1)
            let g : Fin k → ℕ := fun i => mem (outGBase base n + i.1)
            k ≤ Nat.log 2 n ∧ z < n ∧ (∀ i, 2 ≤ d i) ∧ (∏ i, d i = n) ∧ (∀ i, g i < n) ∧
            ∃ (_ : ∀ i, NeZero (d i)) (φ : TupleGroup d ≃ Fin n),
              (φ 0).1 = z ∧
              (∀ i, (φ (unitVec d i)).1 = g i) ∧
              (∀ a b : TupleGroup d, A (φ a) (φ b) = φ (a + b)) := by
  obtain ⟨r, C₀, pc, prog₀, hnw₀, frontier, _out, hrun⟩ :=
    cyclicDecompProg_realizes.exists_standard_basis_init_program_state_from_words
      (i := ⟨0, by decide⟩)
  refine ⟨r, C₀ * 310 + 10, pc, stripRand prog₀,
    not_readsWidth_stripRand hnw₀, isRandFree_stripRand prog₀, frontier, ?_⟩
  intro n A hn hAb w hw
  obtain ⟨G, hG⟩ := (isAbelianGroupTable_iff_nonempty_addCommGroup A).mp hAb
  set words := encodeAbelianInput A
  have hlen : words.length = 1 + n * n := length_encodeAbelianInput A
  have hfr_init : (Memory.State.init words).frontier = 2 + n * n := by
    change words.length + 1 = 2 + n * n; omega
  have hfit_len : Fits w (words.length + 1) :=
    hw.of_le (by grind)
  have hin : InputFits w words := inputFits_encodeAbelianInput A (hw.of_le (by
    grind))
  have hL0 : TableLoaded A (Memory.State.init words) := tableLoaded_init_abelian A
  have hsafe :
      (Memory.State.init words).mem 1 = (Memory.State.init words).mem 1 ∧
      2 + (Memory.State.init words).mem 1 * (Memory.State.init words).mem 1 ≤
        (Memory.State.init words).frontier ∧
      Fits w ((Memory.State.init words).frontier +
        abelianScratch ((Memory.State.init words).mem 1)) := by
    refine ⟨rfl, ?_, ?_⟩
    · rw [hL0.1, hfr_init]
    · rw [hL0.1, hfr_init]; exact hw
  have hvh : (Memory.spec w).ValidHistory (Memory.State.init words)
      ((Memory.spec w).clientHistory (Memory.State.init words) (cyclicDecompProg ())) :=
    validHistory_cyclicDecompProg (Memory.wellFormed_init hin hfit_len) hL0.1 hfr_init hw
  obtain ⟨y, steps, hruns, hhalt, hmem_eq, _, hsteps_le⟩ :=
    hrun w () words (fun j => Fin.elim0 j) (Nat.zero_le _) hfit_len hin hsafe hvh
  let sAlloc : Memory.State := ⟨(Memory.State.init words).mem, 2 + n * n + abelianScratch n⟩
  have hprog_run := cyclicDecompProg_run hL0.1 hfr_init
  have hL_alloc : TableLoaded A sAlloc := hL0
  have hiso := @cyclicDecompCore_iso n (2 + n * n) A (Fin n) G (Equiv.refl (Fin n))
    (fun x y => (hG x y).symm) hn le_rfl sAlloc hL_alloc
  dsimp only at hiso
  have hres1 : (Memory.spec w).clientResult (Memory.State.init words) (cyclicDecompProg ()) = 1 :=
    (memory_clientResult_width_indep w _ _).trans (hprog_run.1.trans hiso.1)
  have hst_eq : (Memory.spec w).clientState (Memory.State.init words) (cyclicDecompProg ()) =
      (Memory.spec 0).clientState sAlloc (cyclicDecompCore (2 + n * n, n)) :=
    (memory_clientState_width_indep w _ _).trans hprog_run.2.1
  have hcost_prog : memoryCost (cyclicDecompProg ()) (Memory.State.init words) ≤
      300 * (n + 1) * (Nat.log 2 n + 1) ^ 2 + 12 := hprog_run.2.2
  have hstep_bound : steps + 1 ≤ (C₀ * 310 + 10) * ((n + 1) * (Nat.log 2 n + 1) ^ 2 + 1) := by
    have h1 : memoryCost (cyclicDecompProg ()) (Memory.State.init words) + 0 + 1 ≤
        310 * ((n + 1) * (Nat.log 2 n + 1) ^ 2 + 1) := by
      have hm1 : 1 ≤ (n + 1) * (Nat.log 2 n + 1) ^ 2 := by nlinarith
      nlinarith only [hcost_prog, hm1]
    have h2 : C₀ * (memoryCost (cyclicDecompProg ()) (Memory.State.init words) + 0 + 1) ≤
        C₀ * (310 * ((n + 1) * (Nat.log 2 n + 1) ^ 2 + 1)) := Nat.mul_le_mul_left C₀ h1
    have h3 : 1 ≤ (n + 1) * (Nat.log 2 n + 1) ^ 2 + 1 := by omega
    nlinarith
  refine ⟨y, steps, runs_stripRand hruns, ?_, hstep_bound, ?_⟩
  · have hhalt' := step_stripRand_of_halt hhalt
    rw [hres1] at hhalt'
    exact hhalt'
  · dsimp only
    rw [hmem_eq, hst_eq]
    exact hiso.2

end Papers.arxiv_2608_07272
