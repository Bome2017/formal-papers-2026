module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sublinear Time
   Algorithms for Abelian Group Property Testing", arXiv:2606.23162,
   https://arxiv.org/abs/2606.23162. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23162.Defs
public import Papers.arxiv_2606_23162.MonomialGroup
public import Papers.arxiv_2606_23162.MonomialGroupAlgo
public import Papers.arxiv_2606_23162.OracleModel
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Pure Oracle RAM Subclass Deciders (`Theorem \ref{kkdd2}`, Section 5)

Defines the deterministic pure-`RAMStmt` subclass decider interface `IsRAMSubclassDecider` on
invariant factors `m₀ ∣ m₁ ∣ … ∣ m_{r-1}` (`2 ≤ m_i`), and implements certified pure `RAMStmt`
deciders for all six concrete paper subclasses:

* `rankAtMostClass k` (`decideRankAtMostProg`, `O(1)` steps),
* `cyclicClass` (`decideCyclicProg`, `O(1)` steps),
* `vectorSpaceClass p` (`decideVectorSpaceProg`, `O(log n)` steps),
* `pGroupClass p` (`decidePGroupProg`, `O(log n)` steps),
* `evenRankClass` (`decideEvenRankProg`, `O(1)` steps),
* `isoZ4PowClass` (`decideIsoZ4PowProg`, `O(log n)` steps).

## Main definitions

* `RAMHasFactors`, `IsRAMSubclassDecider`.
* `decideRankAtMostProg`, `decideCyclicProg`, `decideVectorSpaceProg`, `decidePGroupProg`,
  `decideEvenRankProg`, `decideIsoZ4PowProg`.

## Main results

* `rankAtMost_ramDecider`, `cyclic_ramDecider`, `vectorSpace_ramDecider`, `pGroup_ramDecider`,
  `evenRank_ramDecider`, `isoZ4Pow_ramDecider`.
-/

public section

namespace Papers.arxiv_2606_23162

/-- State predicate: `regR`, `regN`, and `arrFactors` encode invariant factors `m : Fin r → ℕ` of
order `N = ∏ i, m i`. -/
@[expose]
def RAMHasFactors {r : ℕ} (m : Fin r → ℕ) (s : RAMState) : Prop :=
  s.regs regR = r ∧
  s.regs regN = ∏ i : Fin r, m i ∧
  (∀ i : Fin r, s.arrs arrFactors i.val = m i)

/-- A deterministic cost-enforced pure `RAMStmt` decider for an isomorphism-closed abelian group
class `𝒞` with certified time bound `T : ℕ → ℕ` (a function of `|G| = ∏ m_i`): given any
invariant-factor tuple `m₀ ∣ m₁ ∣ … ∣ m_{r-1}` (`2 ≤ m_i`) in `(regR, regN, arrFactors)`, it writes
`1` to `regOut` iff `∀ i, Multiplicative (ZMod (m i))` belongs to `𝒞`, in at most `T (∏ m_i)` RAM
steps (`main.tex:234, 488`). -/
structure IsRAMSubclassDecider (𝒞 : AbelianClass) (prog : RAMStmt) (T : ℕ → ℕ) : Prop where
  /-- The decider is a pure deterministic `RAMStmt` (zero oracle queries, zero free Lean calls). -/
  pure : prog.IsPure
  /-- Correctness and step bound on every valid invariant-factor decomposition. -/
  spec : ∀ (r : ℕ) (m : Fin r → ℕ) (_hm2 : ∀ i, 2 ≤ m i)
      (_hdvd : ∀ i j : Fin r, i.val ≤ j.val → m i ∣ m j) (s : RAMState),
      RAMHasFactors m s →
      let _ : ∀ i, NeZero (m i) := fun i => ⟨by have := _hm2 i; omega⟩
      (((prog.execPure s).1.regs regOut ≠ 0) ↔
        InClassGroup 𝒞 (∀ i : Fin r, Multiplicative (ZMod (m i)))) ∧
      (prog.execPure s).2 ≤ T (∏ i : Fin r, m i)

/-- Pure `RAMStmt` deciding `rankAtMostClass k`: returns `1` iff `r ≤ k` (`O(1)` steps). -/
def decideRankAtMostProg (k : ℕ) : RAMStmt :=
  .assign regOut (.lt (.reg regR) (.const (k + 1)))

/-- `decideRankAtMostProg k` decides `rankAtMostClass k` in `5` RAM steps. -/
theorem rankAtMost_ramDecider (k : ℕ) :
    IsRAMSubclassDecider (rankAtMostClass k) (decideRankAtMostProg k) (fun _ => 5) where
  pure := trivial
  spec := by
    intro r m hm2 hdvd s ⟨hR, _, _⟩
    let _ : ∀ i, NeZero (m i) := fun i => ⟨by have := hm2 i; omega⟩
    simp only [decideRankAtMostProg, RAMStmt.execPure_assign, RAMExpr.eval_const,
      RAMExpr.eval_reg, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_lt]
    simp only [RAMState.setReg_regs_same, hR]
    refine ⟨?_, by omega⟩
    rw [inClassGroup_rankAtMostClass_iff,
      groupRank_prod_zmod_of_dvd m hm2 fun i h0 => hdvd ⟨0, h0⟩ i (Nat.zero_le _)]
    split_ifs with hlt <;> omega

/-- Pure `RAMStmt` deciding `cyclicClass`: returns `1` iff `r ≤ 1` (`O(1)` steps). -/
def decideCyclicProg : RAMStmt :=
  .assign regOut (.lt (.reg regR) (.const 2))

/-- `decideCyclicProg` decides `cyclicClass` in `5` RAM steps. -/
theorem cyclic_ramDecider :
    IsRAMSubclassDecider cyclicClass decideCyclicProg (fun _ => 5) where
  pure := trivial
  spec := by
    intro r m hm2 hdvd s ⟨hR, _, _⟩
    let _ : ∀ i, NeZero (m i) := fun i => ⟨by have := hm2 i; omega⟩
    simp only [decideCyclicProg, RAMStmt.execPure_assign, RAMExpr.eval_const, RAMExpr.eval_reg,
      RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_lt]
    simp only [RAMState.setReg_regs_same, hR]
    refine ⟨?_, by omega⟩
    rw [inClassGroup_cyclicClass_iff,
      isCyclic_prod_zmod_iff m hm2 fun i h0 => hdvd ⟨0, h0⟩ i (Nat.zero_le _)]
    split_ifs with hlt <;> omega

/-- Pure `RAMStmt` deciding `vectorSpaceClass p`: checks `m[i] = p` for all `i < r` (`O(r)` steps).
-/
def decideVectorSpaceProg (p : ℕ) : RAMStmt :=
  .seq (.assign regOut (.const 1))
    (forUpProg 10 11 (.reg regR)
      (.ite (.eq (.load arrFactors (.reg 10)) (.const p))
        .skip
        (.assign regOut (.const 0))))

/-- `decideVectorSpaceProg p` decides `vectorSpaceClass p` (for prime `p`) in
`15 * (Nat.log 2 n + 1)` RAM steps. -/
theorem vectorSpace_ramDecider {p : ℕ} (hp : p.Prime) :
    IsRAMSubclassDecider (vectorSpaceClass p) (decideVectorSpaceProg p)
      (fun n => 15 * (Nat.log 2 n + 1)) where
  pure := ⟨trivial, forUpProg_isPure ⟨trivial, trivial⟩⟩
  spec := by
    intro r m hm2 _ s ⟨hR, _, hF⟩
    let _ : ∀ i, NeZero (m i) := fun i => ⟨by have := hm2 i; omega⟩
    have hr_log : r ≤ Nat.log 2 (∏ i : Fin r, m i) := by
      have hpow : 2 ^ r ≤ ∏ i : Fin r, m i := by
        calc 2 ^ r = ∏ _i : Fin r, 2 := by simp
          _ ≤ ∏ i : Fin r, m i := Finset.prod_le_prod fun i _ => hm2 i
      exact Nat.le_log_of_pow_le (by decide) hpow
    set s₁ := s.setReg regOut 1
    let body : RAMStmt :=
      .ite (.eq (.load arrFactors (.reg 10)) (.const p)) .skip (.assign regOut (.const 0))
    let Inv (k : ℕ) (st : RAMState) : Prop :=
      st.arrs arrFactors = s.arrs arrFactors ∧
      (st.regs regOut ≠ 0 ↔ ∀ i : Fin r, i.val < k → m i = p)
    have hloop := forUpProg_spec (by decide : 10 ≠ 11) (.reg regR) body s₁ Inv 8
      ⟨by simp [s₁], by simp [s₁]⟩
      (fun i st hilt h10 h11 ⟨harr, hiff⟩ => by
        have hir : i < r := by simpa [s₁, hR] using hilt
        have hload : st.arrs arrFactors (st.regs 10) = m ⟨i, hir⟩ := by
          rw [harr, h10]; exact hF ⟨i, hir⟩
        simp only [body, RAMStmt.execPure_skip, RAMStmt.execPure_assign, RAMStmt.execPure_ite,
          RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_eq,
          RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_eq]
        by_cases hmp : m ⟨i, hir⟩ = p
        · simp only [hload, hmp, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
          refine ⟨h10, h11, ⟨by simp [harr], ?_⟩, by omega⟩
          rw [RAMState.setReg_regs_ne _ (by decide : regOut ≠ 10), hiff]
          constructor
          · intro hall j hj
            by_cases hji : j.val = i
            · have : j = ⟨i, hir⟩ := Fin.ext hji; rwa [this]
            · exact hall j (by omega)
          · intro hall j hj; exact hall j (by omega)
        · simp only [hload, hmp, ↓reduceIte, ne_eq, not_true_eq_false]
          refine ⟨by simp [h10], by simp [h11], ⟨by simp [harr], ?_⟩, by omega⟩
          rw [RAMState.setReg_regs_ne _ (by decide : regOut ≠ 10), RAMState.setReg_regs_same]
          simp only [ne_eq, not_true_eq_false, false_iff]
          intro hall; exact hmp (hall ⟨i, hir⟩ (Nat.lt_succ_self i)))
    simp only [decideVectorSpaceProg, RAMStmt.execPure_assign, RAMStmt.execPure_seq,
      RAMExpr.eval_const, RAMExpr.cost_const]
    have hs₁_R : RAMExpr.eval s₁ (.reg regR) = r := by simp [s₁, hR]
    have hfin : Inv r ((forUpProg 10 11 (.reg regR) body).execPure s₁).1 := by
      simpa [hs₁_R] using hloop.2.2.1
    have hcf : ((forUpProg 10 11 (.reg regR) body).execPure s₁).2 ≤ 1 + 6 + r * (8 + 7) := by
      simpa [hs₁_R] using hloop.2.2.2
    refine ⟨?_, by
      change 1 + 1 + ((forUpProg 10 11 (.reg regR) body).execPure s₁).2 ≤ _
      omega⟩
    rw [hfin.2, inClassGroup_vectorSpaceClass_iff, vectorSpace_prod_zmod_iff hp m hm2]
    exact ⟨fun h i => h i i.isLt, fun h i _ => h i⟩

/-- Pure `RAMStmt` deciding `pGroupClass p`: strips all factors of `p` from `regN` via repeated
division, terminating early as soon as `x % p ≠ 0` or `x ≤ 1` in `O(log n)` RAM steps. -/
def decidePGroupProg (p : ℕ) : RAMStmt :=
  ramSeq
    [ .assign 10 (.reg regN),
      .whileBound (.reg regN)
        (.mul (.lt (.const 1) (.reg 10)) (.eq (.mod (.reg 10) (.const p)) (.const 0)))
        (.assign 10 (.div (.reg 10) (.const p))),
      .assign regOut (.eq (.reg 10) (.const 1)) ]

private theorem stripPrimeLoop_spec {p : ℕ} (hp : 2 ≤ p) :
    ∀ (k : ℕ) (s : RAMState),
      s.regs 10 ≤ k →
      let body : RAMStmt := .assign 10 (.div (.reg 10) (.const p))
      let cond : RAMExpr :=
        .mul (.lt (.const 1) (.reg 10)) (.eq (.mod (.reg 10) (.const p)) (.const 0))
      let res := RAMStmt.execPureLoop (fun st => body.execPure st) cond k s
      ((res.1.regs 10 = 1) ↔ (∃ e : ℕ, s.regs 10 = p ^ e)) ∧
      res.2 ≤ 15 * (Nat.log 2 (s.regs 10) + 1) := by
  set body : RAMStmt := .assign 10 (.div (.reg 10) (.const p))
  set cond : RAMExpr :=
    .mul (.lt (.const 1) (.reg 10)) (.eq (.mod (.reg 10) (.const p)) (.const 0))
  set stepF : RAMState → RAMState × ℕ := fun st => body.execPure st
  intro k
  induction k with
  | zero =>
    intro s hs
    have h0 : s.regs 10 = 0 := by omega
    simp only [RAMStmt.execPureLoop_zero]
    rw [h0]
    refine ⟨⟨by omega, fun ⟨e, he⟩ => by
      have : 0 < p ^ e := pow_pos (by omega) e; omega⟩, by omega⟩
  | succ k ih =>
    intro s hs
    set x := s.regs 10 with hx_def
    change let res := RAMStmt.execPureLoop stepF cond (k + 1) s; _
    simp only [RAMStmt.execPureLoop_succ, cond, RAMExpr.eval_const, RAMExpr.eval_reg,
      RAMExpr.eval_mul, RAMExpr.eval_mod, RAMExpr.eval_eq, RAMExpr.eval_lt, RAMExpr.cost_const,
      RAMExpr.cost_reg, RAMExpr.cost_mul, RAMExpr.cost_mod, RAMExpr.cost_eq, RAMExpr.cost_lt]
    by_cases hcond : 1 < x ∧ x % p = 0
    · obtain ⟨hx1, hxp⟩ := hcond
      simp only [← hx_def, hx1, hxp, ↓reduceIte, mul_one, ne_eq, one_ne_zero, not_false_eq_true]
      have hst : body.execPure s = (s.setReg 10 (x / p), 4) := by
        simp only [body, RAMStmt.execPure_assign, RAMExpr.eval_const, RAMExpr.eval_reg,
          RAMExpr.eval_div, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_div, ← hx_def]
      rw [hst]
      dsimp only
      have hdiv_lt : x / p < x := Nat.div_lt_self (by omega) (by omega)
      have hdiv_le_half : x / p ≤ x / 2 := Nat.div_le_div_left hp (by omega)
      have hlog : Nat.log 2 (x / p) + 1 ≤ Nat.log 2 x := by
        have hpos : 0 < x / p := Nat.div_pos (by
          have hdvd : p ∣ x := Nat.dvd_of_mod_eq_zero hxp
          exact Nat.le_of_dvd (by omega) hdvd) (by omega)
        have h1 : 2 ^ (Nat.log 2 (x / p) + 1) ≤ x := by
          have h2 : 2 ^ Nat.log 2 (x / p) ≤ x / p := Nat.pow_log_le_self 2 (Nat.ne_of_gt hpos)
          rw [pow_succ]; omega
        exact Nat.le_log_of_pow_le (by decide) h1
      have hrec := ih (s.setReg 10 (x / p)) (by simp; omega)
      simp only [RAMState.setReg_regs_same] at hrec
      refine ⟨?_, ?_⟩
      · rw [hrec.1]
        have hmul : p * (x / p) = x := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hxp)
        constructor
        · rintro ⟨e, he⟩
          exact ⟨e + 1, by rw [← hmul, he, pow_succ']⟩
        · rintro ⟨e, he⟩
          cases e with
          | zero => simp at he; omega
          | succ e =>
            refine ⟨e, ?_⟩
            rw [pow_succ'] at he
            have : p * (x / p) = p * p ^ e := by omega
            exact Nat.eq_of_mul_eq_mul_left (by omega) this
      · have hrec2 : (RAMStmt.execPureLoop (fun st => body.execPure st) cond k
            (s.setReg 10 (x / p))).2 ≤ 15 * (Nat.log 2 (x / p) + 1) := hrec.2
        change 1 + (1 + 1 + 1) + (1 + (1 + 1 + 1) + 1) + 4 +
          (RAMStmt.execPureLoop (fun st => body.execPure st) cond k (s.setReg 10 (x / p))).2 ≤ _
        omega
    · have heq0 : ((if 1 < x then 1 else 0) * (if x % p = 0 then 1 else 0)) = 0 := by
        by_cases h1 : 1 < x
        · have h2 : x % p ≠ 0 := fun h => hcond ⟨h1, h⟩
          simp [h1, h2]
        · simp [h1]
      simp only [← hx_def, heq0, ne_eq, not_true_eq_false, ↓reduceIte]
      refine ⟨?_, by omega⟩
      constructor
      · intro hx1; exact ⟨0, by simp [hx1]⟩
      · rintro ⟨e, he⟩
        cases e with
        | zero => simpa using he
        | succ e =>
          have hxgt : 1 < x := by
            have : 2 ≤ p ^ (e + 1) := by
              calc 2 ≤ p := hp
                _ = p ^ 1 := (pow_one p).symm
                _ ≤ p ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hxp : x % p = 0 := by rw [he, pow_succ']; exact Nat.mul_mod_right p (p ^ e)
          exact absurd ⟨hxgt, hxp⟩ hcond

/-- `decidePGroupProg p` decides `pGroupClass p` (for prime `p`) in `15 * (Nat.log 2 n + 2)` RAM
steps. -/
theorem pGroup_ramDecider {p : ℕ} (hp : p.Prime) :
    IsRAMSubclassDecider (pGroupClass p) (decidePGroupProg p)
      (fun n => 15 * (Nat.log 2 n + 2)) where
  pure := ramSeq_isPure fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> trivial
  spec := by
    intro r m hm2 _ s ⟨_, hN, _⟩
    let _ : ∀ i, NeZero (m i) := fun i => ⟨by have := hm2 i; omega⟩
    set N : ℕ := ∏ i : Fin r, m i
    set s₁ := s.setReg 10 N
    have hsetN : s₁.regs regN = N := by simp [s₁, hN]
    have hs₁_10 : s₁.regs 10 = N := by simp [s₁]
    have hloop := stripPrimeLoop_spec hp.two_le N s₁ (by simp [s₁])
    rw [hs₁_10] at hloop
    set body : RAMStmt := .assign 10 (.div (.reg 10) (.const p))
    set cond : RAMExpr :=
      .mul (.lt (.const 1) (.reg 10)) (.eq (.mod (.reg 10) (.const p)) (.const 0))
    have hexec : (decidePGroupProg p).execPure s =
        let res := RAMStmt.execPureLoop (fun st => body.execPure st) cond N s₁
        (res.1.setReg regOut (if res.1.regs 10 = 1 then 1 else 0), 1 + 1 + (1 + res.2 + 4)) := by
      unfold decidePGroupProg
      simp only [ramSeq_cons_cons, ramSeq_singleton]
      have h1 : ∀ a b st, (RAMStmt.seq a b).execPure st =
          let (s', c') := a.execPure st; let (s'', c'') := b.execPure s'; (s'', c' + c'') :=
        fun _ _ _ => rfl
      have h2 : ∀ r e st,
          (RAMStmt.assign r e).execPure st = (st.setReg r (e.eval st), 1 + e.cost) :=
        fun _ _ _ => rfl
      have h3 : ∀ b c bd st, (RAMStmt.whileBound b c bd).execPure st =
          let (s', c') := RAMStmt.execPureLoop (fun x => bd.execPure x) c (b.eval st) st
          (s', b.cost + c') := fun _ _ _ _ => rfl
      rw [h1, h2]
      simp only [RAMExpr.eval_reg, RAMExpr.cost_reg]
      rw [hN]
      change let (s₂, c₂) := (RAMStmt.seq (.whileBound (.reg regN) cond body)
        (.assign regOut (.eq (.reg 10) (.const 1)))).execPure s₁; (s₂, 1 + 1 + c₂) = _
      rw [h1, h3]
      simp only [RAMExpr.eval_reg, RAMExpr.cost_reg]
      rw [hsetN, h2]
      rfl
    rw [hexec]
    dsimp only
    rw [RAMState.setReg_regs_same]
    refine ⟨?_, by have := hloop.2; omega⟩
    rw [inClassGroup_pGroupClass_iff,
      isPGroup_prod_zmod_iff hp m (fun i => by have := hm2 i; omega)]
    have hiff_prod : (∃ e : ℕ, N = p ^ e) ↔ ∀ i : Fin r, ∃ e : ℕ, m i = p ^ e := by
      constructor
      · rintro ⟨e, he⟩ i
        have hdvd : m i ∣ p ^ e := by
          rw [← he]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
        exact ⟨k, hk⟩
      · intro hall
        choose e he using hall
        exact ⟨∑ i : Fin r, e i, by
          rw [← Finset.prod_pow_eq_pow_sum]
          exact Finset.prod_congr rfl fun i _ => he i⟩
    rw [← hiff_prod, ← hloop.1]
    split_ifs with h1 <;> simp [h1]

/-- Pure `RAMStmt` deciding `evenRankClass`: returns `1` iff `r % 2 = 0` (`O(1)` steps). -/
def decideEvenRankProg : RAMStmt :=
  .assign regOut (.eq (.mod (.reg regR) (.const 2)) (.const 0))

/-- `decideEvenRankProg` decides `evenRankClass` in `7` RAM steps. -/
theorem evenRank_ramDecider :
    IsRAMSubclassDecider evenRankClass decideEvenRankProg (fun _ => 7) where
  pure := trivial
  spec := by
    intro r m hm2 hdvd s ⟨hR, _, _⟩
    let _ : ∀ i, NeZero (m i) := fun i => ⟨by have := hm2 i; omega⟩
    simp only [decideEvenRankProg, RAMStmt.execPure_assign, RAMExpr.eval_const, RAMExpr.eval_reg,
      RAMExpr.eval_mod, RAMExpr.eval_eq, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_mod,
      RAMExpr.cost_eq]
    simp only [RAMState.setReg_regs_same, hR]
    refine ⟨?_, by omega⟩
    rw [inClassGroup_evenRankClass_iff,
      groupRank_prod_zmod_of_dvd m hm2 fun i h0 => hdvd ⟨0, h0⟩ i (Nat.zero_le _), Nat.even_iff]
    split_ifs with h0 <;> simp [h0]

/-- Pure `RAMStmt` deciding `isoZ4PowClass`: checks `m[i] = 4` for all `i < r`. -/
def decideIsoZ4PowProg : RAMStmt :=
  .seq (.assign regOut (.const 1))
    (forUpProg 10 11 (.reg regR)
      (.ite (.eq (.load arrFactors (.reg 10)) (.const 4))
        .skip
        (.assign regOut (.const 0))))

/-- `decideIsoZ4PowProg` decides `isoZ4PowClass` in `15 * (Nat.log 2 n + 1)` RAM steps. -/
theorem isoZ4Pow_ramDecider :
    IsRAMSubclassDecider isoZ4PowClass decideIsoZ4PowProg
      (fun n => 15 * (Nat.log 2 n + 1)) where
  pure := ⟨trivial, forUpProg_isPure ⟨trivial, trivial⟩⟩
  spec := by
    intro r m hm2 hdvd s ⟨hR, _, hF⟩
    let _ : ∀ i, NeZero (m i) := fun i => ⟨by have := hm2 i; omega⟩
    have hr_log : r ≤ Nat.log 2 (∏ i : Fin r, m i) := by
      have hpow : 2 ^ r ≤ ∏ i : Fin r, m i := by
        calc 2 ^ r = ∏ _i : Fin r, 2 := by simp
          _ ≤ ∏ i : Fin r, m i := Finset.prod_le_prod fun i _ => hm2 i
      exact Nat.le_log_of_pow_le (by decide) hpow
    set s₁ := s.setReg regOut 1
    let body : RAMStmt :=
      .ite (.eq (.load arrFactors (.reg 10)) (.const 4)) .skip (.assign regOut (.const 0))
    let Inv (j : ℕ) (st : RAMState) : Prop :=
      st.arrs arrFactors = s.arrs arrFactors ∧
      (st.regs regOut ≠ 0 ↔ ∀ i : Fin r, i.val < j → m i = 4)
    have hloop := forUpProg_spec (by decide : 10 ≠ 11) (.reg regR) body s₁ Inv 8
      ⟨by simp [s₁], by simp [s₁]⟩
      (fun i st hilt h10 h11 ⟨harr, hiff⟩ => by
        have hir : i < r := by simpa [s₁, hR] using hilt
        have hload : st.arrs arrFactors (st.regs 10) = m ⟨i, hir⟩ := by
          rw [harr, h10]; exact hF ⟨i, hir⟩
        simp only [body, RAMStmt.execPure_skip, RAMStmt.execPure_assign, RAMStmt.execPure_ite,
          RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_eq,
          RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_eq]
        by_cases hm4 : m ⟨i, hir⟩ = 4
        · simp only [hload, hm4, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
          refine ⟨h10, h11, ⟨by simp [harr], ?_⟩, by omega⟩
          rw [RAMState.setReg_regs_ne _ (by decide : regOut ≠ 10), hiff]
          constructor
          · intro hall l hl
            by_cases hli : l.val = i
            · have : l = ⟨i, hir⟩ := Fin.ext hli; rwa [this]
            · exact hall l (by omega)
          · intro hall l hl; exact hall l (by omega)
        · simp only [hload, hm4, ↓reduceIte, ne_eq, not_true_eq_false]
          refine ⟨by simp [h10], by simp [h11], ⟨by simp [harr], ?_⟩, by omega⟩
          rw [RAMState.setReg_regs_ne _ (by decide : regOut ≠ 10), RAMState.setReg_regs_same]
          simp only [ne_eq, not_true_eq_false, false_iff]
          intro hall; exact hm4 (hall ⟨i, hir⟩ (Nat.lt_succ_self i)))
    simp only [decideIsoZ4PowProg, RAMStmt.execPure_assign, RAMStmt.execPure_seq,
      RAMExpr.eval_const, RAMExpr.cost_const]
    have hs₁_R : RAMExpr.eval s₁ (.reg regR) = r := by simp [s₁, hR]
    have hfin : Inv r ((forUpProg 10 11 (.reg regR) body).execPure s₁).1 := by
      simpa [hs₁_R] using hloop.2.2.1
    have hcf : ((forUpProg 10 11 (.reg regR) body).execPure s₁).2 ≤ 1 + 6 + r * (8 + 7) := by
      simpa [hs₁_R] using hloop.2.2.2
    refine ⟨?_, by
      change 1 + 1 + ((forUpProg 10 11 (.reg regR) body).execPure s₁).2 ≤ _
      omega⟩
    rw [hfin.2, inClassGroup_isoZ4PowClass_iff]
    constructor
    · intro hall
      refine ⟨r, ⟨?_⟩⟩
      exact MulEquiv.piCongrRight fun i =>
        { toEquiv := Multiplicative.ofAdd.symm.trans
            ((ZMod.ringEquivCongr (hall i i.isLt)).toAddEquiv.toEquiv.trans Multiplicative.ofAdd)
          map_mul' := fun x y => by
            change Multiplicative.ofAdd ((ZMod.ringEquivCongr (hall i i.isLt))
                (Multiplicative.toAdd (x * y))) =
              Multiplicative.ofAdd ((ZMod.ringEquivCongr (hall i i.isLt))
                (Multiplicative.toAdd x)) *
              Multiplicative.ofAdd ((ZMod.ringEquivCongr (hall i i.isLt))
                (Multiplicative.toAdd y))
            rw [toAdd_mul, map_add, ofAdd_add] }
    · rintro ⟨k, ⟨e⟩⟩
      have hcard : ∏ i : Fin r, m i = 4 ^ k := by
        have hc := Fintype.card_congr e.toEquiv
        simpa [Fintype.card_pi, ZMod.card] using hc
      have hrank : r = k := by
        have hr1 : groupRank (∀ i : Fin r, Multiplicative (ZMod (m i))) = r :=
          groupRank_prod_zmod_of_dvd m hm2 fun i h0 => hdvd ⟨0, h0⟩ i (Nat.zero_le _)
        have hr2 : groupRank (Fin k → Multiplicative (ZMod 4)) = k :=
          groupRank_prod_zmod_of_dvd (fun _ : Fin k => 4) (fun _ => by omega)
            (fun _ _ => dvd_refl _)
        have hcongr := groupRank_congr e
        omega
      have hm_dvd4 : ∀ i : Fin r, m i ∣ 4 := by
        intro i
        let g : ∀ j : Fin r, Multiplicative (ZMod (m j)) :=
          Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (m i)))
        have hg4 : g ^ 4 = 1 := by
          apply e.injective
          rw [map_pow, map_one]
          ext j
          apply Multiplicative.toAdd.injective
          rw [Pi.pow_apply, Pi.one_apply, toAdd_pow, toAdd_one, nsmul_eq_mul]
          exact mul_eq_zero_of_left (by decide : ((4 : ℕ) : ZMod 4) = 0) _
        have hcoord := congrFun hg4 i
        have h1 : ((4 : ℕ) : ZMod (m i)) = 0 := by
          have hto := congrArg Multiplicative.toAdd hcoord
          simpa [g, Pi.pow_apply, Pi.mulSingle_eq_same, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
            using hto
        exact (ZMod.natCast_eq_zero_iff 4 (m i)).mp h1
      have hle4 : ∀ i : Fin r, m i ≤ 4 := fun i => Nat.le_of_dvd (by decide) (hm_dvd4 i)
      intro i _
      by_contra hne4
      have hlt4 : m i < 4 := by have := hle4 i; omega
      have hprod_lt : ∏ j : Fin r, m j < 4 ^ r := by
        rw [show 4 ^ r = ∏ _j : Fin r, 4 by simp,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ : Finset (Fin r)) (fun _ => 4) (Finset.mem_univ i)]
        have hrest : (∏ j ∈ (Finset.univ : Finset (Fin r)).erase i, m j) ≤
            ∏ _j ∈ (Finset.univ : Finset (Fin r)).erase i, 4 :=
          Finset.prod_le_prod fun j _ => hle4 j
        have hpos : 0 < ∏ j ∈ (Finset.univ : Finset (Fin r)).erase i, m j :=
          Finset.prod_pos fun j _ => by have := hm2 j; omega
        exact Nat.mul_lt_mul_of_lt_of_le' hlt4 hrest hpos
      have h4eq : 4 ^ r = 4 ^ k := congrArg (4 ^ ·) hrank
      omega

end Papers.arxiv_2606_23162
