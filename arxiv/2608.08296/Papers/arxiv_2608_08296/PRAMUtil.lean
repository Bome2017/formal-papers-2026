module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "Truly
   Work-efficient Parallel Deterministic $(Δ+1)$-coloring and Maximal Independent Set",
   arXiv:2608.08296, https://arxiv.org/abs/2608.08296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08296.PRAM
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# PRAM Expression-Fitting Combinators, Allocator Helpers, and `ceilLog2Prog`

This module provides reusable proof combinators over `PRAM.lean` (`WExpr.fits_*` constructors,
`AllocUnder` disjointness helpers, `Eval.setReg_eq`, and `ceilLog2Prog` computing `⌈log₂ k⌉` and
`2^⌈log₂ k⌉` in `O(log (k + 2))` work and depth with zero memory accesses).

## Main definitions

- `ceilLog2Prog`: deterministic register-only PRAM program computing
  `(Nat.clog 2 k, 2 ^ Nat.clog 2 k)`.

## Main results

- `two_pow_lt_of_lt`, `two_pow_le_of_le`: monotonicity of `2 ^ ·` for word-width bounds.
- `WExpr.fits_*`: modular word-width fitting lemmas for all `WExpr` operators.
- `AllocUnder.*`: allocator-scope suffix disjointness and monotonicity lemmas.
- `eval_ceilLog2Prog`: exact specification and `O(log (k + 2))` work/depth bound for `ceilLog2Prog`.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Bit-width and `Nat.clog` arithmetic helpers -/

/-- `2 ^ a < 2 ^ b` whenever `a < b`. -/
theorem two_pow_lt_of_lt {a b : ℕ} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by omega) h

/-- `2 ^ a ≤ 2 ^ b` whenever `a ≤ b`. -/
theorem two_pow_le_of_le {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

/-- For `k ≥ 1`, `2 ^ Nat.clog 2 k < 2 * k`. -/
theorem pow_clog_lt_two_mul {k : ℕ} (hk : 1 ≤ k) : 2 ^ Nat.clog 2 k < 2 * k := by
  by_cases h1 : k = 1
  · subst h1; decide
  · have hpos : 1 ≤ Nat.clog 2 k := by
      have : 0 < Nat.clog 2 k := Nat.clog_pos (by omega) (by omega)
      omega
    have hlt : 2 ^ (Nat.clog 2 k - 1) < k := by
      have hne : ¬ Nat.clog 2 k ≤ Nat.clog 2 k - 1 := by omega
      have hiff := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).not.mp hne
      omega
    have hpow : 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
    omega

/-- For all `k`, `2 ^ Nat.clog 2 k ≤ 2 * k + 1`. -/
theorem pow_clog_le_two_mul_add_one (k : ℕ) : 2 ^ Nat.clog 2 k ≤ 2 * k + 1 := by
  by_cases hk0 : k = 0
  · simp [hk0]
  · have := pow_clog_lt_two_mul (by omega : 1 ≤ k)
    omega

/-! ### `AllocUnder` scope-disjointness helpers -/

/-- Freshly allocated array `n :: sc` belongs to `AllocUnder sc n`. -/
theorem AllocUnder.self (sc : List ℕ) (n : ℕ) : AllocUnder sc n (n :: sc) :=
  allocUnder_iff.mpr ⟨[], n, le_refl n, rfl⟩

/-- Monotonicity of `AllocUnder` in the lower counter bound. -/
theorem AllocUnder.mono {sc : List ℕ} {n₁ n₂ : ℕ} {aid : ArrId}
    (hle : n₁ ≤ n₂) (h : AllocUnder sc n₂ aid) : AllocUnder sc n₁ aid := by
  rcases allocUnder_iff.mp h with ⟨pre, k, hk, rfl⟩
  exact allocUnder_iff.mpr ⟨pre, k, hle.trans hk, rfl⟩

/-- Lifting `AllocUnder` from a `call` child scope `n :: sc` back to `(sc, n)`. -/
theorem AllocUnder.of_child {sc : List ℕ} {n : ℕ} {aid : ArrId}
    (h : AllocUnder (n :: sc) 0 aid) : AllocUnder sc n aid := by
  rcases allocUnder_iff.mp h with ⟨pre, k, _, rfl⟩
  exact allocUnder_iff.mpr ⟨pre ++ [k], n, le_refl n, by simp [List.append_assoc]⟩

/-- Lifting `AllocUnder` from a `parFor` thread scope `t :: n :: sc` back to `(sc, n)`. -/
theorem AllocUnder.of_parChild {sc : List ℕ} {n t : ℕ} {aid : ArrId}
    (h : AllocUnder (t :: n :: sc) 0 aid) : AllocUnder sc n aid := by
  rcases allocUnder_iff.mp h with ⟨pre, k, _, rfl⟩
  exact allocUnder_iff.mpr ⟨pre ++ [k, t], n, le_refl n, by simp [List.append_assoc]⟩

/-- An array allocated before `n` is distinct from any array under `AllocUnder sc n`. -/
theorem AllocUnder.ne_of_not {sc : List ℕ} {n : ℕ} {aid₁ aid₂ : ArrId}
    (h₁ : ¬ AllocUnder sc n aid₁) (h₂ : AllocUnder sc n aid₂) : aid₁ ≠ aid₂ := by
  intro hEq; exact h₁ (hEq ▸ h₂)

/-- An array `k :: sc` with `k < n` is not under `AllocUnder sc n`. -/
theorem not_allocUnder_cons_of_lt {sc : List ℕ} {k n : ℕ} (hkn : k < n) :
    ¬ AllocUnder sc n (k :: sc) := by
  intro h
  rcases allocUnder_iff.mp h with ⟨pre, m, hm, hEq⟩
  have hlen : (k :: sc).length = (pre ++ m :: sc).length := congrArg List.length hEq
  simp only [List.length_cons, List.length_append] at hlen
  have hnil : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hnil
  simp only [List.nil_append, List.cons.injEq] at hEq
  omega

/-- Any array allocated in child scope `n :: sc` is not under `AllocUnder sc (n + 1)`. -/
theorem not_allocUnder_succ_of_child {sc : List ℕ} {n : ℕ} {aid : ArrId}
    (h : AllocUnder (n :: sc) 0 aid) : ¬ AllocUnder sc (n + 1) aid := by
  intro h2
  rcases allocUnder_iff.mp h2 with ⟨pre₂, m₂, hm₂, h₂⟩
  rcases allocUnder_iff.mp h with ⟨pre₁, k₁, _, h₁⟩
  have hEq : (pre₁ ++ [k₁, n]) ++ sc = (pre₂ ++ [m₂]) ++ sc := by
    have := h₁.symm.trans h₂
    simpa [List.append_assoc] using this
  have hPre : pre₁ ++ [k₁, n] = pre₂ ++ [m₂] := List.append_cancel_right hEq
  have hLast : n = m₂ := by
    have hl := congrArg List.getLast? hPre
    simpa using hl
  omega

/-- Root-level input array `[k]` with `k < n` is not under `AllocUnder [] n`. -/
theorem not_allocUnder_root_of_lt {k n : ℕ} (hkn : k < n) : ¬ AllocUnder [] n [k] :=
  not_allocUnder_cons_of_lt (sc := []) hkn

/-! ### `WExpr.Fits` modular combinators -/

section WExprFits

variable {w : ℕ} {mem : Mem} {arrEnv : ℕ → ArrId} {env : ℕ → ℕ}

/-- Constant word fitting rule. -/
theorem WExpr.fits_const {c : ℕ} (hc : c < 2 ^ w) :
    (WExpr.const c).Fits w mem arrEnv env := hc

/-- Register word fitting rule. -/
theorem WExpr.fits_reg {r : ℕ} (hr : env r < 2 ^ w) :
    (WExpr.reg r).Fits w mem arrEnv env := hr

/-- Load word fitting rule. -/
theorem WExpr.fits_load {a : ℕ} {idx : WExpr}
    (hidx : idx.Fits w mem arrEnv env)
    (hval : mem (arrEnv a) (idx.eval w mem arrEnv env) < 2 ^ w) :
    (WExpr.load a idx).Fits w mem arrEnv env := ⟨hidx, hval⟩

/-- Addition fitting rule. -/
theorem WExpr.fits_add {e₁ e₂ : WExpr}
    (h₁ : e₁.Fits w mem arrEnv env) (h₂ : e₂.Fits w mem arrEnv env)
    (hlt : e₁.eval w mem arrEnv env + e₂.eval w mem arrEnv env < 2 ^ w) :
    (e₁.add e₂).Fits w mem arrEnv env :=
  ⟨h₁, h₂, (fun h ↦ by rcases h with h | h <;> cases h), hlt⟩

/-- Subtraction fitting rule (automatic output bound). -/
theorem WExpr.fits_sub {e₁ e₂ : WExpr}
    (h₁ : e₁.Fits w mem arrEnv env) (h₂ : e₂.Fits w mem arrEnv env) :
    (e₁.sub e₂).Fits w mem arrEnv env :=
  ⟨h₁, h₂, (fun h ↦ by rcases h with h | h <;> cases h),
    lt_of_le_of_lt (Nat.sub_le _ _) (WExpr.eval_lt_of_fits h₁)⟩

/-- Multiplication fitting rule. -/
theorem WExpr.fits_mul {e₁ e₂ : WExpr}
    (h₁ : e₁.Fits w mem arrEnv env) (h₂ : e₂.Fits w mem arrEnv env)
    (hlt : e₁.eval w mem arrEnv env * e₂.eval w mem arrEnv env < 2 ^ w) :
    (e₁.mul e₂).Fits w mem arrEnv env :=
  ⟨h₁, h₂, (fun h ↦ by rcases h with h | h <;> cases h), hlt⟩

/-- Division fitting rule (automatic output bound when divisor is nonzero). -/
theorem WExpr.fits_div {e₁ e₂ : WExpr}
    (h₁ : e₁.Fits w mem arrEnv env) (h₂ : e₂.Fits w mem arrEnv env)
    (hne : e₂.eval w mem arrEnv env ≠ 0) :
    (e₁.div e₂).Fits w mem arrEnv env :=
  ⟨h₁, h₂, (fun _ ↦ hne),
    lt_of_le_of_lt (Nat.div_le_self _ _) (WExpr.eval_lt_of_fits h₁)⟩

/-- Modulo fitting rule (automatic output bound when divisor is nonzero). -/
theorem WExpr.fits_mod {e₁ e₂ : WExpr}
    (h₁ : e₁.Fits w mem arrEnv env) (h₂ : e₂.Fits w mem arrEnv env)
    (hne : e₂.eval w mem arrEnv env ≠ 0) :
    (e₁.mod e₂).Fits w mem arrEnv env :=
  ⟨h₁, h₂, (fun _ ↦ hne),
    lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hne)) (WExpr.eval_lt_of_fits h₂)⟩

/-- Bitwise left-shift fitting rule. -/
theorem WExpr.fits_shl {e₁ e₂ : WExpr}
    (h₁ : e₁.Fits w mem arrEnv env) (h₂ : e₂.Fits w mem arrEnv env)
    (hlt : e₁.eval w mem arrEnv env <<< e₂.eval w mem arrEnv env < 2 ^ w) :
    (e₁.shl e₂).Fits w mem arrEnv env :=
  ⟨h₁, h₂, (fun h ↦ by rcases h with h | h <;> cases h), hlt⟩

/-- Bitwise right-shift fitting rule (automatic output bound). -/
theorem WExpr.fits_shr {e₁ e₂ : WExpr}
    (h₁ : e₁.Fits w mem arrEnv env) (h₂ : e₂.Fits w mem arrEnv env) :
    (e₁.shr e₂).Fits w mem arrEnv env := by
  refine ⟨h₁, h₂, (fun h ↦ by rcases h with h | h <;> cases h), ?_⟩
  change (e₁.eval w mem arrEnv env >>> e₂.eval w mem arrEnv env) < 2 ^ w
  rw [Nat.shiftRight_eq_div_pow]
  exact lt_of_le_of_lt (Nat.div_le_self _ _) (WExpr.eval_lt_of_fits h₁)

/-- Bitwise AND fitting rule (automatic output bound). -/
theorem WExpr.fits_land {e₁ e₂ : WExpr}
    (h₁ : e₁.Fits w mem arrEnv env) (h₂ : e₂.Fits w mem arrEnv env) :
    (e₁.land e₂).Fits w mem arrEnv env := by
  refine ⟨h₁, h₂, (fun h ↦ by rcases h with h | h <;> cases h), ?_⟩
  change (e₁.eval w mem arrEnv env &&& e₂.eval w mem arrEnv env) < 2 ^ w
  exact lt_of_le_of_lt Nat.and_le_left (WExpr.eval_lt_of_fits h₁)

/-- Bitwise XOR fitting rule (automatic output bound). -/
theorem WExpr.fits_lxor {e₁ e₂ : WExpr}
    (h₁ : e₁.Fits w mem arrEnv env) (h₂ : e₂.Fits w mem arrEnv env) :
    (e₁.lxor e₂).Fits w mem arrEnv env := by
  refine ⟨h₁, h₂, (fun h ↦ by rcases h with h | h <;> cases h), ?_⟩
  change (e₁.eval w mem arrEnv env ^^^ e₂.eval w mem arrEnv env) < 2 ^ w
  exact Nat.xor_lt_two_pow (WExpr.eval_lt_of_fits h₁) (WExpr.eval_lt_of_fits h₂)

/-- Equality comparison fitting rule (`1 ≤ w`). -/
theorem WExpr.fits_eq {e₁ e₂ : WExpr} (hw : 1 ≤ w)
    (h₁ : e₁.Fits w mem arrEnv env) (h₂ : e₂.Fits w mem arrEnv env) :
    (e₁.eq e₂).Fits w mem arrEnv env := by
  refine ⟨h₁, h₂, (fun h ↦ by rcases h with h | h <;> cases h), ?_⟩
  have : 2 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  simp only [WordBinOp.eval_eq]; split_ifs <;> omega

/-- Strict less-than comparison fitting rule (`1 ≤ w`). -/
theorem WExpr.fits_lt {e₁ e₂ : WExpr} (hw : 1 ≤ w)
    (h₁ : e₁.Fits w mem arrEnv env) (h₂ : e₂.Fits w mem arrEnv env) :
    (e₁.lt e₂).Fits w mem arrEnv env := by
  refine ⟨h₁, h₂, (fun h ↦ by rcases h with h | h <;> cases h), ?_⟩
  have : 2 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  simp only [WordBinOp.eval_lt]; split_ifs <;> omega

/-- Less-than-or-equal comparison fitting rule (`1 ≤ w`). -/
theorem WExpr.fits_le {e₁ e₂ : WExpr} (hw : 1 ≤ w)
    (h₁ : e₁.Fits w mem arrEnv env) (h₂ : e₂.Fits w mem arrEnv env) :
    (e₁.le e₂).Fits w mem arrEnv env := by
  refine ⟨h₁, h₂, (fun h ↦ by rcases h with h | h <;> cases h), ?_⟩
  have : 2 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  simp only [WordBinOp.eval_le]; split_ifs <;> omega

/-- Unary `isZero` / `bnot` fitting rule (`1 ≤ w`). -/
theorem WExpr.fits_unop {op : WordUnOp} {e : WExpr} (hw : 1 ≤ w)
    (he : e.Fits w mem arrEnv env) :
    (WExpr.unop op e).Fits w mem arrEnv env := by
  refine ⟨he, ?_⟩
  have : 2 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  cases op <;> simp only [WordUnOp.eval_isZero, WordUnOp.eval_bnot] <;> split_ifs <;> omega

/-- Conditional `ite` fitting rule. -/
theorem WExpr.fits_ite {c t f : WExpr}
    (hc : c.Fits w mem arrEnv env)
    (ht : c.eval w mem arrEnv env ≠ 0 → t.Fits w mem arrEnv env)
    (hf : c.eval w mem arrEnv env = 0 → f.Fits w mem arrEnv env) :
    (WExpr.ite c t f).Fits w mem arrEnv env := by
  refine ⟨hc, ?_⟩
  split_ifs with hne
  · exact ht hne
  · exact hf (by push Not at hne; exact hne)

end WExprFits

/-- Clean `Eval.setReg` wrapper rewriting value and read predicate in one step. -/
theorem Eval.setReg_eq {mode : PRAMMode} {w r v : ℕ} {e : WExpr} {s : PRAMState}
    {R : ArrId × ℕ → Prop}
    (hfit : e.Fits w s.mem s.arrEnv s.env)
    (hev : e.eval w s.mem s.arrEnv s.env = v)
    (hrd : e.Reads w s.mem s.arrEnv s.env = R) :
    Eval mode w (.setReg r e) s (s.setReg r v) e.cost e.cost R (fun _ ↦ False) := by
  rw [← hev, ← hrd]
  exact Eval.setReg hfit

/-! ### `ceilLog2Prog`: Computing `⌈log₂ k⌉` and `2^⌈log₂ k⌉` -/

/-- PRAM program taking `k = env 0` and returning `env 0 = Nat.clog 2 k`,
`env 1 = 2 ^ Nat.clog 2 k` in `O(log (k + 2))` work and depth with zero memory accesses. -/
def ceilLog2Prog : PRAMProg :=
  .seq (.setReg 2 (.const 1)) <|
  .seq (.setReg 1 (.const 0)) <|
  .seq (.whileNz (.lt (.reg 2) (.reg 0))
    (.seq (.setReg 2 (.mul (.reg 2) (.const 2)))
          (.setReg 1 (.add (.reg 1) (.const 1))))) <|
  .seq (.setReg 0 (.reg 1))
       (.setReg 1 (.reg 2))

/-- Exact specification of `ceilLog2Prog`: computes `Nat.clog 2 k` and `2 ^ Nat.clog 2 k`
in `≤ 12 * (Nat.clog 2 k + 1)` work and depth with zero memory reads or writes. -/
theorem eval_ceilLog2Prog {mode : PRAMMode} {w : ℕ} {s : PRAMState}
    (hw : 2 ≤ w) (hk : 2 * s.env 0 < 2 ^ w) :
    ∃ s' W D R T,
      Eval mode w ceilLog2Prog s s' W D R T ∧
      s'.mem = s.mem ∧ s'.arrEnv = s.arrEnv ∧ s'.scope = s.scope ∧ s'.nextArr = s.nextArr ∧
      s'.env 0 = Nat.clog 2 (s.env 0) ∧
      s'.env 1 = 2 ^ Nat.clog 2 (s.env 0) ∧
      W ≤ 12 * (Nat.clog 2 (s.env 0) + 1) ∧
      D ≤ 12 * (Nat.clog 2 (s.env 0) + 1) ∧
      (∀ p, ¬ R p) ∧ (∀ p, ¬ T p) := by
  set k := s.env 0
  set L := Nat.clog 2 k
  have h4 : 4 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hklt : k < 2 ^ w := by omega
  have h2Llt : 2 ^ L < 2 ^ w := by
    by_cases hk0 : k = 0
    · simp [L, hk0]; omega
    · exact lt_trans (pow_clog_lt_two_mul (by omega)) hk
  have hLlt : L < 2 ^ w := lt_trans (Nat.lt_pow_self (by omega : 1 < 2)) h2Llt
  have hs1 : Eval mode w (.setReg 2 (.const 1)) s (s.setReg 2 1) 1 1
      (fun _ ↦ False) (fun _ ↦ False) :=
    .setReg (WExpr.fits_const (by omega))
  let s₁ := s.setReg 2 1
  have hs2 : Eval mode w (.setReg 1 (.const 0)) s₁ (s₁.setReg 1 0) 1 1
      (fun _ ↦ False) (fun _ ↦ False) :=
    .setReg (WExpr.fits_const (by omega))
  let s₂ := s₁.setReg 1 0
  let Inv (rem : ℕ) (st : PRAMState) : Prop :=
    rem ≤ L ∧ st.mem = s.mem ∧ st.arrEnv = s.arrEnv ∧ st.scope = s.scope ∧
    st.nextArr = s.nextArr ∧ st.env 0 = k ∧ st.env 1 = L - rem ∧ st.env 2 = 2 ^ (L - rem)
  have hInv0 : Inv L s₂ := by
    refine ⟨le_refl L, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> simp [s₂, s₁, k]
  have hwhile := Eval.whileNz_of_variant (mode := mode) (w := w)
    (cond := .lt (.reg 2) (.reg 0))
    (body := .seq (.setReg 2 (.mul (.reg 2) (.const 2))) (.setReg 1 (.add (.reg 1) (.const 1))))
    Inv 6 6 (fun _ ↦ False) (fun _ ↦ False)
    (by
      intro rem st ⟨hrem, hmem, harr, hsc, hnx, he0, he1, he2⟩
      have hp_lt : 2 ^ (L - rem) < 2 ^ w :=
        lt_of_le_of_lt (two_pow_le_of_le (Nat.sub_le L rem)) h2Llt
      have hcondFit : (WExpr.lt (.reg 2) (.reg 0)).Fits w st.mem st.arrEnv st.env :=
        WExpr.fits_lt (by omega) (WExpr.fits_reg (he2 ▸ hp_lt)) (WExpr.fits_reg (he0 ▸ hklt))
      have hcondReads : ∀ p, (WExpr.lt (.reg 2) (.reg 0)).Reads w st.mem st.arrEnv st.env p →
          False := by intro p hr; simp at hr
      refine ⟨hcondFit, hcondReads, ?_, ?_⟩
      · intro hr0
        subst hr0
        simp only [WExpr.eval_binop, WExpr.eval_reg, WordBinOp.eval_lt, he0, he2, Nat.sub_zero]
        have hge : k ≤ 2 ^ L := Nat.le_pow_clog (by omega : 1 < 2) k
        simp [Nat.not_lt.mpr hge]
      · intro rem' hremEq
        have hlt_k : 2 ^ (L - rem) < k := by
          have hnot : ¬ L ≤ L - rem := by omega
          have hiff := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).not.mp hnot
          omega
        have hne : (WExpr.lt (.reg 2) (.reg 0)).eval w st.mem st.arrEnv st.env ≠ 0 := by
          simp [he0, he2, hlt_k]
        refine ⟨hne, ?_⟩
        let stA := st.setReg 2 (2 ^ (L - rem) * 2)
        have hEvalA : Eval mode w (.setReg 2 (.mul (.reg 2) (.const 2))) st stA 3 3
            (fun _ ↦ False) (fun _ ↦ False) :=
          Eval.setReg_eq
            (WExpr.fits_mul (WExpr.fits_reg (he2 ▸ hp_lt)) (WExpr.fits_const (by omega))
              (by simp [he2]; omega))
            (by simp [he2])
            (by funext p; simp)
        have hsub1 : L - rem + 1 = L - rem' := by omega
        let stB := stA.setReg 1 (L - rem + 1)
        have hEvalB : Eval mode w (.setReg 1 (.add (.reg 1) (.const 1))) stA stB 3 3
            (fun _ ↦ False) (fun _ ↦ False) :=
          Eval.setReg_eq
            (WExpr.fits_add (WExpr.fits_reg (by simp [stA, he1]; omega))
              (WExpr.fits_const (by omega))
              (by simp [stA, he1]; omega))
            (by simp [stA, he1])
            (by funext p; simp)
        have hInvNext : Inv rem' stB := by
          refine ⟨by omega, hmem, harr, hsc, hnx, ?_, ?_, ?_⟩
          · simp [stB, stA, he0]
          · simp [stB, hsub1]
          · simp [stB, stA, ← pow_succ, hsub1]
        exact ⟨stB, 6, 6, fun _ ↦ False, fun _ ↦ False,
          by simpa using Eval.seq hEvalA hEvalB, hInvNext, le_refl 6, le_refl 6,
          fun _ h ↦ h, fun _ h ↦ h⟩)
    L s₂ hInv0
  rcases hwhile with ⟨s₃, Ww, Dw, Rw, Tw, hEvalW, ⟨_, hmem3, harr3, hsc3, hnx3, _, he13, he23⟩,
    hWw, hDw, hRw, hTw⟩
  simp only [Nat.sub_zero] at he13 he23
  let s₄ := s₃.setReg 0 L
  have hEval4 : Eval mode w (.setReg 0 (.reg 1)) s₃ s₄ 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq (WExpr.fits_reg (he13 ▸ hLlt)) (by simp [he13]) (by funext p; rfl)
  have hEval5 : Eval mode w (.setReg 1 (.reg 2)) s₄ (s₄.setReg 1 (2 ^ L)) 1 1
      (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq (WExpr.fits_reg (by simpa [s₄, he23] using h2Llt))
      (by simp [s₄, he23]) (by funext p; rfl)
  have hAll := Eval.seq hs1 (Eval.seq hs2 (Eval.seq hEvalW (Eval.seq hEval4 hEval5)))
  have hcondCost : (WExpr.lt (.reg 2) (.reg 0)).cost = 3 := rfl
  rw [hcondCost] at hWw hDw
  refine ⟨s₄.setReg 1 (2 ^ L), _, _, _, _, hAll, hmem3, harr3, hsc3, hnx3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s₄]
  · simp [s₄]
  · omega
  · omega
  · intro p hp; rcases hp with h | h | h | h | h
    · exact h
    · exact h
    · exact hRw p h
    · exact h
    · exact h
  · intro p hp; rcases hp with h | h | h | h | h
    · exact h
    · exact h
    · exact hTw p h
    · exact h
    · exact h

end Papers.arxiv_2608_08296
