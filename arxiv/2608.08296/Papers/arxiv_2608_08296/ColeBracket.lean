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

public import Papers.arxiv_2608_08296.ColeCover
public import Papers.arxiv_2608_08296.SortSpec

/-!
# Constant-Depth Bracket Ranking Primitive for Cole's Parallel Merge Sort

This module implements `coleCmpExpr` (stable strict comparison in `O(1)` PRAM work/depth) and
`coleBracketScanProg` (finding `rankOf (coleLt k keys) B x` within a bracket `[lo, hi]` of width
`≤ 5` in `O(1)` work and depth with zero memory writes), plus the pure list-indexing lemmas
connecting `ColeCover`'s `coleList`/`coleSup` to `coleMergeSortProg`.

## Main definitions

- `coleCmpExpr`: `WExpr` implementing `coleLt k keys a b` in `O(1)` steps.
- `coleBracketScanProg`: read-only `O(1)`-time CREW PRAM subroutine computing `rankOf B x`
  inside a known bracket `[lo, hi]`.

## Main results

- `eval_coleBracketScanProg`: exact rank output, zero memory writes, `O(hi - lo + 1)` work & depth.
- `coleList_root_isStableSortPerm`: at stage `3 * h`, the first `k` entries of
  `coleList (coleLt k keys) h 0 (3 * h)` form `IsStableSortPerm k keys`.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### `coleCmpExpr`: `O(1)` stable comparator expression -/

/-- `WExpr` computing `if coleLt (reg 0) (arr 1) aE bE then 1 else 0` in `O(1)` steps. -/
def coleCmpExpr (aE bE : WExpr) : WExpr :=
  .ite (.lt aE (.reg 0))
    (.ite (.lt bE (.reg 0))
      (.ite (.lt (.load 1 aE) (.load 1 bE))
        (.const 1)
        (.ite (.eq (.load 1 aE) (.load 1 bE)) (.lt aE bE) (.const 0)))
      (.const 1))
    (.ite (.lt bE (.reg 0)) (.const 0) (.lt aE bE))

/-- Fitting, evaluation, and read-set characterization for `coleCmpExpr (.reg ra) (.reg rb)`. -/
theorem eval_coleCmpExpr_regs {w ra rb : ℕ} {mem : Mem} {arrEnv : ℕ → ArrId} {env : ℕ → ℕ}
    (hw : 1 ≤ w)
    (hk : env 0 < 2 ^ w) (ha : env ra < 2 ^ w) (hb : env rb < 2 ^ w)
    (hkeysFit : ∀ i < env 0, mem (arrEnv 1) i < 2 ^ w) :
    (coleCmpExpr (.reg ra) (.reg rb)).Fits w mem arrEnv env ∧
    (coleCmpExpr (.reg ra) (.reg rb)).eval w mem arrEnv env =
      (if coleLt (env 0) (mem (arrEnv 1)) (env ra) (env rb) then 1 else 0) ∧
    (∀ p, (coleCmpExpr (.reg ra) (.reg rb)).Reads w mem arrEnv env p →
      p.1 = arrEnv 1 ∧ p.2 < env 0) := by
  have h2 : 2 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hfa : (WExpr.reg ra).Fits w mem arrEnv env := WExpr.fits_reg ha
  have hfb : (WExpr.reg rb).Fits w mem arrEnv env := WExpr.fits_reg hb
  have hfk : (WExpr.reg 0).Fits w mem arrEnv env := WExpr.fits_reg hk
  refine ⟨?_, ?_, ?_⟩
  · refine WExpr.fits_ite (WExpr.fits_lt hw hfa hfk) (fun h1 ↦ ?_) (fun _ ↦ ?_)
    · have hak : env ra < env 0 := by
        simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt] at h1
        by_contra hn; simp [hn] at h1
      refine WExpr.fits_ite (WExpr.fits_lt hw hfb hfk) (fun h2' ↦ ?_)
        (fun _ ↦ WExpr.fits_const (by omega))
      have hbk : env rb < env 0 := by
        simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt] at h2'
        by_contra hn; simp [hn] at h2'
      have hla : (WExpr.load 1 (.reg ra)).Fits w mem arrEnv env :=
        WExpr.fits_load hfa (hkeysFit _ hak)
      have hlb : (WExpr.load 1 (.reg rb)).Fits w mem arrEnv env :=
        WExpr.fits_load hfb (hkeysFit _ hbk)
      exact WExpr.fits_ite (WExpr.fits_lt hw hla hlb) (fun _ ↦ WExpr.fits_const (by omega))
        (fun _ ↦ WExpr.fits_ite (WExpr.fits_eq hw hla hlb)
          (fun _ ↦ WExpr.fits_lt hw hfa hfb) (fun _ ↦ WExpr.fits_const (by omega)))
    · exact WExpr.fits_ite (WExpr.fits_lt hw hfb hfk) (fun _ ↦ WExpr.fits_const (by omega))
        (fun _ ↦ WExpr.fits_lt hw hfa hfb)
  · simp only [coleCmpExpr, WExpr.eval_ite, WExpr.eval_binop, WExpr.eval_load, WExpr.eval_reg,
      WExpr.eval_const, WordBinOp.eval_lt, WordBinOp.eval_eq]
    by_cases hak : env ra < env 0 <;> by_cases hbk : env rb < env 0
    · rw [coleLt_of_lt_of_lt hak hbk]
      simp only [hak, hbk, ite_true, ne_eq, one_ne_zero, not_false_eq_true]
      by_cases hlt : mem (arrEnv 1) (env ra) < mem (arrEnv 1) (env rb)
      · simp [hlt]
      · simp only [hlt, ite_false]
        by_cases heq : mem (arrEnv 1) (env ra) = mem (arrEnv 1) (env rb)
        · simp only [heq, ite_true, one_ne_zero, not_false_eq_true]
          by_cases hab : env ra < env rb <;> simp [hab]
        · simp [heq]
    · rw [coleLt_of_lt_of_ge hak hbk]; simp [hak, hbk]
    · rw [coleLt_of_ge_of_lt hak hbk]; simp [hak, hbk]
    · rw [coleLt_of_ge_of_ge hak hbk]
      simp only [hak, hbk, ite_false]
      by_cases hab : env ra < env rb <;> simp [hab]
  · intro p hr
    rcases hr with hl | hite
    · simp at hl
    · simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt] at hite
      by_cases hak : env ra < env 0
      · simp only [hak, ite_true, ne_eq, one_ne_zero, not_false_eq_true] at hite
        rcases hite with hl2 | hite2
        · simp at hl2
        · simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt] at hite2
          by_cases hbk : env rb < env 0
          · simp only [hbk, ite_true, ne_eq, one_ne_zero, not_false_eq_true] at hite2
            rcases hite2 with hcmp | hite3
            · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop,
                WExpr.eval_reg] at hcmp
              rcases hcmp with (hf | hEq) | (hf | hEq)
              · exact False.elim hf
              · cases hEq; exact ⟨rfl, hak⟩
              · exact False.elim hf
              · cases hEq; exact ⟨rfl, hbk⟩
            · split_ifs at hite3
              · simp at hite3
              · rcases hite3 with heqR | hite4
                · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop,
                    WExpr.eval_reg] at heqR
                  rcases heqR with (hf | hEq) | (hf | hEq)
                  · exact False.elim hf
                  · cases hEq; exact ⟨rfl, hak⟩
                  · exact False.elim hf
                  · cases hEq; exact ⟨rfl, hbk⟩
                · split_ifs at hite4
                  · simp at hite4
                  · simp at hite4
          · simp [hbk] at hite2
      · simp only [hak, ite_false] at hite
        rcases hite with hl2 | hite2
        · simp at hl2
        · split_ifs at hite2
          · simp at hite2
          · simp at hite2

/-! ### `coleBracketScanProg`: `O(hi - lo + 1)` read-only bracket rank lookup -/

/-- Read-only CREW PRAM subroutine computing `rankOf (coleLt k keys) B x` within a bracket
`[lo, hi]`.
Inputs: `k = reg 0`, `bBase = reg 1`, `x = reg 2`, `lo = reg 3`, `hi = reg 4`,
`B = arr 0`, `keys = arr 1`.
Returns `reg 0 = rankOf (coleLt k keys) B x`, writing ZERO memory cells! -/
def coleBracketScanProg : PRAMProg :=
  .seq (.setReg 5 (.reg 3)) <|
  .seq (.setReg 6 (.sub (.reg 4) (.reg 3))) <|
  .seq (.forLoop 7 (.reg 6) <|
    .seq (.setReg 8 (.add (.reg 3) (.reg 7))) <|
    .seq (.setReg 9 (.load 0 (.add (.reg 1) (.reg 8)))) <|
    .setReg 5 (.ite (coleCmpExpr (.reg 9) (.reg 2)) (.add (.reg 8) (.const 1)) (.reg 5))) <|
  .setReg 0 (.reg 5)

/-- Exact specification of `coleBracketScanProg`: returns `rankOf (coleLt k keys) B x` in
`O(hi - lo + 1)` work & depth with zero memory writes. -/
theorem eval_coleBracketScanProg {w : ℕ} {s : PRAMState} {B : List ℕ}
    (hw : 2 ≤ w)
    (hk : s.env 0 < 2 ^ w)
    (hbBase : s.env 1 + B.length < 2 ^ w)
    (hx : s.env 2 < 2 ^ w)
    (hlo : s.env 3 ≤ rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 1))) B (s.env 2))
    (hhi : rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 1))) B (s.env 2) ≤ s.env 4)
    (hhiLen : s.env 4 ≤ B.length)
    (hBPw : B.Pairwise (fun a b ↦ coleLt (s.env 0) (s.mem (s.arrEnv 1)) a b = true))
    (hBMem : ∀ j (hj : j < B.length), s.mem (s.arrEnv 0) (s.env 1 + j) = B[j]'hj)
    (hBFit : ∀ j (hj : j < B.length), B[j]'hj < 2 ^ w)
    (hkeysFit : ∀ i < s.env 0, s.mem (s.arrEnv 1) i < 2 ^ w) :
    ∃ s' W D R T,
      Eval .crew w coleBracketScanProg s s' W D R T ∧
      s'.mem = s.mem ∧ s'.arrEnv = s.arrEnv ∧ s'.scope = s.scope ∧ s'.nextArr = s.nextArr ∧
      s'.env 0 = rankOf (coleLt (s.env 0) (s.mem (s.arrEnv 1))) B (s.env 2) ∧
      (∀ p, ¬ T p) ∧
      (∀ p, R p →
        (p.1 = s.arrEnv 0 ∧ s.env 1 + s.env 3 ≤ p.2 ∧ p.2 < s.env 1 + s.env 4) ∨
        (p.1 = s.arrEnv 1 ∧ p.2 < s.env 0)) ∧
      W ≤ 10 + 50 * (s.env 4 - s.env 3) ∧
      D ≤ 10 + 50 * (s.env 4 - s.env 3) := by
  set k := s.env 0
  set bBase := s.env 1
  set x := s.env 2
  set lo := s.env 3
  set hi := s.env 4
  set bArr := s.arrEnv 0
  set keys := s.arrEnv 1
  set lt := coleLt k (s.mem keys)
  set r := rankOf lt B x
  have h4 : 4 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hloLeHi : lo ≤ hi := le_trans hlo hhi
  have hloLt : lo < 2 ^ w := by omega
  have hhiLt : hi < 2 ^ w := by omega
  have hrLt : r < 2 ^ w := by omega
  have hiff := getElem_lt_iff_lt_rankOf lt (coleLt_irrefl k _) (fun _ _ _ ↦ coleLt_trans)
    (coleLt_total k _) hBPw x
  let s1 := s.setReg 5 lo
  have hE1 : Eval .crew w (.setReg 5 (.reg 3)) s s1 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq (WExpr.fits_reg hloLt) rfl (by funext p; rfl)
  let s2 := s1.setReg 6 (hi - lo)
  have hE2 : Eval .crew w (.setReg 6 (.sub (.reg 4) (.reg 3))) s1 s2 3 3
      (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_sub (WExpr.fits_reg (by simpa [s1] using hhiLt))
        (WExpr.fits_reg (by simpa [s1] using hloLt)))
      (by simp [s1, lo, hi])
      (by funext p; simp)
  let Inv (j : ℕ) (st : PRAMState) : Prop :=
    j ≤ hi - lo ∧ st.mem = s.mem ∧ st.arrEnv = s.arrEnv ∧ st.scope = s.scope ∧
    st.nextArr = s.nextArr ∧ st.env 0 = k ∧ st.env 1 = bBase ∧ st.env 2 = x ∧
    st.env 3 = lo ∧ st.env 5 = min r (lo + j)
  have hInv0 : Inv 0 s2 :=
    ⟨Nat.zero_le _, rfl, rfl, rfl, rfl,
      by simp [s2, s1, k], by simp [s2, s1, bBase],
      by simp [s2, s1, x], by simp [s2, s1, lo],
      by simp [s2, s1, min_eq_right hlo]⟩
  have hLoop := Eval.forLoop_of_inv (mode := .crew) (w := w) (var := 7)
    (countExpr := .reg 6) (body :=
      .seq (.setReg 8 (.add (.reg 3) (.reg 7))) <|
      .seq (.setReg 9 (.load 0 (.add (.reg 1) (.reg 8)))) <|
      .setReg 5 (.ite (coleCmpExpr (.reg 9) (.reg 2)) (.add (.reg 8) (.const 1)) (.reg 5)))
    (s := s2) (WExpr.fits_reg (by simp [s2]; omega))
    Inv (fun _ ↦ 50) (fun _ ↦ 50)
    (fun _ p ↦ (p.1 = bArr ∧ bBase + lo ≤ p.2 ∧ p.2 < bBase + hi) ∨ (p.1 = keys ∧ p.2 < k))
    (fun _ _ ↦ False) hInv0
    (by
      intro j hj st ⟨_, hmem, harr, hsc, hnx, he0, he1, he2, he3, he5⟩
      have hjLen : j < hi - lo := by simpa [s2] using hj
      have hidxB : lo + j < B.length := by omega
      refine ⟨by omega, ?_⟩
      let u0 := st.setReg 7 j
      let u1 := u0.setReg 8 (lo + j)
      have hU1 : Eval .crew w (.setReg 8 (.add (.reg 3) (.reg 7))) u0 u1 3 3
          (fun _ ↦ False) (fun _ ↦ False) :=
        Eval.setReg_eq
          (WExpr.fits_add (WExpr.fits_reg (by simp [u0, he3, hloLt]))
            (WExpr.fits_reg (by simp [u0]; omega))
            (by simp [u0, he3]; omega))
          (by simp [u0, he3])
          (by funext p; simp)
      set bv := B[lo + j]'hidxB
      have hbvFit : bv < 2 ^ w := hBFit (lo + j) hidxB
      let u2 := u1.setReg 9 bv
      have hu1_1 : u1.env 1 = bBase := by simp [u1, u0, he1]
      have hu1_8 : u1.env 8 = lo + j := by simp [u1]
      have hu1_a0 : u1.arrEnv 0 = bArr := by simp [u1, u0, harr, bArr]
      have hu1_mem : u1.mem = s.mem := hmem
      have hU2 : Eval .crew w (.setReg 9 (.load 0 (.add (.reg 1) (.reg 8)))) u1 u2 4 4
          (fun p ↦ p = (bArr, bBase + (lo + j))) (fun _ ↦ False) :=
        Eval.setReg_eq
          (WExpr.fits_load
            (WExpr.fits_add (WExpr.fits_reg (by rw [hu1_1]; omega))
              (WExpr.fits_reg (by rw [hu1_8]; omega))
              (by simp only [WExpr.eval_reg, hu1_1, hu1_8]; omega))
            (by simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, hu1_1, hu1_8,
                hu1_a0, hu1_mem, hBMem (lo + j) hidxB]
                exact hbvFit))
          (by simp [hu1_1, hu1_8, hu1_a0, hu1_mem, hBMem (lo + j) hidxB, bv])
          (by funext p; simp [hu1_1, hu1_8, hu1_a0])
      have hu2_0 : u2.env 0 = k := by simp [u2, u1, u0, he0]
      have hu2_2 : u2.env 2 = x := by simp [u2, u1, u0, he2]
      have hu2_5 : u2.env 5 = min r (lo + j) := by simp [u2, u1, u0, he5]
      have hu2_8 : u2.env 8 = lo + j := by simp [u2, u1]
      have hu2_9 : u2.env 9 = bv := by simp [u2]
      have hu2_mem : u2.mem = s.mem := hmem
      have hu2_a1 : u2.arrEnv 1 = keys := by simp [u2, u1, u0, harr, keys]
      have hCmp := eval_coleCmpExpr_regs (w := w) (ra := 9) (rb := 2) (mem := u2.mem)
        (arrEnv := u2.arrEnv) (env := u2.env) (by omega)
        (by rw [hu2_0]; exact hk) (by rw [hu2_9]; exact hbvFit) (by rw [hu2_2]; exact hx)
        (by rw [hu2_0, hu2_mem, hu2_a1]; exact hkeysFit)
      have hNextVal : (if coleLt k (s.mem keys) bv x = true then lo + j + 1 else min r (lo + j)) =
          min r (lo + (j + 1)) := by
        have hltIff : coleLt k (s.mem keys) bv x = true ↔ lo + j < r := hiff (lo + j) hidxB
        by_cases hlt : lo + j < r
        · have htrue : coleLt k (s.mem keys) bv x = true := hltIff.mpr hlt
          simp [htrue]; omega
        · have hfalse : coleLt k (s.mem keys) bv x = false :=
            Bool.eq_false_iff.mpr fun h ↦ hlt (hltIff.mp h)
          simp [hfalse]; omega
      let u3 := u2.setReg 5 (min r (lo + (j + 1)))
      have hU3 : Eval .crew w
          (.setReg 5 (.ite (coleCmpExpr (.reg 9) (.reg 2)) (.add (.reg 8) (.const 1)) (.reg 5)))
          u2 u3
          ((WExpr.ite (coleCmpExpr (.reg 9) (.reg 2)) (.add (.reg 8) (.const 1)) (.reg 5)).cost)
          ((WExpr.ite (coleCmpExpr (.reg 9) (.reg 2)) (.add (.reg 8) (.const 1)) (.reg 5)).cost)
          (fun p ↦ (coleCmpExpr (.reg 9) (.reg 2)).Reads w u2.mem u2.arrEnv u2.env p)
          (fun _ ↦ False) :=
        Eval.setReg_eq
          (WExpr.fits_ite hCmp.1
            (fun _ ↦ WExpr.fits_add (WExpr.fits_reg (by rw [hu2_8]; omega))
              (WExpr.fits_const (by omega)) (by simp [hu2_8]; omega))
            (fun _ ↦ WExpr.fits_reg (by rw [hu2_5]; omega)))
          (by
            simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WExpr.eval_ite]
            rw [hCmp.2.1]
            simp only [hu2_0, hu2_2, hu2_5, hu2_8, hu2_9, hu2_mem, hu2_a1, WordBinOp.eval_add]
            by_cases hc : coleLt k (s.mem keys) bv x = true
            · simpa [hc] using hNextVal
            · have hcf : coleLt k (s.mem keys) bv x = false := Bool.eq_false_iff.mpr hc
              simpa [hcf] using hNextVal)
          (by
            funext p
            simp only [WExpr.reads_const, WExpr.reads_reg, WExpr.reads_binop, WExpr.reads_ite]
            split_ifs <;> simp)
      have hcost3 : (WExpr.ite (coleCmpExpr (.reg 9) (.reg 2))
          (.add (.reg 8) (.const 1)) (.reg 5)).cost = 39 := rfl
      refine ⟨u3, _, _, _, _, Eval.seq hU1 (Eval.seq hU2 hU3),
        ⟨hjLen, hmem, harr, hsc, hnx,
          by simp [u3, hu2_0],
          by simp [u3, u2, u1, u0, he1],
          by simp [u3, hu2_2],
          by simp [u3, u2, u1, u0, he3],
          by simp [u3]⟩,
        by rw [hcost3]; omega, by rw [hcost3]; omega, ?_, ?_⟩
      · intro p hp
        rcases hp with h | h | h
        · exact False.elim h
        · left; cases h; exact ⟨rfl, by omega, by omega⟩
        · right; rcases hCmp.2.2 p h with ⟨ha, hj'⟩
          rw [hu2_a1] at ha; rw [hu2_0] at hj'; exact ⟨ha, hj'⟩
      · intro p hp; rcases hp with h | h | h <;> exact False.elim h)
  rcases hLoop with ⟨s3, Wl, Dl, Rl, Tl, hEvalL,
    ⟨_, hmem3, harr3, hsc3, hnx3, _, _, _, _, he53⟩, hWl, hDl, hRl, hTl⟩
  have hs2_6 : (WExpr.reg 6).eval w s2.mem s2.arrEnv s2.env = hi - lo := by
    simp [s2]
  simp only [hs2_6] at he53 hWl hDl hRl hTl
  have he5r : s3.env 5 = r := by rw [he53, Nat.add_sub_of_le hloLeHi, min_eq_left hhi]
  let s4 := s3.setReg 0 r
  have hE4 : Eval .crew w (.setReg 0 (.reg 5)) s3 s4 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq (WExpr.fits_reg (he5r ▸ hrLt)) (by simp [he5r]) (by funext p; rfl)
  refine ⟨s4, _, _, _, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hEvalL hE4)),
    hmem3, harr3, hsc3, hnx3, by simp [s4], ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases hp with h | h | h | h
    · exact False.elim h
    · exact False.elim h
    · rcases hTl p h with ⟨_, _, hf⟩; exact hf
    · exact False.elim h
  · intro p hp
    rcases hp with h | h | h | h
    · exact False.elim h
    · exact False.elim h
    · rcases hRl p h with hr | ⟨_, _, hres⟩
      · simp at hr
      · exact hres
    · exact False.elim h
  · rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range] at hWl
    simp at hWl; omega
  · rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range] at hDl
    simp at hDl; omega

/-! ### Final root list of `coleList` is a valid `IsStableSortPerm` -/

private theorem nodup_length_le_of_subset {L₁ L₂ : List ℕ} (hnd : L₁.Nodup)
    (hsub : ∀ x ∈ L₁, x ∈ L₂) : L₁.length ≤ L₂.length := by
  induction L₁ generalizing L₂ with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ L₂ := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ t, x ∈ L₂.erase a := fun x hx ↦
      (List.mem_erase_of_ne (fun hEq ↦ hnd.1 (by rwa [← hEq]))).mpr
        (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    rw [List.length_erase_of_mem ha] at hle
    have hpos : 0 < L₂.length := List.length_pos_of_mem ha
    simp; omega

/-- At stage `3 * h`, the root `coleList (coleLt k keys) h 0 (3 * h)` has its first `k` entries
forming a valid `IsStableSortPerm k keys`! -/
theorem coleList_root_isStableSortPerm {k h : ℕ} (hk : k ≤ 2 ^ h) (keys : ℕ → ℕ) :
    let L := coleList (coleLt k keys) h 0 (3 * h)
    L.length = 2 ^ h ∧
    IsStableSortPerm k keys (fun p ↦ L.getD p 0) := by
  set cmp := coleLt k keys
  set L := coleList cmp h 0 (3 * h)
  have hLen : L.length = 2 ^ h := by
    rw [length_coleList, coleListSize_eq_if]
    by_cases hh : h = 0
    · subst hh; simp
    · simp [hh, show ¬ 3 * h ≤ 2 * h by omega, show min h (3 * h - 2 * h) = h by omega]
  have hPw : L.Pairwise (fun a b ↦ cmp a b = true) :=
    pairwise_coleList cmp (fun _ _ _ ↦ coleLt_trans) (coleLt_total k keys) h 0 (3 * h)
  have hMem : ∀ x, x ∈ L ↔ x < 2 ^ h := fun x ↦ by
    simpa using coleList_complete_mem cmp h 0 x
  have hGetLt : ∀ p < k, L.getD p 0 < k := by
    intro p hp
    have hpL : p < L.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpL, Option.getD_some]
    by_contra hge
    set x := L[p]'hpL
    have hrEq : rankOf cmp L x = p :=
      rankOf_getElem cmp (coleLt_irrefl k keys) (fun _ _ _ ↦ coleLt_trans)
        (coleLt_total k keys) hPw hpL
    have hSub : ∀ i < k, i ∈ L.filter (fun a ↦ cmp a x) := fun i hi ↦ by
      rw [List.mem_filter]
      refine ⟨(hMem i).mpr (lt_of_lt_of_le hi hk), ?_⟩
      exact coleLt_of_lt_of_ge hi hge
    have hNodup : (List.range k).Nodup := List.nodup_range
    have hSubList : ∀ i ∈ List.range k, i ∈ L.filter (fun a ↦ cmp a x) := fun i hi ↦
      hSub i (List.mem_range.mp hi)
    have hCard := nodup_length_le_of_subset hNodup hSubList
    rw [List.length_range] at hCard
    change k ≤ rankOf cmp L x at hCard
    omega
  refine ⟨hLen, hGetLt, ?_, ?_, ?_⟩
  · intro i hi
    rcases List.mem_iff_getElem.mp ((hMem i).mpr (lt_of_lt_of_le hi hk)) with ⟨p, hpL, hpEq⟩
    have hpk : p < k := by
      by_contra hge
      have hrEq : rankOf cmp L i = p := by
        rw [← hpEq]
        exact rankOf_getElem cmp (coleLt_irrefl k keys) (fun _ _ _ ↦ coleLt_trans)
          (coleLt_total k keys) hPw hpL
      have hSub : ∀ a ∈ L.filter (fun a ↦ cmp a i), a ∈ List.range k := fun a ha ↦ by
        rw [List.mem_filter] at ha
        rw [List.mem_range]
        by_contra hage
        have hfalse : cmp a i = false := coleLt_of_ge_of_lt hage hi
        rw [hfalse] at ha; exact Bool.false_ne_true ha.2
      have hNodup : (L.filter (fun a ↦ cmp a i)).Nodup :=
        List.Nodup.filter _ (hPw.imp (fun {a b} h hEq ↦ by
          subst hEq; dsimp only [cmp] at h; rw [coleLt_irrefl] at h; cases h))
      have hSub2 : ∀ a ∈ L.filter (fun a ↦ cmp a i), a ∈ (List.range k).erase i := fun a ha ↦ by
        have hne : a ≠ i := fun hEq ↦ by
          rw [List.mem_filter] at ha; subst hEq; dsimp only [cmp] at ha
          rw [coleLt_irrefl] at ha; cases ha.2
        exact (List.mem_erase_of_ne hne).mpr (hSub a ha)
      have hLe2 := nodup_length_le_of_subset hNodup hSub2
      rw [List.length_erase_of_mem (List.mem_range.mpr hi), List.length_range] at hLe2
      change rankOf cmp L i ≤ k - 1 at hLe2
      omega
    exact ⟨p, hpk, by
      dsimp only
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpL]; exact hpEq⟩
  · intro p₁ p₂ hlt hp₂
    have hp₁L : p₁ < L.length := by omega
    have hp₂L : p₂ < L.length := by omega
    have hltVal : cmp (L[p₁]'hp₁L) (L[p₂]'hp₂L) = true :=
      List.pairwise_iff_getElem.mp hPw p₁ p₂ hp₁L hp₂L hlt
    have ha : L[p₁]'hp₁L < k := by
      have := hGetLt p₁ (lt_trans hlt hp₂)
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₁L, Option.getD_some] at this
    have hb : L[p₂]'hp₂L < k := by
      have := hGetLt p₂ hp₂
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₂L, Option.getD_some] at this
    simp only [cmp, coleLt_of_lt_of_lt ha hb, decide_eq_true_eq] at hltVal
    dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₁L, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₂L, Option.getD_some]
    omega
  · intro p₁ p₂ hlt hp₂ hkeq
    have hp₁L : p₁ < L.length := by omega
    have hp₂L : p₂ < L.length := by omega
    have hltVal : cmp (L[p₁]'hp₁L) (L[p₂]'hp₂L) = true :=
      List.pairwise_iff_getElem.mp hPw p₁ p₂ hp₁L hp₂L hlt
    have ha : L[p₁]'hp₁L < k := by
      have := hGetLt p₁ (lt_trans hlt hp₂)
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₁L, Option.getD_some] at this
    have hb : L[p₂]'hp₂L < k := by
      have := hGetLt p₂ hp₂
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₂L, Option.getD_some] at this
    simp only [cmp, coleLt_of_lt_of_lt ha hb, decide_eq_true_eq] at hltVal
    dsimp only at hkeq ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₁L, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₂L, Option.getD_some] at hkeq ⊢
    omega

end Papers.arxiv_2608_08296
