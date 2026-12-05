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

public import Papers.arxiv_2608_08296.LubyColoringMath
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CREW PRAM Bit-Bisection Step for Luby's Deterministic `(deg + 1)`-Coloring

This module implements and verifies the inner CREW PRAM building blocks for a single color-bit
bisection step of Luby's (1993) §4 deterministic sorted `(deg + 1)`-list coloring algorithm:

- `allocFill_step`: state-bundled wrapper around `Eval.allocFill_exists`.
- `lubyBSearchBitProg`: parallel binary search computing `paletteBitSplit` for every vertex in
  `O(n_r * (steps + 1))` work and `O(steps + 1)` depth.
- `lubyBitSplitStepProg`: single uniform `2*H → H` bit-splitting step using `bitPairLinearProg`
  to keep the bilinear edge collision potential bounded with additive drift `≤ m_r`.
-/

public section

namespace Papers.arxiv_2608_08296

/-- State-bundled wrapper around `Eval.allocFill_exists` returning the updated state `s'` and its
allocator/frame equations directly. -/
theorem allocFill_step {mode : PRAMMode} {w arrReg var : ℕ}
    {countExpr valExpr : WExpr} {s : PRAMState}
    (hlen : countExpr.Fits w s.mem s.arrEnv s.env)
    (hinit : ∀ i < countExpr.eval w s.mem s.arrEnv s.env,
      i < 2 ^ w ∧ valExpr.Fits w s.mem s.arrEnv (Function.update s.env var i)) :
    ∃ s' : PRAMState,
      Eval mode w (.allocFill arrReg var countExpr valExpr) s s'
        (countExpr.cost + max 1 (countExpr.eval w s.mem s.arrEnv s.env) * (valExpr.cost + 1))
        (countExpr.cost + valExpr.cost + 1)
        (fun p ↦ countExpr.Reads w s.mem s.arrEnv s.env p ∨
          ∃ i < countExpr.eval w s.mem s.arrEnv s.env,
            valExpr.Reads w s.mem s.arrEnv (Function.update s.env var i) p)
        (fun p ↦ p.1 = s.nextArr :: s.scope ∧ p.2 < countExpr.eval w s.mem s.arrEnv s.env) ∧
      s'.scope = s.scope ∧ s'.nextArr = s.nextArr + 1 ∧
      s'.arrEnv arrReg = s.nextArr :: s.scope ∧
      (∀ r, r ≠ arrReg → s'.arrEnv r = s.arrEnv r) ∧
      s'.env = s.env ∧
      (∀ i < countExpr.eval w s.mem s.arrEnv s.env,
        s'.mem (s.nextArr :: s.scope) i =
          valExpr.eval w s.mem s.arrEnv (Function.update s.env var i)) ∧
      (∀ aid j, aid ≠ s.nextArr :: s.scope → s'.mem aid j = s.mem aid j) ∧
      True ∧ True := by
  rcases Eval.allocFill_exists (mode := mode) (w := w) (dstArr := arrReg) (var := var)
      (lenExpr := countExpr) (initExpr := valExpr) (s := s) hlen hinit with ⟨m', hE, hW, hO⟩
  exact ⟨{ s with
      mem := m'
      arrEnv := Function.update s.arrEnv arrReg (s.nextArr :: s.scope)
      nextArr := s.nextArr + 1 },
    hE, rfl, rfl, Function.update_self .., fun r hr ↦ Function.update_of_ne hr .., rfl, hW,
    fun aid j hne ↦ hO aid j (Or.inl hne), trivial, trivial⟩

/-! ### Parallel Binary Search for `paletteBitSplit` -/

private def bsMidExpr : WExpr :=
  .div (.add (.load 3 (.reg 15)) (.load 4 (.reg 15))) (.const 2)

private def bsBitExpr : WExpr :=
  .mod (.div (.load 0 bsMidExpr) (.reg 1)) (.const 2)

private def lubyBSearchIterProg : PRAMProg :=
  .seq (.allocFill 5 15 (.reg 0)
    (.ite (.lt (.load 3 (.reg 15)) (.load 4 (.reg 15)))
      (.ite (.eq bsBitExpr (.const 0)) (.add bsMidExpr (.const 1)) (.load 3 (.reg 15)))
      (.load 3 (.reg 15)))) <|
  .seq (.allocFill 6 15 (.reg 0)
    (.ite (.lt (.load 3 (.reg 15)) (.load 4 (.reg 15)))
      (.ite (.eq bsBitExpr (.const 0)) (.load 4 (.reg 15)) bsMidExpr)
      (.load 4 (.reg 15)))) <|
  .seq (.copyArrReg 3 5) <|
  .copyArrReg 4 6

/-- Parallel CREW binary search computing `mid[v] = paletteBitSplit (mem palData) (lo[v]) (hi[v]) b`
for all `v < n_r`.
Inputs: `env 0 = n_r`, `env 1 = 2 ^ b`, `env 2 = steps`, `arr 0 = palData`, `arr 1 = lo`,
`arr 2 = hi`. Output: fresh `arr 0 = mid`. -/
def lubyBSearchBitProg : PRAMProg :=
  .seq (.allocFill 3 15 (.reg 0) (.load 1 (.reg 15))) <|
  .seq (.allocFill 4 15 (.reg 0) (.load 2 (.reg 15))) <|
  .seq (.forLoop 7 (.reg 2) lubyBSearchIterProg) <|
  .copyArrReg 0 3

/-- Exact specification of `lubyBSearchBitProg` on a CREW PRAM. -/
theorem eval_lubyBSearchBitProg {w n_r b steps totalPal : ℕ} {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 8 * (n_r + totalPal + steps + 2 ^ b + 2) < 2 ^ w)
    (he0 : s.env 0 = n_r) (he1 : s.env 1 = 2 ^ b) (he2 : s.env 2 = steps)
    (hFresh : ∀ r ∈ [0, 1, 2], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hSlice : ∀ v < n_r,
      s.mem (s.arrEnv 1) v ≤ s.mem (s.arrEnv 2) v ∧
      s.mem (s.arrEnv 2) v ≤ totalPal ∧
      s.mem (s.arrEnv 2) v - s.mem (s.arrEnv 1) v < 2 ^ steps)
    (hPalFit : ∀ i < totalPal, s.mem (s.arrEnv 0) i < 2 ^ w)
    (hInc : ∀ v < n_r, ∀ i j,
      s.mem (s.arrEnv 1) v ≤ i → i < j → j < s.mem (s.arrEnv 2) v →
      s.mem (s.arrEnv 0) i < s.mem (s.arrEnv 0) j)
    (hPref : ∀ v < n_r, ∃ pref, ∀ i,
      s.mem (s.arrEnv 1) v ≤ i → i < s.mem (s.arrEnv 2) v →
      s.mem (s.arrEnv 0) i / 2 ^ (b + 1) = pref) :
    ∃ s' W D R T,
      Eval .crew w lubyBSearchBitProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ v < n_r, s'.mem (s'.arrEnv 0) v =
        paletteBitSplit (s.mem (s.arrEnv 0)) (s.mem (s.arrEnv 1) v) (s.mem (s.arrEnv 2) v) b) ∧
      W ≤ 120 * (steps + 1) * (n_r + 1) ∧
      D ≤ 120 * (steps + 1) := by
  have hPowPos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hMidSpec : ∀ v < n_r,
      let lo := s.mem (s.arrEnv 1) v
      let hi := s.mem (s.arrEnv 2) v
      let mid := paletteBitSplit (s.mem (s.arrEnv 0)) lo hi b
      lo ≤ mid ∧ mid ≤ hi ∧
      (∀ i, lo ≤ i → i < mid → (s.mem (s.arrEnv 0) i / 2 ^ b) % 2 = 0) ∧
      (∀ i, mid ≤ i → i < hi → (s.mem (s.arrEnv 0) i / 2 ^ b) % 2 = 1) := fun v hv ↦ by
    rcases hPref v hv with ⟨pref, hp⟩
    have hsp := paletteBitSplit_spec (hSlice v hv).1 (hInc v hv) hp
    exact ⟨hsp.1, hsp.2.1, fun i a b ↦ (hsp.2.2.1 i a b).1, fun i a b ↦ (hsp.2.2.2 i a b).1⟩
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 3) (var := 15)
      (countExpr := .reg 0) (valExpr := .load 1 (.reg 15)) (s := s)
      (WExpr.fits_reg (by rw [he0]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [he0] using hv
        refine ⟨by omega, WExpr.fits_load (WExpr.fits_reg (by simp; omega)) (by
          simp only [WExpr.eval_reg, Function.update_self]; have := hSlice v hvn; omega)⟩) with
    ⟨s1, hE1, hs1Sc, hs1Nx, hs1A3, hs1AOth, hs1E, hs1W, hs1O, _, _⟩
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 4) (var := 15)
      (countExpr := .reg 0) (valExpr := .load 2 (.reg 15)) (s := s1)
      (WExpr.fits_reg (by rw [hs1E, he0]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs1E, he0] using hv
        have ha2 : s1.arrEnv 2 = s.arrEnv 2 := hs1AOth 2 (by omega)
        have hm2 : s1.mem (s.arrEnv 2) v = s.mem (s.arrEnv 2) v :=
          hs1O (s.arrEnv 2) v (AllocUnder.ne_of_not (hFresh 2 (by decide)) (AllocUnder.self _ _))
        refine ⟨by omega, WExpr.fits_load (WExpr.fits_reg (by simp; omega)) (by
          simp only [WExpr.eval_reg, Function.update_self, ha2, hm2]
          have := hSlice v hvn; omega)⟩) with
    ⟨s2, hE2, hs2Sc, hs2Nx, hs2A4, hs2AOth, hs2E, hs2W, hs2O, _, _⟩
  have hs2Pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s2.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs2O aid j (AllocUnder.ne_of_not hNA (hs1Sc ▸ AllocUnder.mono (by omega)
        (AllocUnder.self _ _)))).trans
        (hs1O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _)))
  let Inv : ℕ → PRAMState → Prop := fun k st ↦
    st.scope = s.scope ∧ s.nextArr + 2 ≤ st.nextArr ∧
    st.env 0 = n_r ∧ st.env 1 = 2 ^ b ∧ st.env 2 = steps ∧
    st.arrEnv 0 = s.arrEnv 0 ∧
    AllocUnder s.scope s.nextArr (st.arrEnv 3) ∧
    ¬ AllocUnder st.scope st.nextArr (st.arrEnv 3) ∧
    ¬ AllocUnder st.scope st.nextArr (st.arrEnv 4) ∧
    (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → st.mem aid j = s.mem aid j) ∧
    (∀ v < n_r,
      let lo := s.mem (s.arrEnv 1) v
      let hi := s.mem (s.arrEnv 2) v
      let mid := paletteBitSplit (s.mem (s.arrEnv 0)) lo hi b
      lo ≤ st.mem (st.arrEnv 3) v ∧ st.mem (st.arrEnv 3) v ≤ mid ∧
      mid ≤ st.mem (st.arrEnv 4) v ∧ st.mem (st.arrEnv 4) v ≤ hi ∧
      2 ^ k * (st.mem (st.arrEnv 4) v - st.mem (st.arrEnv 3) v) ≤ hi - lo)
  have hInv0 : Inv 0 s2 := by
    have ha3 : s2.arrEnv 3 = s.nextArr :: s.scope := (hs2AOth 3 (by omega)).trans hs1A3
    have ha4 : s2.arrEnv 4 = (s.nextArr + 1) :: s.scope := by
      rw [hs2A4, hs1Sc, hs1Nx]
    refine ⟨hs2Sc.trans hs1Sc, by omega, by rw [hs2E, hs1E, he0],
      by rw [hs2E, hs1E, he1], by rw [hs2E, hs1E, he2],
      (hs2AOth 0 (by omega)).trans (hs1AOth 0 (by omega)),
      by rw [ha3]; exact AllocUnder.self _ _,
      by rw [hs2Sc, hs1Sc, hs2Nx, hs1Nx, ha3]; exact not_allocUnder_cons_of_lt (by omega),
      by rw [hs2Sc, hs1Sc, hs2Nx, hs1Nx, ha4]; exact not_allocUnder_cons_of_lt (by omega),
      hs2Pres, fun v hv ↦ ?_⟩
    have hm3 : s2.mem (s2.arrEnv 3) v = s.mem (s.arrEnv 1) v := by
      rw [ha3, hs2O _ v (AllocUnder.ne_of_not (by
        rw [hs1Sc, hs1Nx]; exact not_allocUnder_cons_of_lt (by omega)) (AllocUnder.self _ _))]
      have hw1 := hs1W v (by simpa [he0] using hv)
      simpa [Function.update_self] using hw1
    have hm4 : s2.mem (s2.arrEnv 4) v = s.mem (s.arrEnv 2) v := by
      rw [hs2A4]
      have hw2 := hs2W v (by simpa [hs1E, he0] using hv)
      have ha2 : s1.arrEnv 2 = s.arrEnv 2 := hs1AOth 2 (by omega)
      have hm2 : s1.mem (s.arrEnv 2) v = s.mem (s.arrEnv 2) v :=
        hs1O _ v (AllocUnder.ne_of_not (hFresh 2 (by decide)) (AllocUnder.self _ _))
      simpa [Function.update_self, ha2, hm2] using hw2
    rw [hm3, hm4]
    have hms := hMidSpec v hv
    exact ⟨le_refl _, hms.1, hms.2.1, le_refl _, by simp⟩
  rcases Eval.forLoop_of_inv (mode := .crew) (w := w) (var := 7) (countExpr := .reg 2)
      (body := lubyBSearchIterProg) (s := s2)
      (WExpr.fits_reg (by rw [hs2E, hs1E, he2]; omega))
      Inv (fun _ ↦ 95 * (n_r + 1)) (fun _ ↦ 95) (fun _ _ ↦ True) (fun _ _ ↦ True) hInv0
      (fun k hk st hI ↦ by
        have hkLt : k < steps := by simpa [hs2E, hs1E, he2] using hk
        rcases hI with ⟨hSc, hNx, hE0, hE1, hE2, hA0, hAu3, hNA3, hNA4, hPres, hBnd⟩
        let st0 := st.setReg 7 k
        have hst0E0 : st0.env 0 = n_r := by simp [st0, hE0]
        have hst0E1 : st0.env 1 = 2 ^ b := by simp [st0, hE1]
        have hst0E2 : st0.env 2 = steps := by simp [st0, hE2]
        have hMidFit : ∀ v < n_r,
            bsMidExpr.Fits w st0.mem st0.arrEnv (Function.update st0.env 15 v) ∧
            bsMidExpr.eval w st0.mem st0.arrEnv (Function.update st0.env 15 v) =
              (st.mem (st.arrEnv 3) v + st.mem (st.arrEnv 4) v) / 2 := fun v hv ↦ by
          have hb := hBnd v hv; have hs := hSlice v hv
          refine ⟨WExpr.fits_div
            (WExpr.fits_add
              (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
                (by simp only [WExpr.eval_reg, Function.update_self]
                    change st.mem (st.arrEnv 3) v < 2 ^ w; omega))
              (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
                (by simp only [WExpr.eval_reg, Function.update_self]
                    change st.mem (st.arrEnv 4) v < 2 ^ w; omega))
              (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self]
                  change st.mem (st.arrEnv 3) v + st.mem (st.arrEnv 4) v < 2 ^ w; omega))
            (WExpr.fits_const (c := 2) (by omega)) (by simp),
            by simp [bsMidExpr, st0]⟩
        have hBitFit : ∀ v < n_r,
            st.mem (st.arrEnv 3) v < st.mem (st.arrEnv 4) v →
            bsBitExpr.Fits w st0.mem st0.arrEnv (Function.update st0.env 15 v) ∧
            bsBitExpr.eval w st0.mem st0.arrEnv (Function.update st0.env 15 v) =
              (s.mem (s.arrEnv 0)
                ((st.mem (st.arrEnv 3) v + st.mem (st.arrEnv 4) v) / 2) / 2 ^ b) % 2 :=
          fun v hv hlt ↦ by
            rcases hMidFit v hv with ⟨hmF, hmE⟩
            have hb := hBnd v hv; have hs := hSlice v hv
            have hmLt : (st.mem (st.arrEnv 3) v + st.mem (st.arrEnv 4) v) / 2 < totalPal := by
              omega
            have hPalEq : st0.mem (st0.arrEnv 0)
                ((st.mem (st.arrEnv 3) v + st.mem (st.arrEnv 4) v) / 2) =
                s.mem (s.arrEnv 0) ((st.mem (st.arrEnv 3) v + st.mem (st.arrEnv 4) v) / 2) := by
              change st.mem (st.arrEnv 0) _ = _; rw [hA0]; exact hPres _ _ (hFresh 0 (by decide))
            have hLoadF : (WExpr.load 0 bsMidExpr).Fits w st0.mem st0.arrEnv
                (Function.update st0.env 15 v) :=
              WExpr.fits_load hmF (by rw [hmE, hPalEq]; exact hPalFit _ hmLt)
            have hDivF : (WExpr.div (.load 0 bsMidExpr) (.reg 1)).Fits w st0.mem st0.arrEnv
                (Function.update st0.env 15 v) :=
              WExpr.fits_div hLoadF (WExpr.fits_reg (by simp [hst0E1]; omega))
                (by simp [hst0E1])
            refine ⟨WExpr.fits_mod hDivF (WExpr.fits_const (c := 2) (by omega))
              (by simp), ?_⟩
            simp only [bsBitExpr, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load,
                WExpr.eval_binop, WordBinOp.eval_mod, WordBinOp.eval_div, hmE, hPalEq,
                Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), hst0E1]
        have hL34Fit : ∀ v < n_r,
            (WExpr.load 3 (.reg 15)).Fits w st0.mem st0.arrEnv (Function.update st0.env 15 v) ∧
            (WExpr.load 4 (.reg 15)).Fits w st0.mem st0.arrEnv (Function.update st0.env 15 v) :=
          fun v hv ↦ by
            have hb := hBnd v hv; have hs := hSlice v hv
            exact ⟨WExpr.fits_load (WExpr.fits_reg (by simp; omega))
                (by simp only [WExpr.eval_reg, Function.update_self]
                    change st.mem (st.arrEnv 3) v < 2 ^ w; omega),
              WExpr.fits_load (WExpr.fits_reg (by simp; omega))
                (by simp only [WExpr.eval_reg, Function.update_self]
                    change st.mem (st.arrEnv 4) v < 2 ^ w; omega)⟩
        rcases allocFill_step (mode := .crew) (w := w) (arrReg := 5) (var := 15)
            (countExpr := .reg 0)
            (valExpr := .ite (.lt (.load 3 (.reg 15)) (.load 4 (.reg 15)))
              (.ite (.eq bsBitExpr (.const 0)) (.add bsMidExpr (.const 1)) (.load 3 (.reg 15)))
              (.load 3 (.reg 15))) (s := st0)
            (WExpr.fits_reg (by rw [hst0E0]; omega))
            (fun v hv ↦ by
              have hvn : v < n_r := by simpa [hst0E0] using hv
              have hb := hBnd v hvn; have hs := hSlice v hvn
              rcases hL34Fit v hvn with ⟨hL3F, hL4F⟩
              refine ⟨by omega,
                WExpr.fits_ite (WExpr.fits_lt (by omega) hL3F hL4F) ?_ (fun _ ↦ hL3F)⟩
              intro hCond
              have hlt : st.mem (st.arrEnv 3) v < st.mem (st.arrEnv 4) v := by
                simpa [st0] using hCond
              rcases hBitFit v hvn hlt with ⟨hbF, _⟩
              rcases hMidFit v hvn with ⟨hmF, hmE⟩
              exact WExpr.fits_ite
                (WExpr.fits_eq (by omega) hbF (WExpr.fits_const (c := 0) (by omega)))
                (fun _ ↦ WExpr.fits_add hmF (WExpr.fits_const (c := 1) (by omega))
                  (by rw [hmE]; simp; omega))
                (fun _ ↦ hL3F)) with
          ⟨st1, hEs1, hst1Sc, hst1Nx, hst1A5, hst1AOth, hst1E, hst1W, hst1O, _, _⟩
        simp only [st0, PRAMState.setReg_mem, PRAMState.setReg_arrEnv, PRAMState.setReg_scope,
            PRAMState.setReg_nextArr] at hst1Sc hst1Nx hst1A5 hst1AOth hst1O
        have hst1M : ∀ r ∈ [0, 3, 4], ∀ j, st1.mem (st1.arrEnv r) j = st.mem (st.arrEnv r) j := by
          intro r hr j
          have ha : st1.arrEnv r = st.arrEnv r := hst1AOth r (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl <;> omega)
          rw [ha]
          have hNA : ¬ AllocUnder st.scope st.nextArr (st.arrEnv r) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · rw [hA0]
              exact fun hA ↦ hFresh 0 (by decide) (AllocUnder.mono (by omega) (hSc ▸ hA))
            · exact hNA3
            · exact hNA4
          exact hst1O _ j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
        have hst1MidFit : ∀ v < n_r,
            bsMidExpr.Fits w st1.mem st1.arrEnv (Function.update st1.env 15 v) ∧
            bsMidExpr.eval w st1.mem st1.arrEnv (Function.update st1.env 15 v) =
              (st.mem (st.arrEnv 3) v + st.mem (st.arrEnv 4) v) / 2 := fun v hv ↦ by
          have hb := hBnd v hv; have hs := hSlice v hv
          have hm3 := hst1M 3 (by decide) v; have hm4 := hst1M 4 (by decide) v
          refine ⟨WExpr.fits_div
            (WExpr.fits_add
              (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
                (by simp [hm3]; omega))
              (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
                (by simp [hm4]; omega))
              (by simp [hm3, hm4]; omega))
            (WExpr.fits_const (c := 2) (by omega)) (by simp),
            by simp [bsMidExpr, hm3, hm4]⟩
        rcases allocFill_step (mode := .crew) (w := w) (arrReg := 6) (var := 15)
            (countExpr := .reg 0)
            (valExpr := .ite (.lt (.load 3 (.reg 15)) (.load 4 (.reg 15)))
              (.ite (.eq bsBitExpr (.const 0)) (.load 4 (.reg 15)) bsMidExpr)
              (.load 4 (.reg 15))) (s := st1)
            (WExpr.fits_reg (by rw [hst1E, hst0E0]; omega))
            (fun v hv ↦ by
              have hvn : v < n_r := by simpa [hst1E, hst0E0] using hv
              have hb := hBnd v hvn; have hs := hSlice v hvn
              have hm3 := hst1M 3 (by decide) v; have hm4 := hst1M 4 (by decide) v
              have hL3F : (WExpr.load 3 (.reg 15)).Fits w st1.mem st1.arrEnv
                  (Function.update st1.env 15 v) :=
                WExpr.fits_load (WExpr.fits_reg (by simp; omega))
                  (by simp [hm3]; omega)
              have hL4F : (WExpr.load 4 (.reg 15)).Fits w st1.mem st1.arrEnv
                  (Function.update st1.env 15 v) :=
                WExpr.fits_load (WExpr.fits_reg (by simp; omega))
                  (by simp [hm4]; omega)
              refine ⟨by omega,
                WExpr.fits_ite (WExpr.fits_lt (by omega) hL3F hL4F) ?_ (fun _ ↦ hL4F)⟩
              intro hCond
              have hlt : st.mem (st.arrEnv 3) v < st.mem (st.arrEnv 4) v := by
                simpa [hm3, hm4] using hCond
              rcases hst1MidFit v hvn with ⟨hmF, hmE⟩
              have hmLt : (st.mem (st.arrEnv 3) v + st.mem (st.arrEnv 4) v) / 2 < totalPal := by
                omega
              have hPalEq : st1.mem (st1.arrEnv 0)
                  ((st.mem (st.arrEnv 3) v + st.mem (st.arrEnv 4) v) / 2) =
                  s.mem (s.arrEnv 0) ((st.mem (st.arrEnv 3) v + st.mem (st.arrEnv 4) v) / 2) := by
                rw [hst1M 0 (by decide), hA0]; exact hPres _ _ (hFresh 0 (by decide))
              have hLoadF := WExpr.fits_load hmF (by rw [hmE, hPalEq]; exact hPalFit _ hmLt)
              have hDivF := WExpr.fits_div hLoadF
                (WExpr.fits_reg (by
                  rw [Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), hst1E, hst0E1]; omega))
                (by
                  simp only [WExpr.eval_reg, Function.update_of_ne (by decide : (1 : ℕ) ≠ 15),
                      hst1E, hst0E1]
                  exact Nat.ne_of_gt hPowPos)
              have hbF := WExpr.fits_mod hDivF (WExpr.fits_const (c := 2) (by omega))
                (by simp)
              exact WExpr.fits_ite
                (WExpr.fits_eq (by omega) hbF (WExpr.fits_const (c := 0) (by omega)))
                (fun _ ↦ hL4F) (fun _ ↦ hmF)) with
          ⟨st2, hEs2, hst2Sc, hst2Nx, hst2A6, hst2AOth, hst2E, hst2W, hst2O, _, _⟩
        let st3 := st2.setArr 3 (st2.arrEnv 5)
        have hEs3 : Eval .crew w (.copyArrReg 3 5) st2 st3 1 1
            (fun _ ↦ False) (fun _ ↦ False) :=
          Eval.copyArrReg 3 5 st2
        let st4 := st3.setArr 4 (st3.arrEnv 6)
        have hEs4 : Eval .crew w (.copyArrReg 4 6) st3 st4 1 1
            (fun _ ↦ False) (fun _ ↦ False) :=
          Eval.copyArrReg 4 6 st3
        have hst4A3 : st4.arrEnv 3 = st.nextArr :: st.scope := by
          change st2.arrEnv 5 = _; rw [hst2AOth 5 (by omega), hst1A5]
        have hst4A4 : st4.arrEnv 4 = (st.nextArr + 1) :: st.scope := by
          change st2.arrEnv 6 = _; rw [hst2A6, hst1Sc, hst1Nx]
        have hst4Pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → st4.mem aid j = s.mem aid j :=
          fun aid j hNA ↦
            (hst2O aid j (AllocUnder.ne_of_not hNA (by
              rw [hst1Sc, hSc]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _)))).trans
              ((hst1O aid j (AllocUnder.ne_of_not hNA (by
                rw [hSc]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _)))).trans
                (hPres aid j hNA))
        refine ⟨by omega, st4, _, _, _, _,
          Eval.seq hEs1 (Eval.seq hEs2 (Eval.seq hEs3 hEs4)),
          ⟨hst2Sc.trans (hst1Sc.trans hSc), by change s.nextArr + 2 ≤ st2.nextArr; omega,
            by change st2.env 0 = n_r; rw [hst2E, hst1E, hst0E0],
            by change st2.env 1 = 2 ^ b; rw [hst2E, hst1E, hst0E1],
            by change st2.env 2 = steps; rw [hst2E, hst1E, hst0E2],
            by change st2.arrEnv 0 = s.arrEnv 0
               rw [hst2AOth 0 (by omega), hst1AOth 0 (by omega), hA0],
            by rw [hst4A3, hSc]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _),
            by rw [hst4A3]; change ¬ AllocUnder st2.scope st2.nextArr _
               rw [hst2Sc, hst1Sc, hst2Nx, hst1Nx]
               exact not_allocUnder_cons_of_lt (by omega),
            by rw [hst4A4]; change ¬ AllocUnder st2.scope st2.nextArr _
               rw [hst2Sc, hst1Sc, hst2Nx, hst1Nx]
               exact not_allocUnder_cons_of_lt (by omega),
            hst4Pres, fun v hv ↦ ?_⟩,
          ?_, ?_, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
        · have hb := hBnd v hv; have hms := hMidSpec v hv
          have hStep := bsearch_bit_step ⟨hms.1, hms.2.1⟩ hms.2.2.1 hms.2.2.2
            hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
          have hm3 : st4.mem (st4.arrEnv 3) v =
              if st.mem (st.arrEnv 3) v < st.mem (st.arrEnv 4) v then
                if (s.mem (s.arrEnv 0) ((st.mem (st.arrEnv 3) v + st.mem (st.arrEnv 4) v) / 2) /
                    2 ^ b) % 2 = 0 then
                  (st.mem (st.arrEnv 3) v + st.mem (st.arrEnv 4) v) / 2 + 1
                else st.mem (st.arrEnv 3) v
              else st.mem (st.arrEnv 3) v := by
            rw [hst4A3]
            change st2.mem (st.nextArr :: st.scope) v = _
            rw [hst2O _ v (AllocUnder.ne_of_not (by
              rw [hst1Sc, hst1Nx]; exact not_allocUnder_cons_of_lt (by omega))
              (AllocUnder.self _ _))]
            have hw1 := hst1W v (by simpa [hst0E0] using hv)
            simp only [st0, PRAMState.setReg_mem, PRAMState.setReg_env, PRAMState.setReg_arrEnv,
                PRAMState.setReg_scope, PRAMState.setReg_nextArr] at hw1
            rw [hw1]
            by_cases hlt : st.mem (st.arrEnv 3) v < st.mem (st.arrEnv 4) v
            · have hmE := (hMidFit v hv).2; have hbE := (hBitFit v hv hlt).2
              simp only [st0, PRAMState.setReg_mem, PRAMState.setReg_env,
                  PRAMState.setReg_arrEnv] at hmE hbE
              simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
                  WExpr.eval_ite, WordBinOp.eval_lt, WordBinOp.eval_eq, WordBinOp.eval_add,
                  Function.update_self, hlt, ite_true]
              change (if (if bsBitExpr.eval w st.mem st.arrEnv
                  (Function.update (Function.update st.env 7 k) 15 v) = 0 then 1 else 0) ≠ 0 then
                bsMidExpr.eval w st.mem st.arrEnv
                  (Function.update (Function.update st.env 7 k) 15 v) + 1
                else st.mem (st.arrEnv 3) v) = _
              rw [hbE, hmE]
              by_cases h0 : s.mem (s.arrEnv 0)
                  ((st.mem (st.arrEnv 3) v + st.mem (st.arrEnv 4) v) / 2) / 2 ^ b % 2 = 0 <;>
                simp [h0]
            · simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WExpr.eval_ite,
                WordBinOp.eval_lt, Function.update_self, hlt, ↓reduceIte, ne_self_iff_false]
          have hm4 : st4.mem (st4.arrEnv 4) v =
              if st.mem (st.arrEnv 3) v < st.mem (st.arrEnv 4) v then
                if (s.mem (s.arrEnv 0) ((st.mem (st.arrEnv 3) v + st.mem (st.arrEnv 4) v) / 2) /
                    2 ^ b) % 2 = 0 then
                  st.mem (st.arrEnv 4) v
                else (st.mem (st.arrEnv 3) v + st.mem (st.arrEnv 4) v) / 2
              else st.mem (st.arrEnv 4) v := by
            rw [hst4A4]
            change st2.mem ((st.nextArr + 1) :: st.scope) v = _
            have hEqA6 : st1.nextArr :: st1.scope = (st.nextArr + 1) :: st.scope := by
              rw [hst1Sc, hst1Nx]
            rw [← hEqA6, hst2W v (by simpa [hst1E, hst0E0] using hv)]
            have hm3' := hst1M 3 (by decide) v; have hm4' := hst1M 4 (by decide) v
            by_cases hlt : st.mem (st.arrEnv 3) v < st.mem (st.arrEnv 4) v
            · have hmE := (hst1MidFit v hv).2
              have hPalEq : st1.mem (st1.arrEnv 0)
                  ((st.mem (st.arrEnv 3) v + st.mem (st.arrEnv 4) v) / 2) =
                  s.mem (s.arrEnv 0) ((st.mem (st.arrEnv 3) v + st.mem (st.arrEnv 4) v) / 2) := by
                rw [hst1M 0 (by decide), hA0]; exact hPres _ _ (hFresh 0 (by decide))
              have hbE1 : bsBitExpr.eval w st1.mem st1.arrEnv (Function.update st1.env 15 v) =
                  s.mem (s.arrEnv 0)
                    ((st.mem (st.arrEnv 3) v + st.mem (st.arrEnv 4) v) / 2) / 2 ^ b % 2 := by
                change (st1.mem (st1.arrEnv 0)
                    (bsMidExpr.eval w st1.mem st1.arrEnv (Function.update st1.env 15 v)) /
                    Function.update st1.env 15 v 1) % 2 = _
                rw [hmE, hPalEq, Function.update_of_ne (by decide : (1 : ℕ) ≠ 15), hst1E, hst0E1]
              have hLtE1 : (WExpr.lt (.load 3 (.reg 15)) (.load 4 (.reg 15))).eval w
                  st1.mem st1.arrEnv (Function.update st1.env 15 v) = 1 := by
                simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_lt,
                    Function.update_self, hm3', hm4', hlt, ↓reduceIte]
              change (if (WExpr.lt (.load 3 (.reg 15)) (.load 4 (.reg 15))).eval w
                    st1.mem st1.arrEnv (Function.update st1.env 15 v) ≠ 0 then
                  if (if bsBitExpr.eval w st1.mem st1.arrEnv (Function.update st1.env 15 v) = 0
                      then 1 else 0) ≠ 0 then
                    st1.mem (st1.arrEnv 4) v
                  else bsMidExpr.eval w st1.mem st1.arrEnv (Function.update st1.env 15 v)
                else st1.mem (st1.arrEnv 4) v) = _
              simp only [hLtE1, hbE1, hmE, hm4']
              by_cases h0 : s.mem (s.arrEnv 0)
                  ((st.mem (st.arrEnv 3) v + st.mem (st.arrEnv 4) v) / 2) / 2 ^ b % 2 = 0 <;>
                simp [hlt, h0]
            · simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WExpr.eval_ite,
                WordBinOp.eval_lt, Function.update_self, hm3', hm4', hlt, ↓reduceIte,
                ne_self_iff_false]
          rw [hm3, hm4]
          refine ⟨hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, ?_⟩
          calc 2 ^ (k + 1) * _
              = 2 ^ k * (2 * _) := by rw [pow_succ]; ring
            _ ≤ 2 ^ k * (st.mem (st.arrEnv 4) v - st.mem (st.arrEnv 3) v) :=
                Nat.mul_le_mul_left _ hStep.2.2.2.2
            _ ≤ s.mem (s.arrEnv 2) v - s.mem (s.arrEnv 1) v := hb.2.2.2.2
        · have hCnt0 : (WExpr.reg 0).eval w st0.mem st0.arrEnv st0.env = n_r := hst0E0
          have hCnt1 : (WExpr.reg 0).eval w st1.mem st1.arrEnv st1.env = n_r :=
            hst1E.symm ▸ hst0E0
          rw [hCnt0, hCnt1]
          simp only [bsBitExpr, bsMidExpr, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load,
              WExpr.cost_binop, WExpr.cost_ite]
          omega
        · simp only [bsBitExpr, bsMidExpr, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load,
            WExpr.cost_binop, WExpr.cost_ite]
          omega) with ⟨s3, W3, D3, R3, T3, hE3, hInv3, hW3, hD3, _, _⟩
  have hCnt3 : (WExpr.reg 2).eval w s2.mem s2.arrEnv s2.env = steps := by
    rw [WExpr.eval_reg, hs2E, hs1E, he2]
  rw [hCnt3] at hInv3 hW3 hD3
  rcases hInv3 with ⟨hs3Sc, hs3Nx, _, _, _, _, hs3Au3, _, _, hs3Pres, hs3Bnd⟩
  let s4 := s3.setArr 0 (s3.arrEnv 3)
  have hE4 : Eval .crew w (.copyArrReg 0 3) s3 s4 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 3 s3
  refine ⟨s4, _, _, _, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 hE4)),
    hs3Sc, by change s.nextArr < s3.nextArr; omega, hs3Au3, hs3Pres, fun v hv ↦ ?_, ?_, ?_⟩
  · have hb := hs3Bnd v hv; have hs := hSlice v hv
    exact (bsearch_converges hb.2.1 hb.2.2.1 (lt_of_le_of_lt hb.2.2.2.2 hs.2.2)).1
  · have hS1 : ∑ _i ∈ Finset.range steps, (95 * (n_r + 1)) = steps * (95 * (n_r + 1)) := by simp
    rw [hS1] at hW3
    have hL1 : (WExpr.reg 0).eval w s.mem s.arrEnv s.env = n_r := he0
    have hL2 : (WExpr.reg 0).eval w s1.mem s1.arrEnv s1.env = n_r := hs1E.symm ▸ he0
    rw [hL1, hL2]
    simp only [WExpr.cost_reg, WExpr.cost_load] at hW3 ⊢
    have hDist : 120 * (steps + 1) * (n_r + 1) =
        120 * steps * (n_r + 1) + 120 * (n_r + 1) := by ring
    have h95 : steps * (95 * (n_r + 1)) ≤ 120 * steps * (n_r + 1) := by
      have : steps * (95 * (n_r + 1)) = 95 * (steps * (n_r + 1)) := by ring
      have : 120 * steps * (n_r + 1) = 120 * (steps * (n_r + 1)) := by ring
      omega
    omega
  · have hS1 : ∑ _i ∈ Finset.range steps, (95 : ℕ) = 95 * steps := by simp [mul_comm]
    rw [hS1] at hD3
    simp at hD3 ⊢
    omega

/-! ### Single Uniform Bit-Splitting Step (`2 * H → H`) via `bitPairLinearProg` -/

/-- Expression for complemented ceiling cost `Wmax - ⌈(a_u * a_v * W0 + c_u * c_v * W1) / H^2⌉`
reading from precomputed arrays `(arr 5..8)` (`a0, a1, c0, c1`), `(arr 0..3)` (`edgeU, edgeV,
W0, W1`), and registers `reg 3 = Wmax`, `reg 4 = H * H`, `reg 5 = H * H - 1`. -/
private def splitCostExpr (auReg avReg cuReg cvReg : ℕ) : WExpr :=
  let u := WExpr.load 0 (.reg 15)
  let v := WExpr.load 1 (.reg 15)
  let t0 := WExpr.mul (WExpr.mul (.load auReg u) (.load avReg v)) (.load 2 (.reg 15))
  let t1 := WExpr.mul (WExpr.mul (.load cuReg u) (.load cvReg v)) (.load 3 (.reg 15))
  let c := WExpr.div (.add (.add t0 t1) (.reg 5)) (.reg 4)
  .sub (.reg 3) c

/-- Single uniform bit-splitting step (`2 * H → H`) using `bitPairLinearProg`.
Inputs: `env 0 = n_r`, `env 1 = m_r`, `env 2 = H` (`0 < H`), `env 3 = Wmax`,
`arr 0 = edgeU`, `arr 1 = edgeV`, `arr 2 = W0`, `arr 3 = W1`, `arr 4 = alpha`.
Output: fresh `arr 0 = alphaNew`. -/
def lubyBitSplitStepProg : PRAMProg :=
  .seq (.setReg 4 (.mul (.reg 2) (.reg 2))) <|
  .seq (.setReg 5 (.sub (.reg 4) (.const 1))) <|
  .seq (.allocFill 5 15 (.reg 0)
    (.ite (.lt (.load 4 (.reg 15)) (.reg 2)) (.load 4 (.reg 15)) (.reg 2))) <|
  .seq (.allocFill 6 15 (.reg 0) (.sub (.load 4 (.reg 15)) (.load 5 (.reg 15)))) <|
  .seq (.allocFill 7 15 (.reg 0) (.sub (.reg 2) (.load 5 (.reg 15)))) <|
  .seq (.allocFill 8 15 (.reg 0) (.sub (.reg 2) (.load 6 (.reg 15)))) <|
  .seq (.allocFill 9 15 (.reg 1) (splitCostExpr 5 5 7 7)) <|
  .seq (.allocFill 10 15 (.reg 1) (splitCostExpr 5 6 7 8)) <|
  .seq (.allocFill 11 15 (.reg 1) (splitCostExpr 6 5 8 7)) <|
  .seq (.allocFill 12 15 (.reg 1) (splitCostExpr 6 6 8 8)) <|
  .seq (.call [.reg 0, .reg 1] [0, 1, 9, 10, 11, 12] [] [13] bitPairLinearProg) <|
  .allocFill 0 15 (.reg 0)
    (.ite (.load 13 (.reg 15)) (.load 6 (.reg 15)) (.load 5 (.reg 15)))

/-- Exact fits & evaluation specification for `splitCostExpr` on any PRAM state storing `edgeU`,
`edgeV`, `W0`, `W1` in `arr 0..3`, vertex split values in `arr au, av, cu, cv`, and `2 * S + 1`,
`H * H`, `H * H - 1` in `env 3..5`. -/
private theorem splitCostExpr_fits_eval {w n_r m_r H S : ℕ} {s st : PRAMState}
    (hH : 0 < H)
    (hBnd1 : 16 * (n_r + m_r + 2) < 2 ^ w)
    (hBnd2 : 4 * (m_r + 1) * (2 * S + 1) < 2 ^ w)
    (hBnd3 : 4 * H * H * (S + 1) < 2 ^ w)
    (hEdge : ∀ e < m_r,
      s.mem (s.arrEnv 0) e < n_r ∧ s.mem (s.arrEnv 1) e < n_r ∧
      s.mem (s.arrEnv 0) e ≠ s.mem (s.arrEnv 1) e)
    (hW : ∀ e < m_r, s.mem (s.arrEnv 2) e ≤ S ∧ s.mem (s.arrEnv 3) e ≤ S)
    {au av cu cv : ℕ} {fu fv : ℕ → ℕ}
    (hstE3 : st.env 3 = 2 * S + 1) (hstE4 : st.env 4 = H * H) (hstE5 : st.env 5 = H * H - 1)
    (h03 : ∀ r ∈ [0, 1, 2, 3],
      st.arrEnv r = s.arrEnv r ∧ ∀ j, st.mem (s.arrEnv r) j = s.mem (s.arrEnv r) j)
    (hau : ∀ v < n_r, st.mem (st.arrEnv au) v = fu v ∧ fu v ≤ H)
    (hav : ∀ v < n_r, st.mem (st.arrEnv av) v = fv v ∧ fv v ≤ H)
    (hcu : ∀ v < n_r, st.mem (st.arrEnv cu) v = H - fu v)
    (hcv : ∀ v < n_r, st.mem (st.arrEnv cv) v = H - fv v)
    {e : ℕ} (he : e < m_r) :
    (splitCostExpr au av cu cv).Fits w st.mem st.arrEnv (Function.update st.env 15 e) ∧
    (splitCostExpr au av cu cv).eval w st.mem st.arrEnv (Function.update st.env 15 e) =
      (2 * S + 1) -
        (fu (s.mem (s.arrEnv 0) e) * fv (s.mem (s.arrEnv 1) e) * s.mem (s.arrEnv 2) e +
         (H - fu (s.mem (s.arrEnv 0) e)) * (H - fv (s.mem (s.arrEnv 1) e)) *
           s.mem (s.arrEnv 3) e + (H * H - 1)) / (H * H) := by
  have hH2Pos : 0 < H * H := Nat.mul_pos hH hH
  have hH2Lt : H * H < 2 ^ w := by
    have : H * H ≤ 4 * H * H * (S + 1) := by nlinarith
    omega
  have hHLt : H < 2 ^ w := by
    have : H ≤ H * H := Nat.le_mul_of_pos_right H hH
    omega
  have h2S1Lt : 2 * S + 1 < 2 ^ w := by
    have : 2 * S + 1 ≤ 4 * (m_r + 1) * (2 * S + 1) := by nlinarith
    omega
  have hEd := hEdge e he; have hWe := hW e he
  let u := s.mem (s.arrEnv 0) e; let v := s.mem (s.arrEnv 1) e
  have huF : st.mem (st.arrEnv au) (s.mem (s.arrEnv 0) e) = fu (s.mem (s.arrEnv 0) e) ∧
      fu (s.mem (s.arrEnv 0) e) ≤ H := hau u hEd.1
  have hvF : st.mem (st.arrEnv av) (s.mem (s.arrEnv 1) e) = fv (s.mem (s.arrEnv 1) e) ∧
      fv (s.mem (s.arrEnv 1) e) ≤ H := hav v hEd.2.1
  have hcuF : st.mem (st.arrEnv cu) (s.mem (s.arrEnv 0) e) = H - fu (s.mem (s.arrEnv 0) e) :=
    hcu u hEd.1
  have hcvF : st.mem (st.arrEnv cv) (s.mem (s.arrEnv 1) e) = H - fv (s.mem (s.arrEnv 1) e) :=
    hcv v hEd.2.1
  have h0 := h03 0 (by decide); have h1 := h03 1 (by decide)
  have h2 := h03 2 (by decide); have h3 := h03 3 (by decide)
  have hU : (WExpr.load 0 (.reg 15)).Fits w st.mem st.arrEnv (Function.update st.env 15 e) ∧
      (WExpr.load 0 (.reg 15)).eval w st.mem st.arrEnv (Function.update st.env 15 e) = u :=
    ⟨WExpr.fits_load (WExpr.fits_reg (by simp; omega))
      (by simp [h0.1, h0.2]; omega),
     by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, h0.1, h0.2, u]⟩
  have hV : (WExpr.load 1 (.reg 15)).Fits w st.mem st.arrEnv (Function.update st.env 15 e) ∧
      (WExpr.load 1 (.reg 15)).eval w st.mem st.arrEnv (Function.update st.env 15 e) = v :=
    ⟨WExpr.fits_load (WExpr.fits_reg (by simp; omega))
      (by simp [h1.1, h1.2]; omega),
     by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, h1.1, h1.2, v]⟩
  have hW0 : (WExpr.load 2 (.reg 15)).Fits w st.mem st.arrEnv (Function.update st.env 15 e) ∧
      (WExpr.load 2 (.reg 15)).eval w st.mem st.arrEnv (Function.update st.env 15 e) =
        s.mem (s.arrEnv 2) e :=
    ⟨WExpr.fits_load (WExpr.fits_reg (by simp; omega))
      (by simp [h2.1, h2.2]; omega),
     by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, h2.1, h2.2]⟩
  have hW1 : (WExpr.load 3 (.reg 15)).Fits w st.mem st.arrEnv (Function.update st.env 15 e) ∧
      (WExpr.load 3 (.reg 15)).eval w st.mem st.arrEnv (Function.update st.env 15 e) =
        s.mem (s.arrEnv 3) e :=
    ⟨WExpr.fits_load (WExpr.fits_reg (by simp; omega))
      (by simp [h3.1, h3.2]; omega),
     by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, h3.1, h3.2]⟩
  have hP0Le : fu (s.mem (s.arrEnv 0) e) * fv (s.mem (s.arrEnv 1) e) ≤ H * H :=
    Nat.mul_le_mul huF.2 hvF.2
  have hP1Le : (H - fu (s.mem (s.arrEnv 0) e)) * (H - fv (s.mem (s.arrEnv 1) e)) ≤ H * H :=
    Nat.mul_le_mul (Nat.sub_le H _) (Nat.sub_le H _)
  have hT0Le : fu (s.mem (s.arrEnv 0) e) * fv (s.mem (s.arrEnv 1) e) * s.mem (s.arrEnv 2) e ≤
      H * H * S := Nat.mul_le_mul hP0Le hWe.1
  have hT1Le : (H - fu (s.mem (s.arrEnv 0) e)) * (H - fv (s.mem (s.arrEnv 1) e)) *
      s.mem (s.arrEnv 3) e ≤ H * H * S := Nat.mul_le_mul hP1Le hWe.2
  have hSumLt : fu (s.mem (s.arrEnv 0) e) * fv (s.mem (s.arrEnv 1) e) * s.mem (s.arrEnv 2) e +
      (H - fu (s.mem (s.arrEnv 0) e)) * (H - fv (s.mem (s.arrEnv 1) e)) *
        s.mem (s.arrEnv 3) e + (H * H - 1) < 2 ^ w := by
    have h4 : 2 * (H * H * S) + H * H ≤ 4 * H * H * (S + 1) := by
      have : 4 * H * H * (S + 1) = 4 * (H * H * S) + 4 * (H * H) := by ring
      omega
    omega
  have hT0F := WExpr.fits_mul
    (WExpr.fits_mul (WExpr.fits_load hU.1 (by rw [hU.2, huF.1]; omega))
      (WExpr.fits_load hV.1 (by rw [hV.2, hvF.1]; omega))
      (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, h0.1, h0.2, h1.1, h1.2,
          huF.1, hvF.1]
          omega))
    hW0.1
    (by simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_mul,
        Function.update_self, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, huF.1, hvF.1]
        omega)
  have hT1F := WExpr.fits_mul
    (WExpr.fits_mul (WExpr.fits_load hU.1 (by rw [hU.2, hcuF]; omega))
      (WExpr.fits_load hV.1 (by rw [hV.2, hcvF]; omega))
      (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, h0.1, h0.2, h1.1, h1.2,
          hcuF, hcvF]
          omega))
    hW1.1
    (by simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_mul,
        Function.update_self, h0.1, h0.2, h1.1, h1.2, h3.1, h3.2, hcuF, hcvF]
        omega)
  have hAdd1F := WExpr.fits_add hT0F hT1F (by
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_mul,
        Function.update_self, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, huF.1, hvF.1, hcuF,
        hcvF]
    omega)
  have hAdd2F := WExpr.fits_add hAdd1F
    (WExpr.fits_reg (by rw [Function.update_of_ne (by decide : (5 : ℕ) ≠ 15), hstE5]; omega))
    (by simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
        WordBinOp.eval_mul, Function.update_self, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2,
        huF.1, hvF.1, hcuF, hcvF, Function.update_of_ne (by decide : (5 : ℕ) ≠ 15), hstE5]
        omega)
  have hDivF := WExpr.fits_div hAdd2F
    (WExpr.fits_reg (by rw [Function.update_of_ne (by decide : (4 : ℕ) ≠ 15), hstE4]; exact hH2Lt))
    (by simp only [WExpr.eval_reg, Function.update_of_ne (by decide : (4 : ℕ) ≠ 15), hstE4]
        exact Nat.ne_of_gt hH2Pos)
  refine ⟨WExpr.fits_sub
    (WExpr.fits_reg (by rw [Function.update_of_ne (by decide : (3 : ℕ) ≠ 15), hstE3]; exact h2S1Lt))
    hDivF, ?_⟩
  simp only [splitCostExpr, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_sub,
      WordBinOp.eval_div, WordBinOp.eval_add, WordBinOp.eval_mul, Function.update_self, h0.1, h0.2,
      h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, huF.1, hvF.1, hcuF, hcvF,
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 15),
      Function.update_of_ne (by decide : (4 : ℕ) ≠ 15),
      Function.update_of_ne (by decide : (5 : ℕ) ≠ 15), hstE3, hstE4, hstE5]

/-- Exact specification of `lubyBitSplitStepProg` on a CREW PRAM. -/
theorem eval_lubyBitSplitStepProg {w n_r m_r H S : ℕ} {s : PRAMState}
    (hw : 4 ≤ w) (hH : 0 < H)
    (hBnd1 : 16 * (n_r + m_r + 2) < 2 ^ w)
    (hBnd2 : 4 * (m_r + 1) * (2 * S + 1) < 2 ^ w)
    (hBnd3 : 4 * H * H * (S + 1) < 2 ^ w)
    (he0 : s.env 0 = n_r) (he1 : s.env 1 = m_r) (he2 : s.env 2 = H)
    (he3 : s.env 3 = 2 * S + 1)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hEdge : ∀ e < m_r,
      s.mem (s.arrEnv 0) e < n_r ∧ s.mem (s.arrEnv 1) e < n_r ∧
      s.mem (s.arrEnv 0) e ≠ s.mem (s.arrEnv 1) e)
    (hW : ∀ e < m_r, s.mem (s.arrEnv 2) e ≤ S ∧ s.mem (s.arrEnv 3) e ≤ S)
    (hAlpha : ∀ v < n_r, s.mem (s.arrEnv 4) v ≤ 2 * H) :
    ∃ s' W D R T,
      Eval .crew w lubyBitSplitStepProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ v < n_r, s'.mem (s'.arrEnv 0) v ≤ H ∧
        (s.mem (s.arrEnv 4) v = 0 → s'.mem (s'.arrEnv 0) v = 0) ∧
        (s.mem (s.arrEnv 4) v = 2 * H → s'.mem (s'.arrEnv 0) v = H)) ∧
      (∑ e : Fin m_r,
        edgeBiPot H (s'.mem (s'.arrEnv 0) (s.mem (s.arrEnv 0) e.1))
          (s'.mem (s'.arrEnv 0) (s.mem (s.arrEnv 1) e.1))
          (s.mem (s.arrEnv 2) e.1 : ℝ) (s.mem (s.arrEnv 3) e.1 : ℝ)) ≤
      (∑ e : Fin m_r,
        edgeBiPot (2 * H) (s.mem (s.arrEnv 4) (s.mem (s.arrEnv 0) e.1))
          (s.mem (s.arrEnv 4) (s.mem (s.arrEnv 1) e.1))
          (s.mem (s.arrEnv 2) e.1 : ℝ) (s.mem (s.arrEnv 3) e.1 : ℝ)) + (m_r : ℝ) ∧
      W ≤ 3200 * (n_r + m_r + 2) ∧
      D ≤ 2300 * (Nat.clog 2 (n_r + 1) + 1) * (Nat.clog 2 m_r + 1) + 200 := by
  have hH2Pos : 0 < H * H := Nat.mul_pos hH hH
  have hH2Le : H * H ≤ 4 * H * H * (S + 1) := by
    calc H * H = 1 * (H * H) * 1 := by ring
      _ ≤ 4 * (H * H) * (S + 1) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
      _ = 4 * H * H * (S + 1) := by ring
  have hHLt : H < 2 ^ w := by
    have : H ≤ H * H := Nat.le_mul_of_pos_right H hH
    omega
  have hH2Lt : H * H < 2 ^ w := by omega
  have h2HLt : 2 * H < 2 ^ w := by
    have h1 : 2 * H ≤ 2 * (H * H) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right H hH)
    have h2 : 2 * (H * H) ≤ 4 * H * H * (S + 1) := by
      calc 2 * (H * H) = 2 * (H * H) * 1 := by ring
        _ ≤ 4 * (H * H) * (S + 1) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
        _ = 4 * H * H * (S + 1) := by ring
    omega
  -- Step 1–2: `reg 4 := H * H`, `reg 5 := H * H - 1`
  let s1 := s.setReg 4 (H * H)
  have hE1 : Eval .crew w (.setReg 4 (.mul (.reg 2) (.reg 2))) s s1 3 3 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_mul (WExpr.fits_reg (by rw [he2]; exact hHLt))
        (WExpr.fits_reg (by rw [he2]; exact hHLt)) (by simpa [he2] using hH2Lt))
      (by simp [he2]) (by funext q; rfl)
  let s2 := s1.setReg 5 (H * H - 1)
  have hE2 : Eval .crew w (.setReg 5 (.sub (.reg 4) (.const 1))) s1 s2 3 3 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_sub (WExpr.fits_reg (by simpa [s1] using hH2Lt))
        (WExpr.fits_const (c := 1) (by omega)))
      (by simp [s1]) (by funext q; rfl)
  have hs2E : s2.env 0 = n_r ∧ s2.env 1 = m_r ∧ s2.env 2 = H ∧ s2.env 3 = 2 * S + 1 ∧
      s2.env 4 = H * H ∧ s2.env 5 = H * H - 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [s2, s1, he0, he1, he2, he3]
  -- Step 3–6: precompute `a0, a1, c0, c1` (`arr 5, 6, 7, 8`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 5) (var := 15)
      (countExpr := .reg 0)
      (valExpr := .ite (.lt (.load 4 (.reg 15)) (.reg 2)) (.load 4 (.reg 15)) (.reg 2)) (s := s2)
      (WExpr.fits_reg (by rw [hs2E.1]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs2E.1] using hv
        have ha := hAlpha v hvn
        have hL4 : (WExpr.load 4 (.reg 15)).Fits w s2.mem s2.arrEnv
            (Function.update s2.env 15 v) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self]
                change s.mem (s.arrEnv 4) v < 2 ^ w; omega)
        have hR2 : (WExpr.reg 2).Fits w s2.mem s2.arrEnv (Function.update s2.env 15 v) :=
          WExpr.fits_reg (by
            rw [Function.update_of_ne (by decide : (2 : ℕ) ≠ 15), hs2E.2.2.1]; exact hHLt)
        exact ⟨by omega,
          WExpr.fits_ite (WExpr.fits_lt (by omega) hL4 hR2) (fun _ ↦ hL4) (fun _ ↦ hR2)⟩) with
    ⟨s3, hE3, hs3Sc, hs3Nx, hs3A5, hs3AOth, hs3E, hs3W, hs3O, _, _⟩
  simp only [s2, s1, PRAMState.setReg_mem, PRAMState.setReg_arrEnv, PRAMState.setReg_scope,
      PRAMState.setReg_nextArr] at hs3Sc hs3Nx hs3A5 hs3AOth hs3O
  have hs3Val5 : ∀ v < n_r, s3.mem (s3.arrEnv 5) v = splitAlpha0 (s.mem (s.arrEnv 4) v) H := by
    intro v hv
    rw [hs3A5]
    change s3.mem (s2.nextArr :: s2.scope) v = _
    rw [hs3W v (by simpa [hs2E.1] using hv)]
    simp only [WExpr.eval_ite, WExpr.eval_binop, WExpr.eval_load, WExpr.eval_reg,
        WordBinOp.eval_lt, Function.update_self,
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 15), hs2E.2.2.1, splitAlpha0_eq_min]
    change (if (if s.mem (s.arrEnv 4) v < H then 1 else 0) ≠ 0 then
      s.mem (s.arrEnv 4) v else H) = min (s.mem (s.arrEnv 4) v) H
    by_cases hlt : s.mem (s.arrEnv 4) v < H <;> simp [hlt, min_def] <;> omega
  have hs3M4 : ∀ v, s3.mem (s3.arrEnv 4) v = s.mem (s.arrEnv 4) v := fun v ↦ by
    rw [hs3AOth 4 (by omega)]
    exact hs3O _ v (AllocUnder.ne_of_not (hFresh 4 (by decide)) (AllocUnder.self _ _))
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 6) (var := 15)
      (countExpr := .reg 0) (valExpr := .sub (.load 4 (.reg 15)) (.load 5 (.reg 15))) (s := s3)
      (WExpr.fits_reg (by rw [hs3E, hs2E.1]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs3E, hs2E.1] using hv
        have ha := hAlpha v hvn; have h5 := hs3Val5 v hvn; have hsp := splitAlpha_spec ha
        exact ⟨by omega, WExpr.fits_sub
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp [hs3M4]; omega))
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp [h5]; omega))⟩) with
    ⟨s4, hE4, hs4Sc, hs4Nx, hs4A6, hs4AOth, hs4E, hs4W, hs4O, _, _⟩
  have hs4Val6 : ∀ v < n_r, s4.mem (s4.arrEnv 6) v = splitAlpha1 (s.mem (s.arrEnv 4) v) H := by
    intro v hv
    rw [hs4A6, hs4W v (by simpa [hs3E, hs2E.1] using hv)]
    simp only [WExpr.eval_binop, WExpr.eval_load, WExpr.eval_reg, WordBinOp.eval_sub,
        Function.update_self, hs3M4, hs3Val5 v hv, splitAlpha1_eq_sub]
  have hs4Val5 : ∀ v < n_r, s4.mem (s4.arrEnv 5) v = splitAlpha0 (s.mem (s.arrEnv 4) v) H := by
    intro v hv
    rw [hs4AOth 5 (by omega), hs4O _ v (AllocUnder.ne_of_not (by
      rw [hs3A5, hs3Sc, hs3Nx]; exact not_allocUnder_cons_of_lt (by omega)) (AllocUnder.self _ _))]
    exact hs3Val5 v hv
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 7) (var := 15)
      (countExpr := .reg 0) (valExpr := .sub (.reg 2) (.load 5 (.reg 15))) (s := s4)
      (WExpr.fits_reg (by rw [hs4E, hs3E, hs2E.1]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs4E, hs3E, hs2E.1] using hv
        have hsp := splitAlpha_spec (hAlpha v hvn)
        exact ⟨by omega, WExpr.fits_sub
          (WExpr.fits_reg (by
            rw [Function.update_of_ne (by decide : (2 : ℕ) ≠ 15), hs4E, hs3E, hs2E.2.2.1]
            exact hHLt))
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp [hs4Val5 v hvn]; omega))⟩) with
    ⟨s5, hE5, hs5Sc, hs5Nx, hs5A7, hs5AOth, hs5E, hs5W, hs5O, _, _⟩
  have hs5Val7 : ∀ v < n_r, s5.mem (s5.arrEnv 7) v = H - splitAlpha0 (s.mem (s.arrEnv 4) v) H := by
    intro v hv
    rw [hs5A7, hs5W v (by simpa [hs4E, hs3E, hs2E.1] using hv)]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_sub,
        Function.update_self, Function.update_of_ne (by decide : (2 : ℕ) ≠ 15), hs4E, hs3E,
        hs2E.2.2.1, hs4Val5 v hv]
  have hs5Val6 : ∀ v < n_r, s5.mem (s5.arrEnv 6) v = splitAlpha1 (s.mem (s.arrEnv 4) v) H := by
    intro v hv
    rw [hs5AOth 6 (by omega), hs5O _ v (AllocUnder.ne_of_not (by
      rw [hs4A6, hs4Sc, hs4Nx]; exact not_allocUnder_cons_of_lt (by omega)) (AllocUnder.self _ _))]
    exact hs4Val6 v hv
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 8) (var := 15)
      (countExpr := .reg 0) (valExpr := .sub (.reg 2) (.load 6 (.reg 15))) (s := s5)
      (WExpr.fits_reg (by rw [hs5E, hs4E, hs3E, hs2E.1]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs5E, hs4E, hs3E, hs2E.1] using hv
        have hsp := splitAlpha_spec (hAlpha v hvn)
        exact ⟨by omega, WExpr.fits_sub
          (WExpr.fits_reg (by
            rw [Function.update_of_ne (by decide : (2 : ℕ) ≠ 15), hs5E, hs4E, hs3E, hs2E.2.2.1]
            exact hHLt))
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp [hs5Val6 v hvn]; omega))⟩) with
    ⟨s6, hE6, hs6Sc, hs6Nx, hs6A8, hs6AOth, hs6E, hs6W, hs6O, _, _⟩
  -- Consolidate all read-only values on `s6` (`arr 0..8` and `env 0..5`)
  have hs6Sc' : s6.scope = s.scope := hs6Sc.trans (hs5Sc.trans (hs4Sc.trans hs3Sc))
  have hs6Nx' : s6.nextArr = s.nextArr + 4 := by omega
  have hs6E' : s6.env = s2.env := hs6E.trans (hs5E.trans (hs4E.trans hs3E))
  have hs6Pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s6.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs6O aid j (AllocUnder.ne_of_not hNA (by
        rw [hs5Sc, hs4Sc, hs3Sc]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _)))).trans
      ((hs5O aid j (AllocUnder.ne_of_not hNA (by
        rw [hs4Sc, hs3Sc]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _)))).trans
      ((hs4O aid j (AllocUnder.ne_of_not hNA (by
        rw [hs3Sc]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _)))).trans
      (hs3O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _)))))
  have hs6A_04 : ∀ r ∈ [0, 1, 2, 3, 4], s6.arrEnv r = s.arrEnv r := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact (hs6AOth _ (by omega)).trans ((hs5AOth _ (by omega)).trans
        ((hs4AOth _ (by omega)).trans (hs3AOth _ (by omega))))
  have hs6A5 : s6.arrEnv 5 = s.nextArr :: s.scope :=
    (hs6AOth 5 (by omega)).trans ((hs5AOth 5 (by omega)).trans ((hs4AOth 5 (by omega)).trans hs3A5))
  have hs6A6 : s6.arrEnv 6 = (s.nextArr + 1) :: s.scope := by
    rw [hs6AOth 6 (by omega), hs5AOth 6 (by omega), hs4A6, hs3Sc, hs3Nx]
  have hs6A7 : s6.arrEnv 7 = (s.nextArr + 2) :: s.scope := by
    rw [hs6AOth 7 (by omega), hs5A7, hs4Sc, hs3Sc, hs4Nx, hs3Nx]
  have hs6A8' : s6.arrEnv 8 = (s.nextArr + 3) :: s.scope := by
    rw [hs6A8, hs5Sc, hs4Sc, hs3Sc, hs5Nx, hs4Nx, hs3Nx]
  have hs6Val5 : ∀ v < n_r, s6.mem (s6.arrEnv 5) v = splitAlpha0 (s.mem (s.arrEnv 4) v) H := by
    intro v hv
    rw [hs6AOth 5 (by omega), hs6O _ v (AllocUnder.ne_of_not (by
      rw [hs5AOth 5 (by omega), hs4AOth 5 (by omega), hs3A5, hs5Sc, hs4Sc, hs3Sc, hs5Nx, hs4Nx,
        hs3Nx]
      exact not_allocUnder_cons_of_lt (by omega)) (AllocUnder.self _ _))]
    rw [hs5AOth 5 (by omega), hs5O _ v (AllocUnder.ne_of_not (by
      rw [hs4AOth 5 (by omega), hs3A5, hs4Sc, hs3Sc, hs4Nx, hs3Nx]
      exact not_allocUnder_cons_of_lt (by omega)) (AllocUnder.self _ _))]
    exact hs4Val5 v hv
  have hs6Val6 : ∀ v < n_r, s6.mem (s6.arrEnv 6) v = splitAlpha1 (s.mem (s.arrEnv 4) v) H := by
    intro v hv
    rw [hs6AOth 6 (by omega), hs6O _ v (AllocUnder.ne_of_not (by
      rw [hs5AOth 6 (by omega), hs4A6, hs5Sc, hs4Sc, hs3Sc, hs5Nx, hs4Nx, hs3Nx]
      exact not_allocUnder_cons_of_lt (by omega)) (AllocUnder.self _ _))]
    exact hs5Val6 v hv
  have hs6Val7 : ∀ v < n_r, s6.mem (s6.arrEnv 7) v = H - splitAlpha0 (s.mem (s.arrEnv 4) v) H := by
    intro v hv
    rw [hs6AOth 7 (by omega), hs6O _ v (AllocUnder.ne_of_not (by
      rw [hs5A7, hs5Sc, hs5Nx]; exact not_allocUnder_cons_of_lt (by omega)) (AllocUnder.self _ _))]
    exact hs5Val7 v hv
  have hs6Val8 : ∀ v < n_r, s6.mem (s6.arrEnv 8) v = H - splitAlpha1 (s.mem (s.arrEnv 4) v) H := by
    intro v hv
    rw [hs6A8, hs6W v (by simpa [hs5E, hs4E, hs3E, hs2E.1] using hv)]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_sub,
        Function.update_self, Function.update_of_ne (by decide : (2 : ℕ) ≠ 15), hs5E, hs4E, hs3E,
        hs2E.2.2.1, hs5Val6 v hv]
  -- Helper for evaluating `splitCostExpr` on any state preserving `arr 0..8` and `env 0..5`
  have hCostEval : ∀ (st : PRAMState) (au av cu cv : ℕ) (fu fv : ℕ → ℕ),
      st.env = s2.env →
      (∀ r ∈ [0, 1, 2, 3],
        st.arrEnv r = s.arrEnv r ∧ ∀ j, st.mem (s.arrEnv r) j = s.mem (s.arrEnv r) j) →
      (∀ v < n_r, st.mem (st.arrEnv au) v = fu v ∧ fu v ≤ H) →
      (∀ v < n_r, st.mem (st.arrEnv av) v = fv v ∧ fv v ≤ H) →
      (∀ v < n_r, st.mem (st.arrEnv cu) v = H - fu v) →
      (∀ v < n_r, st.mem (st.arrEnv cv) v = H - fv v) →
      ∀ e < m_r,
        (splitCostExpr au av cu cv).Fits w st.mem st.arrEnv (Function.update st.env 15 e) ∧
        (splitCostExpr au av cu cv).eval w st.mem st.arrEnv (Function.update st.env 15 e) =
          (2 * S + 1) -
            (fu (s.mem (s.arrEnv 0) e) * fv (s.mem (s.arrEnv 1) e) * s.mem (s.arrEnv 2) e +
             (H - fu (s.mem (s.arrEnv 0) e)) * (H - fv (s.mem (s.arrEnv 1) e)) *
               s.mem (s.arrEnv 3) e + (H * H - 1)) / (H * H) :=
    fun st au av cu cv fu fv hstE h03 hau hav hcu hcv e he ↦
      splitCostExpr_fits_eval hH hBnd1 hBnd2 hBnd3 hEdge hW
        (hstE ▸ hs2E.2.2.2.1) (hstE ▸ hs2E.2.2.2.2.1) (hstE ▸ hs2E.2.2.2.2.2)
        h03 hau hav hcu hcv he
  -- Step 7–10: allocate `w00, w01, w10, w11` (`arr 9, 10, 11, 12`)
  let f0 : ℕ → ℕ := fun v ↦ splitAlpha0 (s.mem (s.arrEnv 4) v) H
  let f1 : ℕ → ℕ := fun v ↦ splitAlpha1 (s.mem (s.arrEnv 4) v) H
  have hfBnd : ∀ v < n_r, f0 v ≤ H ∧ f1 v ≤ H := fun v hv ↦
    ⟨(splitAlpha_spec (hAlpha v hv)).1, (splitAlpha_spec (hAlpha v hv)).2.1⟩
  let c00 : Fin m_r → ℕ := fun e ↦
    (f0 (s.mem (s.arrEnv 0) e.1) * f0 (s.mem (s.arrEnv 1) e.1) * s.mem (s.arrEnv 2) e.1 +
     (H - f0 (s.mem (s.arrEnv 0) e.1)) * (H - f0 (s.mem (s.arrEnv 1) e.1)) *
       s.mem (s.arrEnv 3) e.1 + H * H - 1) / (H * H)
  let c01 : Fin m_r → ℕ := fun e ↦
    (f0 (s.mem (s.arrEnv 0) e.1) * f1 (s.mem (s.arrEnv 1) e.1) * s.mem (s.arrEnv 2) e.1 +
     (H - f0 (s.mem (s.arrEnv 0) e.1)) * (H - f1 (s.mem (s.arrEnv 1) e.1)) *
       s.mem (s.arrEnv 3) e.1 + H * H - 1) / (H * H)
  let c10 : Fin m_r → ℕ := fun e ↦
    (f1 (s.mem (s.arrEnv 0) e.1) * f0 (s.mem (s.arrEnv 1) e.1) * s.mem (s.arrEnv 2) e.1 +
     (H - f1 (s.mem (s.arrEnv 0) e.1)) * (H - f0 (s.mem (s.arrEnv 1) e.1)) *
       s.mem (s.arrEnv 3) e.1 + H * H - 1) / (H * H)
  let c11 : Fin m_r → ℕ := fun e ↦
    (f1 (s.mem (s.arrEnv 0) e.1) * f1 (s.mem (s.arrEnv 1) e.1) * s.mem (s.arrEnv 2) e.1 +
     (H - f1 (s.mem (s.arrEnv 0) e.1)) * (H - f1 (s.mem (s.arrEnv 1) e.1)) *
       s.mem (s.arrEnv 3) e.1 + H * H - 1) / (H * H)
  have h03_s6 : ∀ r ∈ [0, 1, 2, 3],
      s6.arrEnv r = s.arrEnv r ∧ ∀ j, s6.mem (s.arrEnv r) j = s.mem (s.arrEnv r) j :=
    fun r hr ↦ by
      have hr' : r ∈ [0, 1, 2, 3, 4] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl | rfl <;> simp
      exact ⟨hs6A_04 r hr', fun j ↦ hs6Pres _ j (hFresh r hr')⟩
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 9) (var := 15)
      (countExpr := .reg 1) (valExpr := splitCostExpr 5 5 7 7) (s := s6)
      (WExpr.fits_reg (by rw [hs6E', hs2E.2.1]; omega))
      (fun e he ↦ by
        have hem : e < m_r := by simpa [hs6E', hs2E.2.1] using he
        exact ⟨by omega, (hCostEval s6 5 5 7 7 f0 f0 hs6E' h03_s6
          (fun v hv ↦ ⟨hs6Val5 v hv, (hfBnd v hv).1⟩) (fun v hv ↦ ⟨hs6Val5 v hv, (hfBnd v hv).1⟩)
          hs6Val7 hs6Val7 e hem).1⟩) with
    ⟨s7, hE7, hs7Sc, hs7Nx, hs7A9, hs7AOth, hs7E, hs7W, hs7O, _, _⟩
  have hPres67 : ∀ aid j, ¬ AllocUnder s6.scope s6.nextArr aid → s7.mem aid j = s6.mem aid j :=
    fun aid j hNA ↦ hs7O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have h03_s7 : ∀ r ∈ [0, 1, 2, 3],
      s7.arrEnv r = s.arrEnv r ∧ ∀ j, s7.mem (s.arrEnv r) j = s.mem (s.arrEnv r) j :=
    fun r hr ↦ ⟨(hs7AOth r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> omega)).trans (h03_s6 r hr).1,
      fun j ↦ (hPres67 _ j (fun hA ↦ by
        rw [hs6Sc'] at hA
        exact hFresh r (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
          rcases hr with rfl | rfl | rfl | rfl <;> simp)
          (AllocUnder.mono (by omega) hA))).trans ((h03_s6 r hr).2 j)⟩
  have h58_s7 : (∀ v < n_r, s7.mem (s7.arrEnv 5) v = f0 v ∧ f0 v ≤ H) ∧
      (∀ v < n_r, s7.mem (s7.arrEnv 6) v = f1 v ∧ f1 v ≤ H) ∧
      (∀ v < n_r, s7.mem (s7.arrEnv 7) v = H - f0 v) ∧
      (∀ v < n_r, s7.mem (s7.arrEnv 8) v = H - f1 v) := by
    refine ⟨fun v hv ↦ ⟨?_, (hfBnd v hv).1⟩, fun v hv ↦ ⟨?_, (hfBnd v hv).2⟩,
      fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · rw [hs7AOth 5 (by omega), hPres67 _ v (by
        rw [hs6A5, hs6Sc', hs6Nx']; exact not_allocUnder_cons_of_lt (by omega))]
      exact hs6Val5 v hv
    · rw [hs7AOth 6 (by omega), hPres67 _ v (by
        rw [hs6A6, hs6Sc', hs6Nx']; exact not_allocUnder_cons_of_lt (by omega))]
      exact hs6Val6 v hv
    · rw [hs7AOth 7 (by omega), hPres67 _ v (by
        rw [hs6A7, hs6Sc', hs6Nx']; exact not_allocUnder_cons_of_lt (by omega))]
      exact hs6Val7 v hv
    · rw [hs7AOth 8 (by omega), hPres67 _ v (by
        rw [hs6A8', hs6Sc', hs6Nx']; exact not_allocUnder_cons_of_lt (by omega))]
      exact hs6Val8 v hv
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 10) (var := 15)
      (countExpr := .reg 1) (valExpr := splitCostExpr 5 6 7 8) (s := s7)
      (WExpr.fits_reg (by rw [hs7E, hs6E', hs2E.2.1]; omega))
      (fun e he ↦ by
        have hem : e < m_r := by simpa [hs7E, hs6E', hs2E.2.1] using he
        exact ⟨by omega, (hCostEval s7 5 6 7 8 f0 f1 (hs7E.trans hs6E') h03_s7
          h58_s7.1 h58_s7.2.1 h58_s7.2.2.1 h58_s7.2.2.2 e hem).1⟩) with
    ⟨s8, hE8, hs8Sc, hs8Nx, hs8A10, hs8AOth, hs8E, hs8W, hs8O, _, _⟩
  have hPres78 : ∀ aid j, ¬ AllocUnder s7.scope s7.nextArr aid → s8.mem aid j = s7.mem aid j :=
    fun aid j hNA ↦ hs8O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have h03_s8 : ∀ r ∈ [0, 1, 2, 3],
      s8.arrEnv r = s.arrEnv r ∧ ∀ j, s8.mem (s.arrEnv r) j = s.mem (s.arrEnv r) j :=
    fun r hr ↦ ⟨(hs8AOth r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> omega)).trans (h03_s7 r hr).1,
      fun j ↦ (hPres78 _ j (fun hA ↦ by
        rw [hs7Sc, hs6Sc'] at hA
        exact hFresh r (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
          rcases hr with rfl | rfl | rfl | rfl <;> simp)
          (AllocUnder.mono (by omega) hA))).trans ((h03_s7 r hr).2 j)⟩
  have h58_s8 : (∀ v < n_r, s8.mem (s8.arrEnv 5) v = f0 v ∧ f0 v ≤ H) ∧
      (∀ v < n_r, s8.mem (s8.arrEnv 6) v = f1 v ∧ f1 v ≤ H) ∧
      (∀ v < n_r, s8.mem (s8.arrEnv 7) v = H - f0 v) ∧
      (∀ v < n_r, s8.mem (s8.arrEnv 8) v = H - f1 v) := by
    refine ⟨fun v hv ↦ ⟨?_, (hfBnd v hv).1⟩, fun v hv ↦ ⟨?_, (hfBnd v hv).2⟩,
      fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · rw [hs8AOth 5 (by omega), hPres78 _ v (by
        rw [hs7AOth 5 (by omega), hs6A5, hs7Sc, hs6Sc', hs7Nx, hs6Nx']
        exact not_allocUnder_cons_of_lt (by omega))]
      exact (h58_s7.1 v hv).1
    · rw [hs8AOth 6 (by omega), hPres78 _ v (by
        rw [hs7AOth 6 (by omega), hs6A6, hs7Sc, hs6Sc', hs7Nx, hs6Nx']
        exact not_allocUnder_cons_of_lt (by omega))]
      exact (h58_s7.2.1 v hv).1
    · rw [hs8AOth 7 (by omega), hPres78 _ v (by
        rw [hs7AOth 7 (by omega), hs6A7, hs7Sc, hs6Sc', hs7Nx, hs6Nx']
        exact not_allocUnder_cons_of_lt (by omega))]
      exact h58_s7.2.2.1 v hv
    · rw [hs8AOth 8 (by omega), hPres78 _ v (by
        rw [hs7AOth 8 (by omega), hs6A8', hs7Sc, hs6Sc', hs7Nx, hs6Nx']
        exact not_allocUnder_cons_of_lt (by omega))]
      exact h58_s7.2.2.2 v hv
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 11) (var := 15)
      (countExpr := .reg 1) (valExpr := splitCostExpr 6 5 8 7) (s := s8)
      (WExpr.fits_reg (by rw [hs8E, hs7E, hs6E', hs2E.2.1]; omega))
      (fun e he ↦ by
        have hem : e < m_r := by simpa [hs8E, hs7E, hs6E', hs2E.2.1] using he
        exact ⟨by omega, (hCostEval s8 6 5 8 7 f1 f0 (hs8E.trans (hs7E.trans hs6E')) h03_s8
          h58_s8.2.1 h58_s8.1 h58_s8.2.2.2 h58_s8.2.2.1 e hem).1⟩) with
    ⟨s9, hE9, hs9Sc, hs9Nx, hs9A11, hs9AOth, hs9E, hs9W, hs9O, _, _⟩
  have hPres89 : ∀ aid j, ¬ AllocUnder s8.scope s8.nextArr aid → s9.mem aid j = s8.mem aid j :=
    fun aid j hNA ↦ hs9O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have h03_s9 : ∀ r ∈ [0, 1, 2, 3],
      s9.arrEnv r = s.arrEnv r ∧ ∀ j, s9.mem (s.arrEnv r) j = s.mem (s.arrEnv r) j :=
    fun r hr ↦ ⟨(hs9AOth r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> omega)).trans (h03_s8 r hr).1,
      fun j ↦ (hPres89 _ j (fun hA ↦ by
        rw [hs8Sc, hs7Sc, hs6Sc'] at hA
        exact hFresh r (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
          rcases hr with rfl | rfl | rfl | rfl <;> simp)
          (AllocUnder.mono (by omega) hA))).trans ((h03_s8 r hr).2 j)⟩
  have h58_s9 : (∀ v < n_r, s9.mem (s9.arrEnv 5) v = f0 v ∧ f0 v ≤ H) ∧
      (∀ v < n_r, s9.mem (s9.arrEnv 6) v = f1 v ∧ f1 v ≤ H) ∧
      (∀ v < n_r, s9.mem (s9.arrEnv 7) v = H - f0 v) ∧
      (∀ v < n_r, s9.mem (s9.arrEnv 8) v = H - f1 v) := by
    refine ⟨fun v hv ↦ ⟨?_, (hfBnd v hv).1⟩, fun v hv ↦ ⟨?_, (hfBnd v hv).2⟩,
      fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · rw [hs9AOth 5 (by omega), hPres89 _ v (by
        rw [hs8AOth 5 (by omega), hs7AOth 5 (by omega), hs6A5, hs8Sc, hs7Sc, hs6Sc',
          hs8Nx, hs7Nx, hs6Nx']
        exact not_allocUnder_cons_of_lt (by omega))]
      exact (h58_s8.1 v hv).1
    · rw [hs9AOth 6 (by omega), hPres89 _ v (by
        rw [hs8AOth 6 (by omega), hs7AOth 6 (by omega), hs6A6, hs8Sc, hs7Sc, hs6Sc',
          hs8Nx, hs7Nx, hs6Nx']
        exact not_allocUnder_cons_of_lt (by omega))]
      exact (h58_s8.2.1 v hv).1
    · rw [hs9AOth 7 (by omega), hPres89 _ v (by
        rw [hs8AOth 7 (by omega), hs7AOth 7 (by omega), hs6A7, hs8Sc, hs7Sc, hs6Sc',
          hs8Nx, hs7Nx, hs6Nx']
        exact not_allocUnder_cons_of_lt (by omega))]
      exact h58_s8.2.2.1 v hv
    · rw [hs9AOth 8 (by omega), hPres89 _ v (by
        rw [hs8AOth 8 (by omega), hs7AOth 8 (by omega), hs6A8', hs8Sc, hs7Sc, hs6Sc',
          hs8Nx, hs7Nx, hs6Nx']
        exact not_allocUnder_cons_of_lt (by omega))]
      exact h58_s8.2.2.2 v hv
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 12) (var := 15)
      (countExpr := .reg 1) (valExpr := splitCostExpr 6 6 8 8) (s := s9)
      (WExpr.fits_reg (by rw [hs9E, hs8E, hs7E, hs6E', hs2E.2.1]; omega))
      (fun e he ↦ by
        have hem : e < m_r := by simpa [hs9E, hs8E, hs7E, hs6E', hs2E.2.1] using he
        exact ⟨by omega, (hCostEval s9 6 6 8 8 f1 f1 (hs9E.trans (hs8E.trans (hs7E.trans hs6E')))
          h03_s9 h58_s9.2.1 h58_s9.2.1 h58_s9.2.2.2 h58_s9.2.2.2 e hem).1⟩) with
    ⟨s10, hE10, hs10Sc, hs10Nx, hs10A12, hs10AOth, hs10E, hs10W, hs10O, _, _⟩
  have hs10Sc' : s10.scope = s.scope :=
    hs10Sc.trans (hs9Sc.trans (hs8Sc.trans (hs7Sc.trans hs6Sc')))
  have hs10Nx' : s10.nextArr = s.nextArr + 8 := by omega
  have hs10E' : s10.env = s2.env := hs10E.trans (hs9E.trans (hs8E.trans (hs7E.trans hs6E')))
  have hPres910 : ∀ aid j, ¬ AllocUnder s9.scope s9.nextArr aid → s10.mem aid j = s9.mem aid j :=
    fun aid j hNA ↦ hs10O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs10Pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s10.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hPres910 aid j fun hA ↦ by
        rw [hs9Sc, hs8Sc, hs7Sc, hs6Sc'] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
      ((hPres89 aid j fun hA ↦ by
        rw [hs8Sc, hs7Sc, hs6Sc'] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
      ((hPres78 aid j fun hA ↦ by
        rw [hs7Sc, hs6Sc'] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
      ((hPres67 aid j fun hA ↦ by
        rw [hs6Sc'] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
        (hs6Pres aid j hNA))))
  have hs10A_idx : s10.arrEnv 0 = s.arrEnv 0 ∧ s10.arrEnv 1 = s.arrEnv 1 ∧
      s10.arrEnv 5 = s.nextArr :: s.scope ∧ s10.arrEnv 6 = (s.nextArr + 1) :: s.scope ∧
      s10.arrEnv 9 = (s.nextArr + 4) :: s.scope ∧ s10.arrEnv 10 = (s.nextArr + 5) :: s.scope ∧
      s10.arrEnv 11 = (s.nextArr + 6) :: s.scope ∧ s10.arrEnv 12 = (s.nextArr + 7) :: s.scope := by
    refine ⟨(hs10AOth 0 (by omega)).trans (h03_s9 0 (by decide)).1,
      (hs10AOth 1 (by omega)).trans (h03_s9 1 (by decide)).1,
      by rw [hs10AOth 5 (by omega), hs9AOth 5 (by omega), hs8AOth 5 (by omega),
          hs7AOth 5 (by omega), hs6A5],
      by rw [hs10AOth 6 (by omega), hs9AOth 6 (by omega), hs8AOth 6 (by omega),
          hs7AOth 6 (by omega), hs6A6],
      by rw [hs10AOth 9 (by omega), hs9AOth 9 (by omega), hs8AOth 9 (by omega),
          hs7A9, hs6Sc', hs6Nx'],
      by rw [hs10AOth 10 (by omega), hs9AOth 10 (by omega), hs8A10, hs7Sc, hs6Sc', hs7Nx, hs6Nx'],
      by rw [hs10AOth 11 (by omega), hs9A11, hs8Sc, hs7Sc, hs6Sc', hs8Nx, hs7Nx, hs6Nx'],
      by rw [hs10A12, hs9Sc, hs8Sc, hs7Sc, hs6Sc', hs9Nx, hs8Nx, hs7Nx, hs6Nx']⟩
  have hs10W9 : ∀ e (he : e < m_r), s10.mem (s10.arrEnv 9) e = (2 * S + 1) - c00 ⟨e, he⟩ := by
    intro e he
    rw [hs10A_idx.2.2.2.2.1]
    have h9 : s10.mem ((s.nextArr + 4) :: s.scope) e = s7.mem (s7.arrEnv 9) e := by
      rw [hPres910 _ e (by
            rw [hs9Sc, hs8Sc, hs7Sc, hs6Sc', hs9Nx, hs8Nx, hs7Nx, hs6Nx']
            exact not_allocUnder_cons_of_lt (by omega)),
        hPres89 _ e (by
            rw [hs8Sc, hs7Sc, hs6Sc', hs8Nx, hs7Nx, hs6Nx']
            exact not_allocUnder_cons_of_lt (by omega)),
        hPres78 _ e (by
            rw [hs7Sc, hs6Sc', hs7Nx, hs6Nx']; exact not_allocUnder_cons_of_lt (by omega)),
        hs7A9, hs6Sc', hs6Nx']
    rw [h9, hs7A9, hs7W e (by simpa [hs6E', hs2E.2.1] using he)]
    have hCE := (hCostEval s6 5 5 7 7 f0 f0 hs6E' h03_s6
      (fun v hv ↦ ⟨hs6Val5 v hv, (hfBnd v hv).1⟩) (fun v hv ↦ ⟨hs6Val5 v hv, (hfBnd v hv).1⟩)
      hs6Val7 hs6Val7 e he).2
    rwa [← Nat.add_sub_assoc hH2Pos] at hCE
  have hs10W10 : ∀ e (he : e < m_r), s10.mem (s10.arrEnv 10) e = (2 * S + 1) - c01 ⟨e, he⟩ := by
    intro e he
    rw [hs10A_idx.2.2.2.2.2.1]
    have h10 : s10.mem ((s.nextArr + 5) :: s.scope) e = s8.mem (s8.arrEnv 10) e := by
      rw [hPres910 _ e (by
            rw [hs9Sc, hs8Sc, hs7Sc, hs6Sc', hs9Nx, hs8Nx, hs7Nx, hs6Nx']
            exact not_allocUnder_cons_of_lt (by omega)),
        hPres89 _ e (by
            rw [hs8Sc, hs7Sc, hs6Sc', hs8Nx, hs7Nx, hs6Nx']
            exact not_allocUnder_cons_of_lt (by omega)),
        hs8A10, hs7Sc, hs6Sc', hs7Nx, hs6Nx']
    rw [h10, hs8A10, hs8W e (by simpa [hs7E, hs6E', hs2E.2.1] using he)]
    have hCE := (hCostEval s7 5 6 7 8 f0 f1 (hs7E.trans hs6E') h03_s7
      h58_s7.1 h58_s7.2.1 h58_s7.2.2.1 h58_s7.2.2.2 e he).2
    rwa [← Nat.add_sub_assoc hH2Pos] at hCE
  have hs10W11 : ∀ e (he : e < m_r), s10.mem (s10.arrEnv 11) e = (2 * S + 1) - c10 ⟨e, he⟩ := by
    intro e he
    rw [hs10A_idx.2.2.2.2.2.2.1]
    have h11 : s10.mem ((s.nextArr + 6) :: s.scope) e = s9.mem (s9.arrEnv 11) e := by
      rw [hPres910 _ e (by
            rw [hs9Sc, hs8Sc, hs7Sc, hs6Sc', hs9Nx, hs8Nx, hs7Nx, hs6Nx']
            exact not_allocUnder_cons_of_lt (by omega)),
        hs9A11, hs8Sc, hs7Sc, hs6Sc', hs8Nx, hs7Nx, hs6Nx']
    rw [h11, hs9A11, hs9W e (by simpa [hs8E, hs7E, hs6E', hs2E.2.1] using he)]
    have hCE := (hCostEval s8 6 5 8 7 f1 f0 (hs8E.trans (hs7E.trans hs6E')) h03_s8
      h58_s8.2.1 h58_s8.1 h58_s8.2.2.2 h58_s8.2.2.1 e he).2
    rwa [← Nat.add_sub_assoc hH2Pos] at hCE
  have hs10W12 : ∀ e (he : e < m_r), s10.mem (s10.arrEnv 12) e = (2 * S + 1) - c11 ⟨e, he⟩ := by
    intro e he
    rw [hs10A12, hs10W e (by simpa [hs9E, hs8E, hs7E, hs6E', hs2E.2.1] using he)]
    have hCE := (hCostEval s9 6 6 8 8 f1 f1 (hs9E.trans (hs8E.trans (hs7E.trans hs6E'))) h03_s9
      h58_s9.2.1 h58_s9.2.1 h58_s9.2.2.2 h58_s9.2.2.2 e he).2
    rwa [← Nat.add_sub_assoc hH2Pos] at hCE
  -- Step 11: call `bitPairLinearProg`
  let uFin : Fin m_r → Fin n_r := fun e ↦ ⟨s.mem (s.arrEnv 0) e.1, (hEdge e.1 e.2).1⟩
  let vFin : Fin m_r → Fin n_r := fun e ↦ ⟨s.mem (s.arrEnv 1) e.1, (hEdge e.1 e.2).2.1⟩
  let cs : List (BitPairConstraint n_r) := List.ofFn fun e : Fin m_r ↦
    ⟨uFin e, vFin e, (2 * S + 1) - c00 e, (2 * S + 1) - c01 e,
      (2 * S + 1) - c10 e, (2 * S + 1) - c11 e⟩
  have hcsLen : cs.length = m_r := List.length_ofFn
  let scBP : PRAMState :=
    { mem := s10.mem
      env := fun i ↦ ([WExpr.reg 0, .reg 1].map (WExpr.eval w s10.mem s10.arrEnv s10.env)).getD i 0
      arrEnv := fun i ↦ s10.arrEnv ([0, 1, 9, 10, 11, 12].getD i 0)
      scope := s10.nextArr :: s10.scope
      nextArr := 0 }
  have hscBP_e : scBP.env 0 = n_r ∧ scBP.env 1 = m_r :=
    ⟨by simp [scBP, hs10E', hs2E.1], by simp [scBP, hs10E', hs2E.2.1]⟩
  have hscBP_a : scBP.arrEnv 0 = s.arrEnv 0 ∧ scBP.arrEnv 1 = s.arrEnv 1 ∧
      scBP.arrEnv 2 = s10.arrEnv 9 ∧ scBP.arrEnv 3 = s10.arrEnv 10 ∧
      scBP.arrEnv 4 = s10.arrEnv 11 ∧ scBP.arrEnv 5 = s10.arrEnv 12 :=
    ⟨by simp [scBP, hs10A_idx.1], by simp [scBP, hs10A_idx.2.1], rfl, rfl, rfl, rfl⟩
  have hWSumLt : ∑ e ∈ Finset.range m_r,
      (if h : e < m_r then
        let c := cs[e]'(hcsLen ▸ h)
        c.w00 + c.w01 + c.w10 + c.w11
      else 0) < 2 ^ w := by
    have hLe : ∑ e ∈ Finset.range m_r,
        (if h : e < m_r then
          let c := cs[e]'(hcsLen ▸ h)
          c.w00 + c.w01 + c.w10 + c.w11
        else 0) ≤ ∑ _e ∈ Finset.range m_r, (4 * (2 * S + 1)) := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      split_ifs with he
      · simp only [cs, List.getElem_ofFn]; omega
      · exact Nat.zero_le _
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hLe
    have h1 : m_r * (4 * (2 * S + 1)) ≤ 4 * (m_r + 1) * (2 * S + 1) := by
      calc m_r * (4 * (2 * S + 1)) = 4 * m_r * (2 * S + 1) := by ring
        _ ≤ 4 * (m_r + 1) * (2 * S + 1) := Nat.mul_le_mul_right _ (by omega)
    exact lt_of_le_of_lt hLe (by omega)
  rcases eval_bitPairLinearProg (w := w) (n := n_r) (m := m_r) (cs := cs) (s := scBP)
      hw hBnd1 hcsLen hWSumLt hscBP_e.1 hscBP_e.2
      (fun r hr hA ↦ by
        have hLift := AllocUnder.of_child hA
        interval_cases r
        · rw [hscBP_a.1] at hLift
          exact hFresh 0 (by decide) (AllocUnder.mono (by omega) (hs10Sc' ▸ hLift))
        · rw [hscBP_a.2.1] at hLift
          exact hFresh 1 (by decide) (AllocUnder.mono (by omega) (hs10Sc' ▸ hLift))
        · rw [hscBP_a.2.2.1, hs10A_idx.2.2.2.2.1] at hLift
          exact not_allocUnder_cons_of_lt (by omega) (hs10Sc' ▸ hs10Nx' ▸ hLift)
        · rw [hscBP_a.2.2.2.1, hs10A_idx.2.2.2.2.2.1] at hLift
          exact not_allocUnder_cons_of_lt (by omega) (hs10Sc' ▸ hs10Nx' ▸ hLift)
        · rw [hscBP_a.2.2.2.2.1, hs10A_idx.2.2.2.2.2.2.1] at hLift
          exact not_allocUnder_cons_of_lt (by omega) (hs10Sc' ▸ hs10Nx' ▸ hLift)
        · rw [hscBP_a.2.2.2.2.2, hs10A_idx.2.2.2.2.2.2.2] at hLift
          exact not_allocUnder_cons_of_lt (by omega) (hs10Sc' ▸ hs10Nx' ▸ hLift))
      (fun e he ↦ by
        simp only [cs, List.getElem_ofFn, uFin, vFin]
        refine ⟨by rw [hscBP_a.1]; exact hs10Pres _ e (hFresh 0 (by decide)),
          by rw [hscBP_a.2.1]; exact hs10Pres _ e (hFresh 1 (by decide)),
          by rw [hscBP_a.2.2.1]; exact hs10W9 e he,
          by rw [hscBP_a.2.2.2.1]; exact hs10W10 e he,
          by rw [hscBP_a.2.2.2.2.1]; exact hs10W11 e he,
          by rw [hscBP_a.2.2.2.2.2]; exact hs10W12 e he⟩) with
    ⟨sbBP, Wbp, Dbp, Rbp, Tbp, hEbBP, _, _, hsbBPA0, hsbBPPres, hZ01, hZGood, _, _, hWbp, hDbp⟩
  have hCallBP := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0, .reg 1])
    (arrArgs := [0, 1, 9, 10, 11, 12]) (retRegs := []) (retArrs := [13])
    (body := bitPairLinearProg) (s := s10)
    (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact WExpr.fits_reg (by rw [hs10E', hs2E.1]; omega)
      · exact WExpr.fits_reg (by rw [hs10E', hs2E.2.1]; omega)) hEbBP
  set s11 : PRAMState :=
    { s10 with
      mem := sbBP.mem
      env := writeRegs s10.env [] ((List.range 0).map sbBP.env)
      arrEnv := writeRegs s10.arrEnv [13] ((List.range 1).map sbBP.arrEnv)
      nextArr := s10.nextArr + 1 }
  have hs11Pres10 : ∀ aid j, ¬ AllocUnder s10.scope s10.nextArr aid →
      s11.mem aid j = s10.mem aid j :=
    fun aid j hNA ↦ hsbBPPres aid j fun hA ↦ hNA (AllocUnder.of_child hA)
  have hs11A5 : s11.arrEnv 5 = s.nextArr :: s.scope := by
    simp [s11, List.range_one, hs10A_idx.2.2.1]
  have hs11A6 : s11.arrEnv 6 = (s.nextArr + 1) :: s.scope := by
    simp [s11, List.range_one, hs10A_idx.2.2.2.1]
  have hs11A13 : s11.arrEnv 13 = sbBP.arrEnv 0 := by simp [s11, List.range_one]
  have hs11Val5 : ∀ v < n_r, s11.mem (s11.arrEnv 5) v = f0 v := fun v hv ↦ by
    rw [hs11A5, hs11Pres10 _ v (by
          rw [hs10Sc', hs10Nx']; exact not_allocUnder_cons_of_lt (by omega)),
      ← hs10A_idx.2.2.1, hPres910 _ v (by
        rw [hs10A_idx.2.2.1, hs9Sc, hs8Sc, hs7Sc, hs6Sc', hs9Nx, hs8Nx, hs7Nx, hs6Nx']
        exact not_allocUnder_cons_of_lt (by omega)), hs10AOth 5 (by omega)]
    exact (h58_s9.1 v hv).1
  have hs11Val6 : ∀ v < n_r, s11.mem (s11.arrEnv 6) v = f1 v := fun v hv ↦ by
    rw [hs11A6, hs11Pres10 _ v (by
          rw [hs10Sc', hs10Nx']; exact not_allocUnder_cons_of_lt (by omega)),
      ← hs10A_idx.2.2.2.1, hPres910 _ v (by
        rw [hs10A_idx.2.2.2.1, hs9Sc, hs8Sc, hs7Sc, hs6Sc', hs9Nx, hs8Nx, hs7Nx, hs6Nx']
        exact not_allocUnder_cons_of_lt (by omega)), hs10AOth 6 (by omega)]
    exact (h58_s9.2.1 v hv).1
  -- Step 12: allocate output `alphaNew` (`arr 0`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 0) (var := 15)
      (countExpr := .reg 0)
      (valExpr := .ite (.load 13 (.reg 15)) (.load 6 (.reg 15)) (.load 5 (.reg 15))) (s := s11)
      (WExpr.fits_reg (by change s10.env 0 < 2 ^ w; rw [hs10E', hs2E.1]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by change v < s10.env 0 at hv; rw [hs10E', hs2E.1] at hv; exact hv
        have hb := hfBnd v hvn
        exact ⟨by omega, WExpr.fits_ite
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs11A13]
                change sbBP.mem (sbBP.arrEnv 0) v < 2 ^ w
                have := hZ01 v hvn; omega))
          (fun _ ↦ WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp [hs11Val6 v hvn]; omega))
          (fun _ ↦ WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp [hs11Val5 v hvn]; omega))⟩) with
    ⟨s12, hE12, hs12Sc, hs12Nx, hs12A0, _, _, hs12W, hs12O, _, _⟩
  let z : Fin n_r → Bool := fun v ↦ decide (sbBP.mem (sbBP.arrEnv 0) v.1 = 1)
  have hs12Val : ∀ v (hv : v < n_r),
      s12.mem (s12.arrEnv 0) v = if z ⟨v, hv⟩ then f1 v else f0 v := fun v hv ↦ by
    rw [hs12A0, hs12W v (by change v < s10.env 0; rw [hs10E', hs2E.1]; exact hv)]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_ite, Function.update_self, hs11A13,
        hs11Val5 v hv, hs11Val6 v hv, z]
    change (if sbBP.mem (sbBP.arrEnv 0) v ≠ 0 then f1 v else f0 v) = _
    have h01 := hZ01 v hv
    by_cases hz : sbBP.mem (sbBP.arrEnv 0) v = 1
    · simp [hz]
    · have hz0 : sbBP.mem (sbBP.arrEnv 0) v = 0 := by omega
      simp [hz0]
  have hs12Pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s12.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs12O aid j (AllocUnder.ne_of_not hNA (by
        rw [show s11.scope = s.scope from hs10Sc']
        exact AllocUnder.mono (by change s.nextArr ≤ s10.nextArr + 1; omega)
          (AllocUnder.self _ _)))).trans
      ((hs11Pres10 aid j fun hA ↦ hNA (AllocUnder.mono (by omega) (hs10Sc' ▸ hA))).trans
        (hs10Pres aid j hNA))
  -- Potential minimization via `bitPair_min_of_goodPoint` + `ceilDiv_edgeBiPot_bounds`
  have hcBnd : ∀ e : Fin m_r,
      c00 e ≤ 2 * S + 1 ∧ c01 e ≤ 2 * S + 1 ∧ c10 e ≤ 2 * S + 1 ∧ c11 e ≤ 2 * S + 1 := fun e ↦ by
    have hEd := hEdge e.1 e.2; have hWe := hW e.1 e.2
    have h00 := (ceilDiv_edgeBiPot_bounds hH (hfBnd _ hEd.1).1 (hfBnd _ hEd.2.1).1
      (W₀ := s.mem (s.arrEnv 2) e.1) (W₁ := s.mem (s.arrEnv 3) e.1)).1
    have h01 := (ceilDiv_edgeBiPot_bounds hH (hfBnd _ hEd.1).1 (hfBnd _ hEd.2.1).2
      (W₀ := s.mem (s.arrEnv 2) e.1) (W₁ := s.mem (s.arrEnv 3) e.1)).1
    have h10 := (ceilDiv_edgeBiPot_bounds hH (hfBnd _ hEd.1).2 (hfBnd _ hEd.2.1).1
      (W₀ := s.mem (s.arrEnv 2) e.1) (W₁ := s.mem (s.arrEnv 3) e.1)).1
    have h11 := (ceilDiv_edgeBiPot_bounds hH (hfBnd _ hEd.1).2 (hfBnd _ hEd.2.1).2
      (W₀ := s.mem (s.arrEnv 2) e.1) (W₁ := s.mem (s.arrEnv 3) e.1)).1
    exact ⟨by dsimp only [c00]; omega, by dsimp only [c01]; omega,
      by dsimp only [c10]; omega, by dsimp only [c11]; omega⟩
  have hMin := bitPair_min_of_goodPoint uFin vFin c00 c01 c10 c11 (fun _ ↦ 2 * S + 1) hcBnd
    (fun e hEq ↦ (hEdge e.1 e.2).2.2 (congrArg Fin.val hEq)) hZGood
  have hPotLe :
      (∑ e : Fin m_r,
        edgeBiPot H (s12.mem (s12.arrEnv 0) (s.mem (s.arrEnv 0) e.1))
          (s12.mem (s12.arrEnv 0) (s.mem (s.arrEnv 1) e.1))
          (s.mem (s.arrEnv 2) e.1 : ℝ) (s.mem (s.arrEnv 3) e.1 : ℝ)) ≤
      (∑ e : Fin m_r,
        edgeBiPot (2 * H) (s.mem (s.arrEnv 4) (s.mem (s.arrEnv 0) e.1))
          (s.mem (s.arrEnv 4) (s.mem (s.arrEnv 1) e.1))
          (s.mem (s.arrEnv 2) e.1 : ℝ) (s.mem (s.arrEnv 3) e.1 : ℝ)) + (m_r : ℝ) := by
    have hL : (∑ e : Fin m_r,
        edgeBiPot H (s12.mem (s12.arrEnv 0) (s.mem (s.arrEnv 0) e.1))
          (s12.mem (s12.arrEnv 0) (s.mem (s.arrEnv 1) e.1))
          (s.mem (s.arrEnv 2) e.1 : ℝ) (s.mem (s.arrEnv 3) e.1 : ℝ)) ≤
        ∑ e : Fin m_r,
          (match z (uFin e), z (vFin e) with
           | false, false => (c00 e : ℝ) | false, true => (c01 e : ℝ)
           | true, false => (c10 e : ℝ) | true, true => (c11 e : ℝ)) := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      have hEd := hEdge e.1 e.2
      rw [hs12Val _ hEd.1, hs12Val _ hEd.2.1]
      change edgeBiPot H (if z (uFin e) then f1 _ else f0 _)
          (if z (vFin e) then f1 _ else f0 _) _ _ ≤ _
      cases z (uFin e) <;> cases z (vFin e)
      · exact (ceilDiv_edgeBiPot_bounds hH (hfBnd _ hEd.1).1 (hfBnd _ hEd.2.1).1
          (W₀ := s.mem (s.arrEnv 2) e.1) (W₁ := s.mem (s.arrEnv 3) e.1)).2.1
      · exact (ceilDiv_edgeBiPot_bounds hH (hfBnd _ hEd.1).1 (hfBnd _ hEd.2.1).2
          (W₀ := s.mem (s.arrEnv 2) e.1) (W₁ := s.mem (s.arrEnv 3) e.1)).2.1
      · exact (ceilDiv_edgeBiPot_bounds hH (hfBnd _ hEd.1).2 (hfBnd _ hEd.2.1).1
          (W₀ := s.mem (s.arrEnv 2) e.1) (W₁ := s.mem (s.arrEnv 3) e.1)).2.1
      · exact (ceilDiv_edgeBiPot_bounds hH (hfBnd _ hEd.1).2 (hfBnd _ hEd.2.1).2
          (W₀ := s.mem (s.arrEnv 2) e.1) (W₁ := s.mem (s.arrEnv 3) e.1)).2.1
    have hR : ∑ e : Fin m_r, ((c00 e : ℝ) + c01 e + c10 e + c11 e) / 4 ≤
        (∑ e : Fin m_r,
          edgeBiPot (2 * H) (s.mem (s.arrEnv 4) (s.mem (s.arrEnv 0) e.1))
            (s.mem (s.arrEnv 4) (s.mem (s.arrEnv 1) e.1))
            (s.mem (s.arrEnv 2) e.1 : ℝ) (s.mem (s.arrEnv 3) e.1 : ℝ)) + (m_r : ℝ) := by
      have hTerm : ∀ e : Fin m_r,
          ((c00 e : ℝ) + c01 e + c10 e + c11 e) / 4 ≤
            edgeBiPot (2 * H) (s.mem (s.arrEnv 4) (s.mem (s.arrEnv 0) e.1))
              (s.mem (s.arrEnv 4) (s.mem (s.arrEnv 1) e.1))
              (s.mem (s.arrEnv 2) e.1 : ℝ) (s.mem (s.arrEnv 3) e.1 : ℝ) + 1 := fun e ↦ by
        have hEd := hEdge e.1 e.2
        have h00 := (ceilDiv_edgeBiPot_bounds hH (hfBnd _ hEd.1).1 (hfBnd _ hEd.2.1).1
          (W₀ := s.mem (s.arrEnv 2) e.1) (W₁ := s.mem (s.arrEnv 3) e.1)).2.2
        have h01 := (ceilDiv_edgeBiPot_bounds hH (hfBnd _ hEd.1).1 (hfBnd _ hEd.2.1).2
          (W₀ := s.mem (s.arrEnv 2) e.1) (W₁ := s.mem (s.arrEnv 3) e.1)).2.2
        have h10 := (ceilDiv_edgeBiPot_bounds hH (hfBnd _ hEd.1).2 (hfBnd _ hEd.2.1).1
          (W₀ := s.mem (s.arrEnv 2) e.1) (W₁ := s.mem (s.arrEnv 3) e.1)).2.2
        have h11 := (ceilDiv_edgeBiPot_bounds hH (hfBnd _ hEd.1).2 (hfBnd _ hEd.2.1).2
          (W₀ := s.mem (s.arrEnv 2) e.1) (W₁ := s.mem (s.arrEnv 3) e.1)).2.2
        have hAvg := edgeBiPot_avg_eq hH (hAlpha _ hEd.1) (hAlpha _ hEd.2.1)
          (s.mem (s.arrEnv 2) e.1 : ℝ) (s.mem (s.arrEnv 3) e.1 : ℝ)
        dsimp only [c00, c01, c10, c11, f0, f1] at h00 h01 h10 h11 ⊢
        linarith
      calc ∑ e : Fin m_r, ((c00 e : ℝ) + c01 e + c10 e + c11 e) / 4
          ≤ ∑ e : Fin m_r,
              (edgeBiPot (2 * H) (s.mem (s.arrEnv 4) (s.mem (s.arrEnv 0) e.1))
                (s.mem (s.arrEnv 4) (s.mem (s.arrEnv 1) e.1))
                (s.mem (s.arrEnv 2) e.1 : ℝ) (s.mem (s.arrEnv 3) e.1 : ℝ) + 1) :=
            Finset.sum_le_sum fun e _ ↦ hTerm e
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact le_trans hL (le_trans hMin hR)
  refine ⟨s12, _, _, _, _,
    Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 (Eval.seq hE5 (Eval.seq hE6
      (Eval.seq hE7 (Eval.seq hE8 (Eval.seq hE9 (Eval.seq hE10 (Eval.seq hCallBP hE12)))))))))),
    hs12Sc.trans hs10Sc', by rw [hs12Nx]; change s.nextArr < s10.nextArr + 1 + 1; omega,
    by rw [hs12A0]; change AllocUnder s.scope s.nextArr ((s10.nextArr + 1) :: s10.scope)
       rw [hs10Sc']; exact AllocUnder.mono (by omega) (AllocUnder.self _ _),
    hs12Pres,
    fun v hv ↦ by
      rw [hs12Val v hv]
      have hsp := splitAlpha_spec (hAlpha v hv)
      have hep := splitAlpha_endpoints (α := s.mem (s.arrEnv 4) v) (H := H)
      cases z ⟨v, hv⟩
      · exact ⟨hsp.1, fun h0 ↦ (hep.1 h0).1, fun h2H ↦ (hep.2 h2H).1⟩
      · exact ⟨hsp.2.1, fun h0 ↦ (hep.1 h0).2, fun h2H ↦ (hep.2 h2H).2⟩,
    hPotLe, ?_, ?_⟩
  · have hC0 : (WExpr.reg 0).eval w s2.mem s2.arrEnv s2.env = n_r := hs2E.1
    have hC1 : (WExpr.reg 0).eval w s3.mem s3.arrEnv s3.env = n_r := hs3E.symm ▸ hs2E.1
    have hC2 : (WExpr.reg 0).eval w s4.mem s4.arrEnv s4.env = n_r := (hs4E.trans hs3E).symm ▸ hs2E.1
    have hC3 : (WExpr.reg 0).eval w s5.mem s5.arrEnv s5.env = n_r :=
      (hs5E.trans (hs4E.trans hs3E)).symm ▸ hs2E.1
    have hC4 : (WExpr.reg 1).eval w s6.mem s6.arrEnv s6.env = m_r := hs6E'.symm ▸ hs2E.2.1
    have hC5 : (WExpr.reg 1).eval w s7.mem s7.arrEnv s7.env = m_r :=
      (hs7E.trans hs6E').symm ▸ hs2E.2.1
    have hC6 : (WExpr.reg 1).eval w s8.mem s8.arrEnv s8.env = m_r :=
      (hs8E.trans (hs7E.trans hs6E')).symm ▸ hs2E.2.1
    have hC7 : (WExpr.reg 1).eval w s9.mem s9.arrEnv s9.env = m_r :=
      (hs9E.trans (hs8E.trans (hs7E.trans hs6E'))).symm ▸ hs2E.2.1
    have hC8 : (WExpr.reg 0).eval w s11.mem s11.arrEnv s11.env = n_r := hs10E'.symm ▸ hs2E.1
    rw [hC0, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8]
    simp only [splitCostExpr, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, WExpr.cost_ite,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  · simp only [splitCostExpr, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, WExpr.cost_ite,
      List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    have hPos : 1 ≤ (Nat.clog 2 (n_r + 1) + 1) * (Nat.clog 2 m_r + 1) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have h2200 : 2200 * (Nat.clog 2 (n_r + 1) + 1) * (Nat.clog 2 m_r + 1) ≤
        2300 * (Nat.clog 2 (n_r + 1) + 1) * (Nat.clog 2 m_r + 1) := by
      have : 2200 * (Nat.clog 2 (n_r + 1) + 1) * (Nat.clog 2 m_r + 1) =
          2200 * ((Nat.clog 2 (n_r + 1) + 1) * (Nat.clog 2 m_r + 1)) := by ring
      have : 2300 * (Nat.clog 2 (n_r + 1) + 1) * (Nat.clog 2 m_r + 1) =
          2300 * ((Nat.clog 2 (n_r + 1) + 1) * (Nat.clog 2 m_r + 1)) := by ring
      omega
    omega

end Papers.arxiv_2608_08296
