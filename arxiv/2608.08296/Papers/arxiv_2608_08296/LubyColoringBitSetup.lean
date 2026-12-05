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

public import Papers.arxiv_2608_08296.LubyColoringStep
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete Single Color-Bit Bisection for Luby's `(deg + 1)`-Coloring

This module defines `sliceEdgePot` and `lubyColorBitRoundProg`, and proves
`eval_lubyColorBitRoundProg`, executing one full color-bit bisection of Luby's (1993) §4
algorithm on a CREW PRAM.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Complete Single Color-Bit Bisection (`lubyColorBitRoundProg`) -/

/-- Edge collision potential `1 / max (hi u - lo u) (hi v - lo v)` if `pref u = pref v`, else 0. -/
noncomputable def sliceEdgePot (lo hi pref : ℕ → ℕ) (u v : ℕ) : ℝ :=
  if pref u = pref v then
    (1 : ℝ) / max ((hi u - lo u : ℕ) : ℝ) ((hi v - lo v : ℕ) : ℝ)
  else 0

/-- Evaluation of `sliceEdgePot` when both endpoints share the same color prefix. -/
theorem sliceEdgePot_of_eq {lo hi pref : ℕ → ℕ} {u v : ℕ} (h : pref u = pref v) :
    sliceEdgePot lo hi pref u v =
      (1 : ℝ) / max ((hi u - lo u : ℕ) : ℝ) ((hi v - lo v : ℕ) : ℝ) := by
  simp [sliceEdgePot, h]

/-- Evaluation of `sliceEdgePot` when the endpoints have distinct color prefixes. -/
theorem sliceEdgePot_of_ne {lo hi pref : ℕ → ℕ} {u v : ℕ} (h : pref u ≠ pref v) :
    sliceEdgePot lo hi pref u v = 0 := by
  simp [sliceEdgePot, h]

private def lubyEdgeWeightExpr (aReg : ℕ) : WExpr :=
  let u := WExpr.load 0 (.reg 15)
  let v := WExpr.load 1 (.reg 15)
  let au := WExpr.load aReg u
  let av := WExpr.load aReg v
  let mx := WExpr.ite (.lt au av) av au
  .ite (.eq (.load 5 u) (.load 5 v))
    (.ite au
      (.ite av
        (.div (.sub (.add (.reg 4) mx) (.const 1)) mx)
        (.const 0))
      (.const 0))
    (.const 0)

/-- Setup phase of `lubyColorBitRoundProg`: computes palette midpoints, half-slice sizes,
initial fractional weights, and scaled edge collision weights. -/
def lubyBitRoundSetupProg : PRAMProg :=
  .seq (.call [.reg 0, .reg 5, .reg 6] [2, 3, 4] [] [6] lubyBSearchBitProg) <|
  .seq (.allocFill 7 15 (.reg 0) (.sub (.load 6 (.reg 15)) (.load 3 (.reg 15)))) <|
  .seq (.allocFill 8 15 (.reg 0) (.sub (.load 4 (.reg 15)) (.load 6 (.reg 15)))) <|
  .seq (.allocFill 9 15 (.reg 0)
    (.div (.mul (.reg 3) (.load 7 (.reg 15))) (.sub (.load 4 (.reg 15)) (.load 3 (.reg 15))))) <|
  .seq (.allocFill 10 15 (.reg 1) (lubyEdgeWeightExpr 7)) <|
  .seq (.allocFill 11 15 (.reg 1) (lubyEdgeWeightExpr 8)) <|
  .seq (.setReg 8 (.add (.mul (.const 2) (.reg 4)) (.const 1))) <|
  .setReg 9 (.reg 3)


/-- Ceiling-division bounds for scaled inverse-palette edge weights. -/
theorem ceilDiv_weight_bounds {S M : ℕ} (hS : 1 ≤ S) (hM : 1 ≤ M) :
    let w := (S + M - 1) / M
    w ≤ S ∧ (S : ℝ) / M ≤ (w : ℝ) ∧ (w : ℝ) ≤ (S : ℝ) / M + 1 := by
  intro w
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hLeSM : S + M - 1 ≤ M * S := by
    calc S + M - 1 = S + (M - 1) * 1 := by omega
      _ ≤ S + (M - 1) * S := Nat.add_le_add_left (Nat.mul_le_mul_left (M - 1) hS) S
      _ = M * S := by
        have hSM : S ≤ M * S := Nat.le_mul_of_pos_left S (by omega)
        rw [Nat.sub_mul, one_mul]; omega
  have hwLe : w ≤ S := by
    have h1 := Nat.div_le_div_right (c := M) hLeSM
    rwa [Nat.mul_div_cancel_left S hM] at h1
  have hGe : S ≤ w * M := by
    have hdiv : M * w + (S + M - 1) % M = S + M - 1 := Nat.div_add_mod (S + M - 1) M
    have hmod := Nat.mod_lt (S + M - 1) hM
    have hEq : M * w = w * M := mul_comm M w
    omega
  have hLe : w * M ≤ S + M := by
    have h1 : M * w ≤ S + M - 1 := Nat.mul_div_le (S + M - 1) M
    have hEq : M * w = w * M := mul_comm M w
    omega
  refine ⟨hwLe, ?_, ?_⟩
  · rw [div_le_iff₀ hMR]; exact_mod_cast hGe
  · have hR : (w : ℝ) * M ≤ (S : ℝ) + M := by exact_mod_cast hLe
    have hD := div_le_div_of_nonneg_right hR (le_of_lt hMR)
    have hNe : (M : ℝ) ≠ 0 := ne_of_gt hMR
    rw [mul_div_cancel_right₀ _ hNe, add_div, div_self hNe] at hD
    exact hD

private theorem lubyEdgeWeightExpr_fits_eval {w n_r m_r S totalPal colorBound : ℕ}
    {s st : PRAMState}
    (hw : 4 ≤ w)
    (hBndBP : 16 * (n_r + m_r + 2) < 2 ^ w)
    (hBndC : 4 * (colorBound + totalPal + S + 2) < 2 ^ w)
    (he4 : st.env 4 = S)
    (hEdge : ∀ e < m_r,
      s.mem (s.arrEnv 0) e < n_r ∧ s.mem (s.arrEnv 1) e < n_r ∧
      s.mem (s.arrEnv 0) e ≠ s.mem (s.arrEnv 1) e)
    (hPref : ∀ v < n_r, s.mem (s.arrEnv 5) v < colorBound)
    {aReg : ℕ} {aF : ℕ → ℕ}
    (h015 : ∀ r ∈ [0, 1, 5],
      st.arrEnv r = s.arrEnv r ∧ ∀ j, st.mem (s.arrEnv r) j = s.mem (s.arrEnv r) j)
    (haF : ∀ v < n_r, st.mem (st.arrEnv aReg) v = aF v ∧ aF v ≤ totalPal)
    {e : ℕ} (he : e < m_r) :
    (lubyEdgeWeightExpr aReg).Fits w st.mem st.arrEnv (Function.update st.env 15 e) ∧
    (lubyEdgeWeightExpr aReg).eval w st.mem st.arrEnv (Function.update st.env 15 e) =
      (if s.mem (s.arrEnv 5) (s.mem (s.arrEnv 0) e) =
          s.mem (s.arrEnv 5) (s.mem (s.arrEnv 1) e) then
        if aF (s.mem (s.arrEnv 0) e) ≠ 0 ∧ aF (s.mem (s.arrEnv 1) e) ≠ 0 then
          (S + max (aF (s.mem (s.arrEnv 0) e)) (aF (s.mem (s.arrEnv 1) e)) - 1) /
            max (aF (s.mem (s.arrEnv 0) e)) (aF (s.mem (s.arrEnv 1) e))
        else 0
       else 0) := by
  have hEd := hEdge e he
  let u := s.mem (s.arrEnv 0) e; let v := s.mem (s.arrEnv 1) e
  have h0 := h015 0 (by decide); have h1 := h015 1 (by decide); have h5 := h015 5 (by decide)
  have hU : (WExpr.load 0 (.reg 15)).Fits w st.mem st.arrEnv (Function.update st.env 15 e) ∧
      (WExpr.load 0 (.reg 15)).eval w st.mem st.arrEnv (Function.update st.env 15 e) =
        s.mem (s.arrEnv 0) e :=
    ⟨WExpr.fits_load (WExpr.fits_reg (by simp; omega))
      (by simp only [WExpr.eval_reg, Function.update_self, h0.1, h0.2]; omega),
     by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, h0.1, h0.2]⟩
  have hV : (WExpr.load 1 (.reg 15)).Fits w st.mem st.arrEnv (Function.update st.env 15 e) ∧
      (WExpr.load 1 (.reg 15)).eval w st.mem st.arrEnv (Function.update st.env 15 e) =
        s.mem (s.arrEnv 1) e :=
    ⟨WExpr.fits_load (WExpr.fits_reg (by simp; omega))
      (by simp only [WExpr.eval_reg, Function.update_self, h1.1, h1.2]; omega),
     by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, h1.1, h1.2]⟩
  have hAu : st.mem (st.arrEnv aReg) (s.mem (s.arrEnv 0) e) = aF (s.mem (s.arrEnv 0) e) ∧
      aF (s.mem (s.arrEnv 0) e) ≤ totalPal := haF u hEd.1
  have hAv : st.mem (st.arrEnv aReg) (s.mem (s.arrEnv 1) e) = aF (s.mem (s.arrEnv 1) e) ∧
      aF (s.mem (s.arrEnv 1) e) ≤ totalPal := haF v hEd.2.1
  have hAuF : (WExpr.load aReg (.load 0 (.reg 15))).Fits w st.mem st.arrEnv
      (Function.update st.env 15 e) :=
    WExpr.fits_load hU.1 (by rw [hU.2, hAu.1]; omega)
  have hAvF : (WExpr.load aReg (.load 1 (.reg 15))).Fits w st.mem st.arrEnv
      (Function.update st.env 15 e) :=
    WExpr.fits_load hV.1 (by rw [hV.2, hAv.1]; omega)
  have hAuE : (WExpr.load aReg (.load 0 (.reg 15))).eval w st.mem st.arrEnv
      (Function.update st.env 15 e) = aF (s.mem (s.arrEnv 0) e) := by
    simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, h0.1, h0.2, hAu.1]
  have hAvE : (WExpr.load aReg (.load 1 (.reg 15))).eval w st.mem st.arrEnv
      (Function.update st.env 15 e) = aF (s.mem (s.arrEnv 1) e) := by
    simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, h1.1, h1.2, hAv.1]
  have hMxE : (WExpr.ite (.lt (.load aReg (.load 0 (.reg 15))) (.load aReg (.load 1 (.reg 15))))
      (.load aReg (.load 1 (.reg 15))) (.load aReg (.load 0 (.reg 15)))).eval w st.mem st.arrEnv
      (Function.update st.env 15 e) =
      max (aF (s.mem (s.arrEnv 0) e)) (aF (s.mem (s.arrEnv 1) e)) := by
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WExpr.eval_ite, WordBinOp.eval_lt,
        Function.update_self, h0.1, h0.2, h1.1, h1.2, hAu.1, hAv.1]
    by_cases hlt : aF (s.mem (s.arrEnv 0) e) < aF (s.mem (s.arrEnv 1) e) <;>
      simp [hlt, max_def] <;> omega
  have hMxF : (WExpr.ite (.lt (.load aReg (.load 0 (.reg 15))) (.load aReg (.load 1 (.reg 15))))
      (.load aReg (.load 1 (.reg 15))) (.load aReg (.load 0 (.reg 15)))).Fits w st.mem st.arrEnv
      (Function.update st.env 15 e) :=
    WExpr.fits_ite (WExpr.fits_lt (by omega) hAuF hAvF) (fun _ ↦ hAvF) (fun _ ↦ hAuF)
  have hP5uF : (WExpr.load 5 (.load 0 (.reg 15))).Fits w st.mem st.arrEnv
      (Function.update st.env 15 e) :=
    WExpr.fits_load hU.1 (by
      rw [hU.2, h5.1, h5.2]; have := hPref (s.mem (s.arrEnv 0) e) hEd.1; omega)
  have hP5vF : (WExpr.load 5 (.load 1 (.reg 15))).Fits w st.mem st.arrEnv
      (Function.update st.env 15 e) :=
    WExpr.fits_load hV.1 (by
      rw [hV.2, h5.1, h5.2]; have := hPref (s.mem (s.arrEnv 1) e) hEd.2.1; omega)
  have hFit : (lubyEdgeWeightExpr aReg).Fits w st.mem st.arrEnv (Function.update st.env 15 e) :=
    WExpr.fits_ite (WExpr.fits_eq (by omega) hP5uF hP5vF)
      (fun _ ↦ WExpr.fits_ite hAuF
        (fun hAuNe ↦ WExpr.fits_ite hAvF
          (fun hAvNe ↦ WExpr.fits_div
            (WExpr.fits_sub
              (WExpr.fits_add
                (WExpr.fits_reg (by
                  rw [Function.update_of_ne (by decide : (4 : ℕ) ≠ 15), he4]; omega))
                hMxF
                (by
                  rw [show (WExpr.reg 4).eval w st.mem st.arrEnv (Function.update st.env 15 e) = S
                    by simp only [WExpr.eval_reg, Function.update_of_ne (by decide : (4 : ℕ) ≠ 15),
                        he4], hMxE]
                  omega))
              (WExpr.fits_const (c := 1) (by omega)))
            hMxF (by rw [hMxE]; rw [hAuE] at hAuNe; omega))
          (fun _ ↦ WExpr.fits_const (c := 0) (by omega)))
        (fun _ ↦ WExpr.fits_const (c := 0) (by omega)))
      (fun _ ↦ WExpr.fits_const (c := 0) (by omega))
  refine ⟨hFit, ?_⟩
  unfold lubyEdgeWeightExpr
  change (if (WExpr.eq (.load 5 (.load 0 (.reg 15))) (.load 5 (.load 1 (.reg 15)))).eval
        w st.mem st.arrEnv (Function.update st.env 15 e) ≠ 0 then
      if (WExpr.load aReg (.load 0 (.reg 15))).eval
          w st.mem st.arrEnv (Function.update st.env 15 e) ≠ 0 then
        if (WExpr.load aReg (.load 1 (.reg 15))).eval
            w st.mem st.arrEnv (Function.update st.env 15 e) ≠ 0 then
          ((WExpr.reg 4).eval w st.mem st.arrEnv (Function.update st.env 15 e) +
            (WExpr.ite (.lt (.load aReg (.load 0 (.reg 15))) (.load aReg (.load 1 (.reg 15))))
              (.load aReg (.load 1 (.reg 15))) (.load aReg (.load 0 (.reg 15)))).eval
              w st.mem st.arrEnv (Function.update st.env 15 e) - 1) /
          (WExpr.ite (.lt (.load aReg (.load 0 (.reg 15))) (.load aReg (.load 1 (.reg 15))))
            (.load aReg (.load 1 (.reg 15))) (.load aReg (.load 0 (.reg 15)))).eval
            w st.mem st.arrEnv (Function.update st.env 15 e)
        else 0
      else 0
    else 0) = _
  have hEqE : (WExpr.eq (.load 5 (.load 0 (.reg 15))) (.load 5 (.load 1 (.reg 15)))).eval
      w st.mem st.arrEnv (Function.update st.env 15 e) =
      if s.mem (s.arrEnv 5) (s.mem (s.arrEnv 0) e) =
          s.mem (s.arrEnv 5) (s.mem (s.arrEnv 1) e) then 1 else 0 := by
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_eq,
        Function.update_self, h0.1, h0.2, h1.1, h1.2, h5.1, h5.2]
  have hR4E : (WExpr.reg 4).eval w st.mem st.arrEnv (Function.update st.env 15 e) = S := by
    simp only [WExpr.eval_reg, Function.update_of_ne (by decide : (4 : ℕ) ≠ 15), he4]
  rw [hEqE, hAuE, hAvE, hR4E, hMxE]
  by_cases hp : s.mem (s.arrEnv 5) (s.mem (s.arrEnv 0) e) =
      s.mem (s.arrEnv 5) (s.mem (s.arrEnv 1) e)
  · simp only [hp, ↓reduceIte]
    by_cases h1' : aF (s.mem (s.arrEnv 0) e) = 0
    · simp [h1']
    · by_cases h2' : aF (s.mem (s.arrEnv 1) e) = 0
      · simp [h1', h2']
      · simp [h1', h2']
  · simp [hp]

/-- Exact CREW PRAM specification of `lubyBitRoundSetupProg`. -/
theorem eval_lubyBitRoundSetupProg {w n_r m_r t S b bsSteps totalPal colorBound : ℕ}
    {s : PRAMState}
    (hw : 4 ≤ w) (ht : 1 ≤ t) (hS : 1 ≤ S)
    (hBndBS : 8 * (n_r + totalPal + bsSteps + 2 ^ b + 2) < 2 ^ w)
    (hBndBP : 16 * (n_r + m_r + 2) < 2 ^ w)
    (hBndP : 2 ^ t * (totalPal + 1) < 2 ^ w)
    (hBndC : 4 * (colorBound + totalPal + S + t + 2) < 2 ^ w)
    (he0 : s.env 0 = n_r) (he1 : s.env 1 = m_r) (he2 : s.env 2 = t)
    (he3 : s.env 3 = 2 ^ t) (he4 : s.env 4 = S) (he5 : s.env 5 = 2 ^ b) (he6 : s.env 6 = bsSteps)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hEdge : ∀ e < m_r,
      s.mem (s.arrEnv 0) e < n_r ∧ s.mem (s.arrEnv 1) e < n_r ∧
      s.mem (s.arrEnv 0) e ≠ s.mem (s.arrEnv 1) e)
    (hSlice : ∀ v < n_r,
      s.mem (s.arrEnv 3) v < s.mem (s.arrEnv 4) v ∧
      s.mem (s.arrEnv 4) v ≤ totalPal ∧
      s.mem (s.arrEnv 4) v - s.mem (s.arrEnv 3) v < 2 ^ bsSteps)
    (hPalFit : ∀ i < totalPal, s.mem (s.arrEnv 2) i < colorBound)
    (hInc : ∀ v < n_r, ∀ i j,
      s.mem (s.arrEnv 3) v ≤ i → i < j → j < s.mem (s.arrEnv 4) v →
      s.mem (s.arrEnv 2) i < s.mem (s.arrEnv 2) j)
    (hPref : ∀ v < n_r,
      s.mem (s.arrEnv 5) v < colorBound ∧
      ∀ i, s.mem (s.arrEnv 3) v ≤ i → i < s.mem (s.arrEnv 4) v →
        s.mem (s.arrEnv 2) i / 2 ^ (b + 1) = s.mem (s.arrEnv 5) v) :
    let midF := fun v ↦
      paletteBitSplit (s.mem (s.arrEnv 2)) (s.mem (s.arrEnv 3) v) (s.mem (s.arrEnv 4) v) b
    let a0F := fun v ↦ midF v - s.mem (s.arrEnv 3) v
    let a1F := fun v ↦ s.mem (s.arrEnv 4) v - midF v
    let W0F := fun e ↦
      let u := s.mem (s.arrEnv 0) e; let v := s.mem (s.arrEnv 1) e
      if s.mem (s.arrEnv 5) u = s.mem (s.arrEnv 5) v then
        if a0F u ≠ 0 ∧ a0F v ≠ 0 then
          (S + max (a0F u) (a0F v) - 1) / max (a0F u) (a0F v) else 0 else 0
    let W1F := fun e ↦
      let u := s.mem (s.arrEnv 0) e; let v := s.mem (s.arrEnv 1) e
      if s.mem (s.arrEnv 5) u = s.mem (s.arrEnv 5) v then
        if a1F u ≠ 0 ∧ a1F v ≠ 0 then
          (S + max (a1F u) (a1F v) - 1) / max (a1F u) (a1F v) else 0 else 0
    ∃ s8 Ws Ds Rs Ts,
      Eval .crew w lubyBitRoundSetupProg s s8 Ws Ds Rs Ts ∧
      s8.scope = s.scope ∧ s8.nextArr = s.nextArr + 6 ∧
      s8.env 0 = n_r ∧ s8.env 1 = m_r ∧ s8.env 2 = t ∧
      s8.env 8 = 2 * S + 1 ∧ s8.env 9 = 2 ^ t ∧
      s8.arrEnv 0 = s.arrEnv 0 ∧ s8.arrEnv 1 = s.arrEnv 1 ∧
      s8.arrEnv 3 = s.arrEnv 3 ∧ s8.arrEnv 4 = s.arrEnv 4 ∧ s8.arrEnv 5 = s.arrEnv 5 ∧
      AllocUnder (s.nextArr :: s.scope) 0 (s8.arrEnv 6) ∧
      s8.arrEnv 9 = (s.nextArr + 3) :: s.scope ∧
      s8.arrEnv 10 = (s.nextArr + 4) :: s.scope ∧
      s8.arrEnv 11 = (s.nextArr + 5) :: s.scope ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s8.mem aid j = s.mem aid j) ∧
      (∀ v < n_r, s8.mem (s8.arrEnv 6) v = midF v) ∧
      (∀ e < m_r, s8.mem (s8.arrEnv 10) e = W0F e ∧ s8.mem (s8.arrEnv 11) e = W1F e) ∧
      (∀ e < m_r, W0F e ≤ S ∧ W1F e ≤ S) ∧
      (∀ v < n_r, s8.mem (s8.arrEnv 9) v ≤ 2 ^ t ∧
        (a0F v = 0 → s8.mem (s8.arrEnv 9) v = 0) ∧
        (a1F v = 0 → s8.mem (s8.arrEnv 9) v = 2 ^ t)) ∧
      (∑ e : Fin m_r,
        edgeBiPot (2 ^ t) (s8.mem (s8.arrEnv 9) (s.mem (s.arrEnv 0) e.1))
          (s8.mem (s8.arrEnv 9) (s.mem (s.arrEnv 1) e.1)) (W0F e.1 : ℝ) (W1F e.1 : ℝ)) ≤
        (S : ℝ) * (∑ e : Fin m_r,
          sliceEdgePot (s.mem (s.arrEnv 3)) (s.mem (s.arrEnv 4)) (s.mem (s.arrEnv 5))
            (s.mem (s.arrEnv 0) e.1) (s.mem (s.arrEnv 1) e.1)) +
          (S : ℝ) * ((3 : ℝ) * m_r / (2 ^ t : ℝ)) + (m_r : ℝ) ∧
      Ws ≤ 120 * (bsSteps + 1) * (n_r + 1) + 120 * (n_r + m_r + 2) ∧
      Ds ≤ 120 * (bsSteps + 1) + 160 := by
  intro midF a0F a1F W0F W1F
  have h2tPos : 0 < 2 ^ t := Nat.two_pow_pos t
  have h2tLt : 2 ^ t < 2 ^ w := by
    have : 2 ^ t ≤ 2 ^ t * (totalPal + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  -- Step 1: call `lubyBSearchBitProg` → `arr 6 = mid`
  let sc1 : PRAMState :=
    { mem := s.mem
      env := fun i ↦ ([WExpr.reg 0, .reg 5, .reg 6].map
        (WExpr.eval w s.mem s.arrEnv s.env)).getD i 0
      arrEnv := fun i ↦ s.arrEnv ([2, 3, 4].getD i 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  rcases eval_lubyBSearchBitProg (w := w) (n_r := n_r) (b := b) (steps := bsSteps)
      (totalPal := totalPal) (s := sc1) hw hBndBS
      (by simp [sc1, he0]) (by simp [sc1, he5])
      (by simp [sc1, he6])
      (fun r hr hA ↦ by
        have hL := AllocUnder.of_child hA
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact hFresh 2 (by decide) hL
        · exact hFresh 3 (by decide) hL
        · exact hFresh 4 (by decide) hL)
      (fun v hv ↦ ⟨le_of_lt (hSlice v hv).1, (hSlice v hv).2.1, (hSlice v hv).2.2⟩)
      (fun i hi ↦ lt_trans (hPalFit i hi) (by omega)) hInc
      (fun v hv ↦ ⟨s.mem (s.arrEnv 5) v, (hPref v hv).2⟩) with
    ⟨sb1, W1, D1, R1, T1, hEb1, _, _, hsb1A0, hsb1Pres, hMidVal, hW1, hD1⟩
  have hCall1 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0, .reg 5, .reg 6])
    (arrArgs := [2, 3, 4]) (retRegs := []) (retArrs := [6]) (body := lubyBSearchBitProg) (s := s)
    (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact WExpr.fits_reg (by rw [he0]; omega)
      · exact WExpr.fits_reg (by rw [he5]; omega)
      · exact WExpr.fits_reg (by rw [he6]; omega)) hEb1
  set s1 : PRAMState :=
    { s with
      mem := sb1.mem
      env := writeRegs s.env [] ((List.range 0).map sb1.env)
      arrEnv := writeRegs s.arrEnv [6] ((List.range 1).map sb1.arrEnv)
      nextArr := s.nextArr + 1 }
  have hs1Sc : s1.scope = s.scope := rfl
  have hs1Nx : s1.nextArr = s.nextArr + 1 := rfl
  have hs1Pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s1.mem aid j = s.mem aid j :=
    fun aid j hNA ↦ hsb1Pres aid j fun hA ↦ hNA (AllocUnder.of_child hA)
  have hs1A05 : ∀ r ∈ [0, 1, 2, 3, 4, 5], s1.arrEnv r = s.arrEnv r := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [s1, List.range_one]
  have hs1A6 : s1.arrEnv 6 = sb1.arrEnv 0 := by simp [s1, List.range_one]
  have hMidS : ∀ v < n_r,
      s.mem (s.arrEnv 3) v ≤ midF v ∧ midF v ≤ s.mem (s.arrEnv 4) v ∧
      (∀ i, s.mem (s.arrEnv 3) v ≤ i → i < midF v →
        s.mem (s.arrEnv 2) i / 2 ^ b = 2 * s.mem (s.arrEnv 5) v) ∧
      (∀ i, midF v ≤ i → i < s.mem (s.arrEnv 4) v →
        s.mem (s.arrEnv 2) i / 2 ^ b = 2 * s.mem (s.arrEnv 5) v + 1) := fun v hv ↦ by
    have hsp := paletteBitSplit_spec (le_of_lt (hSlice v hv).1) (hInc v hv) (hPref v hv).2
    exact ⟨hsp.1, hsp.2.1, fun i a b ↦ (hsp.2.2.1 i a b).2, fun i a b ↦ (hsp.2.2.2 i a b).2⟩
  have hs1Mid : ∀ v < n_r, s1.mem (s1.arrEnv 6) v = midF v := fun v hv ↦ by
    rw [hs1A6]; exact hMidVal v hv
  let alpha0F : ℕ → ℕ := fun v ↦ (2 ^ t * a0F v) / (s.mem (s.arrEnv 4) v - s.mem (s.arrEnv 3) v)
  -- Step 2–4: allocate `a0` (`arr 7`), `a1` (`arr 8`), `alpha0` (`arr 9`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 7) (var := 15)
      (countExpr := .reg 0) (valExpr := .sub (.load 6 (.reg 15)) (.load 3 (.reg 15))) (s := s1)
      (WExpr.fits_reg (by change s.env 0 < 2 ^ w; rw [he0]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by change v < s.env 0 at hv; rw [he0] at hv; exact hv
        have hm := hMidS v hvn; have hsl := hSlice v hvn
        exact ⟨by omega, WExpr.fits_sub
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs1Mid v hvn]; omega))
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs1A05 3 (by decide),
                hs1Pres _ v (hFresh 3 (by decide))]; omega))⟩) with
    ⟨s2, hE2, hs2Sc, hs2Nx, hs2A7, hs2AOth, hs2E, hs2W, hs2O, _, _⟩
  have hs2A6_na : ¬ AllocUnder s1.scope s1.nextArr (s1.arrEnv 6) := by
    rw [hs1A6]; exact not_allocUnder_succ_of_child hsb1A0
  have hs2Val7 : ∀ v < n_r, s2.mem (s2.arrEnv 7) v = a0F v := fun v hv ↦ by
    rw [hs2A7, hs2W v (by change v < s.env 0; rw [he0]; exact hv)]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_sub,
        Function.update_self, hs1Mid v hv, hs1A05 3 (by decide), hs1Pres _ v (hFresh 3 (by decide)),
        a0F]
  have hs2Pres1 : ∀ aid j, ¬ AllocUnder s1.scope s1.nextArr aid → s2.mem aid j = s1.mem aid j :=
    fun aid j hNA ↦ hs2O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 8) (var := 15)
      (countExpr := .reg 0) (valExpr := .sub (.load 4 (.reg 15)) (.load 6 (.reg 15))) (s := s2)
      (WExpr.fits_reg (by rw [hs2E]; change s.env 0 < 2 ^ w; rw [he0]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by rw [WExpr.eval_reg, hs2E] at hv; change v < s.env 0 at hv; omega
        have hm := hMidS v hvn; have hsl := hSlice v hvn
        have h4 : s2.mem (s2.arrEnv 4) v = s.mem (s.arrEnv 4) v := by
          rw [hs2AOth 4 (by omega), hs1A05 4 (by decide), hs2Pres1 _ v (fun hA ↦
            hFresh 4 (by decide) (AllocUnder.mono (by omega) (hs1Sc ▸ hA)))]
          exact hs1Pres _ v (hFresh 4 (by decide))
        have h6 : s2.mem (s2.arrEnv 6) v = midF v := by
          rw [hs2AOth 6 (by omega), hs2Pres1 _ v hs2A6_na]; exact hs1Mid v hvn
        exact ⟨by omega, WExpr.fits_sub
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, h4]; omega))
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, h6]; omega))⟩) with
    ⟨s3, hE3, hs3Sc, hs3Nx, hs3A8, hs3AOth, hs3E, hs3W, hs3O, _, _⟩
  have hs3Pres2 : ∀ aid j, ¬ AllocUnder s2.scope s2.nextArr aid → s3.mem aid j = s2.mem aid j :=
    fun aid j hNA ↦ hs3O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs3Val8 : ∀ v < n_r, s3.mem (s3.arrEnv 8) v = a1F v := fun v hv ↦ by
    rw [hs3A8, hs3W v (by rw [WExpr.eval_reg, hs2E]; change v < s.env 0; omega)]
    have h4 : s2.mem (s2.arrEnv 4) v = s.mem (s.arrEnv 4) v := by
      rw [hs2AOth 4 (by omega), hs1A05 4 (by decide), hs2Pres1 _ v (fun hA ↦
        hFresh 4 (by decide) (AllocUnder.mono (by omega) (hs1Sc ▸ hA)))]
      exact hs1Pres _ v (hFresh 4 (by decide))
    have h6 : s2.mem (s2.arrEnv 6) v = midF v := by
      rw [hs2AOth 6 (by omega), hs2Pres1 _ v hs2A6_na]; exact hs1Mid v hv
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_sub,
        Function.update_self, h4, h6, a1F]
  have hs3Val7 : ∀ v < n_r, s3.mem (s3.arrEnv 7) v = a0F v := fun v hv ↦ by
    rw [hs3AOth 7 (by omega), hs3Pres2 _ v (by
      rw [hs2A7, hs2Sc, hs2Nx]; exact not_allocUnder_cons_of_lt (by omega))]
    exact hs2Val7 v hv
  have hs3Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s3.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs3Pres2 aid j fun hA ↦ by
        rw [hs2Sc] at hA
        exact hNA (AllocUnder.mono (by omega) hA)).trans
      ((hs2Pres1 aid j fun hA ↦
        hNA (AllocUnder.mono (by change s.nextArr ≤ s.nextArr + 1; omega) hA)).trans
        (hs1Pres aid j hNA))
  have hs3A05 : ∀ r ∈ [0, 1, 2, 3, 4, 5], s3.arrEnv r = s.arrEnv r := fun r hr ↦ by
    have hne7 : r ≠ 7 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hne8 : r ≠ 8 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact (hs3AOth r hne8).trans ((hs2AOth r hne7).trans (hs1A05 r hr))
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 9) (var := 15)
      (countExpr := .reg 0)
      (valExpr := .div (.mul (.reg 3) (.load 7 (.reg 15)))
        (.sub (.load 4 (.reg 15)) (.load 3 (.reg 15)))) (s := s3)
      (WExpr.fits_reg (by rw [hs3E, hs2E]; change s.env 0 < 2 ^ w; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by
          rw [WExpr.eval_reg, hs3E, hs2E] at hv; change v < s.env 0 at hv; omega
        have hm := hMidS v hvn; have hsl := hSlice v hvn
        have h3 : s3.mem (s3.arrEnv 3) v = s.mem (s.arrEnv 3) v := by
          rw [hs3A05 3 (by decide)]; exact hs3Pres0 _ v (hFresh 3 (by decide))
        have h4 : s3.mem (s3.arrEnv 4) v = s.mem (s.arrEnv 4) v := by
          rw [hs3A05 4 (by decide)]; exact hs3Pres0 _ v (hFresh 4 (by decide))
        have hProdLt : 2 ^ t * a0F v < 2 ^ w := by
          have : a0F v ≤ totalPal := by dsimp only [a0F]; omega
          have := Nat.mul_le_mul_left (2 ^ t) (show a0F v ≤ totalPal + 1 by omega)
          omega
        exact ⟨by omega, WExpr.fits_div
          (WExpr.fits_mul
            (WExpr.fits_reg (by
              rw [Function.update_of_ne (by decide : (3 : ℕ) ≠ 15), hs3E, hs2E]
              change s.env 3 < 2 ^ w; rw [he3]; exact h2tLt))
            (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self, hs3Val7 v hvn]
                  dsimp only [a0F]; omega))
            (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                Function.update_of_ne (by decide : (3 : ℕ) ≠ 15), hs3E, hs2E, hs3Val7 v hvn]
                change s.env 3 * a0F v < 2 ^ w; rw [he3]; exact hProdLt))
          (WExpr.fits_sub
            (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self, h4]; omega))
            (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self, h3]; omega)))
          (by simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_sub,
              Function.update_self, h3, h4]
              omega)⟩) with
    ⟨s4, hE4, hs4Sc, hs4Nx, hs4A9, hs4AOth, hs4E, hs4W, hs4O, _, _⟩
  have hs4Pres3 : ∀ aid j, ¬ AllocUnder s3.scope s3.nextArr aid → s4.mem aid j = s3.mem aid j :=
    fun aid j hNA ↦ hs4O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs4Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s4.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs4Pres3 aid j fun hA ↦ by
        rw [hs3Sc, hs2Sc] at hA
        exact hNA (AllocUnder.mono (by omega) hA)).trans
        (hs3Pres0 aid j hNA)
  have hs4Val9 : ∀ v < n_r, s4.mem (s4.arrEnv 9) v = alpha0F v := fun v hv ↦ by
    rw [hs4A9, hs4W v (by rw [WExpr.eval_reg, hs3E, hs2E]; change v < s.env 0; omega)]
    have h3 : s3.mem (s3.arrEnv 3) v = s.mem (s.arrEnv 3) v := by
      rw [hs3A05 3 (by decide)]; exact hs3Pres0 _ v (hFresh 3 (by decide))
    have h4 : s3.mem (s3.arrEnv 4) v = s.mem (s.arrEnv 4) v := by
      rw [hs3A05 4 (by decide)]; exact hs3Pres0 _ v (hFresh 4 (by decide))
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_div,
        WordBinOp.eval_mul, WordBinOp.eval_sub, Function.update_self,
        Function.update_of_ne (by decide : (3 : ℕ) ≠ 15), hs3E, hs2E, hs3Val7 v hv, h3, h4]
    change s.env 3 * a0F v / (s.mem (s.arrEnv 4) v - s.mem (s.arrEnv 3) v) = alpha0F v
    rw [he3]
  -- Step 5–6: allocate `W0` (`arr 10`) and `W1` (`arr 11`)
  have hEdgeW_eval : ∀ (st : PRAMState) (aReg : ℕ) (aF : ℕ → ℕ),
      st.env = s.env →
      (∀ r ∈ [0, 1, 5],
        st.arrEnv r = s.arrEnv r ∧ ∀ j, st.mem (s.arrEnv r) j = s.mem (s.arrEnv r) j) →
      (∀ v < n_r, st.mem (st.arrEnv aReg) v = aF v ∧ aF v ≤ totalPal) →
      ∀ e < m_r,
        (lubyEdgeWeightExpr aReg).Fits w st.mem st.arrEnv (Function.update st.env 15 e) ∧
        (lubyEdgeWeightExpr aReg).eval w st.mem st.arrEnv (Function.update st.env 15 e) =
          (if s.mem (s.arrEnv 5) (s.mem (s.arrEnv 0) e) =
              s.mem (s.arrEnv 5) (s.mem (s.arrEnv 1) e) then
            if aF (s.mem (s.arrEnv 0) e) ≠ 0 ∧ aF (s.mem (s.arrEnv 1) e) ≠ 0 then
              (S + max (aF (s.mem (s.arrEnv 0) e)) (aF (s.mem (s.arrEnv 1) e)) - 1) /
                max (aF (s.mem (s.arrEnv 0) e)) (aF (s.mem (s.arrEnv 1) e))
            else 0
           else 0) :=
    fun st aReg aF hstE h015 haF e he ↦
      lubyEdgeWeightExpr_fits_eval hw hBndBP (by omega) (hstE ▸ he4) hEdge
        (fun v hv ↦ (hPref v hv).1) h015 haF he
  have hs4Sc' : s4.scope = s.scope := hs4Sc.trans (hs3Sc.trans hs2Sc)
  have hs4Nx' : s4.nextArr = s.nextArr + 4 := by omega
  have hs4E' : s4.env = s.env := hs4E.trans (hs3E.trans hs2E)
  have h015_s4 : ∀ r ∈ [0, 1, 5],
      s4.arrEnv r = s.arrEnv r ∧ ∀ j, s4.mem (s.arrEnv r) j = s.mem (s.arrEnv r) j := fun r hr ↦ by
    have hr' : r ∈ [0, 1, 2, 3, 4, 5] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl <;> simp
    have hne9 : r ≠ 9 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> omega
    exact ⟨(hs4AOth r hne9).trans (hs3A05 r hr'), fun j ↦ hs4Pres0 _ j (hFresh r hr')⟩
  have hs4A7 : s4.arrEnv 7 = (s.nextArr + 1) :: s.scope := by
    rw [hs4AOth 7 (by omega), hs3AOth 7 (by omega), hs2A7]
  have hs4A8 : s4.arrEnv 8 = (s.nextArr + 2) :: s.scope := by
    rw [hs4AOth 8 (by omega), hs3A8, hs2Sc, hs2Nx]
  have hs4Val7 : ∀ v < n_r, s4.mem (s4.arrEnv 7) v = a0F v ∧ a0F v ≤ totalPal := fun v hv ↦ by
    have hm := hMidS v hv; have hsl := hSlice v hv
    refine ⟨?_, by dsimp only [a0F]; omega⟩
    rw [hs4AOth 7 (by omega), hs4Pres3 _ v (by
      rw [hs3AOth 7 (by omega), hs2A7, hs3Sc, hs2Sc, hs3Nx, hs2Nx]
      exact not_allocUnder_cons_of_lt (by change s.nextArr + 1 < s.nextArr + 1 + 1 + 1; omega))]
    exact hs3Val7 v hv
  have hs4Val8 : ∀ v < n_r, s4.mem (s4.arrEnv 8) v = a1F v ∧ a1F v ≤ totalPal := fun v hv ↦ by
    have hm := hMidS v hv; have hsl := hSlice v hv
    refine ⟨?_, by dsimp only [a1F]; omega⟩
    rw [hs4AOth 8 (by omega), hs4Pres3 _ v (by
      rw [hs3A8, hs3Sc, hs3Nx]; exact not_allocUnder_cons_of_lt (by omega))]
    exact hs3Val8 v hv
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 10) (var := 15)
      (countExpr := .reg 1) (valExpr := lubyEdgeWeightExpr 7) (s := s4)
      (WExpr.fits_reg (by rw [hs4E', he1]; omega))
      (fun e he ↦ by
        have hem : e < m_r := by simpa [hs4E', he1] using he
        exact ⟨by omega, (hEdgeW_eval s4 7 a0F hs4E' h015_s4 hs4Val7 e hem).1⟩) with
    ⟨s5, hE5, hs5Sc, hs5Nx, hs5A10, hs5AOth, hs5E, hs5W, hs5O, _, _⟩
  have hs5Pres4 : ∀ aid j, ¬ AllocUnder s4.scope s4.nextArr aid → s5.mem aid j = s4.mem aid j :=
    fun aid j hNA ↦ hs5O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs5Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s5.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs5Pres4 aid j fun hA ↦ hNA (AllocUnder.mono (by omega) (hs4Sc' ▸ hA))).trans
        (hs4Pres0 aid j hNA)
  have h015_s5 : ∀ r ∈ [0, 1, 5],
      s5.arrEnv r = s.arrEnv r ∧ ∀ j, s5.mem (s.arrEnv r) j = s.mem (s.arrEnv r) j := fun r hr ↦ by
    have hr' : r ∈ [0, 1, 2, 3, 4, 5] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl <;> simp
    have hne10 : r ≠ 10 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> omega
    exact ⟨(hs5AOth r hne10).trans (h015_s4 r hr).1, fun j ↦ hs5Pres0 _ j (hFresh r hr')⟩
  have hs5Val8 : ∀ v < n_r, s5.mem (s5.arrEnv 8) v = a1F v ∧ a1F v ≤ totalPal := fun v hv ↦ by
    rw [hs5AOth 8 (by omega), hs5Pres4 _ v (by
      rw [hs4A8, hs4Sc', hs4Nx']; exact not_allocUnder_cons_of_lt (by omega))]
    exact hs4Val8 v hv
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 11) (var := 15)
      (countExpr := .reg 1) (valExpr := lubyEdgeWeightExpr 8) (s := s5)
      (WExpr.fits_reg (by rw [hs5E, hs4E', he1]; omega))
      (fun e he ↦ by
        have hem : e < m_r := by simpa [hs5E, hs4E', he1] using he
        exact ⟨by omega, (hEdgeW_eval s5 8 a1F (hs5E.trans hs4E') h015_s5 hs5Val8 e hem).1⟩) with
    ⟨s6, hE6, hs6Sc, hs6Nx, hs6A11, hs6AOth, hs6E, hs6W, hs6O, _, _⟩
  have hs6Pres5 : ∀ aid j, ¬ AllocUnder s5.scope s5.nextArr aid → s6.mem aid j = s5.mem aid j :=
    fun aid j hNA ↦ hs6O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs6Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s6.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs6Pres5 aid j fun hA ↦ by
        rw [hs5Sc, hs4Sc'] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
        (hs5Pres0 aid j hNA)
  have hs6Sc' : s6.scope = s.scope := hs6Sc.trans (hs5Sc.trans hs4Sc')
  have hs6Nx' : s6.nextArr = s.nextArr + 6 := by omega
  have hs6E' : s6.env = s.env := hs6E.trans (hs5E.trans hs4E')
  have hs6A_all : s6.arrEnv 0 = s.arrEnv 0 ∧ s6.arrEnv 1 = s.arrEnv 1 ∧
      s6.arrEnv 3 = s.arrEnv 3 ∧ s6.arrEnv 4 = s.arrEnv 4 ∧ s6.arrEnv 5 = s.arrEnv 5 ∧
      s6.arrEnv 6 = sb1.arrEnv 0 ∧ s6.arrEnv 9 = (s.nextArr + 3) :: s.scope ∧
      s6.arrEnv 10 = (s.nextArr + 4) :: s.scope ∧ s6.arrEnv 11 = (s.nextArr + 5) :: s.scope := by
    refine ⟨(hs6AOth 0 (by omega)).trans (h015_s5 0 (by decide)).1,
      (hs6AOth 1 (by omega)).trans (h015_s5 1 (by decide)).1,
      (hs6AOth 3 (by omega)).trans ((hs5AOth 3 (by omega)).trans
        ((hs4AOth 3 (by omega)).trans (hs3A05 3 (by decide)))),
      (hs6AOth 4 (by omega)).trans ((hs5AOth 4 (by omega)).trans
        ((hs4AOth 4 (by omega)).trans (hs3A05 4 (by decide)))),
      (hs6AOth 5 (by omega)).trans (h015_s5 5 (by decide)).1,
      (hs6AOth 6 (by omega)).trans ((hs5AOth 6 (by omega)).trans ((hs4AOth 6 (by omega)).trans
        ((hs3AOth 6 (by omega)).trans ((hs2AOth 6 (by omega)).trans hs1A6)))),
      by rw [hs6AOth 9 (by omega), hs5AOth 9 (by omega), hs4A9, hs3Sc, hs2Sc, hs3Nx, hs2Nx],
      by rw [hs6AOth 10 (by omega), hs5A10, hs4Sc', hs4Nx'],
      by rw [hs6A11, hs5Sc, hs4Sc', hs5Nx, hs4Nx']⟩
  have hs6Val10 : ∀ e < m_r, s6.mem (s6.arrEnv 10) e = W0F e := fun e he ↦ by
    rw [hs6AOth 10 (by omega), hs6Pres5 _ e (by
        rw [hs5A10, hs5Sc, hs5Nx]; exact not_allocUnder_cons_of_lt (by omega)),
      hs5A10, hs5W e (by rw [WExpr.eval_reg, hs4E', he1]; exact he)]
    exact (hEdgeW_eval s4 7 a0F hs4E' h015_s4 hs4Val7 e he).2
  have hs6Val11 : ∀ e < m_r, s6.mem (s6.arrEnv 11) e = W1F e := fun e he ↦ by
    rw [hs6A11, hs6W e (by rw [WExpr.eval_reg, hs5E, hs4E', he1]; exact he)]
    exact (hEdgeW_eval s5 8 a1F (hs5E.trans hs4E') h015_s5 hs5Val8 e he).2
  have hs6Val9 : ∀ v < n_r, s6.mem (s6.arrEnv 9) v = alpha0F v := fun v hv ↦ by
    rw [hs6A_all.2.2.2.2.2.2.1,
      hs6Pres5 _ v (by
        rw [hs5Sc, hs4Sc', hs5Nx, hs4Nx']; exact not_allocUnder_cons_of_lt (by omega)),
      hs5Pres4 _ v (by rw [hs4Sc', hs4Nx']; exact not_allocUnder_cons_of_lt (by omega)),
      ← show s4.arrEnv 9 = (s.nextArr + 3) :: s.scope by
          rw [hs4A9, hs3Sc, hs2Sc, hs3Nx, hs2Nx]]
    exact hs4Val9 v hv
  have hs6Mid : ∀ v < n_r, s6.mem (s6.arrEnv 6) v = midF v := fun v hv ↦ by
    rw [hs6A_all.2.2.2.2.2.1]
    have hNA6 : ∀ k ≥ s.nextArr + 1, ¬ AllocUnder s.scope k (sb1.arrEnv 0) := fun k hk hA ↦
      not_allocUnder_succ_of_child hsb1A0 (AllocUnder.mono hk hA)
    rw [hs6Pres5 _ v (by rw [hs5Sc, hs4Sc', hs5Nx, hs4Nx']; exact hNA6 _ (by omega)),
      hs5Pres4 _ v (by rw [hs4Sc', hs4Nx']; exact hNA6 _ (by omega)),
      hs4Pres3 _ v (by
        rw [hs3Sc, hs2Sc, hs3Nx, hs2Nx]
        exact hNA6 _ (by change s.nextArr + 1 ≤ s.nextArr + 1 + 1 + 1; omega)),
      hs3Pres2 _ v (by
        rw [hs2Sc, hs2Nx]
        exact hNA6 _ (by change s.nextArr + 1 ≤ s.nextArr + 1 + 1; omega)),
      hs2Pres1 _ v (by exact not_allocUnder_succ_of_child hsb1A0)]
    exact hMidVal v hv
  have hW01Bnd : ∀ e < m_r, W0F e ≤ S ∧ W1F e ≤ S := fun e _ ↦ by
    constructor
    · dsimp only [W0F]; split_ifs with hp ha
      · exact (ceilDiv_weight_bounds hS (show 1 ≤ max (a0F _) (a0F _) by omega)).1
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    · dsimp only [W1F]; split_ifs with hp ha
      · exact (ceilDiv_weight_bounds hS (show 1 ≤ max (a1F _) (a1F _) by omega)).1
      · exact Nat.zero_le _
      · exact Nat.zero_le _
  -- Step 7–8: `reg 8 := 2 * S + 1`, `reg 9 := 2 ^ t`
  let s7 := s6.setReg 8 (2 * S + 1)
  have hE7 : Eval .crew w (.setReg 8 (.add (.mul (.const 2) (.reg 4)) (.const 1))) s6 s7 5 5 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_add
        (WExpr.fits_mul (WExpr.fits_const (c := 2) (by omega))
          (WExpr.fits_reg (by rw [hs6E', he4]; omega))
          (by simp [hs6E', he4]; omega))
        (WExpr.fits_const (c := 1) (by omega))
        (by simp [hs6E', he4]; omega))
      (by simp [hs6E', he4]) (by funext q; rfl)
  let s8 := s7.setReg 9 (2 ^ t)
  have hE8 : Eval .crew w (.setReg 9 (.reg 3)) s7 s8 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by simpa [s7, hs6E', he3] using h2tLt))
      (by simp [s7, hs6E', he3]) (by funext q; rfl)
  -- Initial potential bound at `j = 0` (`D = 2 ^ t`)
  have hInitPot :
      (∑ e : Fin m_r,
        edgeBiPot (2 ^ t) (alpha0F (s.mem (s.arrEnv 0) e.1)) (alpha0F (s.mem (s.arrEnv 1) e.1))
          (W0F e.1 : ℝ) (W1F e.1 : ℝ)) ≤
      (S : ℝ) * (∑ e : Fin m_r,
        sliceEdgePot (s.mem (s.arrEnv 3)) (s.mem (s.arrEnv 4)) (s.mem (s.arrEnv 5))
          (s.mem (s.arrEnv 0) e.1) (s.mem (s.arrEnv 1) e.1)) +
        (S : ℝ) * ((3 : ℝ) * m_r / (2 ^ t : ℝ)) + (m_r : ℝ) := by
    have hTerm : ∀ e : Fin m_r,
        edgeBiPot (2 ^ t) (alpha0F (s.mem (s.arrEnv 0) e.1)) (alpha0F (s.mem (s.arrEnv 1) e.1))
          (W0F e.1 : ℝ) (W1F e.1 : ℝ) ≤
        (S : ℝ) * sliceEdgePot (s.mem (s.arrEnv 3)) (s.mem (s.arrEnv 4)) (s.mem (s.arrEnv 5))
          (s.mem (s.arrEnv 0) e.1) (s.mem (s.arrEnv 1) e.1) +
        (S : ℝ) * ((3 : ℝ) / (2 ^ t : ℝ)) + 1 := fun e ↦ by
      have hEd := hEdge e.1 e.2
      set u := s.mem (s.arrEnv 0) e.1; set v := s.mem (s.arrEnv 1) e.1
      have hmu := hMidS u hEd.1; have hmv := hMidS v hEd.2.1
      have hsu := hSlice u hEd.1; have hsv := hSlice v hEd.2.1
      have hAuSum : a0F u + a1F u = s.mem (s.arrEnv 4) u - s.mem (s.arrEnv 3) u := by
        dsimp only [a0F, a1F]; omega
      have hAvSum : a0F v + a1F v = s.mem (s.arrEnv 4) v - s.mem (s.arrEnv 3) v := by
        dsimp only [a0F, a1F]; omega
      have haPos : 0 < a0F u + a1F u := by omega
      have hbPos : 0 < a0F v + a1F v := by omega
      have hαuLe : alpha0F u ≤ 2 ^ t := by
        dsimp only [alpha0F]; rw [← hAuSum]; exact (luby_alpha_bounds haPos).1
      have hαvLe : alpha0F v ≤ 2 ^ t := by
        dsimp only [alpha0F]; rw [← hAvSum]; exact (luby_alpha_bounds hbPos).1
      by_cases hp : s.mem (s.arrEnv 5) u = s.mem (s.arrEnv 5) v
      · let w0 : ℝ := if a0F u = 0 ∨ a0F v = 0 then 0 else (1 : ℝ) / max (a0F u : ℝ) (a0F v : ℝ)
        let w1 : ℝ := if a1F u = 0 ∨ a1F v = 0 then 0 else (1 : ℝ) / max (a1F u : ℝ) (a1F v : ℝ)
        have hW0Eq : W0F e.1 =
            if a0F u ≠ 0 ∧ a0F v ≠ 0 then
              (S + max (a0F u) (a0F v) - 1) / max (a0F u) (a0F v)
            else 0 := by
          dsimp only [W0F]
          change (if s.mem (s.arrEnv 5) u = s.mem (s.arrEnv 5) v then
            if a0F u ≠ 0 ∧ a0F v ≠ 0 then
              (S + max (a0F u) (a0F v) - 1) / max (a0F u) (a0F v)
            else 0 else 0) = _
          simp only [hp, ↓reduceIte]
        have hW1Eq : W1F e.1 =
            if a1F u ≠ 0 ∧ a1F v ≠ 0 then
              (S + max (a1F u) (a1F v) - 1) / max (a1F u) (a1F v)
            else 0 := by
          dsimp only [W1F]
          change (if s.mem (s.arrEnv 5) u = s.mem (s.arrEnv 5) v then
            if a1F u ≠ 0 ∧ a1F v ≠ 0 then
              (S + max (a1F u) (a1F v) - 1) / max (a1F u) (a1F v)
            else 0 else 0) = _
          simp only [hp, ↓reduceIte]
        have hW0Le : (W0F e.1 : ℝ) ≤ (S : ℝ) * w0 + 1 := by
          rw [hW0Eq]; dsimp only [w0]
          by_cases h0 : a0F u = 0 ∨ a0F v = 0
          · rcases h0 with h | h <;> simp [h]
          · push Not at h0
            have hM : 1 ≤ max (a0F u) (a0F v) := by omega
            have hcb := (ceilDiv_weight_bounds hS hM).2.2
            have hCast : ((max (a0F u) (a0F v) : ℕ) : ℝ) = max (a0F u : ℝ) (a0F v : ℝ) := by
              push_cast; rfl
            simp only [h0.1, h0.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, or_self]
            rw [hCast] at hcb; linarith [mul_one_div (S : ℝ) (max (a0F u : ℝ) (a0F v : ℝ))]
        have hW1Le : (W1F e.1 : ℝ) ≤ (S : ℝ) * w1 + 1 := by
          rw [hW1Eq]; dsimp only [w1]
          by_cases h0 : a1F u = 0 ∨ a1F v = 0
          · rcases h0 with h | h <;> simp [h]
          · push Not at h0
            have hM : 1 ≤ max (a1F u) (a1F v) := by omega
            have hcb := (ceilDiv_weight_bounds hS hM).2.2
            have hCast : ((max (a1F u) (a1F v) : ℕ) : ℝ) = max (a1F u : ℝ) (a1F v : ℝ) := by
              push_cast; rfl
            simp only [h0.1, h0.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, or_self]
            rw [hCast] at hcb; linarith [mul_one_div (S : ℝ) (max (a1F u : ℝ) (a1F v : ℝ))]
        have h2tR : (0 : ℝ) < (2 ^ t : ℕ) := Nat.cast_pos.mpr h2tPos
        set qu : ℝ := (alpha0F u : ℝ) / ((2 ^ t : ℕ) : ℝ)
        set qv : ℝ := (alpha0F v : ℝ) / ((2 ^ t : ℕ) : ℝ)
        set ru : ℝ := ((2 ^ t - alpha0F u : ℕ) : ℝ) / ((2 ^ t : ℕ) : ℝ)
        set rv : ℝ := ((2 ^ t - alpha0F v : ℕ) : ℝ) / ((2 ^ t : ℕ) : ℝ)
        have hBiEq : edgeBiPot (2 ^ t) (alpha0F u) (alpha0F v) (W0F e.1 : ℝ) (W1F e.1 : ℝ) =
            qu * qv * (W0F e.1 : ℝ) + ru * rv * (W1F e.1 : ℝ) :=
          edgeBiPot_eq_ratio h2tPos (alpha0F u) (alpha0F v) (W0F e.1 : ℝ) (W1F e.1 : ℝ)
        have hQRLe1 : qu * qv + ru * rv ≤ 1 := by
          have hqu1 : qu ≤ 1 := (div_le_one h2tR).mpr (by exact_mod_cast hαuLe)
          have hqv1 : qv ≤ 1 := (div_le_one h2tR).mpr (by exact_mod_cast hαvLe)
          have hru : ru = 1 - qu := by
            simp only [ru, qu, Nat.cast_sub hαuLe, sub_div, div_self (ne_of_gt h2tR)]
          have hrv : rv = 1 - qv := by
            simp only [rv, qv, Nat.cast_sub hαvLe, sub_div, div_self (ne_of_gt h2tR)]
          have hqu0 : 0 ≤ qu := by positivity
          have hqv0 : 0 ≤ qv := by positivity
          nlinarith
        have hRnd := luby_rounded_bisect_ineq haPos hbPos h2tPos
        dsimp only at hRnd
        have hαuEq : (2 ^ t * a0F u) / (a0F u + a1F u) = alpha0F u := by rw [hAuSum]
        have hαvEq : (2 ^ t * a0F v) / (a0F v + a1F v) = alpha0F v := by rw [hAvSum]
        rw [hαuEq, hαvEq, hAuSum, hAvSum] at hRnd
        have hSNN : (0 : ℝ) ≤ S := Nat.cast_nonneg S
        have hMul := mul_le_mul_of_nonneg_left hRnd hSNN
        have hStep1 : qu * qv * (W0F e.1 : ℝ) + ru * rv * (W1F e.1 : ℝ) ≤
            (S : ℝ) * (qu * qv * w0 + ru * rv * w1) + (qu * qv + ru * rv) := by
          have h1 := mul_le_mul_of_nonneg_left hW0Le (by positivity : (0 : ℝ) ≤ qu * qv)
          have h2 := mul_le_mul_of_nonneg_left hW1Le (by positivity : (0 : ℝ) ≤ ru * rv)
          linarith
        rw [hBiEq]
        simp only [sliceEdgePot, hp, ↓reduceIte]
        have h2tCast : ((2 ^ t : ℕ) : ℝ) = (2 : ℝ) ^ t := by push_cast; rfl
        have hLHS : (S : ℝ) * (qu * qv * w0 + ru * rv * w1) ≤
            (S : ℝ) *
              (1 / max ((s.mem (s.arrEnv 4) u - s.mem (s.arrEnv 3) u : ℕ) : ℝ)
                ((s.mem (s.arrEnv 4) v - s.mem (s.arrEnv 3) v : ℕ) : ℝ) +
                3 / (2 : ℝ) ^ t) := by
          simpa only [qu, qv, ru, rv, w0, w1, h2tCast] using hMul
        linarith
      · have hW0z : W0F e.1 = 0 := by simp [W0F, u, v, hp]
        have hW1z : W1F e.1 = 0 := by simp [W1F, u, v, hp]
        rw [hW0z, hW1z, Nat.cast_zero, edgeBiPot_zero_weights]
        simp only [sliceEdgePot, hp, ↓reduceIte, mul_zero, zero_add]
        positivity
    calc _ ≤ ∑ _e : Fin m_r, _ := Finset.sum_le_sum fun e _ ↦ hTerm e
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        ring
  refine ⟨s8, _, _, _, _,
    Eval.seq hCall1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 (Eval.seq hE5
      (Eval.seq hE6 (Eval.seq hE7 hE8)))))),
    hs6Sc', by change s6.nextArr = s.nextArr + 6; exact hs6Nx',
    by simp [s8, s7, hs6E', he0],
    by simp [s8, s7, hs6E', he1],
    by simp [s8, s7, hs6E', he2],
    by simp [s8, s7],
    by simp [s8],
    hs6A_all.1, hs6A_all.2.1, hs6A_all.2.2.1, hs6A_all.2.2.2.1, hs6A_all.2.2.2.2.1,
    by change AllocUnder (s.nextArr :: s.scope) 0 (s6.arrEnv 6)
       rw [hs6A_all.2.2.2.2.2.1]; exact hsb1A0,
    hs6A_all.2.2.2.2.2.2.1, hs6A_all.2.2.2.2.2.2.2.1, hs6A_all.2.2.2.2.2.2.2.2,
    hs6Pres0, hs6Mid, fun e he ↦ ⟨hs6Val10 e he, hs6Val11 e he⟩, hW01Bnd,
    fun v hv ↦ by
      change s6.mem (s6.arrEnv 9) v ≤ 2 ^ t ∧
        (a0F v = 0 → s6.mem (s6.arrEnv 9) v = 0) ∧
        (a1F v = 0 → s6.mem (s6.arrEnv 9) v = 2 ^ t)
      rw [hs6Val9 v hv]
      have hm := hMidS v hv; have hsl := hSlice v hv
      have hSum : a0F v + a1F v = s.mem (s.arrEnv 4) v - s.mem (s.arrEnv 3) v := by
        dsimp only [a0F, a1F]; omega
      have hab := luby_alpha_bounds (M_t := 2 ^ t) (by omega : 0 < a0F v + a1F v)
      dsimp only [alpha0F]; rw [← hSum]
      exact ⟨hab.1, hab.2.1, hab.2.2.1⟩,
    by
      have hEq : ∀ e : Fin m_r,
          edgeBiPot (2 ^ t) (s8.mem (s8.arrEnv 9) (s.mem (s.arrEnv 0) e.1))
            (s8.mem (s8.arrEnv 9) (s.mem (s.arrEnv 1) e.1)) (W0F e.1 : ℝ) (W1F e.1 : ℝ) =
          edgeBiPot (2 ^ t) (alpha0F (s.mem (s.arrEnv 0) e.1))
            (alpha0F (s.mem (s.arrEnv 1) e.1)) (W0F e.1 : ℝ) (W1F e.1 : ℝ) := fun e ↦ by
        have hEd := hEdge e.1 e.2
        change edgeBiPot _ (s6.mem (s6.arrEnv 9) _) (s6.mem (s6.arrEnv 9) _) _ _ = _
        rw [hs6Val9 _ hEd.1, hs6Val9 _ hEd.2.1]
      simpa only [hEq] using hInitPot,
    ?_, ?_⟩
  · have hL0 : (WExpr.reg 0).eval w s1.mem s1.arrEnv s1.env = n_r := he0
    have hL1 : (WExpr.reg 0).eval w s2.mem s2.arrEnv s2.env = n_r := by
      simp only [WExpr.eval_reg, hs2E]; exact he0
    have hL2 : (WExpr.reg 0).eval w s3.mem s3.arrEnv s3.env = n_r := by
      simp only [WExpr.eval_reg, hs3E, hs2E]; exact he0
    have hL3 : (WExpr.reg 1).eval w s4.mem s4.arrEnv s4.env = m_r := by
      simp [hs4E', he1]
    have hL4 : (WExpr.reg 1).eval w s5.mem s5.arrEnv s5.env = m_r := by
      simp [hs5E, hs4E', he1]
    rw [hL0, hL1, hL2, hL3, hL4]
    simp only [lubyEdgeWeightExpr, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load,
        WExpr.cost_binop, WExpr.cost_ite, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  · simp only [lubyEdgeWeightExpr, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load,
      WExpr.cost_binop, WExpr.cost_ite, List.map_cons, List.map_nil, List.foldr_cons,
      List.foldr_nil]
    omega


end Papers.arxiv_2608_08296
