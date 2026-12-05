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
public import Papers.arxiv_2608_08296.ColeSort
public import Papers.arxiv_2608_08296.Primitives
import Papers.arxiv_2608_08296.LubyColoringStep
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Strict-CREW Order-Preserving Palette Coordinate Compression

This module builds and verifies `lubyCompressPalProg`, a strict CREW PRAM program that compresses
any word-bounded `SortedPalette H w (2 ^ w)` (`totalPal = n' + 2 * m'`) into an order-isomorphic
`SortedPalette H w totalPal` along with a decoding table `rankToOrig`, in
`O((totalPal + 1) log (totalPal + 2))` work and `O(log (totalPal + 2))` depth.

## Main definitions

- `lubyCompressPalProg`: strict CREW PRAM program compressing `palData` into `[0, totalPal)`.

## Main results

- `eval_lubyCompressPalProg`: exact CREW PRAM specification preserving `SortedPalette`, strict
  color order, and exact decoding `rankToOrig[compPal[i]] = palData[i]`.
-/

public section

namespace Papers.arxiv_2608_08296

private def lubyCompressPalSortProg : PRAMProg :=
  .seq (.setReg 1 (.load 0 (.reg 0))) <|
  .seq (.call [.reg 1] [1, 1] [] [2, 3, 4] coleMergeSortProg) <|
  .seq (.allocFill 5 15 (.reg 1)
    (.ite (.eq (.reg 15) (.const 0))
      (.const 1)
      (.lt (.load 2 (.sub (.reg 15) (.const 1))) (.load 2 (.reg 15))))) <|
  .call [.reg 1] [5] [2] [6] prefixSumProg

private def lubyCompressPalCompProg : PRAMProg :=
  .seq (.allocFill 7 15 (.reg 1) (.const 0)) <|
  .parWrite 15 (.reg 1) (.const 1) 7
    (.load 4 (.reg 15)) (.sub (.load 6 (.add (.reg 15) (.const 1))) (.const 1))

private def lubyCompressPalDecProg : PRAMProg :=
  .seq (.allocFill 8 15 (.reg 1) (.const 0)) <|
  .seq (.parWrite 15 (.reg 1) (.load 5 (.reg 15)) 8
    (.load 6 (.reg 15)) (.load 2 (.reg 15))) <|
  .seq (.copyArrReg 0 7) <|
  .seq (.copyArrReg 1 8) <|
  .setReg 0 (.reg 1)

/-- Strict CREW PRAM program compressing `palData[0..totalPal)` into order-preserving ranks
`< totalPal` and building the inverse lookup table `rankToOrig`.
Inputs: `env 0 = n'`, `arr 0 = palOff`, `arr 1 = palData`.
Outputs: `env 0 = totalPal`, fresh `arr 0 = compPal`, `arr 1 = rankToOrig`. -/
def lubyCompressPalProg : PRAMProg :=
  .seq lubyCompressPalSortProg (.seq lubyCompressPalCompProg lubyCompressPalDecProg)

private theorem rank_mono_iff {k : ℕ} {f : ℕ → ℕ}
    (hMono : ∀ p₁ p₂, p₁ < p₂ → p₂ < k → f p₁ ≤ f p₂) :
    let isNew : ℕ → ℕ := fun p ↦ if p = 0 then 1 else if f (p - 1) < f p then 1 else 0
    let pref : ℕ → ℕ := fun i ↦ ∑ j ∈ Finset.range i, isNew j
    (∀ p < k, 1 ≤ pref (p + 1) ∧ pref (p + 1) ≤ p + 1) ∧
    (∀ p₁ p₂, p₁ < k → p₂ < k → (f p₁ < f p₂ ↔ pref (p₁ + 1) - 1 < pref (p₂ + 1) - 1)) ∧
    (∀ p₁ p₂, p₁ < k → p₂ < k → (f p₁ = f p₂ ↔ pref (p₁ + 1) - 1 = pref (p₂ + 1) - 1)) := by
  intro isNew pref
  have hBnd : ∀ p < k, 1 ≤ pref (p + 1) ∧ pref (p + 1) ≤ p + 1 := fun p _ ↦ by
    have h0 : isNew 0 = 1 := by simp [isNew]
    have hGe : 1 ≤ pref (p + 1) := by
      have hMem : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.succ_pos p)
      calc 1 = isNew 0 := h0.symm
        _ ≤ ∑ j ∈ Finset.range (p + 1), isNew j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hMem
    have hLe : pref (p + 1) ≤ p + 1 := by
      calc ∑ j ∈ Finset.range (p + 1), isNew j
          ≤ ∑ _j ∈ Finset.range (p + 1), 1 := Finset.sum_le_sum fun j _ ↦ by
              dsimp only [isNew]; split_ifs <;> omega
        _ = p + 1 := by simp
    exact ⟨hGe, hLe⟩
  have hStepEq : ∀ a b, a ≤ b → b < k → f a = f b → pref (a + 1) = pref (b + 1) := by
    intro a b hab hb hEq
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; rfl
    | succ m ih =>
      by_cases ham : a = m + 1
      · subst ham; rfl
      · have h1 : f a ≤ f m := by
          by_cases hEq' : a = m
          · rw [hEq']
          · exact hMono a m (by omega) (by omega)
        have h2 : f m ≤ f (m + 1) := hMono m (m + 1) (Nat.lt_succ_self m) hb
        have hEqM : f a = f m := by omega
        have hNotLt : ¬ f m < f (m + 1) := by omega
        have hNew0 : isNew (m + 1) = 0 := by simp [isNew, hNotLt]
        rw [show pref (m + 1 + 1) = pref (m + 1) + isNew (m + 1) from Finset.sum_range_succ _ _,
          hNew0, add_zero]
        exact ih (by omega) (by omega) hEqM
  have hStepLt : ∀ a b, a < b → b < k → f a < f b → pref (a + 1) < pref (b + 1) := by
    intro a b hab hb hLt
    induction b with
    | zero => omega
    | succ m ih =>
      have hStep : pref (m + 1 + 1) = pref (m + 1) + isNew (m + 1) := Finset.sum_range_succ _ _
      by_cases hLtM : f m < f (m + 1)
      · have hNew1 : isNew (m + 1) = 1 := by simp [isNew, hLtM]
        have hGe : pref (a + 1) ≤ pref (m + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ ↦ Nat.zero_le _
        omega
      · have h2 : f m ≤ f (m + 1) := hMono m (m + 1) (Nat.lt_succ_self m) hb
        have hEqM : f m = f (m + 1) := by omega
        have hAm : a < m := by
          by_contra hGe; have hEqA : a = m := by omega
          subst hEqA; omega
        have hI := ih hAm (by omega) (by omega)
        omega
  have hIffLt : ∀ p₁ p₂, p₁ < k → p₂ < k →
      (f p₁ < f p₂ ↔ pref (p₁ + 1) - 1 < pref (p₂ + 1) - 1) := fun p₁ p₂ h1 h2 ↦ by
    have hb1 := (hBnd p₁ h1).1; have hb2 := (hBnd p₂ h2).1
    constructor
    · intro hlt
      have hp12 : p₁ < p₂ := by
        by_contra hGe
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hGe) with rfl | hgt
        · exact lt_irrefl _ hlt
        · have := hMono p₂ p₁ hgt h1; omega
      have := hStepLt p₁ p₂ hp12 h2 hlt; omega
    · intro hlt
      rcases lt_trichotomy (f p₁) (f p₂) with h | h | h
      · exact h
      · rcases le_total p₁ p₂ with hle | hle
        · have := hStepEq p₁ p₂ hle h2 h; omega
        · have := hStepEq p₂ p₁ hle h1 h.symm; omega
      · have hp21 : p₂ < p₁ := by
          by_contra hGe
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hGe) with rfl | hgt
          · exact lt_irrefl _ h
          · have := hMono p₁ p₂ hgt h2; omega
        have := hStepLt p₂ p₁ hp21 h1 h; omega
  refine ⟨hBnd, hIffLt, fun p₁ p₂ h1 h2 ↦ ?_⟩
  have hL1 := hIffLt p₁ p₂ h1 h2; have hL2 := hIffLt p₂ p₁ h2 h1
  omega

private lemma isNew_pref_le (fSort : ℕ → ℕ) (i : ℕ) :
    (∑ j ∈ Finset.range i, if j = 0 then 1 else if fSort (j - 1) < fSort j then 1 else 0) ≤ i := by
  calc ∑ j ∈ Finset.range i, (if j = 0 then 1 else if fSort (j - 1) < fSort j then 1 else 0)
      ≤ ∑ _j ∈ Finset.range i, 1 := Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega
    _ = i := by simp

private theorem eval_lubyCompressPalSortProg {w n' : ℕ} {H : SimpleGraph (Fin n')}
    [DecidableRel H.Adj] {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 16 * (n' + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (he0 : s.env 0 = n')
    (hFresh1 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 1))
    (hPal : SortedPalette H w (2 ^ w) s.mem (s.arrEnv 0) (s.arrEnv 1)) :
    let totalPal := n' + 2 * H.edgeFinset.card
    ∃ s4 W D R T, ∃ (fSort permF : ℕ → ℕ),
      Eval .crew w lubyCompressPalSortProg s s4 W D R T ∧
      s4.scope = s.scope ∧ s.nextArr < s4.nextArr ∧
      s4.env 1 = totalPal ∧
      (∀ r ∈ [2, 4, 5, 6], ¬ AllocUnder s4.scope s4.nextArr (s4.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s4.mem aid j = s.mem aid j) ∧
      IsStableSortPerm totalPal (fun i ↦ s.mem (s.arrEnv 1) i) permF ∧
      (∀ p < totalPal, fSort p = s.mem (s.arrEnv 1) (permF p) ∧ fSort p < 2 ^ w) ∧
      (∀ p₁ p₂, p₁ < p₂ → p₂ < totalPal → fSort p₁ ≤ fSort p₂) ∧
      (∀ p, s4.mem (s4.arrEnv 2) p = fSort p) ∧
      (∀ p, s4.mem (s4.arrEnv 4) p = permF p) ∧
      (∀ p < totalPal, s4.mem (s4.arrEnv 5) p =
        if p = 0 then 1 else if fSort (p - 1) < fSort p then 1 else 0) ∧
      (∀ i ≤ totalPal, s4.mem (s4.arrEnv 6) i =
        ∑ j ∈ Finset.range i,
          if j = 0 then 1 else if fSort (j - 1) < fSort j then 1 else 0) ∧
      W ≤ 182000 * (totalPal + 1) * (Nat.clog 2 totalPal + 1) + 400 ∧
      D ≤ 9300 * (Nat.clog 2 totalPal + 1) + 50 := by
  intro totalPal
  have hEndPal : s.mem (s.arrEnv 0) n' = totalPal := hPal.off_end
  have hPalFit : ∀ i < totalPal, s.mem (s.arrEnv 1) i < 2 ^ w := fun i hi ↦ by
    have hEx : ∀ b ≤ n', i < s.mem (s.arrEnv 0) b →
        ∃ v : Fin n', s.mem (s.arrEnv 0) v.1 ≤ i ∧ i < s.mem (s.arrEnv 0) (v.1 + 1) := by
      intro b hb hib
      induction b with
      | zero => rw [hPal.off_zero] at hib; omega
      | succ k ih =>
        by_cases hlt : i < s.mem (s.arrEnv 0) k
        · exact ih (by omega) hlt
        · exact ⟨⟨k, Nat.lt_of_succ_le hb⟩, Nat.le_of_not_lt hlt, hib⟩
    rcases hEx n' (le_refl n') (hEndPal.symm ▸ hi) with ⟨v, h1, h2⟩
    exact hPal.color_lt v i h1 h2
  let s1 := s.setReg 1 totalPal
  have hs1Nx : s1.nextArr = s.nextArr := rfl
  have hs1Sc : s1.scope = s.scope := rfl
  have hE1 : Eval .crew w (.setReg 1 (.load 0 (.reg 0))) s s1 2 2 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by rw [he0]; omega))
        (by rw [WExpr.eval_reg, he0, hEndPal]; omega))
      (by simp [he0, hEndPal]) (by funext q; rfl)
  let sc2 : PRAMState :=
    { mem := s1.mem
      env := fun i ↦ ([WExpr.reg 1].map (WExpr.eval w s1.mem s1.arrEnv s1.env)).getD i 0
      arrEnv := fun i ↦ s1.arrEnv ([1, 1].getD i 0)
      scope := s1.nextArr :: s1.scope
      nextArr := 0 }
  have hsc2_0 : sc2.env 0 = totalPal := by simp [sc2, s1]
  rcases eval_coleMergeSortProg (w := w) (s := sc2) hw (by rw [hsc2_0]; omega)
      (fun hA ↦ hFresh1 (AllocUnder.of_child hA))
      (fun hA ↦ hFresh1 (AllocUnder.of_child hA))
      (fun i hi ↦ by rw [hsc2_0] at hi; exact hPalFit i hi)
      (fun i hi ↦ by rw [hsc2_0] at hi; exact hPalFit i hi) with
    ⟨sb2, W2, D2, _, _, hEb2, _, _, hsb2A0, _, hsb2A2, hTb2, _, hPerm2, hOutI2, _, hW2, hD2⟩
  rw [hsc2_0] at hPerm2 hOutI2 hW2 hD2
  have hCall2 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1]) (arrArgs := [1, 1])
    (retRegs := []) (retArrs := [2, 3, 4]) (body := coleMergeSortProg) (s := s1)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by simp [s1]; omega)) hEb2
  set s2 : PRAMState :=
    { s1 with
      mem := sb2.mem
      env := writeRegs s1.env [] ((List.range 0).map sb2.env)
      arrEnv := writeRegs s1.arrEnv [2, 3, 4] ((List.range 3).map sb2.arrEnv)
      nextArr := s1.nextArr + 1 }
  have hs2Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s2.mem aid j = s.mem aid j :=
    fun aid j hNA ↦ Eval.mem_eq_of_not_writes hEb2 fun hT ↦
      hNA (AllocUnder.of_child (hTb2 aid j hT))
  have hs2Sc : s2.scope = s.scope := rfl
  have hs2Nx : s2.nextArr = s.nextArr + 1 := rfl
  have hs2Mem : s2.mem = sb2.mem := rfl
  have hs2E1 : s2.env 1 = totalPal := by simp [s2, s1]
  have hs2A2 : s2.arrEnv 2 = sb2.arrEnv 0 := by simp [s2, List.range_succ]
  have hs2A4 : s2.arrEnv 4 = sb2.arrEnv 2 := by simp [s2, List.range_succ]
  let fSort : ℕ → ℕ := fun p ↦ sb2.mem (sb2.arrEnv 0) p
  let permF : ℕ → ℕ := fun p ↦ sb2.mem (sb2.arrEnv 2) p
  have hfSortEq : ∀ p < totalPal, fSort p = s.mem (s.arrEnv 1) (permF p) := fun p hp ↦ hOutI2 p hp
  have hfSortFit : ∀ p < totalPal, fSort p < 2 ^ w := fun p hp ↦ by
    rw [hfSortEq p hp]; exact hPalFit _ (hPerm2.1 p hp)
  have hfSortMono : ∀ p₁ p₂, p₁ < p₂ → p₂ < totalPal → fSort p₁ ≤ fSort p₂ := fun p₁ p₂ h1 h2 ↦ by
    rw [hfSortEq p₁ (lt_trans h1 h2), hfSortEq p₂ h2]
    exact hPerm2.2.2.1 p₁ p₂ h1 h2
  let isNewF : ℕ → ℕ := fun p ↦ if p = 0 then 1 else if fSort (p - 1) < fSort p then 1 else 0
  let prefF : ℕ → ℕ := fun i ↦ ∑ j ∈ Finset.range i, isNewF j
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 5) (var := 15)
      (countExpr := .reg 1)
      (valExpr := .ite (.eq (.reg 15) (.const 0)) (.const 1)
        (.lt (.load 2 (.sub (.reg 15) (.const 1))) (.load 2 (.reg 15)))) (s := s2)
      (WExpr.fits_reg (by rw [hs2E1]; omega))
      (fun p hp ↦ by
        have hpt : p < totalPal := by simpa [hs2E1] using hp
        exact ⟨by omega, WExpr.fits_ite
          (WExpr.fits_eq (by omega) (WExpr.fits_reg (by simp; omega))
            (WExpr.fits_const (c := 0) (by omega)))
          (fun _ ↦ WExpr.fits_const (c := 1) (by omega))
          (fun hne ↦ by
            have hpPos : 0 < p := by
              simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_eq,
                  Function.update_self] at hne
              split_ifs at hne with h; omega
            exact WExpr.fits_lt (by omega)
              (WExpr.fits_load
                (WExpr.fits_sub (WExpr.fits_reg (by simp; omega))
                  (WExpr.fits_const (c := 1) (by omega)))
                (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop,
                    WordBinOp.eval_sub, Function.update_self, hs2A2]
                    exact hfSortFit (p - 1) (by omega)))
              (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
                (by simp only [WExpr.eval_reg, Function.update_self,
                    hs2A2]; exact hfSortFit p hpt)))⟩) with
    ⟨s3, hE3, hs3Sc, hs3Nx, hs3A5, hs3AOth, hs3E, hs3W, hs3O, _, _⟩
  have hs3Pres2 : ∀ aid j, ¬ AllocUnder s2.scope s2.nextArr aid → s3.mem aid j = s2.mem aid j :=
    fun aid j hNA ↦ hs3O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs3Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s3.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs3Pres2 aid j fun hA ↦ hNA (AllocUnder.mono
        (by change s.nextArr ≤ s.nextArr + 1; omega) hA)).trans (hs2Pres0 aid j hNA)
  have hs3IsNew : ∀ p < totalPal, s3.mem (s3.arrEnv 5) p = isNewF p := fun p hp ↦ by
    rw [hs3A5, hs3W p (by simpa [hs2E1] using hp)]
    simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WExpr.eval_ite,
        WordBinOp.eval_eq, WordBinOp.eval_lt, WordBinOp.eval_sub, Function.update_self, hs2A2,
        hs2Mem, isNewF, fSort]
    by_cases h0 : p = 0
    · simp [h0]
    · by_cases hlt : sb2.mem (sb2.arrEnv 0) (p - 1) < sb2.mem (sb2.arrEnv 0) p <;> simp [h0, hlt]
  let sc4 : PRAMState :=
    { mem := s3.mem
      env := fun i ↦ ([WExpr.reg 1].map (WExpr.eval w s3.mem s3.arrEnv s3.env)).getD i 0
      arrEnv := fun i ↦ s3.arrEnv ([5].getD i 0)
      scope := s3.nextArr :: s3.scope
      nextArr := 0 }
  have hsc4_0 : sc4.env 0 = totalPal := by simp [sc4, hs3E, hs2E1]
  have hSumNew : ∀ i ≤ totalPal, ∑ j ∈ Finset.range i, s3.mem (s3.arrEnv 5) j = prefF i := by
    intro i hi
    exact Finset.sum_congr rfl fun j hj ↦ hs3IsNew j (lt_of_lt_of_le (Finset.mem_range.mp hj) hi)
  have hPrefLe : ∀ i ≤ totalPal, prefF i ≤ i := fun i _ ↦ isNew_pref_le fSort i
  rcases eval_prefixSumProg (w := w) (s := sc4) hw (by rw [hsc4_0]; omega)
      (by
        rw [hsc4_0]; change ∑ j ∈ Finset.range totalPal, s3.mem (s3.arrEnv 5) j < 2 ^ w
        rw [hSumNew totalPal (le_refl _)]; have := hPrefLe totalPal (le_refl _); omega) with
    ⟨sb4, W4, D4, _, _, hEb4, _, _, hsb4A0, hTb4, _, _, hsb4Pref, hW4, hD4⟩
  have hCall4 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1]) (arrArgs := [5])
    (retRegs := [2]) (retArrs := [6]) (body := prefixSumProg) (s := s3)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs3E, hs2E1]; omega)) hEb4
  set s4 : PRAMState :=
    { s3 with
      mem := sb4.mem
      env := writeRegs s3.env [2] ((List.range 1).map sb4.env)
      arrEnv := writeRegs s3.arrEnv [6] ((List.range 1).map sb4.arrEnv)
      nextArr := s3.nextArr + 1 }
  have hs4Pres3 : ∀ aid j, ¬ AllocUnder s3.scope s3.nextArr aid → s4.mem aid j = s3.mem aid j :=
    fun aid j hNA ↦ Eval.mem_eq_of_not_writes hEb4 fun hT ↦
      hNA (AllocUnder.of_child (hTb4 aid j hT))
  have hs4Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s4.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs4Pres3 aid j fun hA ↦ by
        rw [hs3Sc, hs2Sc] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
          (hs3Pres0 aid j hNA)
  have hs4Sc : s4.scope = s.scope := by change s3.scope = s.scope; rw [hs3Sc, hs2Sc]
  have hs4Nx : s4.nextArr = s.nextArr + 3 := by change s3.nextArr + 1 = _; omega
  have hs4E1 : s4.env 1 = totalPal := by simp [s4, List.range_one, hs3E, hs2E1]
  have hs4A2 : s4.arrEnv 2 = sb2.arrEnv 0 := by
    simp [s4, List.range_one, hs3AOth 2 (by omega), hs2A2]
  have hs4A4 : s4.arrEnv 4 = sb2.arrEnv 2 := by
    simp [s4, List.range_one, hs3AOth 4 (by omega), hs2A4]
  have hs4A5 : s4.arrEnv 5 = (s.nextArr + 1) :: s.scope := by
    simp [s4, List.range_one, hs3A5, hs2Nx, hs2Sc]
  have hs4A6 : s4.arrEnv 6 = sb4.arrEnv 0 := by simp [s4, List.range_one]
  refine ⟨s4, _, _, _, _, fSort, permF,
    Eval.seq hE1 (Eval.seq hCall2 (Eval.seq hE3 hCall4)),
    hs4Sc, by omega, hs4E1,
    fun r hr ↦ by
      rw [hs4Sc, hs4Nx]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [hs4A2]
        exact fun hA ↦ not_allocUnder_succ_of_child hsb2A0 (AllocUnder.mono (by omega) hA)
      · rw [hs4A4]
        exact fun hA ↦ not_allocUnder_succ_of_child hsb2A2 (AllocUnder.mono (by omega) hA)
      · rw [hs4A5]; exact not_allocUnder_cons_of_lt (by omega)
      · rw [hs4A6]; exact fun hA ↦ not_allocUnder_succ_of_child hsb4A0 (by
          rw [hs3Sc, hs2Sc, hs3Nx, hs2Nx]; exact hA),
    hs4Pres0, hPerm2, fun p hp ↦ ⟨hfSortEq p hp, hfSortFit p hp⟩, hfSortMono,
    fun p ↦ by
      rw [hs4A2,
        hs4Pres3 _ p (by
          rw [hs3Sc, hs2Sc, hs3Nx, hs2Nx]
          exact fun hA ↦ not_allocUnder_succ_of_child hsb2A0 (AllocUnder.mono (by omega) hA)),
        hs3Pres2 _ p (not_allocUnder_succ_of_child hsb2A0)],
    fun p ↦ by
      rw [hs4A4,
        hs4Pres3 _ p (by
          rw [hs3Sc, hs2Sc, hs3Nx, hs2Nx]
          exact fun hA ↦ not_allocUnder_succ_of_child hsb2A2 (AllocUnder.mono (by omega) hA)),
        hs3Pres2 _ p (not_allocUnder_succ_of_child hsb2A2)],
    fun p hp ↦ by
      rw [hs4A5,
        hs4Pres3 _ p (by
          rw [hs3Sc, hs2Sc, hs3Nx, hs2Nx]; exact not_allocUnder_cons_of_lt (by omega)),
        ← show s3.arrEnv 5 = (s.nextArr + 1) :: s.scope by rw [hs3A5, hs2Nx, hs2Sc]]
      exact hs3IsNew p hp,
    fun i hi ↦ by
      rw [hs4A6]; change sb4.mem (sb4.arrEnv 0) i = _
      rw [hsb4Pref i (by rw [hsc4_0]; exact hi)]
      exact hSumNew i hi,
    ?_, ?_⟩
  · rw [hsc4_0] at hW4
    have hL3 : (WExpr.reg 1).eval w s2.mem s2.arrEnv s2.env = totalPal := hs2E1
    rw [hL3]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, WExpr.cost_ite,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hLe : totalPal + 1 ≤ (totalPal + 1) * (Nat.clog 2 totalPal + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hW2' : W2 ≤ 180000 * (totalPal + 1) * (Nat.clog 2 totalPal + 1) := hW2
    have hW4' : W4 ≤ 360 * (totalPal + 1) := hW4
    have hEq : 182000 * (totalPal + 1) * (Nat.clog 2 totalPal + 1) =
        180000 * (totalPal + 1) * (Nat.clog 2 totalPal + 1) +
        2000 * ((totalPal + 1) * (Nat.clog 2 totalPal + 1)) := by ring
    have hM : max 1 totalPal ≤ totalPal + 1 := max_le (by omega) (by omega)
    omega
  · rw [hsc4_0] at hD4
    simp
    omega

private theorem eval_lubyCompressPalCompProg {w n' : ℕ} {H : SimpleGraph (Fin n')}
    [DecidableRel H.Adj] {s s4 : PRAMState} {fSort permF : ℕ → ℕ}
    (hBound : 16 * (n' + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (hs4Sc : s4.scope = s.scope) (hs4Nx : s.nextArr < s4.nextArr)
    (hs4E1 : s4.env 1 = n' + 2 * H.edgeFinset.card)
    (hs4NA : ∀ r ∈ [2, 4, 5, 6], ¬ AllocUnder s4.scope s4.nextArr (s4.arrEnv r))
    (hs4Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s4.mem aid j = s.mem aid j)
    (hPerm2 : IsStableSortPerm (n' + 2 * H.edgeFinset.card) (fun i ↦ s.mem (s.arrEnv 1) i) permF)
    (hs4M2 : ∀ p, s4.mem (s4.arrEnv 2) p = fSort p)
    (hs4M4 : ∀ p, s4.mem (s4.arrEnv 4) p = permF p)
    (hs4M5 : ∀ p < n' + 2 * H.edgeFinset.card, s4.mem (s4.arrEnv 5) p =
      if p = 0 then 1 else if fSort (p - 1) < fSort p then 1 else 0)
    (hs4M6 : ∀ i ≤ n' + 2 * H.edgeFinset.card, s4.mem (s4.arrEnv 6) i =
      ∑ j ∈ Finset.range i,
        if j = 0 then 1 else if fSort (j - 1) < fSort j then 1 else 0) :
    let totalPal := n' + 2 * H.edgeFinset.card
    ∃ s6 W D R T,
      Eval .crew w lubyCompressPalCompProg s4 s6 W D R T ∧
      s6.scope = s.scope ∧ s.nextArr < s6.nextArr ∧ s6.env 1 = totalPal ∧
      AllocUnder s.scope s.nextArr (s6.arrEnv 7) ∧
      ¬ AllocUnder s6.scope s6.nextArr (s6.arrEnv 7) ∧
      (∀ r ∈ [2, 5, 6], ¬ AllocUnder s6.scope s6.nextArr (s6.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s6.mem aid j = s.mem aid j) ∧
      (∀ p, s6.mem (s6.arrEnv 2) p = fSort p) ∧
      (∀ p < totalPal, s6.mem (s6.arrEnv 5) p =
        if p = 0 then 1 else if fSort (p - 1) < fSort p then 1 else 0) ∧
      (∀ i ≤ totalPal, s6.mem (s6.arrEnv 6) i =
        ∑ j ∈ Finset.range i,
          if j = 0 then 1 else if fSort (j - 1) < fSort j then 1 else 0) ∧
      (∀ p < totalPal, s6.mem (s6.arrEnv 7) (permF p) =
        (∑ j ∈ Finset.range (p + 1),
          if j = 0 then 1 else if fSort (j - 1) < fSort j then 1 else 0) - 1) ∧
      W ≤ 40 * (totalPal + 1) ∧ D ≤ 20 := by
  intro totalPal
  let isNewF : ℕ → ℕ := fun p ↦ if p = 0 then 1 else if fSort (p - 1) < fSort p then 1 else 0
  let prefF : ℕ → ℕ := fun i ↦ ∑ j ∈ Finset.range i, isNewF j
  have hPrefLe : ∀ i ≤ totalPal, prefF i ≤ i := fun i _ ↦ isNew_pref_le fSort i
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 7) (var := 15)
      (countExpr := .reg 1) (valExpr := .const 0) (s := s4)
      (WExpr.fits_reg (by rw [hs4E1]; omega))
      (fun i hi ↦ by
        have hit : i < totalPal := by simpa [hs4E1] using hi
        exact ⟨by omega, WExpr.fits_const (c := 0) (by omega)⟩) with
    ⟨s5, hE5, hs5Sc, hs5Nx, hs5A7, hs5AOth, hs5E, _, hs5O, _, _⟩
  have hs5Pres4 : ∀ aid j, ¬ AllocUnder s4.scope s4.nextArr aid → s5.mem aid j = s4.mem aid j :=
    fun aid j hNA ↦ hs5O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs5M4 : ∀ p, s5.mem (s5.arrEnv 4) p = permF p := fun p ↦ by
    rw [hs5AOth 4 (by omega), hs5Pres4 _ p (hs4NA 4 (by decide))]
    exact hs4M4 p
  have hs5M6 : ∀ i ≤ totalPal, s5.mem (s5.arrEnv 6) i = prefF i := fun i hi ↦ by
    rw [hs5AOth 6 (by omega), hs5Pres4 _ i (hs4NA 6 (by decide))]
    exact hs4M6 i hi
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (countExpr := .reg 1)
      (condExpr := .const 1) (arrReg := 7) (idxExpr := .load 4 (.reg 15))
      (valExpr := .sub (.load 6 (.add (.reg 15) (.const 1))) (.const 1)) (s := s5)
      (WExpr.fits_reg (by rw [hs5E, hs4E1]; omega))
      (fun p hp ↦ by
        have hpt : p < totalPal := by simpa [hs5E, hs4E1] using hp
        have hPermLt : permF p < totalPal := hPerm2.1 p hpt
        have hPfLe := hPrefLe (p + 1) (by omega)
        exact ⟨by omega, WExpr.fits_const (c := 1) (by omega), fun _ ↦
          ⟨WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs5M4]; omega),
           WExpr.fits_sub
            (WExpr.fits_load
              (WExpr.fits_add (WExpr.fits_reg (by simp; omega))
                (WExpr.fits_const (c := 1) (by omega)) (by simp; omega))
              (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                  Function.update_self, hs5M6 (p + 1) (by omega)]; omega))
            (WExpr.fits_const (c := 1) (by omega))⟩⟩)
      (fun p₁ hp₁ p₂ hp₂ _ _ hEq ↦ by
        have h1 : p₁ < totalPal := by simpa [hs5E, hs4E1] using hp₁
        have h2 : p₂ < totalPal := by simpa [hs5E, hs4E1] using hp₂
        simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs5M4] at hEq
        rcases lt_trichotomy p₁ p₂ with hlt | heq | hgt
        · have hK : s.mem (s.arrEnv 1) (permF p₁) = s.mem (s.arrEnv 1) (permF p₂) := by rw [hEq]
          have hLt' : permF p₁ < permF p₂ := hPerm2.2.2.2 p₁ p₂ hlt h2 hK
          omega
        · exact heq
        · have hK : s.mem (s.arrEnv 1) (permF p₂) = s.mem (s.arrEnv 1) (permF p₁) := by rw [hEq]
          have hLt' : permF p₂ < permF p₁ := hPerm2.2.2.2 p₂ p₁ hgt h1 hK
          omega) with
    ⟨mem6, hE6, hWr6, hOth6⟩
  set s6 : PRAMState := { s5 with mem := mem6 }
  have hs6Pres4 : ∀ aid j, ¬ AllocUnder s4.scope s4.nextArr aid → s6.mem aid j = s4.mem aid j :=
    fun aid j hNA ↦ by
      have hNe7 : aid ≠ s5.arrEnv 7 := by
        rw [hs5A7]; exact AllocUnder.ne_of_not hNA (AllocUnder.self _ _)
      exact (hOth6 aid j (Or.inl hNe7)).trans (hs5Pres4 aid j hNA)
  refine ⟨s6, _, _, _, _, Eval.seq hE5 hE6, hs5Sc.trans hs4Sc,
    by change s.nextArr < s5.nextArr; omega,
    by change s5.env 1 = totalPal; rw [hs5E, hs4E1],
    by change AllocUnder s.scope s.nextArr (s5.arrEnv 7); rw [hs5A7, hs4Sc]
       exact AllocUnder.mono (by omega) (AllocUnder.self _ _),
    by change ¬ AllocUnder s5.scope s5.nextArr (s5.arrEnv 7)
       rw [hs5A7, hs5Sc, hs5Nx]; exact not_allocUnder_cons_of_lt (Nat.lt_succ_self _),
    fun r hr ↦ by
      change ¬ AllocUnder s5.scope s5.nextArr (s5.arrEnv r)
      have hne7 : r ≠ 7 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> decide
      rw [hs5AOth r hne7, hs5Sc]
      exact fun hA ↦ hs4NA r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl <;> simp) (AllocUnder.mono (by omega) hA),
    fun aid j hNA ↦
      (hs6Pres4 aid j fun hA ↦ hNA (AllocUnder.mono (by omega) (hs4Sc ▸ hA))).trans
        (hs4Pres0 aid j hNA),
    fun p ↦ by
      change s6.mem (s5.arrEnv 2) p = _
      rw [hs5AOth 2 (by omega), hs6Pres4 _ p (hs4NA 2 (by decide))]; exact hs4M2 p,
    fun p hp ↦ by
      change s6.mem (s5.arrEnv 5) p = _
      rw [hs5AOth 5 (by omega), hs6Pres4 _ p (hs4NA 5 (by decide))]; exact hs4M5 p hp,
    fun i hi ↦ by
      change s6.mem (s5.arrEnv 6) i = _
      rw [hs5AOth 6 (by omega), hs6Pres4 _ i (hs4NA 6 (by decide))]; exact hs4M6 i hi,
    fun p hp ↦ by
      have hw6 := hWr6 p (by simpa [hs5E, hs4E1] using hp) (by simp)
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
          WordBinOp.eval_sub, WordBinOp.eval_add, Function.update_self, hs5M4,
          hs5M6 (p + 1) (by omega)] at hw6
      exact hw6,
    ?_, ?_⟩
  · have hL4 : (WExpr.reg 1).eval w s4.mem s4.arrEnv s4.env = totalPal := hs4E1
    have hL5 : (WExpr.reg 1).eval w s5.mem s5.arrEnv s5.env = totalPal := by
      rw [WExpr.eval_reg, hs5E, hs4E1]
    rw [hL4, hL5]; simp; omega
  · simp

private theorem exists_first_eq_of_mono {k : ℕ} {f : ℕ → ℕ}
    (hMono : ∀ p₁ p₂, p₁ < p₂ → p₂ < k → f p₁ ≤ f p₂) {p : ℕ} (hp : p < k) :
    let isNew : ℕ → ℕ := fun q ↦ if q = 0 then 1 else if f (q - 1) < f q then 1 else 0
    let pref : ℕ → ℕ := fun i ↦ ∑ j ∈ Finset.range i, isNew j
    ∃ p₀ < k, f p₀ = f p ∧ isNew p₀ = 1 ∧ pref p₀ = pref (p + 1) - 1 := by
  intro isNew pref
  have hRankM := rank_mono_iff hMono
  have hSNe : ((Finset.range k).filter fun q ↦ f q = f p).Nonempty :=
    ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, rfl⟩⟩
  let p₀ := ((Finset.range k).filter fun q ↦ f q = f p).min' hSNe
  rcases Finset.mem_filter.mp (Finset.min'_mem _ hSNe) with ⟨hp₀R, hp₀Eq⟩
  have hp₀Lt : p₀ < k := Finset.mem_range.mp hp₀R
  have hNew0 : isNew p₀ = 1 := by
    dsimp only [isNew]
    by_cases h0 : p₀ = 0
    · simp [h0]
    · have hLe := hMono (p₀ - 1) p₀ (by omega) hp₀Lt
      have hNe : f (p₀ - 1) ≠ f p₀ := fun hEq' ↦ by
        have hM' : p₀ - 1 ∈ (Finset.range k).filter (fun q ↦ f q = f p) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hEq'.trans hp₀Eq⟩
        have := Finset.min'_le _ (p₀ - 1) hM'; omega
      have hlt : f (p₀ - 1) < f p₀ := by omega
      simp [h0, hlt]
  have hRankEq : pref p₀ = pref (p + 1) - 1 := by
    have hEq1 := (hRankM.2.2 p₀ p hp₀Lt hp).mp hp₀Eq
    have hSt : pref (p₀ + 1) = pref p₀ + isNew p₀ := Finset.sum_range_succ _ _
    dsimp only [pref, isNew] at hEq1 hSt hNew0 ⊢
    omega
  exact ⟨p₀, hp₀Lt, hp₀Eq, hNew0, hRankEq⟩

private theorem eval_lubyCompressPalDecProg {w n' : ℕ} {H : SimpleGraph (Fin n')}
    [DecidableRel H.Adj] {s s6 : PRAMState} {fSort permF : ℕ → ℕ}
    (hBound : 16 * (n' + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (hFresh0 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hPal : SortedPalette H w (2 ^ w) s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hs6Sc : s6.scope = s.scope) (hs6Nx : s.nextArr < s6.nextArr)
    (hs6E1 : s6.env 1 = n' + 2 * H.edgeFinset.card)
    (hs6A7 : AllocUnder s.scope s.nextArr (s6.arrEnv 7))
    (hs6NA7 : ¬ AllocUnder s6.scope s6.nextArr (s6.arrEnv 7))
    (hs6NA : ∀ r ∈ [2, 5, 6], ¬ AllocUnder s6.scope s6.nextArr (s6.arrEnv r))
    (hs6Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s6.mem aid j = s.mem aid j)
    (hPerm2 : IsStableSortPerm (n' + 2 * H.edgeFinset.card) (fun i ↦ s.mem (s.arrEnv 1) i) permF)
    (hfSort : ∀ p < n' + 2 * H.edgeFinset.card,
      fSort p = s.mem (s.arrEnv 1) (permF p) ∧ fSort p < 2 ^ w)
    (hfSortMono : ∀ p₁ p₂, p₁ < p₂ → p₂ < n' + 2 * H.edgeFinset.card → fSort p₁ ≤ fSort p₂)
    (hs6M2 : ∀ p, s6.mem (s6.arrEnv 2) p = fSort p)
    (hs6M5 : ∀ p < n' + 2 * H.edgeFinset.card, s6.mem (s6.arrEnv 5) p =
      if p = 0 then 1 else if fSort (p - 1) < fSort p then 1 else 0)
    (hs6M6 : ∀ i ≤ n' + 2 * H.edgeFinset.card, s6.mem (s6.arrEnv 6) i =
      ∑ j ∈ Finset.range i,
        if j = 0 then 1 else if fSort (j - 1) < fSort j then 1 else 0)
    (hs6M7 : ∀ p < n' + 2 * H.edgeFinset.card, s6.mem (s6.arrEnv 7) (permF p) =
      (∑ j ∈ Finset.range (p + 1),
        if j = 0 then 1 else if fSort (j - 1) < fSort j then 1 else 0) - 1) :
    let m' := H.edgeFinset.card
    let totalPal := n' + 2 * m'
    ∃ s' W D R T,
      Eval .crew w lubyCompressPalDecProg s6 s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = totalPal ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 1) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      SortedPalette H w totalPal s'.mem (s.arrEnv 0) (s'.arrEnv 0) ∧
      (∀ i < totalPal,
        s'.mem (s'.arrEnv 0) i < totalPal ∧
        s'.mem (s'.arrEnv 1) (s'.mem (s'.arrEnv 0) i) = s.mem (s.arrEnv 1) i) ∧
      (∀ i₁ < totalPal, ∀ i₂ < totalPal,
        s'.mem (s'.arrEnv 0) i₁ = s'.mem (s'.arrEnv 0) i₂ ↔
          s.mem (s.arrEnv 1) i₁ = s.mem (s.arrEnv 1) i₂) ∧
      W ≤ 60 * (totalPal + 1) ∧ D ≤ 30 := by
  intro m' totalPal
  have hEndPal : s.mem (s.arrEnv 0) n' = totalPal := hPal.off_end
  let isNewF : ℕ → ℕ := fun p ↦ if p = 0 then 1 else if fSort (p - 1) < fSort p then 1 else 0
  let prefF : ℕ → ℕ := fun i ↦ ∑ j ∈ Finset.range i, isNewF j
  have hRankM := rank_mono_iff hfSortMono
  have hPrefLe : ∀ i ≤ totalPal, prefF i ≤ i := fun i _ ↦ isNew_pref_le fSort i
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 8) (var := 15)
      (countExpr := .reg 1) (valExpr := .const 0) (s := s6)
      (WExpr.fits_reg (by rw [hs6E1]; omega))
      (fun i hi ↦ by
        have hit : i < totalPal := by simpa [hs6E1] using hi
        exact ⟨by omega, WExpr.fits_const (c := 0) (by omega)⟩) with
    ⟨s7, hE7, hs7Sc, hs7Nx, hs7A8, hs7AOth, hs7E, _, hs7O, _, _⟩
  have hs7Pres6 : ∀ aid j, ¬ AllocUnder s6.scope s6.nextArr aid → s7.mem aid j = s6.mem aid j :=
    fun aid j hNA ↦ hs7O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs7Sc' : s7.scope = s.scope := hs7Sc.trans hs6Sc
  have hs7M2 : ∀ p, s7.mem (s7.arrEnv 2) p = fSort p := fun p ↦ by
    rw [hs7AOth 2 (by omega), hs7Pres6 _ p (hs6NA 2 (by decide))]; exact hs6M2 p
  have hs7M5 : ∀ p < totalPal, s7.mem (s7.arrEnv 5) p = isNewF p := fun p hp ↦ by
    rw [hs7AOth 5 (by omega), hs7Pres6 _ p (hs6NA 5 (by decide))]; exact hs6M5 p hp
  have hs7M6 : ∀ i ≤ totalPal, s7.mem (s7.arrEnv 6) i = prefF i := fun i hi ↦ by
    rw [hs7AOth 6 (by omega), hs7Pres6 _ i (hs6NA 6 (by decide))]; exact hs6M6 i hi
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (countExpr := .reg 1)
      (condExpr := .load 5 (.reg 15)) (arrReg := 8) (idxExpr := .load 6 (.reg 15))
      (valExpr := .load 2 (.reg 15)) (s := s7)
      (WExpr.fits_reg (by rw [hs7E, hs6E1]; omega))
      (fun p hp ↦ by
        have hpt : p < totalPal := by simpa [hs7E, hs6E1] using hp
        have hPfLe := hPrefLe p (le_of_lt hpt)
        exact ⟨by omega,
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs7M5 p hpt]; dsimp [isNewF]
                split_ifs <;> omega),
          fun _ ↦
            ⟨WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self, hs7M6 p (le_of_lt hpt)]; omega),
             WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self,
                  hs7M2]; exact (hfSort p hpt).2)⟩⟩)
      (fun p₁ hp₁ p₂ hp₂ hg1 hg2 hEq ↦ by
        by_contra hne
        have h1 : p₁ < totalPal := by simpa [hs7E, hs6E1] using hp₁
        have h2 : p₂ < totalPal := by simpa [hs7E, hs6E1] using hp₂
        simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs7M5 p₁ h1,
            hs7M5 p₂ h2] at hg1 hg2
        simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs7M6 p₁ (le_of_lt h1),
            hs7M6 p₂ (le_of_lt h2)] at hEq
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hGe : prefF (p₁ + 1) ≤ prefF p₂ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              fun _ _ _ ↦ Nat.zero_le _
          have hSt : prefF (p₁ + 1) = prefF p₁ + isNewF p₁ := Finset.sum_range_succ _ _
          omega
        · have hGe : prefF (p₂ + 1) ≤ prefF p₁ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              fun _ _ _ ↦ Nat.zero_le _
          have hSt : prefF (p₂ + 1) = prefF p₂ + isNewF p₂ := Finset.sum_range_succ _ _
          omega) with
    ⟨mem8, hE8, hWr8, hOth8⟩
  set s8 : PRAMState := { s7 with mem := mem8 }
  let s9 := s8.setArr 0 (s8.arrEnv 7)
  have hE9 : Eval .crew w (.copyArrReg 0 7) s8 s9 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 7 s8
  let s10 := s9.setArr 1 (s9.arrEnv 8)
  have hE10 : Eval .crew w (.copyArrReg 1 8) s9 s10 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 1 8 s9
  let s11 := s10.setReg 0 totalPal
  have hE11 : Eval .crew w (.setReg 0 (.reg 1)) s10 s11 1 1 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_reg (by change s7.env 1 < 2 ^ w; rw [hs7E, hs6E1]; omega))
      (by change s7.env 1 = totalPal; rw [hs7E, hs6E1])
      (by funext q; rfl)
  have hs11Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s11.mem aid j = s.mem aid j :=
    fun aid j hNA ↦ by
      have hNA6 : ¬ AllocUnder s6.scope s6.nextArr aid := fun hA ↦
        hNA (AllocUnder.mono (by omega) (hs6Sc ▸ hA))
      have hNe8 : aid ≠ s7.arrEnv 8 := by
        rw [hs7A8]; exact AllocUnder.ne_of_not hNA6 (AllocUnder.self _ _)
      change mem8 aid j = _
      rw [hOth8 aid j (Or.inl hNe8), hs7Pres6 aid j hNA6, hs6Pres0 aid j hNA]
  have hCompAtPerm : ∀ p < totalPal,
      s11.mem (s11.arrEnv 0) (permF p) = prefF (p + 1) - 1 := fun p hp ↦ by
    have hNe78 : s6.arrEnv 7 ≠ s7.arrEnv 8 := by
      rw [hs7A8]; exact AllocUnder.ne_of_not hs6NA7 (AllocUnder.self _ _)
    change mem8 (s7.arrEnv 7) (permF p) = _
    rw [hs7AOth 7 (by omega), hOth8 _ _ (Or.inl hNe78), hs7Pres6 _ _ hs6NA7]
    exact hs6M7 p hp
  have hDecAtPerm : ∀ p < totalPal,
      s11.mem (s11.arrEnv 1) (prefF (p + 1) - 1) = fSort p := fun p hp ↦ by
    rcases exists_first_eq_of_mono hfSortMono hp with ⟨p₀, hp₀Lt, hp₀Eq, hNew0, hRankEq⟩
    change isNewF p₀ = 1 at hNew0
    change prefF p₀ = prefF (p + 1) - 1 at hRankEq
    change mem8 (s7.arrEnv 8) (prefF (p + 1) - 1) = fSort p
    have hw8 := hWr8 p₀ (by rw [WExpr.eval_reg, hs7E, hs6E1]; exact hp₀Lt)
      (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs7M5 p₀ hp₀Lt,
          hNew0]; decide)
    simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs7M6 p₀ (le_of_lt hp₀Lt),
        hs7M2, hRankEq, hp₀Eq] at hw8
    exact hw8
  have hCompProps : ∀ i < totalPal,
      s11.mem (s11.arrEnv 0) i < totalPal ∧
      s11.mem (s11.arrEnv 1) (s11.mem (s11.arrEnv 0) i) = s.mem (s.arrEnv 1) i := fun i hi ↦ by
    rcases hPerm2.2.1 i hi with ⟨p, hp, hpe⟩
    rw [← hpe, hCompAtPerm p hp]
    have hb : 1 ≤ prefF (p + 1) ∧ prefF (p + 1) ≤ p + 1 := hRankM.1 p hp
    exact ⟨by omega, (hDecAtPerm p hp).trans (hfSort p hp).1⟩
  have hCompOrder : ∀ i₁ < totalPal, ∀ i₂ < totalPal,
      (s.mem (s.arrEnv 1) i₁ < s.mem (s.arrEnv 1) i₂ ↔
        s11.mem (s11.arrEnv 0) i₁ < s11.mem (s11.arrEnv 0) i₂) ∧
      (s.mem (s.arrEnv 1) i₁ = s.mem (s.arrEnv 1) i₂ ↔
        s11.mem (s11.arrEnv 0) i₁ = s11.mem (s11.arrEnv 0) i₂) := fun i₁ h1 i₂ h2 ↦ by
    rcases hPerm2.2.1 i₁ h1 with ⟨p₁, hp₁, hpe₁⟩
    rcases hPerm2.2.1 i₂ h2 with ⟨p₂, hp₂, hpe₂⟩
    rw [← hpe₁, ← hpe₂, hCompAtPerm p₁ hp₁, hCompAtPerm p₂ hp₂, ← (hfSort p₁ hp₁).1,
      ← (hfSort p₂ hp₂).1]
    exact ⟨hRankM.2.1 p₁ p₂ hp₁ hp₂, hRankM.2.2 p₁ p₂ hp₁ hp₂⟩
  obtain ⟨_, _, hE911⟩ : ∃ R T, Eval .crew w
      (.seq (.copyArrReg 0 7) (.seq (.copyArrReg 1 8) (.setReg 0 (.reg 1))))
      s8 s11 _ _ R T := ⟨_, _, Eval.seq hE9 (Eval.seq hE10 hE11)⟩
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyCompressPalDecProg s6 s11 _ _ R T :=
    ⟨_, _, Eval.seq hE7 (Eval.seq hE8 hE911)⟩
  refine ⟨s11, _, _, Rall, Tall, hAll,
    hs7Sc', by change s.nextArr < s7.nextArr; omega, by simp [s11],
    by change AllocUnder s.scope s.nextArr (s7.arrEnv 7); rw [hs7AOth 7 (by omega)]; exact hs6A7,
    by change AllocUnder s.scope s.nextArr (s7.arrEnv 8); rw [hs7A8, hs6Sc]
       exact AllocUnder.mono (by omega) (AllocUnder.self _ _),
    hs11Pres0,
    ⟨by rw [hs11Pres0 _ 0 hFresh0]; exact hPal.off_zero,
     fun v ↦ by rw [hs11Pres0 _ _ hFresh0, hs11Pres0 _ _ hFresh0]; exact hPal.off_succ v,
     by rw [hs11Pres0 _ _ hFresh0]; exact hPal.total_lt,
     fun v i j hi1 hij hj2 ↦ by
       rw [hs11Pres0 _ _ hFresh0] at hi1 hj2
       have hjLt : j < totalPal :=
         lt_of_lt_of_le hj2 (hEndPal ▸ hPal.off_mono (Nat.succ_le_of_lt v.isLt) (le_refl n'))
       exact (hCompOrder i (lt_trans hij hjLt) j hjLt).1.mp (hPal.strict_inc v i j hi1 hij hj2),
     fun v i hi1 hi2 ↦ by
       rw [hs11Pres0 _ _ hFresh0] at hi1 hi2
       have hiLt : i < totalPal :=
         lt_of_lt_of_le hi2 (hEndPal ▸ hPal.off_mono (Nat.succ_le_of_lt v.isLt) (le_refl n'))
       exact (hCompProps i hiLt).1⟩,
    hCompProps,
    fun i₁ h1 i₂ h2 ↦ (hCompOrder i₁ h1 i₂ h2).2.symm,
    ?_, ?_⟩
  · have hL6 : (WExpr.reg 1).eval w s6.mem s6.arrEnv s6.env = totalPal := hs6E1
    have hL7 : (WExpr.reg 1).eval w s7.mem s7.arrEnv s7.env = totalPal := by
      rw [WExpr.eval_reg, hs7E, hs6E1]
    rw [hL6, hL7]; simp; omega
  · simp

/-- Exact strict-CREW PRAM specification of `lubyCompressPalProg`. -/
theorem eval_lubyCompressPalProg {w n' : ℕ} {H : SimpleGraph (Fin n')} [DecidableRel H.Adj]
    {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 16 * (n' + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (he0 : s.env 0 = n')
    (hFresh0 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hFresh1 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 1))
    (hPal : SortedPalette H w (2 ^ w) s.mem (s.arrEnv 0) (s.arrEnv 1)) :
    let m' := H.edgeFinset.card
    let totalPal := n' + 2 * m'
    ∃ s' W D R T,
      Eval .crew w lubyCompressPalProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = totalPal ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 1) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      SortedPalette H w totalPal s'.mem (s.arrEnv 0) (s'.arrEnv 0) ∧
      (∀ i < totalPal,
        s'.mem (s'.arrEnv 0) i < totalPal ∧
        s'.mem (s'.arrEnv 1) (s'.mem (s'.arrEnv 0) i) = s.mem (s.arrEnv 1) i) ∧
      (∀ i₁ < totalPal, ∀ i₂ < totalPal,
        s'.mem (s'.arrEnv 0) i₁ = s'.mem (s'.arrEnv 0) i₂ ↔
          s.mem (s.arrEnv 1) i₁ = s.mem (s.arrEnv 1) i₂) ∧
      W ≤ 185000 * (totalPal + 1) * (Nat.clog 2 totalPal + 1) + 500 ∧
      D ≤ 9500 * (Nat.clog 2 totalPal + 1) + 100 := by
  intro m' totalPal
  rcases eval_lubyCompressPalSortProg hw hBound he0 hFresh1 hPal with
    ⟨s4, Ws, Ds, _, _, fSort, permF, hEs, hs4Sc, hs4Nx, hs4E1, hs4NA, hs4Pres0, hPerm2,
      hfSort, hfSortMono, hs4M2, hs4M4, hs4M5, hs4M6, hWs, hDs⟩
  rcases eval_lubyCompressPalCompProg hBound hs4Sc hs4Nx hs4E1 hs4NA hs4Pres0 hPerm2
      hs4M2 hs4M4 hs4M5 hs4M6 with
    ⟨s6, Wc, Dc, _, _, hEc, hs6Sc, hs6Nx, hs6E1, hs6A7, hs6NA7, hs6NA, hs6Pres0, hs6M2, hs6M5,
      hs6M6, hs6M7, hWc, hDc⟩
  rcases eval_lubyCompressPalDecProg hBound hFresh0 hPal hs6Sc hs6Nx hs6E1 hs6A7 hs6NA7 hs6NA
      hs6Pres0 hPerm2 hfSort hfSortMono hs6M2 hs6M5 hs6M6 hs6M7 with
    ⟨s', Wd, Dd, _, _, hEd, hSc, hNx, hE0, hA0, hA1, hPres0, hPalNew, hProps, hOrder, hWd, hDd⟩
  have hLe : totalPal + 1 ≤ (totalPal + 1) * (Nat.clog 2 totalPal + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hWs' : Ws ≤ 182000 * (totalPal + 1) * (Nat.clog 2 totalPal + 1) + 400 := hWs
  have hWc' : Wc ≤ 40 * (totalPal + 1) := hWc
  have hWd' : Wd ≤ 60 * (totalPal + 1) := hWd
  have hDs' : Ds ≤ 9300 * (Nat.clog 2 totalPal + 1) + 50 := hDs
  have hEq : 185000 * (totalPal + 1) * (Nat.clog 2 totalPal + 1) =
      182000 * (totalPal + 1) * (Nat.clog 2 totalPal + 1) +
      3000 * ((totalPal + 1) * (Nat.clog 2 totalPal + 1)) := by ring
  exact ⟨s', _, _, _, _, Eval.seq hEs (Eval.seq hEc hEd), hSc, hNx, hE0, hA0, hA1, hPres0,
    hPalNew, hProps, hOrder, by omega, by omega⟩

end Papers.arxiv_2608_08296
