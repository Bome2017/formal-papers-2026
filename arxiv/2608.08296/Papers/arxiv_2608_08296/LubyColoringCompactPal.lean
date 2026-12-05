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

public import Papers.arxiv_2608_08296.LubyColoringCompactGraph
public import Papers.arxiv_2608_08296.LubyColoringMath
import Papers.arxiv_2608_08296.LubyColoringStep
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict-CREW Palette Filtering and Truncation for Luby Coloring

This module implements and verifies `lubyCompactPalProg`, which computes palette owners, filters
out deleted colors marked by `lubyPalMarkProg`, truncates every surviving vertex `k`'s palette
to exact size `H_next.degree k + 1`, and constructs the new palette offsets
`palOffNew[k] = adjOffNew[k] + k` on a strict CREW PRAM.

## Main definitions

- `lubyCompactPalProg`: CREW palette-filtering and truncation program.

## Main results

- `eval_lubyCompactPalProg`: exact specification producing `SortedPalette (H.comap emb)`.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Pure Palette Owner & Truncation Accounting -/

private theorem sortedPalette_existsUnique_owner {n w colorBound : ℕ}
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {mem : Mem} {palOff palData : ArrId}
    (hP : SortedPalette H w colorBound mem palOff palData) {i : ℕ} (hi : i < mem palOff n) :
    ∃! v : Fin n, mem palOff v.1 ≤ i ∧ i < mem palOff (v.1 + 1) := by
  have hEx : ∀ b ≤ n, i < mem palOff b →
      ∃ v : Fin n, v.1 < b ∧ mem palOff v.1 ≤ i ∧ i < mem palOff (v.1 + 1) := by
    intro b hb hib
    induction b with
    | zero => rw [hP.off_zero] at hib; omega
    | succ k ih =>
      by_cases hlt : i < mem palOff k
      · rcases ih (by omega) hlt with ⟨v, hvk, h1, h2⟩
        exact ⟨v, by omega, h1, h2⟩
      · exact ⟨⟨k, Nat.lt_of_succ_le hb⟩, Nat.lt_succ_self k, Nat.le_of_not_lt hlt, hib⟩
  rcases hEx n (le_refl n) hi with ⟨v, _, h1, h2⟩
  refine ⟨v, ⟨h1, h2⟩, fun u ⟨hu1, hu2⟩ ↦ ?_⟩
  by_contra hne
  have hneV : u.1 ≠ v.1 := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hneV with hlt | hgt
  · have := hP.off_mono (show u.1 + 1 ≤ v.1 by omega) (le_of_lt v.isLt); omega
  · have := hP.off_mono (show v.1 + 1 ≤ u.1 by omega) (le_of_lt u.isLt); omega

private theorem palette_surviving_ge_deg_succ {n w colorBound : ℕ}
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {mem : Mem} {palOff palData drop delMark : ArrId} {colF : ℕ → ℕ}
    (hPal : SortedPalette H w colorBound mem palOff palData)
    (hDrop01 : ∀ v < n, mem drop v ≤ 1)
    (hDel01 : ∀ i < mem palOff n, mem delMark i ≤ 1)
    (hDelIff : ∀ v : Fin n, ∀ i,
      mem palOff v.1 ≤ i → i < mem palOff (v.1 + 1) →
      (mem delMark i = 1 ↔
        mem drop v.1 = 1 ∧
        ∃ u : Fin n, H.Adj v u ∧ mem drop u.1 = 0 ∧ mem palData i = colF u.1))
    (k : Fin (filterCount (fun v ↦ decide (mem drop v = 1)) n)) :
    let Pv : ℕ → Bool := fun v ↦ decide (mem drop v = 1)
    let emb := dropEmb Pv n
    let v := emb k
    (H.comap emb).degree k + 1 ≤
      ((Finset.Ico (mem palOff v.1) (mem palOff (v.1 + 1))).filter
        fun i ↦ mem delMark i = 0).card := by
  intro Pv emb v
  set I := Finset.Ico (mem palOff v.1) (mem palOff (v.1 + 1))
  set Del := I.filter fun i ↦ mem delMark i = 1
  set Surv := I.filter fun i ↦ mem delMark i = 0
  have hEndLe : mem palOff (v.1 + 1) ≤ mem palOff n :=
    hPal.off_mono (Nat.succ_le_of_lt v.isLt) (le_refl n)
  have hDisj : Disjoint Del Surv := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hUnion : Del ∪ Surv = I := by
    ext i; simp only [Del, Surv, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      have h01 := hDel01 i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hEndLe)
      by_cases h1 : mem delMark i = 1
      · exact Or.inl ⟨hi, h1⟩
      · exact Or.inr ⟨hi, by omega⟩
  have hIcard : I.card = H.degree v + 1 := by
    rw [Nat.card_Ico, hPal.off_succ v]; omega
  have hSumCard : Del.card + Surv.card = H.degree v + 1 := by
    rw [← Finset.card_union_of_disjoint hDisj, hUnion, hIcard]
  set KeptNbr := Finset.univ.filter fun u : Fin n ↦ H.Adj v u ∧ mem drop u.1 = 0
  set DropNbr := Finset.univ.filter fun u : Fin n ↦ H.Adj v u ∧ mem drop u.1 = 1
  have hDelLe : Del.card ≤ KeptNbr.card := by
    have hEx : ∀ i ∈ Del, ∃ u ∈ KeptNbr, mem palData i = colF u.1 := fun i hi ↦ by
      rcases Finset.mem_filter.mp hi with ⟨hiI, h1⟩
      rcases Finset.mem_Ico.mp hiI with ⟨a, b⟩
      rcases ((hDelIff v i a b).mp h1).2 with ⟨u, hadj, hdu, hcol⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj, hdu⟩, hcol⟩
    classical
    let f : ℕ → Fin n := fun i ↦ if hi : i ∈ Del then (hEx i hi).choose else v
    refine Finset.card_le_card_of_injOn f
      (fun i hi ↦ by
        simp only [f, Finset.mem_coe.mp hi, ↓reduceDIte]
        exact Finset.mem_coe.mpr (hEx i (Finset.mem_coe.mp hi)).choose_spec.1)
      (fun i₁ h1 i₂ h2 hEq ↦ ?_)
    have hC1 : mem palData i₁ = colF (f i₁).1 := by
      simp only [f, Finset.mem_coe.mp h1, ↓reduceDIte]
      exact (hEx i₁ (Finset.mem_coe.mp h1)).choose_spec.2
    have hC2 : mem palData i₂ = colF (f i₂).1 := by
      simp only [f, Finset.mem_coe.mp h2, ↓reduceDIte]
      exact (hEx i₂ (Finset.mem_coe.mp h2)).choose_spec.2
    have hColEq : mem palData i₁ = mem palData i₂ := by rw [hC1, hC2, hEq]
    rcases Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1 with ⟨a1, b1⟩
    rcases Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1 with ⟨a2, b2⟩
    rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
    · have := hPal.strict_inc v i₁ i₂ a1 hlt b2; omega
    · exact heq
    · have := hPal.strict_inc v i₂ i₁ a2 hgt b1; omega
  have hNbrSum : KeptNbr.card + DropNbr.card = H.degree v := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega),
      ← H.card_neighborFinset_eq_degree]
    congr 1; ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have h01 := hDrop01 u.1 u.isLt
      by_cases h1 : mem drop u.1 = 1
      · exact Or.inr ⟨h, h1⟩
      · exact Or.inl ⟨h, by omega⟩
  have hDropCard : DropNbr.card = (H.comap emb).degree k := by
    rw [← (H.comap emb).card_neighborFinset_eq_degree]
    refine Finset.card_bij
      (fun u hu ↦ (⟨filterCount Pv u.1, filterCount_lt_of_true u.isLt
        (by simp [Pv, (Finset.mem_filter.mp hu).2.2])⟩ : Fin (filterCount Pv n))) ?_ ?_ ?_
    · intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨hadj, hdu⟩
      rw [SimpleGraph.mem_neighborFinset]
      change H.Adj (emb k) (emb ⟨filterCount Pv u.1, _⟩)
      have hEq : emb ⟨filterCount Pv u.1, filterCount_lt_of_true u.isLt (by simp [Pv, hdu])⟩ = u :=
        Fin.ext (dropEmb_filterCount Pv u.isLt (by simp [Pv, hdu]))
      rw [hEq]; exact hadj
    · intro u₁ h1 u₂ h2 hEq
      have hP1 : Pv u₁.1 = true := by simp [Pv, (Finset.mem_filter.mp h1).2.2]
      have hP2 : Pv u₂.1 = true := by simp [Pv, (Finset.mem_filter.mp h2).2.2]
      have hE : (emb ⟨filterCount Pv u₁.1, filterCount_lt_of_true u₁.isLt hP1⟩).1 =
          (emb ⟨filterCount Pv u₂.1, filterCount_lt_of_true u₂.isLt hP2⟩).1 :=
        congrArg (fun x ↦ (emb x).1) hEq
      rw [dropEmb_filterCount Pv u₁.isLt hP1, dropEmb_filterCount Pv u₂.isLt hP2] at hE
      exact Fin.ext hE
    · intro k' hk'
      rw [SimpleGraph.mem_neighborFinset] at hk'
      have hPk' : Pv (emb k').1 = true := dropEmb_pred Pv n k'
      simp only [Pv, decide_eq_true_eq] at hPk'
      refine ⟨emb k', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk', hPk'⟩,
        Fin.ext (filterCount_dropEmb Pv n k')⟩
  omega

private theorem filterCount_truncate_Ico {P : ℕ → Bool} {a b d : ℕ}
    (hGe : d ≤ ((Finset.Ico a b).filter fun i ↦ P i = true).card) :
    let Q : ℕ → Bool := fun i ↦ P i && decide (filterCount P i - filterCount P a < d)
    ((Finset.Ico a b).filter fun i ↦ Q i = true).card = d := by
  intro Q
  set S := (Finset.Ico a b).filter fun i ↦ P i = true
  let r : ℕ → ℕ := fun i ↦ filterCount P i - filterCount P a
  have hrLt : ∀ i ∈ S, r i < S.card := fun i hi ↦ by
    rcases Finset.mem_filter.mp hi with ⟨hiI, hPi⟩
    rcases Finset.mem_Ico.mp hiI with ⟨hia, hib⟩
    have hSp : filterCount P b = filterCount P a + S.card := by
      rw [filterCount_eq_sum, filterCount_eq_sum]
      have hU : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hD : Disjoint (Finset.range a) (Finset.Ico a b) :=
        Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hU, Finset.sum_union hD, Finset.card_filter]
    have h1 := filterCount_mono P hia
    have h2 := filterCount_lt_of_true hib hPi
    dsimp only [r]; omega
  have hrInj : Set.InjOn r S := fun i₁ h1 i₂ h2 hEq ↦ by
    rcases Finset.mem_filter.mp h1 with ⟨hi1, hP1⟩
    rcases Finset.mem_filter.mp h2 with ⟨hi2, hP2⟩
    have hA1 := filterCount_mono P (Finset.mem_Ico.mp hi1).1
    have hA2 := filterCount_mono P (Finset.mem_Ico.mp hi2).1
    rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
    · have := filterCount_lt_of_true hlt hP1; dsimp only [r] at hEq; omega
    · exact heq
    · have := filterCount_lt_of_true hgt hP2; dsimp only [r] at hEq; omega
  have hrImg : S.image r = Finset.range S.card := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact Finset.mem_range.mpr (hrLt i hi)
    · rw [Finset.card_range, Finset.card_image_of_injOn hrInj]
  have hSub : ((Finset.Ico a b).filter fun i ↦ Q i = true).image r = Finset.range d := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨i, ⟨_, hQi⟩, rfl⟩
      simp only [Q, Bool.and_eq_true, decide_eq_true_eq] at hQi
      exact hQi.2
    · intro hxd
      have hxImg : x ∈ S.image r := by
        rw [hrImg]; exact Finset.mem_range.mpr (lt_of_lt_of_le hxd hGe)
      rcases Finset.mem_image.mp hxImg with ⟨i, hiS, hri⟩
      rcases Finset.mem_filter.mp hiS with ⟨hiI, hPi⟩
      refine ⟨i, ⟨hiI, ?_⟩, hri⟩
      simp only [Q, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hPi, by change r i < d; rw [hri]; exact hxd⟩
  have hInjSub : Set.InjOn r ((Finset.Ico a b).filter fun i ↦ Q i = true) :=
    hrInj.mono fun i hi ↦ by
      rcases Finset.mem_filter.mp hi with ⟨hiI, hQi⟩
      simp only [Q, Bool.and_eq_true] at hQi
      exact Finset.mem_filter.mpr ⟨hiI, hQi.1⟩
  rw [← Finset.card_image_of_injOn hInjSub, hSub, Finset.card_range]

/-! ### `lubyCompactPalProg`: CREW Palette Filtering & Truncation -/

private def lubyCompactPalSurvProg : PRAMProg :=
  .seq (.setReg 2 (.load 0 (.reg 0))) <|
  .seq (.allocFill 6 15 (.reg 2) (.const 0)) <|
  .seq (.parFor 14 (.reg 0)
    (.parWrite 15 (.sub (.load 0 (.add (.reg 14) (.const 1))) (.load 0 (.reg 14))) (.const 1)
      6 (.add (.load 0 (.reg 14)) (.reg 15)) (.reg 14))) <|
  .seq (.allocFill 7 15 (.reg 2)
    (.ite (.load 2 (.load 6 (.reg 15))) (.eq (.load 3 (.reg 15)) (.const 0)) (.const 0))) <|
  .call [.reg 2] [7] [3] [8] prefixSumProg

private def lubyCompactPalTruncProg : PRAMProg :=
  .seq (.allocFill 9 15 (.reg 2)
    (.ite (.load 7 (.reg 15))
      (.lt (.sub (.load 8 (.reg 15)) (.load 8 (.load 0 (.load 6 (.reg 15)))))
        (.add (.sub (.load 4 (.add (.load 5 (.load 6 (.reg 15))) (.const 1)))
          (.load 4 (.load 5 (.load 6 (.reg 15))))) (.const 1)))
      (.const 0))) <|
  .seq (.call [.reg 2] [1, 9] [4] [10] filterProg) <|
  .seq (.allocFill 11 15 (.add (.reg 1) (.const 1)) (.add (.load 4 (.reg 15)) (.reg 15))) <|
  .seq (.copyArrReg 0 11) <|
  .copyArrReg 1 10

/-- Strict CREW PRAM program filtering out marked deleted colors and truncating every surviving
vertex `k`'s palette to exact size `H_next.degree k + 1`.
Inputs: `env 0 = n_r`, `env 1 = n_next`,
`arr 0 = palOff`, `arr 1 = palData`, `arr 2 = drop`, `arr 3 = delMark`,
`arr 4 = adjOffNew`, `arr 5 = newId`.
Outputs: fresh `arr 0 = palOffNew`, `arr 1 = palDataNew`. -/
def lubyCompactPalProg : PRAMProg :=
  .seq lubyCompactPalSurvProg lubyCompactPalTruncProg

private theorem eval_lubyCompactPalSurvProg {w n_r colorBound : ℕ}
    {H : SimpleGraph (Fin n_r)} [DecidableRel H.Adj]
    {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 16 * (n_r + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (he0 : s.env 0 = n_r)
    (he1 : s.env 1 = filterCount (fun v ↦ decide (s.mem (s.arrEnv 2) v = 1)) n_r)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hPal : SortedPalette H w colorBound s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hDrop01 : ∀ v < n_r, s.mem (s.arrEnv 2) v ≤ 1)
    (hDel01 : ∀ i < n_r + 2 * H.edgeFinset.card, s.mem (s.arrEnv 3) i ≤ 1) :
    let m_r := H.edgeFinset.card
    let totalPal := n_r + 2 * m_r
    let Pv : ℕ → Bool := fun v ↦ decide (s.mem (s.arrEnv 2) v = 1)
    let n_next := filterCount Pv n_r
    ∃ s5 W D R T,
      Eval .crew w lubyCompactPalSurvProg s s5 W D R T ∧
      s5.scope = s.scope ∧ s5.nextArr = s.nextArr + 4 ∧
      s5.env 1 = n_next ∧ s5.env 2 = totalPal ∧
      (∀ r ∈ [0, 1, 2, 3, 4, 5], s5.arrEnv r = s.arrEnv r) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s5.mem aid j = s.mem aid j) ∧
      (∀ v : Fin n_r, ∀ i, s.mem (s.arrEnv 0) v.1 ≤ i → i < s.mem (s.arrEnv 0) (v.1 + 1) →
        s5.mem (s5.arrEnv 6) i = v.1) ∧
      (∀ i < totalPal, s5.mem (s5.arrEnv 6) i < n_r) ∧
      (∀ i < totalPal, s5.mem (s5.arrEnv 7) i =
        if Pv (s5.mem (s5.arrEnv 6) i) && decide (s.mem (s.arrEnv 3) i = 0) then 1 else 0) ∧
      (∀ i ≤ totalPal, s5.mem (s5.arrEnv 8) i =
        filterCount (fun q ↦ Pv (s5.mem (s5.arrEnv 6) q) && decide (s.mem (s.arrEnv 3) q = 0)) i) ∧
      W ≤ 1200 * (n_r + 2 * m_r + 2) ∧
      D ≤ 400 * (Nat.clog 2 (n_r + 2 * m_r + 2) + 1) + 100 := by
  intro m_r totalPal Pv n_next
  have hEndPal : s.mem (s.arrEnv 0) n_r = totalPal := hPal.off_end
  have hF0 := hFresh 0 (by decide); have hF2 := hFresh 2 (by decide)
  have hF3 := hFresh 3 (by decide)
  let s1 := s.setReg 2 totalPal
  have hE1 : Eval .crew w (.setReg 2 (.load 0 (.reg 0))) s s1 2 2 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by rw [he0]; omega))
        (by rw [WExpr.eval_reg, he0, hEndPal]; omega))
      (by simp [he0, hEndPal]) (by funext q; rfl)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 6) (var := 15)
      (countExpr := .reg 2) (valExpr := .const 0) (s := s1)
      (WExpr.fits_reg (by simp [s1]; omega))
      (fun i hi ↦ by
        have hit : i < totalPal := by simpa [s1] using hi
        exact ⟨by omega, WExpr.fits_const (c := 0) (by omega)⟩) with
    ⟨s2, hE2, hs2Sc, hs2Nx, hs2A6, hs2AOth, hs2E, _, hs2O, _, _⟩
  simp only [s1, PRAMState.setReg_mem, PRAMState.setReg_arrEnv, PRAMState.setReg_scope,
      PRAMState.setReg_nextArr] at hs2Sc hs2Nx hs2A6 hs2AOth hs2O
  have hs2E0 : s2.env 0 = n_r := by rw [hs2E]; simp [s1, he0]
  have hs2E1 : s2.env 1 = n_next := by rw [hs2E]; simp [s1, he1, n_next, Pv]
  have hs2E2 : s2.env 2 = totalPal := by rw [hs2E]; simp [s1]
  have hs2A0 : s2.arrEnv 0 = s.arrEnv 0 := hs2AOth 0 (by omega)
  have hs2M0 : ∀ j, s2.mem (s2.arrEnv 0) j = s.mem (s.arrEnv 0) j := fun j ↦ by
    rw [hs2A0]; exact hs2O _ j (AllocUnder.ne_of_not hF0 (AllocUnder.self _ _))
  have hA6Ne0 : s2.arrEnv 6 ≠ s.arrEnv 0 := by
    rw [hs2A6]; exact (AllocUnder.ne_of_not hF0 (AllocUnder.self _ _)).symm
  let body := PRAMProg.parWrite 15
    (.sub (.load 0 (.add (.reg 14) (.const 1))) (.load 0 (.reg 14)))
    (.const 1) 6 (.add (.load 0 (.reg 14)) (.reg 15)) (.reg 14)
  let Post3 : ℕ → PRAMState → Prop := fun v stV ↦
    ∀ i, s.mem (s.arrEnv 0) v ≤ i → i < s.mem (s.arrEnv 0) (v + 1) →
      stV.mem (s2.arrEnv 6) i = v
  let Wb3 : ℕ → ℕ := fun v ↦ if hv : v < n_r then 15 + 10 * (H.degree ⟨v, hv⟩ + 1) else 0
  let Tb3 : ℕ → ArrId × ℕ → Prop := fun v p ↦
    p.1 = s2.arrEnv 6 ∧ s.mem (s.arrEnv 0) v ≤ p.2 ∧ p.2 < s.mem (s.arrEnv 0) (v + 1)
  rcases Eval.parFor_of_spec (mode := .crew) (w := w) (var := 14) (countExpr := .reg 0)
      (body := body) (s := s2) (WExpr.fits_reg (by rw [hs2E0]; omega))
      Post3 Wb3 (fun _ ↦ 20) (fun _ p ↦ p.1 = s.arrEnv 0) Tb3
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs2E0] using hv
        refine ⟨by omega, ?_⟩
        let stV : PRAMState :=
          { s2 with
            env := Function.update s2.env 14 v
            scope := v :: s2.nextArr :: s2.scope
            nextArr := 0 }
        have hOffV : s.mem (s.arrEnv 0) v ≤ totalPal :=
          hEndPal ▸ hPal.off_mono (le_of_lt hvn) (le_refl n_r)
        have hOffV1 : s.mem (s.arrEnv 0) (v + 1) ≤ totalPal :=
          hEndPal ▸ hPal.off_mono (Nat.succ_le_of_lt hvn) (le_refl n_r)
        have hSzEq : s.mem (s.arrEnv 0) (v + 1) - s.mem (s.arrEnv 0) v =
            H.degree ⟨v, hvn⟩ + 1 := by
          have hs := hPal.off_succ ⟨v, hvn⟩; dsimp only at hs; omega
        have hCntFit : (WExpr.sub (.load 0 (.add (.reg 14) (.const 1))) (.load 0 (.reg 14))).Fits
            w stV.mem stV.arrEnv stV.env :=
          WExpr.fits_sub
            (WExpr.fits_load
              (WExpr.fits_add (WExpr.fits_reg (by simp [stV]; omega))
                (WExpr.fits_const (c := 1) (by omega)) (by simp [stV]; omega))
              (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                  stV, Function.update_self, hs2M0]; omega))
            (WExpr.fits_load (WExpr.fits_reg (by simp [stV]; omega))
              (by simp only [WExpr.eval_reg, stV, Function.update_self, hs2M0]; omega))
        have hCntEval : (WExpr.sub (.load 0 (.add (.reg 14) (.const 1))) (.load 0 (.reg 14))).eval
            w stV.mem stV.arrEnv stV.env = H.degree ⟨v, hvn⟩ + 1 := by
          simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
              WordBinOp.eval_sub, WordBinOp.eval_add, stV, Function.update_self, hs2M0]
          exact hSzEq
        rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15)
            (countExpr := .sub (.load 0 (.add (.reg 14) (.const 1))) (.load 0 (.reg 14)))
            (condExpr := .const 1) (arrReg := 6)
            (idxExpr := .add (.load 0 (.reg 14)) (.reg 15)) (valExpr := .reg 14) (s := stV)
            hCntFit
            (fun t ht ↦ by
              rw [hCntEval] at ht
              refine ⟨by omega, WExpr.fits_const (c := 1) (by omega), fun _ ↦
                ⟨WExpr.fits_add
                  (WExpr.fits_load (WExpr.fits_reg (by simp [stV]; omega))
                    (by simp only [WExpr.eval_reg,
                        Function.update_of_ne (by decide : (14 : ℕ) ≠ 15), stV,
                        Function.update_self, hs2M0]; omega))
                  (WExpr.fits_reg (by simp; omega))
                  (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                      Function.update_of_ne (by decide : (14 : ℕ) ≠ 15), stV, hs2M0]; omega),
                 WExpr.fits_reg (by simp [stV]; omega)⟩⟩)
            (fun t₁ _ t₂ _ _ _ hEq ↦ by
              simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
                  Function.update_self, Function.update_of_ne (by decide : (14 : ℕ) ≠ 15), stV,
                  hs2M0] at hEq
              omega) with
          ⟨memV, hEvV, hWrV, _⟩
        refine ⟨{ stV with mem := memV }, _, _, _, _, hEvV, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi1 hi2
          have hStep := hPal.off_succ ⟨v, hvn⟩; dsimp only at hStep
          have hwj := hWrV (i -
            s.mem (s.arrEnv 0) v) (by rw [hCntEval]; omega) (by simp)
          simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
              Function.update_self, Function.update_of_ne (by decide : (14 : ℕ) ≠ 15), stV,
              hs2M0] at hwj
          rwa [Nat.add_sub_of_le hi1] at hwj
        · rw [hCntEval]
          simp only [Wb3, hvn, ↓reduceDIte, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load,
              WExpr.cost_binop]; omega
        · simp
        · intro p hp
          rcases hp with h1 | ⟨t, _, h2 | ⟨_, h3 | h4⟩⟩
          · simp only [WExpr.reads_const, WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, stV,
              hs2A0, or_false, false_or] at h1
            rcases h1 with h | h <;> rw [h]
          · simp at h2
          · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, stV, hs2A0, or_false,
              false_or] at h3
            rw [h3]
          · simp at h4
        · rintro ⟨aid, pos⟩ ⟨rfl, t, ht, _, hEq⟩
          rw [hCntEval] at ht
          simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
              Function.update_self, Function.update_of_ne (by decide : (14 : ℕ) ≠ 15), stV,
              hs2M0] at hEq
          have hs := hPal.off_succ ⟨v, hvn⟩; dsimp only at hs
          exact ⟨rfl, by omega, by omega⟩)
      (fun t₁ ht₁ t₂ ht₂ hne p ⟨h1, h2⟩ ↦ by
        have h1n : t₁ < n_r := by simpa [hs2E0] using ht₁
        have h2n : t₂ < n_r := by simpa [hs2E0] using ht₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hPal.off_mono (show t₁ + 1 ≤ t₂ by omega) (le_of_lt h2n); omega
        · have := hPal.off_mono (show t₂ + 1 ≤ t₁ by omega) (le_of_lt h1n); omega)
      (fun _ _ _ _ _ p ⟨hR, hT⟩ ↦ hA6Ne0 (hT.1.symm.trans hR)) with
    ⟨mem3, _, W3, D3, _, _, hE3, hPost3, hWr3, hOth3, hW3, hD3, _, _⟩
  set s3 : PRAMState := { s2 with mem := mem3, nextArr := s2.nextArr + 1 }
  have hs3Sc : s3.scope = s.scope := hs2Sc
  have hs3Nx : s3.nextArr = s.nextArr + 2 := by change s2.nextArr + 1 = _; omega
  have hs3Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s3.mem aid j = s.mem aid j := by
    intro aid j hNA
    have hNe6 : aid ≠ s2.arrEnv 6 := by
      rw [hs2A6]; exact AllocUnder.ne_of_not hNA (AllocUnder.self _ _)
    change mem3 aid j = _
    rw [hOth3 aid j (fun t _ hT ↦ hNe6 hT.1)]
    exact hs2O aid j (by rw [← hs2A6]; exact hNe6)
  have hs3Own : ∀ v : Fin n_r, ∀ i,
      s.mem (s.arrEnv 0) v.1 ≤ i → i < s.mem (s.arrEnv 0) (v.1 + 1) →
      s3.mem (s3.arrEnv 6) i = v.1 := fun v i hi1 hi2 ↦ by
    change mem3 (s2.arrEnv 6) i = v.1
    rw [hWr3 v.1 (by simp [hs2E0]) (s2.arrEnv 6) i ⟨rfl, hi1, hi2⟩]
    exact hPost3 v.1 (by simp [hs2E0]) i hi1 hi2
  have hs3OwnLt : ∀ i < totalPal, s3.mem (s3.arrEnv 6) i < n_r := fun i hi ↦ by
    rcases (sortedPalette_existsUnique_owner hPal (hEndPal.symm ▸ hi)).exists with ⟨v, h1, h2⟩
    rw [hs3Own v i h1 h2]; exact v.isLt
  have hs3A05 : ∀ r ∈ [0, 1, 2, 3, 4, 5], s3.arrEnv r = s.arrEnv r := fun r hr ↦ by
    have hne6 : r ≠ 6 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact hs2AOth r hne6
  let Psurv : ℕ → Bool := fun i ↦
    Pv (s3.mem (s3.arrEnv 6) i) && decide (s.mem (s.arrEnv 3) i = 0)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 7) (var := 15)
      (countExpr := .reg 2)
      (valExpr := .ite (.load 2 (.load 6 (.reg 15))) (.eq (.load 3 (.reg 15)) (.const 0))
        (.const 0))
      (s := s3) (WExpr.fits_reg (by change s2.env 2 < 2 ^ w; rw [hs2E2]; omega))
      (fun i hi ↦ by
        have hit : i < totalPal := by
          change i < s2.env 2 at hi; rw [hs2E2] at hi; exact hi
        have hoLt := hs3OwnLt i hit
        have hL6 : (WExpr.load 6 (.reg 15)).Fits w s3.mem s3.arrEnv (Function.update s3.env 15 i) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self]; omega)
        exact ⟨by omega, WExpr.fits_ite
          (WExpr.fits_load hL6 (by
            simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs3A05 2 (by decide),
                hs3Pres0 _ _ hF2]; have := hDrop01 _ hoLt; omega))
          (fun _ ↦ WExpr.fits_eq (by omega)
            (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self, hs3A05 3 (by decide),
                  hs3Pres0 _ i hF3]; have := hDel01 i hit; omega))
            (WExpr.fits_const (c := 0) (by omega)))
          (fun _ ↦ WExpr.fits_const (c := 0) (by omega))⟩) with
    ⟨s4, hE4, hs4Sc, hs4Nx, hs4A7, hs4AOth, hs4E, hs4W, hs4O, _, _⟩
  have hs4Pres3 : ∀ aid j, ¬ AllocUnder s3.scope s3.nextArr aid → s4.mem aid j = s3.mem aid j :=
    fun aid j hNA ↦ hs4O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs4Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s4.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs4Pres3 aid j fun hA ↦ by
        rw [hs3Sc] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans (hs3Pres0 aid j hNA)
  have hs4Surv : ∀ i < totalPal, s4.mem (s4.arrEnv 7) i = if Psurv i then 1 else 0 := fun i hi ↦ by
    rw [hs4A7, hs4W i (by change i < s2.env 2; rw [hs2E2]; exact hi)]
    simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WExpr.eval_ite,
        WordBinOp.eval_eq, Function.update_self, hs3A05 2 (by decide), hs3A05 3 (by decide),
        hs3Pres0 _ _ hF2, hs3Pres0 _ i hF3]
    have hd := hDrop01 _ (hs3OwnLt i hi)
    simp only [Psurv, Pv, Bool.and_eq_true, decide_eq_true_eq]
    by_cases h1 : s.mem (s.arrEnv 2) (s3.mem (s3.arrEnv 6) i) = 1
    · by_cases h2 : s.mem (s.arrEnv 3) i = 0 <;> simp [h1, h2]
    · have h0 : s.mem (s.arrEnv 2) (s3.mem (s3.arrEnv 6) i) = 0 := by omega
      by_cases h2 : s.mem (s.arrEnv 3) i = 0 <;> simp [h0, h2]
  let sc5 : PRAMState :=
    { mem := s4.mem
      env := fun i ↦ ([WExpr.reg 2].map (WExpr.eval w s4.mem s4.arrEnv s4.env)).getD i 0
      arrEnv := fun i ↦ s4.arrEnv ([7].getD i 0)
      scope := s4.nextArr :: s4.scope
      nextArr := 0 }
  have hsc5_0 : sc5.env 0 = totalPal := by
    simp only [sc5, List.map_cons, List.map_nil, List.getD_cons_zero, WExpr.eval_reg, hs4E]
    exact hs2E2
  have hSumSurv : ∀ i ≤ totalPal,
      ∑ j ∈ Finset.range i, s4.mem (s4.arrEnv 7) j = filterCount Psurv i := fun i hi ↦ by
    rw [filterCount_eq_sum]
    exact Finset.sum_congr rfl fun j hj ↦ hs4Surv j (lt_of_lt_of_le (Finset.mem_range.mp hj) hi)
  have hFcSurvLe : ∀ i ≤ totalPal, filterCount Psurv i ≤ totalPal := fun i hi ↦ by
    have h1 := filterCount_mono Psurv hi
    have h2 : filterCount Psurv totalPal ≤ totalPal := by
      rw [filterCount_eq_sum]
      calc _ ≤ ∑ _j ∈ Finset.range totalPal, 1 :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
        _ = totalPal := by simp
    omega
  rcases eval_prefixSumProg (w := w) (s := sc5) hw (by rw [hsc5_0]; omega)
      (by
        rw [hsc5_0]; change ∑ j ∈ Finset.range totalPal, s4.mem (s4.arrEnv 7) j < 2 ^ w
        rw [hSumSurv totalPal (le_refl _)]; have := hFcSurvLe totalPal (le_refl _); omega) with
    ⟨sb5, W5, D5, _, _, hEb5, _, _, _, hTb5, _, _, hsb5Pref, hW5, hD5⟩
  have hCall5 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 2]) (arrArgs := [7])
    (retRegs := [3]) (retArrs := [8]) (body := prefixSumProg) (s := s4)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs4E]; change s2.env 2 < 2 ^ w; rw [hs2E2]; omega)) hEb5
  set s5 : PRAMState :=
    { s4 with
      mem := sb5.mem
      env := writeRegs s4.env [3] ((List.range 1).map sb5.env)
      arrEnv := writeRegs s4.arrEnv [8] ((List.range 1).map sb5.arrEnv)
      nextArr := s4.nextArr + 1 }
  have hs5Pres4 : ∀ aid j, ¬ AllocUnder s4.scope s4.nextArr aid → s5.mem aid j = s4.mem aid j :=
    fun aid j hNA ↦ Eval.mem_eq_of_not_writes hEb5 fun hT ↦
      hNA (AllocUnder.of_child (hTb5 aid j hT))
  have hs5Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s5.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs5Pres4 aid j fun hA ↦ by
        rw [hs4Sc, hs3Sc] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
        (hs4Pres0 aid j hNA)
  have hs5M6 : ∀ i, s5.mem (s5.arrEnv 6) i = s3.mem (s3.arrEnv 6) i := fun i ↦ by
    have ha6 : s5.arrEnv 6 = s.nextArr :: s.scope := by
      change Function.update s4.arrEnv 8 (sb5.arrEnv 0) 6 = _
      rw [Function.update_of_ne (by decide), hs4AOth 6 (by omega)]
      exact hs2A6
    rw [ha6, hs5Pres4 _ i (by
        rw [hs4Sc, hs3Sc, hs4Nx, hs3Nx]; exact not_allocUnder_cons_of_lt (by omega)),
      hs4Pres3 _ i (by rw [hs3Sc, hs3Nx]; exact not_allocUnder_cons_of_lt (by omega))]
    change s3.mem (s.nextArr :: s.scope) i = s3.mem (s2.arrEnv 6) i
    rw [hs2A6]
  have hs5M7 : ∀ i < totalPal, s5.mem (s5.arrEnv 7) i = if Psurv i then 1 else 0 := fun i hi ↦ by
    have ha7 : s5.arrEnv 7 = s3.nextArr :: s3.scope := by
      change Function.update s4.arrEnv 8 (sb5.arrEnv 0) 7 = _
      rw [Function.update_of_ne (by decide), hs4A7]
    rw [ha7, hs5Pres4 _ i (by rw [hs4Sc, hs4Nx]; exact not_allocUnder_cons_of_lt (by omega)),
      ← hs4A7]
    exact hs4Surv i hi
  have hs5M8 : ∀ i ≤ totalPal, s5.mem (s5.arrEnv 8) i = filterCount Psurv i := fun i hi ↦ by
    have ha8 : s5.arrEnv 8 = sb5.arrEnv 0 := by simp [s5, List.range_one]
    rw [ha8]; change sb5.mem (sb5.arrEnv 0) i = _
    rw [hsb5Pref i (by rw [hsc5_0]; exact hi)]
    exact hSumSurv i hi
  have hPsurvEq : (fun q ↦ Pv (s5.mem (s5.arrEnv 6) q) && decide (s.mem (s.arrEnv 3) q = 0)) =
      Psurv := by funext q; simp only [Psurv, hs5M6 q]
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyCompactPalSurvProg s s5 _ _ R T :=
    ⟨_, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 hCall5)))⟩
  refine ⟨s5, _, _, Rall, Tall, hAll, hs4Sc.trans hs3Sc, by change s4.nextArr + 1 = _; omega,
    by change Function.update s4.env 3 (sb5.env 0) 1 = _
       rw [Function.update_of_ne (by decide : (1 : ℕ) ≠ 3), hs4E]; exact hs2E1,
    by change Function.update s4.env 3 (sb5.env 0) 2 = _
       rw [Function.update_of_ne (by decide : (2 : ℕ) ≠ 3), hs4E]; exact hs2E2,
    fun r hr ↦ by
      have hne7 : r ≠ 7 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hne8 : r ≠ 8 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      change Function.update s4.arrEnv 8 (sb5.arrEnv 0) r = s.arrEnv r
      rw [Function.update_of_ne hne8, hs4AOth r hne7, hs3A05 r hr],
    hs5Pres0,
    fun v i hi1 hi2 ↦ by rw [hs5M6 i]; exact hs3Own v i hi1 hi2,
    fun i hi ↦ by rw [hs5M6 i]; exact hs3OwnLt i hi,
    fun i hi ↦ by rw [hs5M7 i hi, hs5M6 i],
    fun i hi ↦ by rw [hPsurvEq]; exact hs5M8 i hi,
    ?_, ?_⟩
  · have hSumW3 : ∑ v ∈ Finset.range n_r, Wb3 v = 25 * n_r + 20 * m_r := by
      have hFin : ∑ v ∈ Finset.range n_r, Wb3 v = ∑ v : Fin n_r, (25 + 10 * H.degree v) := by
        rw [← Fin.sum_univ_eq_sum_range Wb3]
        exact Finset.sum_congr rfl fun v _ ↦ by simp [Wb3, v.isLt]; ring
      rw [hFin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, ← Finset.mul_sum, SimpleGraph.sum_degrees_eq_twice_card_edges H]
      ring
    rw [show (WExpr.reg 0).eval w s2.mem s2.arrEnv s2.env = n_r from hs2E0, hSumW3] at hW3
    rw [hsc5_0] at hW5
    have hL2 : (WExpr.reg 2).eval w s1.mem s1.arrEnv s1.env = totalPal := by
      simp [s1]
    have hL4 : (WExpr.reg 2).eval w s3.mem s3.arrEnv s3.env = totalPal := hs2E2
    rw [hL2, hL4]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, WExpr.cost_ite,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      at hW3 hW5 ⊢
    have hM : max 1 totalPal ≤ totalPal + 1 := max_le (by omega) (by omega)
    have hW5' : W5 ≤ 360 * (totalPal + 1) := hW5
    have hTp : totalPal = n_r + 2 * m_r := rfl
    linarith
  · have hSupD3 : (Finset.range ((WExpr.reg 0).eval w s2.mem s2.arrEnv s2.env)).sup (fun _ ↦ 20) ≤
        20 := Finset.sup_le fun _ _ ↦ le_refl 20
    rw [hsc5_0] at hD5
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, WExpr.cost_ite,
        List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
      at hD3 hD5 ⊢
    have hC : Nat.clog 2 totalPal ≤ Nat.clog 2 (n_r + 2 * m_r + 2) :=
      Nat.clog_mono_right 2 (by omega)
    have hD5' : D5 ≤ 160 * (Nat.clog 2 totalPal + 1) := hD5
    omega

private theorem eval_lubyCompactPalTruncProg {w n_r colorBound : ℕ}
    {H : SimpleGraph (Fin n_r)} [DecidableRel H.Adj]
    {s s5 : PRAMState} {colF : ℕ → ℕ} {newData : ArrId}
    (hw : 4 ≤ w)
    (hBound : 16 * (n_r + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (hColBnd : colorBound < 2 ^ w)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hPal : SortedPalette H w colorBound s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hDrop01 : ∀ v < n_r, s.mem (s.arrEnv 2) v ≤ 1)
    (hDel01 : ∀ i < n_r + 2 * H.edgeFinset.card, s.mem (s.arrEnv 3) i ≤ 1)
    (hDelIff : ∀ v : Fin n_r, ∀ i,
      s.mem (s.arrEnv 0) v.1 ≤ i → i < s.mem (s.arrEnv 0) (v.1 + 1) →
      (s.mem (s.arrEnv 3) i = 1 ↔
        s.mem (s.arrEnv 2) v.1 = 1 ∧
        ∃ u : Fin n_r, H.Adj v u ∧ s.mem (s.arrEnv 2) u.1 = 0 ∧
          s.mem (s.arrEnv 1) i = colF u.1))
    (hCSRNew : CSRGraph (H.comap (dropEmb (fun v ↦ decide (s.mem (s.arrEnv 2) v = 1)) n_r)) w
      s.mem (s.arrEnv 4) newData)
    (hNewId : ∀ v ≤ n_r, s.mem (s.arrEnv 5) v =
      filterCount (fun v ↦ decide (s.mem (s.arrEnv 2) v = 1)) v)
    (hs5Sc : s5.scope = s.scope) (hs5Nx : s5.nextArr = s.nextArr + 4)
    (hs5E1 : s5.env 1 = filterCount (fun v ↦ decide (s.mem (s.arrEnv 2) v = 1)) n_r)
    (hs5E2 : s5.env 2 = n_r + 2 * H.edgeFinset.card)
    (hs5A05 : ∀ r ∈ [0, 1, 2, 3, 4, 5], s5.arrEnv r = s.arrEnv r)
    (hs5Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s5.mem aid j = s.mem aid j)
    (hs5Own : ∀ v : Fin n_r, ∀ i, s.mem (s.arrEnv 0) v.1 ≤ i → i < s.mem (s.arrEnv 0) (v.1 + 1) →
      s5.mem (s5.arrEnv 6) i = v.1)
    (hs5OwnLt : ∀ i < n_r + 2 * H.edgeFinset.card, s5.mem (s5.arrEnv 6) i < n_r)
    (hs5M7 : ∀ i < n_r + 2 * H.edgeFinset.card, s5.mem (s5.arrEnv 7) i =
      if decide (s.mem (s.arrEnv 2) (s5.mem (s5.arrEnv 6) i) = 1) &&
          decide (s.mem (s.arrEnv 3) i = 0) then 1 else 0)
    (hs5M8 : ∀ i ≤ n_r + 2 * H.edgeFinset.card, s5.mem (s5.arrEnv 8) i =
      filterCount (fun q ↦ decide (s.mem (s.arrEnv 2) (s5.mem (s5.arrEnv 6) q) = 1) &&
        decide (s.mem (s.arrEnv 3) q = 0)) i) :
    let m_r := H.edgeFinset.card
    let Pv : ℕ → Bool := fun v ↦ decide (s.mem (s.arrEnv 2) v = 1)
    let emb := dropEmb Pv n_r
    let n_next := filterCount Pv n_r
    ∃ s' W D R T,
      Eval .crew w lubyCompactPalTruncProg s5 s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 1) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      SortedPalette (H.comap emb) w colorBound s'.mem (s'.arrEnv 0) (s'.arrEnv 1) ∧
      (∀ k : Fin n_next, ∀ p,
        s'.mem (s'.arrEnv 0) k.1 ≤ p → p < s'.mem (s'.arrEnv 0) (k.1 + 1) →
        ∃ i, s.mem (s.arrEnv 0) (emb k).1 ≤ i ∧ i < s.mem (s.arrEnv 0) ((emb k).1 + 1) ∧
          s'.mem (s'.arrEnv 1) p = s.mem (s.arrEnv 1) i ∧ s.mem (s.arrEnv 3) i = 0) ∧
      W ≤ 1800 * (n_r + 2 * m_r + 2) ∧
      D ≤ 800 * (Nat.clog 2 (n_r + 2 * m_r + 2) + 1) + 100 := by
  intro m_r Pv emb n_next
  set totalPal := n_r + 2 * m_r
  have hEndPal : s.mem (s.arrEnv 0) n_r = totalPal := hPal.off_end
  have hNnextLe : n_next ≤ n_r := by
    rw [show n_next = filterCount Pv n_r from rfl, filterCount_eq_sum]
    calc _ ≤ ∑ _i ∈ Finset.range n_r, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
      _ = n_r := by simp
  have hNewEdgeLe : 2 * (H.comap emb).edgeFinset.card ≤ 2 * m_r := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges,
      ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    have hLe : ∀ k : Fin n_next, (H.comap emb).degree k ≤ H.degree (emb k) := fun k ↦ by
      rw [← (H.comap emb).card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
      exact Finset.card_le_card_of_injOn emb
        (fun k' hk' ↦ by
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hk' ⊢; exact hk')
        (fun _ _ _ _ h ↦ dropEmb_injective Pv n_r h)
    calc ∑ k : Fin n_next, (H.comap emb).degree k
        ≤ ∑ k : Fin n_next, H.degree (emb k) := Finset.sum_le_sum fun k _ ↦ hLe k
      _ = ∑ v ∈ Finset.univ.image emb, H.degree v := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ dropEmb_injective Pv n_r h]
      _ ≤ ∑ v : Fin n_r, H.degree v :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hBnd' : 16 * (n_r + 2 * m_r + 2) < 2 ^ w := hBound
  have hCSRNew' : CSRGraph (H.comap emb) w s.mem (s.arrEnv 4) newData := hCSRNew
  have hNewId' : ∀ v ≤ n_r, s.mem (s.arrEnv 5) v = filterCount Pv v := hNewId
  have hEndCSRNew : s.mem (s.arrEnv 4) n_next = 2 * (H.comap emb).edgeFinset.card :=
    hCSRNew'.off_end_eq_two_mul_edges
  have hF0 := hFresh 0 (by decide); have hF1 := hFresh 1 (by decide)
  have hF4 := hFresh 4 (by decide); have hF5 := hFresh 5 (by decide)
  have hNrLt : n_r < 2 ^ w := by omega
  have h2mLt : 2 * m_r < 2 ^ w := by omega
  have hTpLt : totalPal < 2 ^ w := by omega
  let Psurv : ℕ → Bool := fun i ↦ Pv (s5.mem (s5.arrEnv 6) i) && decide (s.mem (s.arrEnv 3) i = 0)
  have hFcSurvLe : ∀ i ≤ totalPal, filterCount Psurv i ≤ totalPal := fun i hi ↦ by
    have h1 := filterCount_mono Psurv hi
    have h2 : filterCount Psurv totalPal ≤ totalPal := by
      rw [filterCount_eq_sum]
      calc _ ≤ ∑ _j ∈ Finset.range totalPal, 1 :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
        _ = totalPal := by simp
    omega
  let Pkeep : ℕ → Bool := fun i ↦
    Psurv i && decide
      (filterCount Psurv i - filterCount Psurv (s.mem (s.arrEnv 0) (s5.mem (s5.arrEnv 6) i)) <
        (s.mem (s.arrEnv 4) (filterCount Pv (s5.mem (s5.arrEnv 6) i) + 1) -
          s.mem (s.arrEnv 4) (filterCount Pv (s5.mem (s5.arrEnv 6) i))) + 1)
  let keepExpr := WExpr.ite (.load 7 (.reg 15))
    (.lt (.sub (.load 8 (.reg 15)) (.load 8 (.load 0 (.load 6 (.reg 15)))))
      (.add (.sub (.load 4 (.add (.load 5 (.load 6 (.reg 15))) (.const 1)))
        (.load 4 (.load 5 (.load 6 (.reg 15))))) (.const 1)))
    (.const 0)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 9) (var := 15)
      (countExpr := .reg 2) (valExpr := keepExpr) (s := s5)
      (WExpr.fits_reg (by rw [hs5E2]; exact hTpLt))
      (fun i hi ↦ by
        have hit : i < totalPal := by simpa [hs5E2] using hi
        have hoLt := hs5OwnLt i hit
        refine ⟨by omega, WExpr.fits_ite
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs5M7 i hit]; split_ifs <;> omega))
          (fun hSurv ↦ by
            have hPs : Psurv i = true := by
              simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                  hs5M7 i hit] at hSurv
              change (if Psurv i = true then 1 else 0) ≠ 0 at hSurv
              split_ifs at hSurv with h
              · exact h
              · omega
            have hPv : Pv (s5.mem (s5.arrEnv 6) i) = true := (Bool.and_eq_true _ _).mp hPs |>.1
            have hkLt : filterCount Pv (s5.mem (s5.arrEnv 6) i) < n_next :=
              filterCount_lt_of_true hoLt hPv
            have hOffLe : s.mem (s.arrEnv 0) (s5.mem (s5.arrEnv 6) i) ≤ totalPal :=
              hEndPal ▸ hPal.off_mono (le_of_lt hoLt) (le_refl n_r)
            have hA4a : s.mem (s.arrEnv 4) (filterCount Pv (s5.mem (s5.arrEnv 6) i)) ≤ 2 * m_r :=
              le_trans (hEndCSRNew ▸ hCSRNew'.off_mono (le_of_lt hkLt) (le_refl n_next)) hNewEdgeLe
            have hA4b : s.mem (s.arrEnv 4) (filterCount Pv (s5.mem (s5.arrEnv 6) i) + 1) ≤
                2 * m_r :=
              le_trans (hEndCSRNew ▸ hCSRNew'.off_mono (Nat.succ_le_of_lt hkLt) (le_refl n_next))
                hNewEdgeLe
            have hL6 : (WExpr.load 6 (.reg 15)).Fits w s5.mem s5.arrEnv
                (Function.update s5.env 15 i) :=
              WExpr.fits_load (WExpr.fits_reg (by simp; omega))
                (by simp only [WExpr.eval_reg, Function.update_self]; omega)
            have hL5 : (WExpr.load 5 (.load 6 (.reg 15))).Fits w s5.mem s5.arrEnv
                (Function.update s5.env 15 i) :=
              WExpr.fits_load hL6 (by
                simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                    hs5A05 5 (by decide), hs5Pres0 _ _ hF5, hNewId' _ (le_of_lt hoLt)]; omega)
            have hL0 : (WExpr.load 0 (.load 6 (.reg 15))).Fits w s5.mem s5.arrEnv
                (Function.update s5.env 15 i) :=
              WExpr.fits_load hL6 (by
                simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                    hs5A05 0 (by decide), hs5Pres0 _ _ hF0]; omega)
            exact WExpr.fits_lt (by omega)
              (WExpr.fits_sub
                (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
                  (by simp only [WExpr.eval_reg, Function.update_self, hs5M8 i (le_of_lt hit)]
                      have := hFcSurvLe i (le_of_lt hit)
                      change filterCount Psurv i < 2 ^ w; omega))
                (WExpr.fits_load hL0 (by
                  simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                      hs5A05 0 (by decide), hs5Pres0 _ _ hF0, hs5M8 _ hOffLe]
                  have := hFcSurvLe _ hOffLe
                  change filterCount Psurv _ < 2 ^ w; omega)))
              (WExpr.fits_add
                (WExpr.fits_sub
                  (WExpr.fits_load
                    (WExpr.fits_add hL5 (WExpr.fits_const (c := 1) (by omega))
                      (by
                        simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load,
                        Function.update_self, hs5A05 5 (by decide), hs5Pres0 _ _ hF5,
                        hNewId' _ (le_of_lt hoLt)]
                        omega))
                    (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load,
                        WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
                        hs5A05 4 (by decide), hs5A05 5 (by decide), hs5Pres0 _ _ hF4,
                        hs5Pres0 _ _ hF5, hNewId' _ (le_of_lt hoLt)]; omega))
                  (WExpr.fits_load hL5 (by
                    simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                        hs5A05 4 (by decide), hs5A05 5 (by decide), hs5Pres0 _ _ hF4,
                        hs5Pres0 _ _ hF5, hNewId' _ (le_of_lt hoLt)]; omega)))
                (WExpr.fits_const (c := 1) (by omega))
                (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
                    WordBinOp.eval_sub, WordBinOp.eval_add, Function.update_self,
                    hs5A05 4 (by decide), hs5A05 5 (by decide), hs5Pres0 _ _ hF4, hs5Pres0 _ _ hF5,
                    hNewId' _ (le_of_lt hoLt)]; omega)))
          (fun _ ↦ WExpr.fits_const (c := 0) (by omega))⟩) with
    ⟨s6, hE6, hs6Sc, hs6Nx, hs6A9, hs6AOth, hs6E, hs6W, hs6O, _, _⟩
  have hs6Pres5 : ∀ aid j, ¬ AllocUnder s5.scope s5.nextArr aid → s6.mem aid j = s5.mem aid j :=
    fun aid j hNA ↦ hs6O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs6Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s6.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs6Pres5 aid j fun hA ↦ by
        rw [hs5Sc] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans (hs5Pres0 aid j hNA)
  have hs6Keep : ∀ i < totalPal, s6.mem (s6.arrEnv 9) i = if Pkeep i then 1 else 0 := fun i hi ↦ by
    rw [hs6A9, hs6W i (by simpa [hs5E2] using hi)]
    have hoLt := hs5OwnLt i hi
    have hOffLe : s.mem (s.arrEnv 0) (s5.mem (s5.arrEnv 6) i) ≤ totalPal :=
      hEndPal ▸ hPal.off_mono (le_of_lt hoLt) (le_refl n_r)
    simp only [keepExpr, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
        WExpr.eval_ite, WordBinOp.eval_lt, WordBinOp.eval_sub, WordBinOp.eval_add,
        Function.update_self, hs5M7 i hi, hs5A05 0 (by decide), hs5A05 4 (by decide),
        hs5A05 5 (by decide), hs5Pres0 _ _ hF0, hs5Pres0 _ _ hF4, hs5Pres0 _ _ hF5,
        hs5M8 i (le_of_lt hi), hs5M8 _ hOffLe, hNewId _ (le_of_lt hoLt), Pkeep]
    by_cases h1 : s.mem (s.arrEnv 2) (s5.mem (s5.arrEnv 6) i) = 1 <;>
      by_cases h2 : s.mem (s.arrEnv 3) i = 0 <;> simp [Pkeep, Psurv, Pv, h1, h2]
  let sc7 : PRAMState :=
    { mem := s6.mem
      env := fun i ↦ ([WExpr.reg 2].map (WExpr.eval w s6.mem s6.arrEnv s6.env)).getD i 0
      arrEnv := fun i ↦ s6.arrEnv ([1, 9].getD i 0)
      scope := s6.nextArr :: s6.scope
      nextArr := 0 }
  have hsc7_0 : sc7.env 0 = totalPal := by simp [sc7, hs6E, hs5E2]
  have hs6A1 : s6.arrEnv 1 = s.arrEnv 1 := (hs6AOth 1 (by omega)).trans (hs5A05 1 (by decide))
  rcases eval_filterProg (w := w) (s := sc7) hw (by rw [hsc7_0]; omega)
      (fun hA ↦ by
        have hL := AllocUnder.of_child hA
        change AllocUnder s6.scope s6.nextArr (s6.arrEnv 1) at hL
        rw [hs6A1, hs6Sc, hs5Sc, hs6Nx, hs5Nx] at hL
        exact hF1 (AllocUnder.mono (by omega) hL))
      (fun hA ↦ by
        have hL := AllocUnder.of_child hA
        change AllocUnder s6.scope s6.nextArr (s6.arrEnv 9) at hL
        rw [hs6A9, hs6Sc, hs6Nx] at hL; exact not_allocUnder_cons_of_lt (by omega) hL)
      (fun i hi ↦ by
        rw [hsc7_0] at hi; change s6.mem (s6.arrEnv 1) i < 2 ^ w
        rw [hs6A1, hs6Pres0 _ i hF1]
        rcases (sortedPalette_existsUnique_owner hPal (hEndPal.symm ▸ hi)).exists with ⟨v, h1, h2⟩
        exact lt_trans (hPal.color_lt v i h1 h2) hColBnd)
      (fun i hi ↦ by
        rw [hsc7_0] at hi; change s6.mem (s6.arrEnv 9) i ≤ 1
        rw [hs6Keep i hi]; split_ifs <;> omega) with
    ⟨sb7, W7, D7, _, _, hEb7, _, _, hsb7A0, hTb7, _, _, hsb7Out, hW7, hD7⟩
  have hCall7 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 2]) (arrArgs := [1, 9])
    (retRegs := [4]) (retArrs := [10]) (body := filterProg) (s := s6)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs6E, hs5E2]; exact hTpLt)) hEb7
  set s7 : PRAMState :=
    { s6 with
      mem := sb7.mem
      env := writeRegs s6.env [4] ((List.range 1).map sb7.env)
      arrEnv := writeRegs s6.arrEnv [10] ((List.range 1).map sb7.arrEnv)
      nextArr := s6.nextArr + 1 }
  have hs7Pres6 : ∀ aid j, ¬ AllocUnder s6.scope s6.nextArr aid → s7.mem aid j = s6.mem aid j :=
    fun aid j hNA ↦ Eval.mem_eq_of_not_writes hEb7 fun hT ↦
      hNA (AllocUnder.of_child (hTb7 aid j hT))
  have hs7Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s7.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs7Pres6 aid j fun hA ↦ by
        rw [hs6Sc, hs5Sc, hs6Nx, hs5Nx] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
        (hs6Pres0 aid j hNA)
  have hs7E1 : s7.env 1 = n_next := by simp [s7, List.range_one, hs6E, hs5E1, n_next, Pv]
  have hs7A4 : s7.arrEnv 4 = s.arrEnv 4 := by
    simp [s7, List.range_one, hs6AOth 4 (by omega), hs5A05 4 (by decide)]
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 11) (var := 15)
      (countExpr := .add (.reg 1) (.const 1))
      (valExpr := .add (.load 4 (.reg 15)) (.reg 15)) (s := s7)
      (WExpr.fits_add (WExpr.fits_reg (by rw [hs7E1]; omega))
        (WExpr.fits_const (c := 1) (by omega)) (by simp [hs7E1]; omega))
      (fun k hk ↦ by
        have hkn : k ≤ n_next := by
          simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
              hs7E1] at hk; omega
        have hLe : s.mem (s.arrEnv 4) k ≤ 2 * m_r :=
          le_trans (hEndCSRNew ▸ hCSRNew.off_mono hkn (le_refl n_next)) hNewEdgeLe
        exact ⟨by omega, WExpr.fits_add
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs7A4, hs7Pres0 _ k hF4]; omega))
          (WExpr.fits_reg (by simp; omega))
          (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs7A4,
              hs7Pres0 _ k hF4]; omega)⟩) with
    ⟨s8, hE8, hs8Sc, hs8Nx, hs8A11, hs8AOth, _, hs8W, hs8O, _, _⟩
  let s9 := s8.setArr 0 (s8.arrEnv 11)
  have hE9 : Eval .crew w (.copyArrReg 0 11) s8 s9 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 11 s8
  let s10 := s9.setArr 1 (s9.arrEnv 10)
  have hE10 : Eval .crew w (.copyArrReg 1 10) s9 s10 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 1 10 s9
  have hs8Pres7 : ∀ aid j, ¬ AllocUnder s7.scope s7.nextArr aid → s8.mem aid j = s7.mem aid j :=
    fun aid j hNA ↦ hs8O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs10Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s10.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs8Pres7 aid j fun hA ↦ by
        change AllocUnder s6.scope (s6.nextArr + 1) aid at hA
        rw [hs6Sc, hs5Sc, hs6Nx, hs5Nx] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
        (hs7Pres0 aid j hNA)
  have hs10Off : ∀ k ≤ n_next, s10.mem (s10.arrEnv 0) k = s.mem (s.arrEnv 4) k + k := fun k hk ↦ by
    change s8.mem (s8.arrEnv 11) k = _
    rw [hs8A11, hs8W k (by
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
          hs7E1]; omega)]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
        Function.update_self, hs7A4, hs7Pres0 _ k hF4]
  have hKeepStep :
      (∀ v : Fin n_r, Pv v.1 = false →
        filterCount Pkeep (s.mem (s.arrEnv 0) (v.1 + 1)) =
          filterCount Pkeep (s.mem (s.arrEnv 0) v.1)) ∧
      (∀ k : Fin n_next,
        filterCount Pkeep (s.mem (s.arrEnv 0) ((emb k).1 + 1)) =
          filterCount Pkeep (s.mem (s.arrEnv 0) (emb k).1) + ((H.comap emb).degree k + 1)) := by
    constructor
    · intro v hPv
      have hLe : s.mem (s.arrEnv 0) v.1 ≤ s.mem (s.arrEnv 0) (v.1 + 1) :=
        hPal.off_mono (by omega) (by omega)
      rw [filterCount_eq_sum, filterCount_eq_sum]
      have hSp : Finset.range (s.mem (s.arrEnv 0) (v.1 + 1)) =
          Finset.range (s.mem (s.arrEnv 0) v.1) ∪
            Finset.Ico (s.mem (s.arrEnv 0) v.1) (s.mem (s.arrEnv 0) (v.1 + 1)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hDj : Disjoint (Finset.range (s.mem (s.arrEnv 0) v.1))
          (Finset.Ico (s.mem (s.arrEnv 0) v.1) (s.mem (s.arrEnv 0) (v.1 + 1))) :=
        Finset.disjoint_left.mpr fun i a b ↦ by
          rw [Finset.mem_range] at a; rw [Finset.mem_Ico] at b; omega
      rw [hSp, Finset.sum_union hDj]
      have hZ : ∑ i ∈ Finset.Ico (s.mem (s.arrEnv 0) v.1) (s.mem (s.arrEnv 0) (v.1 + 1)),
          (if Pkeep i then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rcases Finset.mem_Ico.mp hi with ⟨a, b⟩
          simp [Pkeep, Psurv, hs5Own v i a b, hPv]
      omega
    · intro k
      have hLe : s.mem (s.arrEnv 0) (emb k).1 ≤ s.mem (s.arrEnv 0) ((emb k).1 + 1) :=
        hPal.off_mono (by omega) (by omega)
      rw [filterCount_eq_sum, filterCount_eq_sum]
      have hSp : Finset.range (s.mem (s.arrEnv 0) ((emb k).1 + 1)) =
          Finset.range (s.mem (s.arrEnv 0) (emb k).1) ∪
            Finset.Ico (s.mem (s.arrEnv 0) (emb k).1) (s.mem (s.arrEnv 0) ((emb k).1 + 1)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hDj : Disjoint (Finset.range (s.mem (s.arrEnv 0) (emb k).1))
          (Finset.Ico (s.mem (s.arrEnv 0) (emb k).1) (s.mem (s.arrEnv 0) ((emb k).1 + 1))) :=
        Finset.disjoint_left.mpr fun i a b ↦ by
          rw [Finset.mem_range] at a; rw [Finset.mem_Ico] at b; omega
      rw [hSp, Finset.sum_union hDj]
      congr 1
      have hSurvGe : (H.comap emb).degree k + 1 ≤
          ((Finset.Ico (s.mem (s.arrEnv 0) (emb k).1)
            (s.mem (s.arrEnv 0) ((emb k).1 + 1))).filter fun i ↦ Psurv i = true).card := by
        have hG := palette_surviving_ge_deg_succ hPal hDrop01
          (fun i hi ↦ hDel01 i (by rw [hEndPal] at hi; exact hi)) hDelIff k
        refine le_trans hG (le_of_eq (congrArg Finset.card (Finset.filter_congr fun i hi ↦ ?_)))
        rcases Finset.mem_Ico.mp hi with ⟨a, b⟩
        dsimp only [Psurv]
        rw [hs5Own (emb k) i a b]
        have hPk : Pv (emb k).1 = true := dropEmb_pred Pv n_r k
        simp only [hPk, Bool.true_and, decide_eq_true_eq]
      have hTr := filterCount_truncate_Ico hSurvGe
      have hCongr :
          (Finset.Ico (s.mem (s.arrEnv 0) (emb k).1)
            (s.mem (s.arrEnv 0) ((emb k).1 + 1))).filter (fun i ↦ Pkeep i = true) =
          (Finset.Ico (s.mem (s.arrEnv 0) (emb k).1)
            (s.mem (s.arrEnv 0) ((emb k).1 + 1))).filter
            (fun i ↦ (Psurv i && decide
              (filterCount Psurv i - filterCount Psurv (s.mem (s.arrEnv 0) (emb k).1) <
                (H.comap emb).degree k + 1)) = true) := by
        refine Finset.filter_congr fun i hi ↦ ?_
        rcases Finset.mem_Ico.mp hi with ⟨a, b⟩
        have hSucc := hCSRNew'.off_succ k
        dsimp only [Pkeep]
        rw [hs5Own (emb k) i a b,
          show filterCount Pv (emb k).1 = k.1 from filterCount_dropEmb Pv n_r k,
          hSucc, Nat.add_sub_cancel_left]
      rw [← Finset.card_filter (p := fun i ↦ Pkeep i = true), hCongr]
      exact hTr
  have hKeepGap : ∀ a b, a ≤ b → b ≤ n_r → (∀ u, a ≤ u → u < b → Pv u = false) →
      filterCount Pkeep (s.mem (s.arrEnv 0) b) = filterCount Pkeep (s.mem (s.arrEnv 0) a) := by
    intro a b hab hb hF
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; rfl
    | succ u ih =>
      by_cases hEq : a = u + 1
      · subst hEq; rfl
      · have hSt := hKeepStep.1 ⟨u, by omega⟩ (hF u (by omega) (by omega))
        dsimp only at hSt
        exact hSt.trans (ih (by omega) (by omega) fun x h1 h2 ↦ hF x h1 (by omega))
  have hKeepAtEmb : ∀ j (hj : j < n_next),
      filterCount Pkeep (s.mem (s.arrEnv 0) (emb ⟨j, hj⟩).1) = s.mem (s.arrEnv 4) j + j := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hGap := (dropEmb_gap_false Pv n_r).1
      have hEq := hKeepGap 0 (emb ⟨0, hj⟩).1 (Nat.zero_le _) (le_of_lt (emb ⟨0, hj⟩).isLt)
        (fun u _ hu ↦ hGap u (lt_trans hu (emb _).isLt) fun k' ↦
          lt_of_lt_of_le hu ((dropEmb_strictMono Pv n_r).monotone (Nat.zero_le k'.1)))
      have hFc0 : filterCount Pkeep 0 = 0 := rfl
      rw [hPal.off_zero, hFc0] at hEq
      rw [hEq, hCSRNew.off_zero, add_zero]
    | succ j ih =>
      intro hj
      let k0 : Fin n_next := ⟨j, by omega⟩
      let k1 : Fin n_next := ⟨j + 1, hj⟩
      have hGap := (dropEmb_gap_false Pv n_r).2 k0
      have hLtEmb : (emb k0).1 < (emb k1).1 := dropEmb_strictMono Pv n_r (show k0 < k1 by
        simp [k0, k1])
      have hEq := hKeepGap ((emb k0).1 + 1) (emb k1).1 (by omega) (le_of_lt (emb k1).isLt)
        (fun u h1 h2 ↦ hGap u (by dsimp only [emb] at h1; omega) (lt_trans h2 (emb k1).isLt)
          (fun _ ↦ by simpa [k1] using h2))
      rw [hEq, hKeepStep.2 k0, ih (by omega)]
      have hSc := hCSRNew'.off_succ k0
      dsimp only [k0] at hSc ⊢
      omega
  have hDataNewVal : ∀ p (hp : p < filterCount Pkeep totalPal),
      s10.mem (s10.arrEnv 1) p =
        s.mem (s.arrEnv 1) (((List.range totalPal).filter Pkeep)[p]'hp) := by
    intro p hp
    change s8.mem (s8.arrEnv 10) p = _
    rw [hs8AOth 10 (by omega), hs8Pres7 _ p (by
      change ¬ AllocUnder s6.scope (s6.nextArr + 1) (s7.arrEnv 10)
      have ha10 : s7.arrEnv 10 = sb7.arrEnv 0 := by simp [s7, List.range_one]
      rw [ha10]; exact not_allocUnder_succ_of_child hsb7A0)]
    have ha10 : s7.arrEnv 10 = sb7.arrEnv 0 := by simp [s7, List.range_one]
    rw [ha10]; change sb7.mem (sb7.arrEnv 0) p = _
    have hFl7 : (List.range totalPal).filter (fun i ↦ decide (sc7.mem (sc7.arrEnv 1) i ≠ 0)) =
        (List.range totalPal).filter Pkeep := by
      refine List.filter_congr fun i hi ↦ ?_
      change decide (s6.mem (s6.arrEnv 9) i ≠ 0) = Pkeep i
      rw [hs6Keep i (List.mem_range.mp hi)]; cases Pkeep i <;> simp
    have hp7 : p < filterCount (fun i ↦ decide (sc7.mem (sc7.arrEnv 1) i ≠ 0)) (sc7.env 0) := by
      rw [hsc7_0]; exact lt_of_lt_of_eq hp (congrArg List.length hFl7.symm)
    rw [hsb7Out p hp7]
    have hIeq : ((List.range (sc7.env 0)).filter
        (fun i ↦ decide (sc7.mem (sc7.arrEnv 1) i ≠ 0)))[p]'hp7 =
        ((List.range totalPal).filter Pkeep)[p]'hp := by
      congr 1; rw [hsc7_0]; exact hFl7
    rw [hIeq]; change s6.mem (s6.arrEnv 1) _ = _
    rw [hs6A1, hs6Pres0 _ _ hF1]
  have hPosInSlice : ∀ k : Fin n_next, ∀ p,
      s10.mem (s10.arrEnv 0) k.1 ≤ p → p < s10.mem (s10.arrEnv 0) (k.1 + 1) →
      ∃ hp : p < filterCount Pkeep totalPal,
        let i := ((List.range totalPal).filter Pkeep)[p]'hp
        s.mem (s.arrEnv 0) (emb k).1 ≤ i ∧ i < s.mem (s.arrEnv 0) ((emb k).1 + 1) ∧
        Pkeep i = true := fun k p hp1 hp2 ↦ by
    rw [hs10Off k.1 (le_of_lt k.isLt)] at hp1
    rw [hs10Off (k.1 + 1) k.isLt, hCSRNew'.off_succ k] at hp2
    have hLo : filterCount Pkeep (s.mem (s.arrEnv 0) (emb k).1) ≤ p := by
      rw [hKeepAtEmb k.1 k.isLt]; exact hp1
    have hHi : p < filterCount Pkeep (s.mem (s.arrEnv 0) ((emb k).1 + 1)) := by
      rw [hKeepStep.2 k, hKeepAtEmb k.1 k.isLt]; omega
    have hpLt : p < filterCount Pkeep totalPal :=
      lt_of_lt_of_le hHi (filterCount_mono Pkeep
        (hEndPal ▸ hPal.off_mono (Nat.succ_le_of_lt (emb k).isLt) (le_refl n_r)))
    let i := ((List.range totalPal).filter Pkeep)[p]'hpLt
    have hMem := List.getElem_mem hpLt
    rw [List.mem_filter, List.mem_range] at hMem
    have hNd : ((List.range totalPal).filter Pkeep).Nodup :=
      List.Nodup.filter Pkeep List.nodup_range
    have hFp : filterCount Pkeep i = p :=
      (List.Nodup.getElem_inj_iff hNd).mp (getElem_filter_range hMem.1 hMem.2)
    have hi1 : s.mem (s.arrEnv 0) (emb k).1 ≤ i := by
      by_contra hlt; push Not at hlt; have := filterCount_lt_of_true hlt hMem.2; omega
    have hi2 : i < s.mem (s.arrEnv 0) ((emb k).1 + 1) := by
      by_contra hge; push Not at hge; have := filterCount_mono Pkeep hge; omega
    exact ⟨hpLt, hi1, hi2, hMem.2⟩
  have hPalNew : SortedPalette (H.comap emb) w colorBound s10.mem
      (s10.arrEnv 0) (s10.arrEnv 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hs10Off 0 (Nat.zero_le _), hCSRNew.off_zero]
    · intro k
      have hSc := hCSRNew'.off_succ k
      rw [hs10Off (k.1 + 1) k.isLt, hs10Off k.1 (le_of_lt k.isLt), hSc]; omega
    · rw [hs10Off n_next (le_refl _), hEndCSRNew]; omega
    · intro k p₁ p₂ hp1 h12 hp2
      rcases hPosInSlice k p₁ hp1 (lt_trans h12 hp2) with ⟨hp1Lt, hi1a, hi1b, _⟩
      rcases hPosInSlice k p₂ (le_of_lt (lt_of_le_of_lt hp1 h12)) hp2 with ⟨hp2Lt, hi2a, hi2b, _⟩
      rw [hDataNewVal p₁ hp1Lt, hDataNewVal p₂ hp2Lt]
      have hSorted : ((List.range totalPal).filter Pkeep).Pairwise (· < ·) :=
        List.Pairwise.filter Pkeep List.pairwise_lt_range
      have hi12 := List.pairwise_iff_getElem.mp hSorted p₁ p₂ hp1Lt hp2Lt h12
      exact hPal.strict_inc (emb k) _ _ hi1a hi12 hi2b
    · intro k p hp1 hp2
      rcases hPosInSlice k p hp1 hp2 with ⟨hpLt, hi1, hi2, _⟩
      rw [hDataNewVal p hpLt]
      exact hPal.color_lt (emb k) _ hi1 hi2
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyCompactPalTruncProg s5 s10 _ _ R T :=
    ⟨_, _, Eval.seq hE6 (Eval.seq hCall7 (Eval.seq hE8 (Eval.seq hE9 hE10)))⟩
  refine ⟨s10, _, _, Rall, Tall, hAll,
    by change s8.scope = s.scope; exact hs8Sc.trans (hs6Sc.trans hs5Sc),
    by change s.nextArr < s8.nextArr
       have : s7.nextArr = s6.nextArr + 1 := rfl
       omega,
    by change AllocUnder s.scope s.nextArr (s8.arrEnv 11); rw [hs8A11]
       change AllocUnder s.scope s.nextArr ((s6.nextArr + 1) :: s6.scope)
       rw [hs6Sc, hs5Sc]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _),
    by change AllocUnder s.scope s.nextArr (s8.arrEnv 10); rw [hs8AOth 10 (by omega)]
       have ha10 : s7.arrEnv 10 = sb7.arrEnv 0 := by simp [s7, List.range_one]
       rw [ha10]
       have hCh : AllocUnder s.scope s6.nextArr (sb7.arrEnv 0) := by
         have h := AllocUnder.of_child hsb7A0
         rwa [hs6Sc, hs5Sc] at h
       exact AllocUnder.mono (by omega) hCh,
    hs10Pres0, hPalNew,
    fun k p hp1 hp2 ↦ by
      rcases hPosInSlice k p hp1 hp2 with ⟨hpLt, hi1, hi2, hPk⟩
      have hPs := (Bool.and_eq_true _ _).mp hPk |>.1
      have hDel0 : s.mem (s.arrEnv 3) (((List.range totalPal).filter Pkeep)[p]'hpLt) = 0 := by
        simpa [Psurv] using (Bool.and_eq_true _ _).mp hPs |>.2
      exact ⟨_, hi1, hi2, hDataNewVal p hpLt, hDel0⟩,
    ?_, ?_⟩
  · rw [hsc7_0] at hW7
    have hL6 : (WExpr.reg 2).eval w s5.mem s5.arrEnv s5.env = totalPal := hs5E2
    have hL8 : (WExpr.add (.reg 1) (.const 1)).eval w s7.mem s7.arrEnv s7.env = n_next + 1 := by
      simp [hs7E1]
    rw [hL6, hL8]
    simp only [keepExpr, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop,
        WExpr.cost_ite, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hW7 ⊢
    have hMt : max 1 totalPal ≤ totalPal + 1 := max_le (by omega) (by omega)
    have hMn : max 1 (n_next + 1) ≤ totalPal + 1 := max_le (by omega) (by omega)
    have hW7' : W7 ≤ 400 * (totalPal + 1) := hW7
    linarith
  · rw [hsc7_0] at hD7
    simp only [keepExpr, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop,
        WExpr.cost_ite, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hD7 ⊢
    have hC : Nat.clog 2 totalPal ≤ Nat.clog 2 (totalPal + 2) :=
      Nat.clog_mono_right 2 (by omega)
    have hD7' : D7 ≤ 200 * (Nat.clog 2 totalPal + 1) := hD7
    omega

/-- Exact strict-CREW PRAM specification of `lubyCompactPalProg`. -/
theorem eval_lubyCompactPalProg {w n_r colorBound : ℕ}
    {H : SimpleGraph (Fin n_r)} [DecidableRel H.Adj]
    {s : PRAMState} {colF : ℕ → ℕ} {newData : ArrId}
    (hw : 4 ≤ w)
    (hBound : 16 * (n_r + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (hColBnd : colorBound < 2 ^ w)
    (he0 : s.env 0 = n_r)
    (he1 : s.env 1 = filterCount (fun v ↦ decide (s.mem (s.arrEnv 2) v = 1)) n_r)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hPal : SortedPalette H w colorBound s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hDrop01 : ∀ v < n_r, s.mem (s.arrEnv 2) v ≤ 1)
    (hDel01 : ∀ i < n_r + 2 * H.edgeFinset.card, s.mem (s.arrEnv 3) i ≤ 1)
    (hDelIff : ∀ v : Fin n_r, ∀ i,
      s.mem (s.arrEnv 0) v.1 ≤ i → i < s.mem (s.arrEnv 0) (v.1 + 1) →
      (s.mem (s.arrEnv 3) i = 1 ↔
        s.mem (s.arrEnv 2) v.1 = 1 ∧
        ∃ u : Fin n_r, H.Adj v u ∧ s.mem (s.arrEnv 2) u.1 = 0 ∧
          s.mem (s.arrEnv 1) i = colF u.1))
    (hCSRNew : CSRGraph (H.comap (dropEmb (fun v ↦ decide (s.mem (s.arrEnv 2) v = 1)) n_r)) w
      s.mem (s.arrEnv 4) newData)
    (hNewId : ∀ v ≤ n_r, s.mem (s.arrEnv 5) v =
      filterCount (fun v ↦ decide (s.mem (s.arrEnv 2) v = 1)) v) :
    let m_r := H.edgeFinset.card
    let Pv : ℕ → Bool := fun v ↦ decide (s.mem (s.arrEnv 2) v = 1)
    let emb := dropEmb Pv n_r
    let n_next := filterCount Pv n_r
    ∃ s' W D R T,
      Eval .crew w lubyCompactPalProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 1) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      SortedPalette (H.comap emb) w colorBound s'.mem (s'.arrEnv 0) (s'.arrEnv 1) ∧
      (∀ k : Fin n_next, ∀ p,
        s'.mem (s'.arrEnv 0) k.1 ≤ p → p < s'.mem (s'.arrEnv 0) (k.1 + 1) →
        ∃ i, s.mem (s.arrEnv 0) (emb k).1 ≤ i ∧ i < s.mem (s.arrEnv 0) ((emb k).1 + 1) ∧
          s'.mem (s'.arrEnv 1) p = s.mem (s.arrEnv 1) i ∧ s.mem (s.arrEnv 3) i = 0) ∧
      W ≤ 3000 * (n_r + 2 * m_r + 2) ∧
      D ≤ 1200 * (Nat.clog 2 (n_r + 2 * m_r + 2) + 1) + 200 := by
  intro m_r Pv emb n_next
  rcases eval_lubyCompactPalSurvProg hw hBound he0 he1 hFresh hPal hDrop01 hDel01 with
    ⟨s5, Ws, Ds, _, _, hEs, hs5Sc, hs5Nx, hs5E1, hs5E2, hs5A05, hs5Pres0, hs5Own, hs5OwnLt,
      hs5M7, hs5M8, hWs, hDs⟩
  rcases eval_lubyCompactPalTruncProg hw hBound hColBnd hFresh hPal hDrop01 hDel01 hDelIff hCSRNew
      hNewId hs5Sc hs5Nx hs5E1 hs5E2 hs5A05 hs5Pres0 hs5Own hs5OwnLt hs5M7 hs5M8 with
    ⟨s', Wt, Dt, _, _, hEt, hSc, hNx, hA0, hA1, hPres0, hPalNew, hSrc, hWt, hDt⟩
  exact ⟨s', _, _, _, _, Eval.seq hEs hEt, hSc, hNx, hA0, hA1, hPres0, hPalNew, hSrc,
    by linarith, by linarith⟩

end Papers.arxiv_2608_08296
