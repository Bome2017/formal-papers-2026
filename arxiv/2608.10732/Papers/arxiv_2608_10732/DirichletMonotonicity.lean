module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
E. Yu. Panov, "On a multi-phase Stefan problem in the half-line with different boundary conditions
at the fixed boundary", arXiv:2608.10732, https://arxiv.org/abs/2608.10732. Original paper
copyright (c) 2026 E. Yu. Panov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2608_10732.DirichletUniqueness

import Mathlib.Topology.Order.IntermediateValue

/-!
# Strict Monotonicity of Self-Similar Dirichlet Solutions in Boundary Data

Formalizes `Proposition 1.4` (`\label{cor2}`, `EPanov1.tex` lines 299–319) of `arXiv:2608.10732`:
if `p.u 0 < uD₂ < uD₁`, then `dirichletSolution p uD₂ x < dirichletSolution p uD₁ x` for every
`x > 0`.

## Main declarations

- `Papers.arxiv_2608_10732.dirichletSolution_strictMono`: strict monotonicity of
  `dirichletSolution p uD x` with respect to `uD > p.u 0` at every `x > 0` (`Proposition 1.4`).

## Source correspondence (`EPanov1.tex`, `arXiv:2608.10732`)

- Section 1.3, `Proposition 1.4`: `dirichletSolution_strictMono`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for `Example 2.1`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2608_10732

/-! ### Unified phase endpoints and strict antitonicity of self-similar profiles -/

private def phaseUpperF (p : StefanParams) {n : ℕ} (ξ : Fin n → ℝ) (i : ℕ) : ℝ :=
  if _ : 0 < i then
    if hi : i - 1 < n then stefanF (ξ ⟨i - 1, hi⟩ / p.a i) else 0
  else 1

private def phaseLowerF (p : StefanParams) {n : ℕ} (ξ : Fin n → ℝ) (i : ℕ) : ℝ :=
  if hi : i < n then stefanF (ξ ⟨i, hi⟩ / p.a i) else 0

private def phaseUUpper (p : StefanParams) (n : ℕ) (uD : ℝ) (i : ℕ) : ℝ :=
  if i = n then uD else p.u (i + 1)

private lemma phaseUpperF_lt (p : StefanParams) {n : ℕ} (ξ : Fin n → ℝ) {i : ℕ} (hi : i < n) :
    phaseUpperF p ξ i = upperF p ξ ⟨i, hi⟩ := by
  cases i with
  | zero => simp [phaseUpperF, upperF_zero]
  | succ m =>
    have hm : m < n := Nat.lt_of_succ_lt hi
    simp [phaseUpperF, hm, upperF_succ]

private lemma phaseLowerF_lt (p : StefanParams) {n : ℕ} (ξ : Fin n → ℝ) {i : ℕ} (hi : i < n) :
    phaseLowerF p ξ i = lowerF p ξ ⟨i, hi⟩ := by
  simp [phaseLowerF, hi, lowerF_eq]

private lemma phaseUUpper_lt (p : StefanParams) (n : ℕ) (uD : ℝ) {i : ℕ} (hi : i < n) :
    phaseUUpper p n uD i = p.u (i + 1) := by
  simp [phaseUUpper, hi.ne]

private lemma dirichletPhaseFormula_eq_unified (p : StefanParams) {n : ℕ} (ξ : Fin n → ℝ)
    (uD : ℝ) {i : ℕ} (hi : i ≤ n) (t : ℝ) :
    dirichletPhaseFormula p n ξ uD i t =
      p.u i + (phaseUUpper p n uD i - p.u i) / (phaseLowerF p ξ i - phaseUpperF p ξ i) *
        (stefanF (t / p.a i) - phaseUpperF p ξ i) := by
  rcases lt_or_eq_of_le hi with hlt | hi_eq
  · rw [dirichletPhaseFormula_lt p ξ uD hlt, phaseUpperF_lt p ξ hlt, phaseLowerF_lt p ξ hlt,
      phaseUUpper_lt p n uD hlt]
  · subst hi_eq
    cases i with
    | zero =>
      rw [dirichletPhaseFormula_zero]
      simp only [phaseUpperF, phaseLowerF, phaseUUpper, lt_irrefl, ↓reduceDIte, ↓reduceIte]
      ring
    | succ m =>
      rw [dirichletPhaseFormula_succ p ξ uD (lt_irrefl _)]
      simp only [phaseUpperF, phaseLowerF, phaseUUpper, Nat.succ_pos, ↓reduceDIte,
        Nat.add_sub_cancel, Nat.lt_succ_self, lt_irrefl, ↓reduceIte]
      ring

private lemma dirichletJumpEqs_eq_unified (p : StefanParams) (n : ℕ) (uD : ℝ) (ξ : Fin n → ℝ)
    (j : Fin n) :
    dirichletJumpEqs p n uD ξ j =
      p.d (j.val + 1) * ξ j / 2 +
        p.k (j.val + 1) * (phaseUUpper p n uD (j.val + 1) - p.u (j.val + 1)) *
          deriv stefanF (ξ j / p.a (j.val + 1)) /
          (p.a (j.val + 1) * (phaseLowerF p ξ (j.val + 1) - phaseUpperF p ξ (j.val + 1))) -
        p.k j.val * (p.u (j.val + 1) - p.u j.val) *
          deriv stefanF (ξ j / p.a j.val) /
          (p.a j.val * (phaseLowerF p ξ j.val - phaseUpperF p ξ j.val)) := by
  rw [dirichletJumpEqs_def, phaseUpperF_lt p ξ j.isLt, phaseLowerF_lt p ξ j.isLt]
  have hup : phaseUpperF p ξ (j.val + 1) = stefanF (ξ j / p.a (j.val + 1)) := by
    simp [phaseUpperF, j.isLt]
  rw [hup]
  rfl

private lemma phaseLowerF_lt_phaseUpperF (p : StefanParams) {n : ℕ} {ξ : Fin n → ℝ}
    (hξ : ξ ∈ stefanCone n) {i : ℕ} (hi : i ≤ n) :
    phaseLowerF p ξ i < phaseUpperF p ξ i := by
  rcases lt_or_eq_of_le hi with hlt | hi_eq
  · rw [phaseLowerF_lt p ξ hlt, phaseUpperF_lt p ξ hlt]
    linarith [upperF_sub_lowerF_pos p hξ.1 ⟨i, hlt⟩]
  · subst hi_eq
    cases i with
    | zero => simp [phaseLowerF, phaseUpperF]
    | succ m =>
      simp only [phaseLowerF, phaseUpperF, lt_irrefl, ↓reduceDIte, Nat.succ_pos,
        Nat.add_sub_cancel, Nat.lt_succ_self]
      exact stefanF_pos (div_pos (hξ.2 _) (p.a_pos (m + 1)))

private lemma u_lt_phaseUUpper (p : StefanParams) {n : ℕ} {uD : ℝ} (huD : p.u n < uD)
    {i : ℕ} (hi : i ≤ n) :
    p.u i < phaseUUpper p n uD i := by
  rcases lt_or_eq_of_le hi with hlt | rfl
  · rw [phaseUUpper_lt p n uD hlt]; exact p.u_lt_succ i
  · simp [phaseUUpper, huD]

private lemma strictAnti_dirichletPhaseFormula (p : StefanParams) {n : ℕ} {ξ : Fin n → ℝ}
    (hξ : ξ ∈ stefanCone n) {uD : ℝ} (huD : p.u n < uD) {i : ℕ} (hi : i ≤ n) :
    StrictAnti (dirichletPhaseFormula p n ξ uD i) := by
  intro x y hxy
  rw [dirichletPhaseFormula_eq_unified p ξ uD hi x, dirichletPhaseFormula_eq_unified p ξ uD hi y]
  have hnum : 0 < phaseUUpper p n uD i - p.u i := sub_pos.mpr (u_lt_phaseUUpper p huD hi)
  have hden : phaseLowerF p ξ i - phaseUpperF p ξ i < 0 :=
    sub_neg.mpr (phaseLowerF_lt_phaseUpperF p hξ hi)
  have hslope : (phaseUUpper p n uD i - p.u i) / (phaseLowerF p ξ i - phaseUpperF p ξ i) < 0 :=
    div_neg_of_pos_of_neg hnum hden
  have hF : stefanF (x / p.a i) < stefanF (y / p.a i) :=
    strictMono_stefanF (div_lt_div_of_pos_right hxy (p.a_pos i))
  nlinarith

private lemma dirichletPhaseFormula_at_transition (p : StefanParams) {n : ℕ} {ξ : Fin n → ℝ}
    (_hξ : ξ ∈ stefanCone n) (uD : ℝ) (j : Fin n) :
    dirichletPhaseFormula p n ξ uD (j.val + 1) (ξ j) = p.u (j.val + 1) := by
  rw [dirichletPhaseFormula_eq_unified p ξ uD j.isLt]
  have hup : phaseUpperF p ξ (j.val + 1) = stefanF (ξ j / p.a (j.val + 1)) := by
    simp [phaseUpperF, j.isLt]
  rw [hup, sub_self, mul_zero, add_zero]

private lemma card_filter_lt_fin (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.val < k).card = k := by
  have h1 : (Finset.univ.filter fun j : Fin n ↦ j.val < k).card = (Finset.range k).card := by
    refine Finset.card_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun j₁ _ j₂ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, Nat.lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
        by simpa using hm, rfl⟩)
  rw [h1, Finset.card_range]

private lemma strictAnti_selfSimilarTemp (p : StefanParams) {n : ℕ} {ξ : Fin n → ℝ}
    (hξ : ξ ∈ stefanCone n) {uD : ℝ} (huD : p.u n < uD) :
    StrictAnti (selfSimilarTemp p n ξ uD) := by
  have hind : ∀ (d : ℕ) {x y : ℝ}, x < y →
      phaseIndex n ξ x - phaseIndex n ξ y = d →
      selfSimilarTemp p n ξ uD y < selfSimilarTemp p n ξ uD x := by
    intro d
    induction d with
    | zero =>
      intro x y hxy hd
      have hle : phaseIndex n ξ y ≤ phaseIndex n ξ x := phaseIndex_antitone ξ hxy.le
      have heq : phaseIndex n ξ x = phaseIndex n ξ y := by omega
      rw [selfSimilarTemp_def, selfSimilarTemp_def, heq]
      exact strictAnti_dirichletPhaseFormula p hξ huD (phaseIndex_le n ξ y) hxy
    | succ d ih =>
      intro x y hxy hd
      have hle : phaseIndex n ξ y ≤ phaseIndex n ξ x := phaseIndex_antitone ξ hxy.le
      set i := phaseIndex n ξ x with hi_def
      have hi_pos : 0 < i := by omega
      have hi_le : i ≤ n := phaseIndex_le n ξ x
      let prev : Fin n := ⟨i - 1, by omega⟩
      have hxz : x < ξ prev := by
        by_contra hge
        push Not at hge
        have hsub : (Finset.univ.filter fun j : Fin n ↦ x < ξ j) ⊆
            Finset.univ.filter fun j : Fin n ↦ j.val < i - 1 := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_contra hj_ge
          have hj_le : ξ j ≤ ξ prev := hξ.1.antitone (Fin.mk_le_mk.mpr (not_lt.mp hj_ge))
          linarith
        have hcard : i ≤ (Finset.univ.filter fun j : Fin n ↦ j.val < i - 1).card := by
          simpa [i, phaseIndex_def] using Finset.card_le_card hsub
        rw [card_filter_lt_fin n (i - 1) (by omega)] at hcard
        omega
      have hzy : ξ prev ≤ y := by
        by_contra hlt
        push Not at hlt
        have hsub : (Finset.univ.filter fun j : Fin n ↦ j.val < i) ⊆
            Finset.univ.filter fun j : Fin n ↦ y < ξ j := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have hj_ge : ξ prev ≤ ξ j := hξ.1.antitone (Fin.mk_le_mk.mpr (by omega))
          linarith
        have hcard : i ≤ phaseIndex n ξ y := by
          rw [phaseIndex_def, ← card_filter_lt_fin n i hi_le]
          exact Finset.card_le_card hsub
        omega
      have hidx_z : phaseIndex n ξ (ξ prev) = i - 1 := by
        have hsub : (Finset.univ.filter fun j : Fin n ↦ ξ prev < ξ j) =
            Finset.univ.filter fun j : Fin n ↦ j.val < i - 1 := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hj
            by_contra hj_ge
            have hj_le : ξ j ≤ ξ prev := hξ.1.antitone (Fin.mk_le_mk.mpr (not_lt.mp hj_ge))
            linarith
          · intro hj
            exact hξ.1 (Fin.mk_lt_mk.mpr hj)
        rw [phaseIndex_def, hsub, card_filter_lt_fin n (i - 1) (by omega)]
      have hz_lt_x : selfSimilarTemp p n ξ uD (ξ prev) < selfSimilarTemp p n ξ uD x := by
        rw [selfSimilarTemp_at_transition p hξ.1 uD prev, selfSimilarTemp_def]
        have hi_eq : phaseIndex n ξ x = prev.val + 1 := by simp [prev, ← hi_def]; omega
        rw [hi_eq, ← dirichletPhaseFormula_at_transition p hξ uD prev]
        exact strictAnti_dirichletPhaseFormula p hξ huD (by omega) hxz
      rcases eq_or_lt_of_le hzy with hzy_eq | hzy_lt
      · rw [← hzy_eq]; exact hz_lt_x
      · have hd' : phaseIndex n ξ (ξ prev) - phaseIndex n ξ y = d := by omega
        exact (ih hzy_lt hd').trans hz_lt_x
  intro x y hxy
  exact hind (phaseIndex n ξ x - phaseIndex n ξ y) hxy rfl

private lemma u_zero_lt_selfSimilarTemp (p : StefanParams) {n : ℕ} {ξ : Fin n → ℝ}
    (hξ : ξ ∈ stefanCone n) {uD : ℝ} (huD : p.u n < uD) (t : ℝ) :
    p.u 0 < selfSimilarTemp p n ξ uD t := by
  have hanti := strictAnti_selfSimilarTemp p hξ huD
  have hle : p.u 0 ≤ selfSimilarTemp p n ξ uD (max t 0 + 1) := by
    refine le_of_tendsto_of_tendsto (tendsto_selfSimilarTemp_atTop p hξ.1 uD) tendsto_const_nhds ?_
    filter_upwards [eventually_ge_atTop (max t 0 + 1)] with y hy
    exact hanti.antitone hy
  have hlt : t < max t 0 + 1 := by linarith [le_max_left t 0]
  exact hle.trans_lt (hanti hlt)

private lemma dirichletSolution_zero (p : StefanParams) (uD : ℝ) :
    dirichletSolution p uD 0 = uD := by
  rw [dirichletSolution_def]
  exact selfSimilarTemp_zero p (dirichletMinimizer_mem_stefanCone p _ uD) uD

private lemma dirichletSolution_strictAnti (p : StefanParams) {uD : ℝ} (huD : p.u 0 < uD) :
    StrictAnti (dirichletSolution p uD) := by
  rw [funext (dirichletSolution_def p uD)]
  exact strictAnti_selfSimilarTemp p (dirichletMinimizer_mem_stefanCone p _ uD)
    (p.u_dirichletType_lt huD)

private lemma continuous_dirichletSolution (p : StefanParams) (uD : ℝ) :
    Continuous (dirichletSolution p uD) := by
  rw [funext (dirichletSolution_def p uD)]
  exact continuous_selfSimilarTemp p (dirichletMinimizer_mem_stefanCone p _ uD).1 uD

private lemma u_zero_lt_dirichletSolution (p : StefanParams) {uD : ℝ} (huD : p.u 0 < uD) (t : ℝ) :
    p.u 0 < dirichletSolution p uD t := by
  rw [dirichletSolution_def]
  exact u_zero_lt_selfSimilarTemp p (dirichletMinimizer_mem_stefanCone p _ uD)
    (p.u_dirichletType_lt huD) t

/-! ### Invariance under fictive phase insertion (`EPanov1.tex` line 306) -/

private def insertCoord {n k : ℕ} (hk : k ≤ n) (x₀ : ℝ) (ξ : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  if h1 : j.val < k then ξ ⟨j.val, by omega⟩
  else if h2 : j.val = k then x₀
  else ξ ⟨j.val - 1, by have := j.isLt; omega⟩

private lemma insertCoord_lt {n k : ℕ} (hk : k ≤ n) (x₀ : ℝ) (ξ : Fin n → ℝ) {j : Fin (n + 1)}
    (hj : j.val < k) :
    insertCoord hk x₀ ξ j = ξ ⟨j.val, by omega⟩ :=
  dite_eq_left hj

private lemma insertCoord_eq {n k : ℕ} (hk : k ≤ n) (x₀ : ℝ) (ξ : Fin n → ℝ) :
    insertCoord hk x₀ ξ ⟨k, Nat.lt_succ_of_le hk⟩ = x₀ := by
  simp [insertCoord]

private lemma insertCoord_gt {n k : ℕ} (hk : k ≤ n) (x₀ : ℝ) (ξ : Fin n → ℝ) {j : Fin (n + 1)}
    (hj : k < j.val) :
    insertCoord hk x₀ ξ j = ξ ⟨j.val - 1, by have := j.isLt; omega⟩ := by
  simp only [insertCoord]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

private lemma dirichletSolution_insertPhase (p : StefanParams) {k : ℕ} {uStar : ℝ}
    (hlo : p.u k < uStar) (hhi : uStar < p.u (k + 1)) {uD : ℝ} (huD : p.u 0 < uD)
    (huStar : uStar < uD) :
    dirichletSolution (p.insertPhase k uStar hlo hhi) uD = dirichletSolution p uD := by
  let p' := p.insertPhase k uStar hlo hhi
  have hu0' : p'.u 0 < uD := by
    dsimp only [p']; rw [p.insertPhase_u_le (Nat.zero_le k)]; exact huD
  refine unique_selfSimilarDirichletSol p' hu0' (dirichletSolution_isSol p' hu0') ?_
  let n := p.dirichletType uD
  let ξ := dirichletMinimizer p n uD
  have hlo_n : p.u n < uD := p.u_dirichletType_lt huD
  have hhi_n : uD ≤ p.u (n + 1) := p.le_u_dirichletType_succ uD
  have hξ : ξ ∈ stefanCone n := dirichletMinimizer_mem_stefanCone p n uD
  have hjump : ∀ j : Fin n, dirichletJumpEqs p n uD ξ j = 0 :=
    dirichletMinimizer_jumpEqs_zero p n hlo_n
  have hkn : k ≤ n := by
    have hlt : p.u k < p.u (n + 1) := hlo.trans (huStar.trans_le hhi_n)
    exact Nat.lt_succ_iff.mp (p.u_strictMono.lt_iff_lt.mp hlt)
  have huStar_gt0 : p.u 0 < uStar := (p.u_le_of_le (Nat.zero_le k)).trans_lt hlo
  have hanti : StrictAnti (selfSimilarTemp p n ξ uD) := strictAnti_selfSimilarTemp p hξ hlo_n
  have hcont : Continuous (selfSimilarTemp p n ξ uD) := continuous_selfSimilarTemp p hξ.1 uD
  obtain ⟨M, hM⟩ := ((tendsto_selfSimilarTemp_atTop p hξ.1 uD).eventually
    (eventually_lt_nhds huStar_gt0)).exists
  let R := max M 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hR_le : selfSimilarTemp p n ξ uD R ≤ uStar :=
    (hanti.antitone (le_max_left M 1)).trans hM.le
  have h0_ge : uStar ≤ selfSimilarTemp p n ξ uD 0 := by
    rw [selfSimilarTemp_zero p hξ uD]; exact huStar.le
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc' hR_pos.le hcont.continuousOn
    ⟨hR_le, h0_ge⟩
  have hx₀_pos : 0 < x₀ := by
    rcases eq_or_lt_of_le hx₀_mem.1 with rfl | hpos
    · rw [selfSimilarTemp_zero p hξ uD] at hx₀_eq; linarith
    · exact hpos
  have hx₀_lt_ξ : ∀ j : Fin n, j.val < k → x₀ < ξ j := by
    intro j hj
    have hval : selfSimilarTemp p n ξ uD (ξ j) < selfSimilarTemp p n ξ uD x₀ := by
      rw [selfSimilarTemp_at_transition p hξ.1 uD j, hx₀_eq]
      exact (p.u_le_of_le hj).trans_lt hlo
    by_contra hge
    exact not_lt_of_ge (hanti.antitone (not_lt.mp hge)) hval
  have hξ_lt_x₀ : ∀ j : Fin n, k ≤ j.val → ξ j < x₀ := by
    intro j hj
    have hval : selfSimilarTemp p n ξ uD x₀ < selfSimilarTemp p n ξ uD (ξ j) := by
      rw [selfSimilarTemp_at_transition p hξ.1 uD j, hx₀_eq]
      exact hhi.trans_le (p.u_le_of_le (Nat.succ_le_succ hj))
    by_contra hge
    exact not_lt_of_ge (hanti.antitone (not_lt.mp hge)) hval
  let ξ' : Fin (n + 1) → ℝ := insertCoord hkn x₀ ξ
  have hξ' : ξ' ∈ stefanCone (n + 1) := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have ha_lt := a.isLt; have hb_lt := b.isLt
      dsimp only [ξ']
      by_cases ha1 : a.val < k
      · rw [insertCoord_lt hkn x₀ ξ (j := a) ha1]
        by_cases hb1 : b.val < k
        · rw [insertCoord_lt hkn x₀ ξ (j := b) hb1]; exact hξ.1 (Fin.mk_lt_mk.mpr hab)
        · by_cases hb2 : b.val = k
          · have hb_eq : b = ⟨k, by omega⟩ := Fin.ext hb2
            rw [hb_eq, insertCoord_eq hkn x₀ ξ]; exact hx₀_lt_ξ ⟨a.val, by omega⟩ ha1
          · have hb_gt : k < b.val := by omega
            rw [insertCoord_gt hkn x₀ ξ (j := b) hb_gt]
            exact (hξ_lt_x₀ ⟨b.val - 1, by omega⟩ (by dsimp only; omega)).trans
              (hx₀_lt_ξ ⟨a.val, by omega⟩ ha1)
      · by_cases ha2 : a.val = k
        · have ha_eq : a = ⟨k, by omega⟩ := Fin.ext ha2
          have hb_gt : k < b.val := by omega
          rw [ha_eq, insertCoord_eq hkn x₀ ξ, insertCoord_gt hkn x₀ ξ (j := b) hb_gt]
          exact hξ_lt_x₀ ⟨b.val - 1, by omega⟩ (by dsimp only; omega)
        · have ha_gt : k < a.val := by omega
          have hb_gt : k < b.val := by omega
          rw [insertCoord_gt hkn x₀ ξ (j := b) hb_gt, insertCoord_gt hkn x₀ ξ (j := a) ha_gt]
          exact hξ.1 (Fin.mk_lt_mk.mpr (by omega))
    · intro j
      have hj_lt := j.isLt
      dsimp only [ξ']
      by_cases hj1 : j.val < k
      · rw [insertCoord_lt hkn x₀ ξ (j := j) hj1]; exact hξ.2 _
      · by_cases hj2 : j.val = k
        · have hj_eq : j = ⟨k, by omega⟩ := Fin.ext hj2
          rw [hj_eq, insertCoord_eq hkn x₀ ξ]; exact hx₀_pos
        · have hj_gt : k < j.val := by omega
          rw [insertCoord_gt hkn x₀ ξ (j := j) hj_gt]; exact hξ.2 _
  have hidx_x₀ : phaseIndex n ξ x₀ = k := by
    have hsub : (Finset.univ.filter fun j : Fin n ↦ x₀ < ξ j) =
        Finset.univ.filter fun j : Fin n ↦ j.val < k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ not_le.mp fun hge ↦ not_lt_of_gt (hξ_lt_x₀ j hge) h, hx₀_lt_ξ j⟩
    rw [phaseIndex_def, hsub, card_filter_lt_fin n k hkn]
  have hform_x₀ : dirichletPhaseFormula p n ξ uD k x₀ = uStar := by
    rw [← hx₀_eq, selfSimilarTemp_def, hidx_x₀]
  let Uk := phaseUpperF p ξ k
  let Lk := phaseLowerF p ξ k
  let UUk := phaseUUpper p n uD k
  let F₀ := stefanF (x₀ / p.a k)
  let S := (UUk - p.u k) / (Lk - Uk)
  have hLk_lt_Uk : Lk < Uk := phaseLowerF_lt_phaseUpperF p hξ hkn
  have hden_ne : Lk - Uk ≠ 0 := (sub_neg.mpr hLk_lt_Uk).ne
  have hF₀_lt_Uk : F₀ < Uk := by
    dsimp only [F₀, Uk, phaseUpperF]
    by_cases hk0 : 0 < k
    · simp only [hk0, ↓reduceDIte, show k - 1 < n by omega]
      exact strictMono_stefanF (div_lt_div_of_pos_right
        (hx₀_lt_ξ ⟨k - 1, by omega⟩ (by dsimp only; omega)) (p.a_pos k))
    · simp only [hk0, ↓reduceDIte]
      exact stefanF_lt_one _
  have hLk_lt_F₀ : Lk < F₀ := by
    dsimp only [F₀, Lk, phaseLowerF]
    by_cases hkn_lt : k < n
    · simp only [hkn_lt, ↓reduceDIte]
      exact strictMono_stefanF (div_lt_div_of_pos_right (hξ_lt_x₀ ⟨k, hkn_lt⟩ le_rfl)
        (p.a_pos k))
    · simp only [hkn_lt, ↓reduceDIte]
      exact stefanF_pos (div_pos hx₀_pos (p.a_pos k))
  have hslope_eq : p.u k + S * (F₀ - Uk) = uStar := by
    rw [← hform_x₀, dirichletPhaseFormula_eq_unified p ξ uD hkn x₀]
  have hS_left : (uStar - p.u k) / (F₀ - Uk) = S := by
    rw [← hslope_eq, add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hF₀_lt_Uk.ne)]
  have hS_right : (UUk - uStar) / (Lk - F₀) = S := by
    have hnum : UUk - uStar = S * (Lk - F₀) := by
      have h1 : UUk - p.u k = S * (Lk - Uk) := (div_mul_cancel₀ _ hden_ne).symm
      linarith [hslope_eq]
    rw [hnum, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hLk_lt_F₀.ne)]
  have hup_eq_lt : ∀ i ≤ k, phaseUpperF p' ξ' i = phaseUpperF p ξ i := by
    intro i hi
    dsimp only [phaseUpperF, ξ']
    by_cases hi0 : 0 < i
    · simp only [hi0, ↓reduceDIte, show i - 1 < n + 1 by omega, show i - 1 < n by omega]
      have hlt_k : i - 1 < k := by omega
      rw [insertCoord_lt hkn x₀ ξ (j := ⟨i - 1, by omega⟩) hlt_k, p.insertPhase_a_le (by omega)]
    · simp [hi0]
  have hup_k1 : phaseUpperF p' ξ' (k + 1) = F₀ := by
    simp only [phaseUpperF, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel,
      show k < n + 1 by omega, F₀, ξ']
    rw [insertCoord_eq hkn x₀ ξ, p.insertPhase_a_gt (Nat.lt_succ_self k), Nat.succ_sub_one]
  have hup_gt : ∀ i : ℕ, k + 1 < i → i ≤ n + 1 → phaseUpperF p' ξ' i = phaseUpperF p ξ (i - 1) := by
    intro i hi1 hi2
    simp only [phaseUpperF, show 0 < i by omega, ↓reduceDIte, show i - 1 < n + 1 by omega,
      show 0 < i - 1 by omega, show i - 1 - 1 < n by omega, ξ']
    have hgt_k : k < i - 1 := by omega
    rw [insertCoord_gt hkn x₀ ξ (j := ⟨i - 1, by omega⟩) hgt_k, p.insertPhase_a_gt (by omega)]
  have hlo_lt : ∀ i < k, phaseLowerF p' ξ' i = phaseLowerF p ξ i := by
    intro i hi
    simp only [phaseLowerF, show i < n + 1 by omega, show i < n by omega, ↓reduceDIte, ξ']
    rw [insertCoord_lt hkn x₀ ξ (j := ⟨i, by omega⟩) hi, p.insertPhase_a_le hi.le]
  have hlo_k : phaseLowerF p' ξ' k = F₀ := by
    simp only [phaseLowerF, show k < n + 1 by omega, ↓reduceDIte, F₀, ξ']
    rw [insertCoord_eq hkn x₀ ξ, p.insertPhase_a_le le_rfl]
  have hlo_gt : ∀ i : ℕ, k < i → i ≤ n + 1 → phaseLowerF p' ξ' i = phaseLowerF p ξ (i - 1) := by
    intro i hi1 hi2
    dsimp only [phaseLowerF, ξ']
    by_cases hin : i < n + 1
    · simp only [hin, ↓reduceDIte, show i - 1 < n by omega]
      rw [insertCoord_gt hkn x₀ ξ (j := ⟨i, hin⟩) hi1, p.insertPhase_a_gt hi1]
    · simp only [hin, ↓reduceDIte, show ¬i - 1 < n by omega]
  have hUU_lt : ∀ i < k, phaseUUpper p' (n + 1) uD i = phaseUUpper p n uD i := by
    intro i hi
    simp only [phaseUUpper, show i ≠ n + 1 by omega, show i ≠ n by omega, ↓reduceIte]
    exact p.insertPhase_u_le (by omega)
  have hUU_k : phaseUUpper p' (n + 1) uD k = uStar := by
    simp only [phaseUUpper, show k ≠ n + 1 by omega, ↓reduceIte]
    exact p.insertPhase_u_mid
  have hUU_gt : ∀ i : ℕ, k < i → i ≤ n + 1 →
      phaseUUpper p' (n + 1) uD i = phaseUUpper p n uD (i - 1) := by
    intro i hi1 hi2
    dsimp only [phaseUUpper]
    by_cases hin : i = n + 1
    · simp [hin]
    · simp only [hin, ↓reduceIte, show i - 1 ≠ n by omega]
      rw [p.insertPhase_u_gt (by omega)]
      congr 1; omega
  have hlo_n' : p'.u (n + 1) < uD := by
    by_cases hkn_eq : k = n
    · subst hkn_eq; dsimp only [p']; rw [p.insertPhase_u_mid]; exact huStar
    · dsimp only [p']; rw [p.insertPhase_u_gt (by omega), Nat.add_sub_cancel]; exact hlo_n
  have hhi_n' : uD ≤ p'.u (n + 2) := by
    dsimp only [p']
    rw [p.insertPhase_u_gt (by omega), show n + 2 - 1 = n + 1 by omega]; exact hhi_n
  refine ⟨n + 1, ξ', hlo_n', hhi_n', hξ', ?_, ?_⟩
  · intro j
    have hj_lt := j.isLt
    rw [dirichletJumpEqs_eq_unified]
    by_cases hj1 : j.val + 1 < k
    · have hj0 : j.val < k := by omega
      have hj_eq : ξ' j = ξ ⟨j.val, by omega⟩ := by
        dsimp only [ξ']; exact insertCoord_lt hkn x₀ ξ (j := j) hj0
      rw [hj_eq, p.insertPhase_d_le hj1.le, p.insertPhase_k_le hj1.le,
        p.insertPhase_k_le hj0.le, p.insertPhase_a_le hj1.le, p.insertPhase_a_le hj0.le,
        p.insertPhase_u_le hj1.le, p.insertPhase_u_le hj0.le,
        hUU_lt (j.val + 1) hj1, hlo_lt (j.val + 1) hj1, hup_eq_lt (j.val + 1) hj1.le,
        hlo_lt j.val hj0, hup_eq_lt j.val hj0.le,
        ← dirichletJumpEqs_eq_unified p n uD ξ ⟨j.val, by omega⟩]
      exact hjump ⟨j.val, by omega⟩
    · by_cases hj2 : j.val + 1 = k
      · have hj0 : j.val < k := by omega
        have hj_eq : ξ' j = ξ ⟨j.val, by omega⟩ := by
          dsimp only [ξ']; exact insertCoord_lt hkn x₀ ξ (j := j) hj0
        rw [hj_eq, p.insertPhase_d_le hj2.le, p.insertPhase_k_le hj2.le,
          p.insertPhase_k_le hj0.le, p.insertPhase_a_le hj2.le, p.insertPhase_a_le hj0.le,
          p.insertPhase_u_le hj2.le, p.insertPhase_u_le hj0.le,
          hlo_lt j.val hj0, hup_eq_lt j.val hj0.le, hj2, hUU_k, hlo_k, hup_eq_lt k le_rfl]
        have hflux : p.k k * (uStar - p.u k) * deriv stefanF (ξ ⟨j.val, by omega⟩ / p.a k) /
              (p.a k * (F₀ - phaseUpperF p ξ k)) =
            p.k k * (phaseUUpper p n uD k - p.u k) *
              deriv stefanF (ξ ⟨j.val, by omega⟩ / p.a k) /
              (p.a k * (phaseLowerF p ξ k - phaseUpperF p ξ k)) := by
          have hr1 : p.k k * (uStar - p.u k) * deriv stefanF (ξ ⟨j.val, by omega⟩ / p.a k) /
                (p.a k * (F₀ - phaseUpperF p ξ k)) =
              ((uStar - p.u k) / (F₀ - Uk)) *
                (p.k k * deriv stefanF (ξ ⟨j.val, by omega⟩ / p.a k) / p.a k) := by
            dsimp only [Uk]; simp only [div_eq_mul_inv, mul_inv]; ring
          have hr2 : p.k k * (phaseUUpper p n uD k - p.u k) *
                deriv stefanF (ξ ⟨j.val, by omega⟩ / p.a k) /
                (p.a k * (phaseLowerF p ξ k - phaseUpperF p ξ k)) =
              S * (p.k k * deriv stefanF (ξ ⟨j.val, by omega⟩ / p.a k) / p.a k) := by
            dsimp only [S, UUk, Lk, Uk]; simp only [div_eq_mul_inv, mul_inv]; ring
          rw [hr1, hr2, hS_left]
        rw [hflux]
        have heq := hjump ⟨j.val, by omega⟩
        rw [dirichletJumpEqs_eq_unified] at heq
        dsimp only at heq
        rw [hj2] at heq
        exact heq
      · by_cases hj3 : j.val = k
        · have hj_eq : ξ' j = x₀ := by
            have : j = ⟨k, by omega⟩ := Fin.ext hj3
            dsimp only [ξ']; rw [this]; exact insertCoord_eq hkn x₀ ξ
          rw [hj3, hj_eq, p.insertPhase_d_mid,
            p.insertPhase_k_gt (Nat.lt_succ_self k), p.insertPhase_k_le le_rfl,
            p.insertPhase_a_gt (Nat.lt_succ_self k), p.insertPhase_a_le le_rfl,
            p.insertPhase_u_mid, p.insertPhase_u_le le_rfl, Nat.succ_sub_one,
            hUU_gt (k + 1) (Nat.lt_succ_self k) (by omega), Nat.add_sub_cancel,
            hlo_gt (k + 1) (Nat.lt_succ_self k) (by omega), Nat.add_sub_cancel,
            hup_k1, hlo_k, hup_eq_lt k le_rfl]
          have hr1 : p.k k * (UUk - uStar) * deriv stefanF (x₀ / p.a k) /
                (p.a k * (Lk - F₀)) =
              ((UUk - uStar) / (Lk - F₀)) *
                (p.k k * deriv stefanF (x₀ / p.a k) / p.a k) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
          have hr2 : p.k k * (uStar - p.u k) * deriv stefanF (x₀ / p.a k) /
                (p.a k * (F₀ - Uk)) =
              ((uStar - p.u k) / (F₀ - Uk)) *
                (p.k k * deriv stefanF (x₀ / p.a k) / p.a k) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
          dsimp only [UUk, Lk, Uk] at hr1 hr2
          rw [hr1, hr2, hS_right, hS_left]
          ring
        · by_cases hj4 : j.val = k + 1
          · have hj_eq : ξ' j = ξ ⟨k, by omega⟩ := by
              dsimp only [ξ']
              rw [insertCoord_gt hkn x₀ ξ (j := j) (by omega)]
              congr 1; ext; dsimp only; omega
            rw [hj_eq, hj4,
              p.insertPhase_d_gt (by omega), show k + 1 + 1 - 1 = k + 1 by omega,
              p.insertPhase_k_gt (by omega), show k + 1 + 1 - 1 = k + 1 by omega,
              p.insertPhase_k_gt (Nat.lt_succ_self k), Nat.succ_sub_one,
              p.insertPhase_a_gt (by omega), show k + 1 + 1 - 1 = k + 1 by omega,
              p.insertPhase_a_gt (Nat.lt_succ_self k), Nat.succ_sub_one,
              p.insertPhase_u_gt (by omega), show k + 1 + 1 - 1 = k + 1 by omega,
              p.insertPhase_u_mid,
              hUU_gt (k + 1 + 1) (by omega) (by omega), show k + 1 + 1 - 1 = k + 1 by omega,
              hlo_gt (k + 1 + 1) (by omega) (by omega), show k + 1 + 1 - 1 = k + 1 by omega,
              hup_gt (k + 1 + 1) (by omega) (by omega), show k + 1 + 1 - 1 = k + 1 by omega,
              hlo_gt (k + 1) (Nat.lt_succ_self k) (by omega), Nat.add_sub_cancel, hup_k1]
            have hflux : p.k k * (p.u (k + 1) - uStar) *
                  deriv stefanF (ξ ⟨k, by omega⟩ / p.a k) /
                  (p.a k * (phaseLowerF p ξ k - F₀)) =
                p.k k * (p.u (k + 1) - p.u k) *
                  deriv stefanF (ξ ⟨k, by omega⟩ / p.a k) /
                  (p.a k * (phaseLowerF p ξ k - phaseUpperF p ξ k)) := by
              have hUU_eq : p.u (k + 1) = UUk := (phaseUUpper_lt p n uD (by omega)).symm
              have hr1 : p.k k * (p.u (k + 1) - uStar) *
                    deriv stefanF (ξ ⟨k, by omega⟩ / p.a k) /
                    (p.a k * (phaseLowerF p ξ k - F₀)) =
                  ((UUk - uStar) / (Lk - F₀)) *
                    (p.k k * deriv stefanF (ξ ⟨k, by omega⟩ / p.a k) / p.a k) := by
                rw [hUU_eq]; dsimp only [Lk]; simp only [div_eq_mul_inv, mul_inv]; ring
              have hr2 : p.k k * (p.u (k + 1) - p.u k) *
                    deriv stefanF (ξ ⟨k, by omega⟩ / p.a k) /
                    (p.a k * (phaseLowerF p ξ k - phaseUpperF p ξ k)) =
                  S * (p.k k * deriv stefanF (ξ ⟨k, by omega⟩ / p.a k) / p.a k) := by
                rw [hUU_eq]; dsimp only [S, Lk, Uk]; simp only [div_eq_mul_inv, mul_inv]; ring
              rw [hr1, hr2, hS_right]
            rw [hflux]
            have heq := hjump ⟨k, by omega⟩
            rw [dirichletJumpEqs_eq_unified] at heq
            exact heq
          · have hj_gt : k + 1 < j.val := by omega
            have hj_eq : ξ' j = ξ ⟨j.val - 1, by omega⟩ := by
              dsimp only [ξ']; exact insertCoord_gt hkn x₀ ξ (j := j) (by omega)
            rw [hj_eq,
              p.insertPhase_d_gt (by omega), Nat.add_sub_cancel,
              p.insertPhase_k_gt (by omega), Nat.add_sub_cancel,
              p.insertPhase_k_gt (by omega),
              p.insertPhase_a_gt (by omega), Nat.add_sub_cancel,
              p.insertPhase_a_gt (by omega),
              p.insertPhase_u_gt (by omega), Nat.add_sub_cancel,
              p.insertPhase_u_gt hj_gt,
              hUU_gt (j.val + 1) (by omega) (by omega), Nat.add_sub_cancel,
              hlo_gt (j.val + 1) (by omega) (by omega), Nat.add_sub_cancel,
              hup_gt (j.val + 1) (by omega) (by omega), Nat.add_sub_cancel,
              hlo_gt j.val (by omega) (by omega), hup_gt j.val hj_gt (by omega)]
            have hidx_eq : j.val - 1 + 1 = j.val := by omega
            have heq := hjump ⟨j.val - 1, by omega⟩
            rw [dirichletJumpEqs_eq_unified, hidx_eq] at heq
            exact heq
  · ext t
    change selfSimilarTemp p n ξ uD t = selfSimilarTemp p' (n + 1) ξ' uD t
    rw [selfSimilarTemp_def, selfSimilarTemp_def]
    by_cases htx : x₀ ≤ t
    · have hidx : phaseIndex (n + 1) ξ' t = phaseIndex n ξ t := by
        simp only [phaseIndex_def]
        refine Finset.card_bij (fun j hj ↦ ⟨j.val, ?_⟩) ?_ ?_ ?_
        · have hj_lt := j.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ξ'] at hj
          by_contra hge
          push Not at hge
          by_cases hjk : j.val = k
          · have : j = ⟨k, by omega⟩ := Fin.ext hjk
            rw [this, insertCoord_eq hkn x₀ ξ] at hj; linarith
          · have hj_gt : k < j.val := by omega
            rw [insertCoord_gt hkn x₀ ξ (j := j) hj_gt] at hj
            linarith [hξ_lt_x₀ ⟨j.val - 1, by omega⟩ (by dsimp only; omega)]
        · intro j hj
          have hj_lt := j.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ξ'] at hj ⊢
          by_cases hjk : j.val < k
          · rwa [insertCoord_lt hkn x₀ ξ (j := j) hjk] at hj
          · exfalso
            by_cases hjeq : j.val = k
            · have : j = ⟨k, by omega⟩ := Fin.ext hjeq
              rw [this, insertCoord_eq hkn x₀ ξ] at hj; linarith
            · have hj_gt : k < j.val := by omega
              rw [insertCoord_gt hkn x₀ ξ (j := j) hj_gt] at hj
              linarith [hξ_lt_x₀ ⟨j.val - 1, by omega⟩ (by dsimp only; omega)]
        · intro j₁ _ j₂ _ h
          exact Fin.ext (congrArg (Fin.val (n := n)) h)
        · intro m hm
          have hm_lt := m.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          have hmk : m.val < k := by
            by_contra hge
            linarith [hξ_lt_x₀ m (not_lt.mp hge)]
          refine ⟨⟨m.val, by omega⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ξ']
          rwa [insertCoord_lt hkn x₀ ξ (j := ⟨m.val, by omega⟩) hmk]
      have hik : phaseIndex n ξ t ≤ k := by
        rw [← hidx_x₀]
        exact phaseIndex_antitone ξ htx
      rw [hidx, dirichletPhaseFormula_eq_unified p ξ uD (phaseIndex_le n ξ t) t,
        dirichletPhaseFormula_eq_unified p' ξ' uD (by omega) t]
      rcases lt_or_eq_of_le hik with hlt | heq
      · rw [p.insertPhase_u_le hlt.le, p.insertPhase_a_le hlt.le,
          hUU_lt _ hlt, hlo_lt _ hlt, hup_eq_lt _ hlt.le]
      · rw [heq, p.insertPhase_u_le le_rfl, p.insertPhase_a_le le_rfl,
          hUU_k, hlo_k, hup_eq_lt k le_rfl]
        have hr : (uStar - p.u k) / (F₀ - phaseUpperF p ξ k) =
            (phaseUUpper p n uD k - p.u k) / (phaseLowerF p ξ k - phaseUpperF p ξ k) := hS_left
        rw [hr]
    · push Not at htx
      have hidx : phaseIndex (n + 1) ξ' t = phaseIndex n ξ t + 1 := by
        have hsplit : (Finset.univ.filter fun j : Fin (n + 1) ↦ t < ξ' j) =
            insert ⟨k, by omega⟩
              ((Finset.univ.filter fun m : Fin n ↦ t < ξ m).image
                fun m ↦ if m.val < k then ⟨m.val, by omega⟩ else ⟨m.val + 1, by omega⟩) := by
          ext j
          have hj_lt := j.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image]
          constructor
          · intro hj
            dsimp only [ξ'] at hj
            by_cases hjk : j.val = k
            · left; exact Fin.ext hjk
            · right
              by_cases hlt : j.val < k
              · rw [insertCoord_lt hkn x₀ ξ (j := j) hlt] at hj
                refine ⟨⟨j.val, by omega⟩, hj, ?_⟩
                simp [hlt]
              · have hj_gt : k < j.val := by omega
                rw [insertCoord_gt hkn x₀ ξ (j := j) hj_gt] at hj
                refine ⟨⟨j.val - 1, by omega⟩, hj, ?_⟩
                have hnot : ¬j.val - 1 < k := by omega
                simp only [hnot, ↓reduceIte]
                ext; dsimp only; omega
          · rintro (rfl | ⟨m, hm, rfl⟩)
            · dsimp only [ξ']; rw [insertCoord_eq hkn x₀ ξ]; exact htx
            · have hm_lt := m.isLt
              by_cases hmk : m.val < k
              · simp only [hmk, ↓reduceIte]
                dsimp only [ξ']
                rw [insertCoord_lt hkn x₀ ξ (j := ⟨m.val, by omega⟩) hmk]; exact hm
              · simp only [hmk, ↓reduceIte]
                dsimp only [ξ']
                have hm_gt : k < m.val + 1 := by omega
                rw [insertCoord_gt hkn x₀ ξ (j := ⟨m.val + 1, by omega⟩) hm_gt]
                convert hm using 2; ext; dsimp only; omega
        have hnotmem : (⟨k, by omega⟩ : Fin (n + 1)) ∉
            (Finset.univ.filter fun m : Fin n ↦ t < ξ m).image
              fun m ↦ if m.val < k then ⟨m.val, by omega⟩ else ⟨m.val + 1, by omega⟩ := by
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
            not_and]
          intro m _ hEq
          have hval := congrArg Fin.val hEq
          by_cases hmk : m.val < k <;> simp [hmk] at hval <;> omega
        have hinj : Set.InjOn
            (fun m : Fin n ↦ if m.val < k then (⟨m.val, by omega⟩ : Fin (n + 1))
              else ⟨m.val + 1, by omega⟩)
            ↑(Finset.univ.filter fun m : Fin n ↦ t < ξ m) := by
          intro m₁ _ m₂ _ hEq
          have hval := congrArg Fin.val hEq
          by_cases hm₁ : m₁.val < k <;> by_cases hm₂ : m₂.val < k <;>
            simp [hm₁, hm₂] at hval <;> ext <;> omega
        rw [phaseIndex_def, phaseIndex_def, hsplit, Finset.card_insert_of_notMem hnotmem,
          Finset.card_image_of_injOn hinj]
      have hidx_le : phaseIndex n ξ t ≤ n := phaseIndex_le n ξ t
      have hki : k ≤ phaseIndex n ξ t := by
        rw [← hidx_x₀]
        exact phaseIndex_antitone ξ htx.le
      rw [hidx, dirichletPhaseFormula_eq_unified p ξ uD hidx_le t,
        dirichletPhaseFormula_eq_unified p' ξ' uD (by omega) t]
      rcases eq_or_lt_of_le hki with heq | hlt
      · rw [← heq, p.insertPhase_u_mid,
          p.insertPhase_a_gt (Nat.lt_succ_self k), Nat.succ_sub_one,
          hUU_gt (k + 1) (Nat.lt_succ_self k) (by omega), Nat.add_sub_cancel,
          hlo_gt (k + 1) (Nat.lt_succ_self k) (by omega), Nat.add_sub_cancel, hup_k1]
        have hr : (phaseUUpper p n uD k - uStar) / (phaseLowerF p ξ k - F₀) = S := hS_right
        rw [hr]
        dsimp only [S, UUk, Lk, Uk]
        linarith [hslope_eq]
      · rw [p.insertPhase_u_gt (by omega), Nat.add_sub_cancel,
          p.insertPhase_a_gt (by omega), Nat.add_sub_cancel,
          hUU_gt _ (by omega) (by omega), Nat.add_sub_cancel,
          hlo_gt _ (by omega) (by omega), Nat.add_sub_cancel,
          hup_gt _ (by omega) (by omega), Nat.add_sub_cancel]

/-! ### Truncated variational potential (`EPanov1.tex` lines 308–315) -/

private def snocR {m : ℕ} (η : Fin m → ℝ) (x : ℝ) : Fin (m + 1) → ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) η x

@[simp]
private lemma snocR_castSucc {m : ℕ} (η : Fin m → ℝ) (x : ℝ) (l : Fin m) :
    snocR η x l.castSucc = η l := by
  simp [snocR]

@[simp]
private lemma snocR_last {m : ℕ} (η : Fin m → ℝ) (x : ℝ) :
    snocR η x (Fin.last m) = x := by
  simp [snocR]

private lemma decreasingPotential_apply (p : StefanParams) (n : ℕ) (ξ : Fin n → ℝ) :
    decreasingPotential p n ξ =
      - ∑ i : Fin n, p.k i.val * (p.u (i.val + 1) - p.u i.val) *
        Real.log (upperF p ξ i - lowerF p ξ i) :=
  rfl

private def truncPot (p : StefanParams) (m : ℕ) (xStar : ℝ) (η : Fin m → ℝ) : ℝ :=
  decreasingPotential p (m + 1) (snocR η xStar) +
    (∑ l : Fin m, p.d (l.val + 1) * (η l) ^ 2) / 4

private lemma snocR_mem_decreasingCone {m : ℕ} {xStar : ℝ} {η : Fin m → ℝ}
    (hη : η ∈ robinCone m xStar) :
    snocR η xStar ∈ decreasingCone (m + 1) := by
  intro a b hab
  have hb_lt := b.isLt
  by_cases hb : b.val < m
  · have ha : a.val < m := lt_trans hab hb
    have ha_eq : snocR η xStar a = η ⟨a.val, ha⟩ := snocR_castSucc η xStar ⟨a.val, ha⟩
    have hb_eq : snocR η xStar b = η ⟨b.val, hb⟩ := snocR_castSucc η xStar ⟨b.val, hb⟩
    rw [ha_eq, hb_eq]
    exact hη.1 (Fin.mk_lt_mk.mpr hab)
  · have hb_eq : b = Fin.last m := Fin.ext (by simp; omega)
    have ha : a.val < m := by omega
    have ha_eq : snocR η xStar a = η ⟨a.val, ha⟩ := snocR_castSucc η xStar ⟨a.val, ha⟩
    rw [hb_eq, snocR_last, ha_eq]
    exact hη.2 ⟨a.val, ha⟩

private lemma snocR_mem_stefanCone {m : ℕ} {xStar : ℝ} (hxStar : 0 < xStar) {η : Fin m → ℝ}
    (hη : η ∈ robinCone m xStar) :
    snocR η xStar ∈ stefanCone (m + 1) := by
  refine ⟨snocR_mem_decreasingCone hη, fun j ↦ ?_⟩
  have hj_lt := j.isLt
  by_cases hj : j.val < m
  · have hj_eq : snocR η xStar j = η ⟨j.val, hj⟩ := snocR_castSucc η xStar ⟨j.val, hj⟩
    rw [hj_eq]
    exact hxStar.trans (hη.2 ⟨j.val, hj⟩)
  · have hj_eq : j = Fin.last m := Fin.ext (by simp; omega)
    rw [hj_eq, snocR_last]
    exact hxStar

private lemma strictConvexOn_truncPot (p : StefanParams) (m : ℕ) (xStar : ℝ) :
    StrictConvexOn ℝ (robinCone m xStar) (truncPot p m xStar) := by
  have h1 : StrictConvexOn ℝ (robinCone m xStar)
      (fun η : Fin m → ℝ ↦ decreasingPotential p (m + 1) (snocR η xStar)) := by
    refine ⟨convex_robinCone m xStar, ?_⟩
    intro η₁ hη₁ η₂ hη₂ hne a b ha hb hab
    have hsnoc_ne : snocR η₁ xStar ≠ snocR η₂ xStar := by
      intro heq
      apply hne
      ext l
      have h := congrFun heq l.castSucc
      simpa using h
    have haff : snocR (a • η₁ + b • η₂) xStar =
        a • snocR η₁ xStar + b • snocR η₂ xStar := by
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp only [snocR_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc xStar = (a + b) * xStar := by rw [hab, one_mul]
          _ = a * xStar + b * xStar := by ring
      · intro l
        simp
    dsimp only
    rw [haff]
    exact (strictConvexOn_decreasingPotential p (m + 1)).2
      (snocR_mem_decreasingCone hη₁) (snocR_mem_decreasingCone hη₂) hsnoc_ne ha hb hab
  let termQ : (Fin m → ℝ) → ℝ := fun η ↦ (∑ l : Fin m, p.d (l.val + 1) * (η l) ^ 2) / 4
  have h2 : ConvexOn ℝ (robinCone m xStar) termQ := by
    have hsum : ConvexOn ℝ (robinCone m xStar) (∑ l : Fin m, fun η : Fin m → ℝ ↦
        (p.d (l.val + 1) / 4) •
          ((fun x : ℝ ↦ x ^ 2) ((LinearMap.proj l : (Fin m → ℝ) →ₗ[ℝ] ℝ) η))) := by
      refine Finset.sum_induction _ (ConvexOn ℝ (robinCone m xStar)) (fun _ _ ha hb ↦ ha.add hb)
        (convexOn_const 0 (convex_robinCone m xStar)) fun l _ ↦ ?_
      refine ConvexOn.smul (div_nonneg (p.d_nonneg (l.val + 1) (by omega)) (by norm_num)) ?_
      exact ((Even.convexOn_pow (by decide : Even 2)).comp_linearMap
        (LinearMap.proj l : (Fin m → ℝ) →ₗ[ℝ] ℝ)).subset
        (Set.subset_univ _) (convex_robinCone m xStar)
    have heq : termQ = ∑ l : Fin m, fun η : Fin m → ℝ ↦
        (p.d (l.val + 1) / 4) •
          ((fun x : ℝ ↦ x ^ 2) ((LinearMap.proj l : (Fin m → ℝ) →ₗ[ℝ] ℝ) η)) := by
      ext η
      dsimp only [termQ]
      rw [Finset.sum_div]
      simp only [Finset.sum_apply, LinearMap.coe_proj, Function.eval, smul_eq_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [heq]; exact hsum
  have htot : truncPot p m xStar =
      (fun η ↦ decreasingPotential p (m + 1) (snocR η xStar)) + termQ := by
    ext η; rfl
  rw [htot]
  exact h1.add_convexOn h2

private lemma hasDerivAt_truncPot_line (p : StefanParams) (m : ℕ) {xStar : ℝ}
    (hxStar : 0 < xStar) {η : Fin m → ℝ} (hη : η ∈ robinCone m xStar) (ζ : Fin m → ℝ) :
    HasDerivAt (fun t : ℝ ↦ truncPot p m xStar (η + t • ζ))
      (∑ j : Fin m, dirichletJumpEqs p (m + 1) (p.u (m + 1)) (snocR η xStar) j.castSucc * ζ j)
      0 := by
  have hrel : (fun t : ℝ ↦ truncPot p m xStar (η + t • ζ)) =
      fun t : ℝ ↦ dirichletPotential p (m + 1) (p.u (m + 1))
        (snocR η xStar + t • snocR ζ 0) - p.d (m + 1) * xStar ^ 2 / 4 := by
    ext t
    have hsnoc : snocR (η + t • ζ) xStar = snocR η xStar + t • snocR ζ 0 := by
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp
      · intro l; simp
    rw [truncPot, hsnoc, dirichletPotential_def, decreasingPotential_apply,
      sub_self, mul_zero, zero_mul, sub_zero]
    have hq : ∑ i : Fin (m + 1), p.d (i.val + 1) * ((snocR η xStar + t • snocR ζ 0) i) ^ 2 =
        (∑ l : Fin m, p.d (l.val + 1) * ((η + t • ζ) l) ^ 2) + p.d (m + 1) * xStar ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      simp
    rw [hq]
    ring
  rw [hrel]
  have hd := (hasDerivAt_dirichletPotential_line p (m + 1) (p.u (m + 1))
    (snocR_mem_stefanCone hxStar hη) (snocR ζ 0)).sub_const (p.d (m + 1) * xStar ^ 2 / 4)
  refine hd.congr_deriv ?_
  rw [Fin.sum_univ_castSucc]
  simp

private lemma unique_truncPot_crit (p : StefanParams) (m : ℕ) {xStar : ℝ}
    (hxStar : 0 < xStar) {η₁ η₂ : Fin m → ℝ}
    (hη₁ : η₁ ∈ robinCone m xStar) (hη₂ : η₂ ∈ robinCone m xStar)
    (hcrit₁ : ∀ j : Fin m,
      dirichletJumpEqs p (m + 1) (p.u (m + 1)) (snocR η₁ xStar) j.castSucc = 0)
    (hcrit₂ : ∀ j : Fin m,
      dirichletJumpEqs p (m + 1) (p.u (m + 1)) (snocR η₂ xStar) j.castSucc = 0) :
    η₁ = η₂ := by
  have hmin_of_crit : ∀ {ξ η : Fin m → ℝ}, ξ ∈ robinCone m xStar →
      (∀ j : Fin m, dirichletJumpEqs p (m + 1) (p.u (m + 1)) (snocR ξ xStar) j.castSucc = 0) →
      η ∈ robinCone m xStar → η ≠ ξ →
      truncPot p m xStar ξ < truncPot p m xStar η := by
    intro ξ η hξ hjump hη hne
    let φ : ℝ → ℝ := fun t ↦ truncPot p m xStar (ξ + t • (η - ξ))
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ξ + t • (η - ξ) ∈ robinCone m xStar := by
      rintro t ⟨ht0, ht1⟩
      have hcomb : ξ + t • (η - ξ) = (1 - t) • ξ + t • η := by
        ext i; simp [smul_eq_mul]; ring
      rw [hcomb]
      exact convex_robinCone m xStar hξ hη (sub_nonneg.mpr ht1) ht0 (by ring)
    have hsc : StrictConvexOn ℝ (Set.Icc 0 1) φ := by
      refine ⟨convex_Icc 0 1, ?_⟩
      rintro t₁ ht₁ t₂ ht₂ ht_ne a b ha hb hab
      have hpt_ne : ξ + t₁ • (η - ξ) ≠ ξ + t₂ • (η - ξ) := by
        intro heq
        have hsmul : (t₁ - t₂) • (η - ξ) = 0 := by
          rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel heq)
        rcases smul_eq_zero.mp hsmul with ht0 | hdiff0
        · exact ht_ne (sub_eq_zero.mp ht0)
        · exact hne (sub_eq_zero.mp hdiff0)
      have harg : ξ + (a • t₁ + b • t₂) • (η - ξ) =
          a • (ξ + t₁ • (η - ξ)) + b • (ξ + t₂ • (η - ξ)) := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        calc ξ i + (a * t₁ + b * t₂) * (η i - ξ i)
            = (a + b) * ξ i + (a * t₁ + b * t₂) * (η i - ξ i) := by rw [hab, one_mul]
          _ = a * (ξ i + t₁ * (η i - ξ i)) + b * (ξ i + t₂ * (η i - ξ i)) := by ring
      dsimp only [φ]
      rw [harg]
      exact (strictConvexOn_truncPot p m xStar).2 (hseg t₁ ht₁) (hseg t₂ ht₂)
        hpt_ne ha hb hab
    have hd0 : HasDerivAt φ 0 0 := by
      have h := hasDerivAt_truncPot_line p m hxStar hξ (η - ξ)
      have hzero : (∑ j : Fin m,
          dirichletJumpEqs p (m + 1) (p.u (m + 1)) (snocR ξ xStar) j.castSucc *
            (η - ξ) j) = 0 := by
        simp [hjump]
      rwa [hzero] at h
    by_contra hle
    push Not at hle
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hhalf_lt : φ (1 / 2) < φ 0 := by
      have hstep := hsc.2 h0_mem ⟨zero_le_one, le_rfl⟩ zero_ne_one
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have harg : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 := by norm_num
      rw [harg] at hstep
      have h0_eq : φ 0 = truncPot p m xStar ξ := by simp [φ]
      have h1_eq : φ 1 = truncPot p m xStar η := by simp [φ]
      simp only [smul_eq_mul, h0_eq, h1_eq] at hstep ⊢
      linarith
    set δ := φ 0 - φ (1 / 2)
    have hδ : 0 < δ := sub_pos.mpr hhalf_lt
    have hslope_le : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ • (φ (0 + s) - φ 0) ≤ -2 * δ := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
      have hconv := hsc.convexOn.2 h0_mem hhalf_mem (by linarith [hs.2] : (0 : ℝ) ≤ 1 - 2 * s)
        (by linarith [hs.1] : (0 : ℝ) ≤ 2 * s) (by ring)
      have harg : (1 - 2 * s) • (0 : ℝ) + (2 * s) • (1 / 2 : ℝ) = s := by
        simp [smul_eq_mul]; ring
      rw [harg] at hconv
      simp only [zero_add, smul_eq_mul] at hconv ⊢
      have hdiff : φ s - φ 0 ≤ s * (-2 * δ) := by dsimp only [δ]; linarith
      calc s⁻¹ * (φ s - φ 0) ≤ s⁻¹ * (s * (-2 * δ)) :=
            mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hs.1.le)
        _ = -2 * δ := by field_simp [hs.1.ne']
    have hcontra : 0 ≤ -2 * δ := le_of_tendsto hd0.tendsto_slope_zero_right hslope_le
    linarith
  by_contra hne
  have h12 := hmin_of_crit hη₁ hcrit₁ hη₂ (Ne.symm hne)
  have h21 := hmin_of_crit hη₂ hcrit₂ hη₁ hne
  linarith

/-! ### Proposition 1.4: Strict monotonicity in Dirichlet boundary data -/

private lemma dirichletSolution_strictMono_of_eq_u (p : StefanParams) {uD₁ uD₂ xStar : ℝ}
    (hu₂ : p.u 0 < uD₂) (hu₁₂ : uD₂ < uD₁) (hxStar_pos : 0 < xStar)
    (hlt_left : ∀ t ∈ Set.Ioo (0 : ℝ) xStar,
      dirichletSolution p uD₂ t < dirichletSolution p uD₁ t)
    (hxStar_eq : dirichletSolution p uD₁ xStar = dirichletSolution p uD₂ xStar)
    (k : ℕ) (hk : 1 ≤ k) (huStar_eq : dirichletSolution p uD₁ xStar = p.u k) :
    False := by
  have hu₁ : p.u 0 < uD₁ := hu₂.trans hu₁₂
  set m := k - 1
  have hk_eq : k = m + 1 := (Nat.sub_add_cancel hk).symm
  have huStar_lt_uD₂ : p.u (m + 1) < uD₂ := by
    calc p.u (m + 1) = dirichletSolution p uD₂ xStar := by rw [← hk_eq, ← huStar_eq, hxStar_eq]
      _ < dirichletSolution p uD₂ 0 := dirichletSolution_strictAnti p hu₂ hxStar_pos
      _ = uD₂ := dirichletSolution_zero p uD₂
  let n₁ := p.dirichletType uD₁
  let n₂ := p.dirichletType uD₂
  let ξ₁ := dirichletMinimizer p n₁ uD₁
  let ξ₂ := dirichletMinimizer p n₂ uD₂
  have hlo₁ : p.u n₁ < uD₁ := p.u_dirichletType_lt hu₁
  have hhi₁ : uD₁ ≤ p.u (n₁ + 1) := p.le_u_dirichletType_succ uD₁
  have hlo₂ : p.u n₂ < uD₂ := p.u_dirichletType_lt hu₂
  have hhi₂ : uD₂ ≤ p.u (n₂ + 1) := p.le_u_dirichletType_succ uD₂
  have hξ₁ : ξ₁ ∈ stefanCone n₁ := dirichletMinimizer_mem_stefanCone p n₁ uD₁
  have hξ₂ : ξ₂ ∈ stefanCone n₂ := dirichletMinimizer_mem_stefanCone p n₂ uD₂
  have hm_lt_n₂ : m < n₂ := by
    have hlt : p.u (m + 1) < p.u (n₂ + 1) := huStar_lt_uD₂.trans_le hhi₂
    exact Nat.lt_of_succ_lt_succ (p.u_strictMono.lt_iff_lt.mp hlt)
  have hm_lt_n₁ : m < n₁ := by
    have hlt : p.u (m + 1) < p.u (n₁ + 1) := huStar_lt_uD₂.trans (hu₁₂.trans_le hhi₁)
    exact Nat.lt_of_succ_lt_succ (p.u_strictMono.lt_iff_lt.mp hlt)
  have hξ₁_m : ξ₁ ⟨m, hm_lt_n₁⟩ = xStar := by
    apply (strictAnti_selfSimilarTemp p hξ₁ hlo₁).injective
    rw [selfSimilarTemp_at_transition p hξ₁.1 uD₁ ⟨m, hm_lt_n₁⟩, ← hk_eq, ← huStar_eq,
      dirichletSolution_def]
  have hξ₂_m : ξ₂ ⟨m, hm_lt_n₂⟩ = xStar := by
    apply (strictAnti_selfSimilarTemp p hξ₂ hlo₂).injective
    rw [selfSimilarTemp_at_transition p hξ₂.1 uD₂ ⟨m, hm_lt_n₂⟩, ← hk_eq, ← huStar_eq,
      hxStar_eq, dirichletSolution_def]
  let η₁ : Fin m → ℝ := fun l ↦ ξ₁ ⟨l.val, Nat.lt_trans l.isLt hm_lt_n₁⟩
  let η₂ : Fin m → ℝ := fun l ↦ ξ₂ ⟨l.val, Nat.lt_trans l.isLt hm_lt_n₂⟩
  have hη₁_cone : η₁ ∈ robinCone m xStar := by
    refine ⟨fun a b hab ↦ hξ₁.1 (Fin.mk_lt_mk.mpr hab), fun l ↦ ?_⟩
    rw [← hξ₁_m]
    exact hξ₁.1 (Fin.mk_lt_mk.mpr l.isLt)
  have hη₂_cone : η₂ ∈ robinCone m xStar := by
    refine ⟨fun a b hab ↦ hξ₂.1 (Fin.mk_lt_mk.mpr hab), fun l ↦ ?_⟩
    rw [← hξ₂_m]
    exact hξ₂.1 (Fin.mk_lt_mk.mpr l.isLt)
  have hsnoc_eq : ∀ (n : ℕ) (ξ : Fin n → ℝ) (hm_n : m < n) (hξm : ξ ⟨m, hm_n⟩ = xStar)
      (j : Fin (m + 1)),
      snocR (fun l : Fin m ↦ ξ ⟨l.val, Nat.lt_trans l.isLt hm_n⟩) xStar j =
        ξ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm_n⟩ := by
    intro n ξ hm_n hξm j
    have hj_lt := j.isLt
    by_cases hj : j.val < m
    · exact snocR_castSucc _ xStar ⟨j.val, hj⟩
    · have hj_eq : j = Fin.last m := Fin.ext (by simp; omega)
      rw [hj_eq, snocR_last]
      exact hξm.symm
  have hcrit_of_min : ∀ (n : ℕ) (uD : ℝ) (ξ : Fin n → ℝ)
      (hm_n : m < n) (hξm : ξ ⟨m, hm_n⟩ = xStar)
      (hjump : ∀ i : Fin n, dirichletJumpEqs p n uD ξ i = 0) (j : Fin m),
      dirichletJumpEqs p (m + 1) (p.u (m + 1))
        (snocR (fun l : Fin m ↦ ξ ⟨l.val, Nat.lt_trans l.isLt hm_n⟩) xStar) j.castSucc = 0 := by
    intro n uD ξ hm_n hξm hjump j
    have hsnoc := hsnoc_eq n ξ hm_n hξm
    rw [dirichletJumpEqs_eq_unified, ← hjump ⟨j.val, Nat.lt_trans j.isLt hm_n⟩,
      dirichletJumpEqs_eq_unified]
    simp only [Fin.val_castSucc, hsnoc j.castSucc]
    have hUU : phaseUUpper p (m + 1) (p.u (m + 1)) (j.val + 1) =
        phaseUUpper p n uD (j.val + 1) := by
      have hj_lt := j.isLt
      simp only [phaseUUpper, show j.val + 1 ≠ m + 1 by omega,
        show j.val + 1 ≠ n by omega, ↓reduceIte]
    have hlo_j1 : phaseLowerF p
        (snocR (fun l : Fin m ↦ ξ ⟨l.val, Nat.lt_trans l.isLt hm_n⟩) xStar) (j.val + 1) =
        phaseLowerF p ξ (j.val + 1) := by
      simp only [phaseLowerF, Nat.succ_lt_succ j.isLt, show j.val + 1 < n by omega, ↓reduceDIte]
      exact congrArg (fun x ↦ stefanF (x / p.a (j.val + 1)))
        (hsnoc ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    have hup_j1 : phaseUpperF p
        (snocR (fun l : Fin m ↦ ξ ⟨l.val, Nat.lt_trans l.isLt hm_n⟩) xStar) (j.val + 1) =
        phaseUpperF p ξ (j.val + 1) := by
      simp only [phaseUpperF, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel,
        show j.val < m + 1 by omega, show j.val < n by omega]
      exact congrArg (fun x ↦ stefanF (x / p.a (j.val + 1))) (hsnoc j.castSucc)
    have hlo_j0 : phaseLowerF p
        (snocR (fun l : Fin m ↦ ξ ⟨l.val, Nat.lt_trans l.isLt hm_n⟩) xStar) j.val =
        phaseLowerF p ξ j.val := by
      simp only [phaseLowerF, show j.val < m + 1 by omega,
        show j.val < n by omega, ↓reduceDIte]
      exact congrArg (fun x ↦ stefanF (x / p.a j.val)) (hsnoc j.castSucc)
    have hup_j0 : phaseUpperF p
        (snocR (fun l : Fin m ↦ ξ ⟨l.val, Nat.lt_trans l.isLt hm_n⟩) xStar) j.val =
        phaseUpperF p ξ j.val := by
      dsimp only [phaseUpperF]
      by_cases hj0 : 0 < j.val
      · simp only [hj0, ↓reduceDIte, show j.val - 1 < m + 1 by omega, show j.val - 1 < n by omega]
        exact congrArg (fun x ↦ stefanF (x / p.a j.val)) (hsnoc ⟨j.val - 1, by omega⟩)
      · simp [hj0]
    rw [hUU, hlo_j1, hup_j1, hlo_j0, hup_j0]
  have hη_eq : η₁ = η₂ :=
    unique_truncPot_crit p m hxStar_pos hη₁_cone hη₂_cone
      (hcrit_of_min n₁ uD₁ ξ₁ hm_lt_n₁ hξ₁_m (dirichletMinimizer_jumpEqs_zero p n₁ hlo₁))
      (hcrit_of_min n₂ uD₂ ξ₂ hm_lt_n₂ hξ₂_m (dirichletMinimizer_jumpEqs_zero p n₂ hlo₂))
  have hξ_prefix : ∀ (l : ℕ) (hl : l ≤ m),
      ξ₁ ⟨l, Nat.lt_of_le_of_lt hl hm_lt_n₁⟩ = ξ₂ ⟨l, Nat.lt_of_le_of_lt hl hm_lt_n₂⟩ := by
    intro l hl
    rcases lt_or_eq_of_le hl with hlt | rfl
    · exact congrFun hη_eq ⟨l, hlt⟩
    · rw [hξ₁_m, hξ₂_m]
  have hjump₁_m : dirichletJumpEqs p n₁ uD₁ ξ₁ ⟨m, hm_lt_n₁⟩ = 0 :=
    dirichletMinimizer_jumpEqs_zero p n₁ hlo₁ ⟨m, hm_lt_n₁⟩
  have hjump₂_m : dirichletJumpEqs p n₂ uD₂ ξ₂ ⟨m, hm_lt_n₂⟩ = 0 :=
    dirichletMinimizer_jumpEqs_zero p n₂ hlo₂ ⟨m, hm_lt_n₂⟩
  rw [dirichletJumpEqs_eq_unified, hξ₁_m] at hjump₁_m
  rw [dirichletJumpEqs_eq_unified, hξ₂_m] at hjump₂_m
  have hup_m_eq : phaseUpperF p ξ₁ m = phaseUpperF p ξ₂ m := by
    dsimp only [phaseUpperF]
    by_cases hm0 : 0 < m
    · simp only [hm0, ↓reduceDIte, show m - 1 < n₁ by omega, show m - 1 < n₂ by omega]
      rw [hξ_prefix (m - 1) (by omega)]
    · simp [hm0]
  have hlo_m_eq : phaseLowerF p ξ₁ m = phaseLowerF p ξ₂ m := by
    simp only [phaseLowerF, hm_lt_n₁, hm_lt_n₂, ↓reduceDIte, hξ₁_m, hξ₂_m]
  have hflux_eq :
      p.k (m + 1) * (phaseUUpper p n₁ uD₁ (m + 1) - p.u (m + 1)) *
        deriv stefanF (xStar / p.a (m + 1)) /
        (p.a (m + 1) * (phaseLowerF p ξ₁ (m + 1) - phaseUpperF p ξ₁ (m + 1))) =
      p.k (m + 1) * (phaseUUpper p n₂ uD₂ (m + 1) - p.u (m + 1)) *
        deriv stefanF (xStar / p.a (m + 1)) /
        (p.a (m + 1) * (phaseLowerF p ξ₂ (m + 1) - phaseUpperF p ξ₂ (m + 1))) := by
    rw [hup_m_eq, hlo_m_eq] at hjump₁_m
    linarith [hjump₁_m, hjump₂_m]
  have hslopes_eq :
      (phaseUUpper p n₁ uD₁ (m + 1) - p.u (m + 1)) /
        (phaseLowerF p ξ₁ (m + 1) - phaseUpperF p ξ₁ (m + 1)) =
      (phaseUUpper p n₂ uD₂ (m + 1) - p.u (m + 1)) /
        (phaseLowerF p ξ₂ (m + 1) - phaseUpperF p ξ₂ (m + 1)) := by
    have hk_ne : p.k (m + 1) ≠ 0 := (p.k_pos (m + 1)).ne'
    have ha_ne : p.a (m + 1) ≠ 0 := (p.a_pos (m + 1)).ne'
    have hd_ne : deriv stefanF (xStar / p.a (m + 1)) ≠ 0 :=
      (deriv_stefanF_pos (xStar / p.a (m + 1))).ne'
    have hmul : ((phaseUUpper p n₁ uD₁ (m + 1) - p.u (m + 1)) /
          (phaseLowerF p ξ₁ (m + 1) - phaseUpperF p ξ₁ (m + 1))) *
          (p.k (m + 1) * deriv stefanF (xStar / p.a (m + 1)) / p.a (m + 1)) =
        ((phaseUUpper p n₂ uD₂ (m + 1) - p.u (m + 1)) /
          (phaseLowerF p ξ₂ (m + 1) - phaseUpperF p ξ₂ (m + 1))) *
          (p.k (m + 1) * deriv stefanF (xStar / p.a (m + 1)) / p.a (m + 1)) := by
      have hr1 : ((phaseUUpper p n₁ uD₁ (m + 1) - p.u (m + 1)) /
            (phaseLowerF p ξ₁ (m + 1) - phaseUpperF p ξ₁ (m + 1))) *
            (p.k (m + 1) * deriv stefanF (xStar / p.a (m + 1)) / p.a (m + 1)) =
          p.k (m + 1) * (phaseUUpper p n₁ uD₁ (m + 1) - p.u (m + 1)) *
            deriv stefanF (xStar / p.a (m + 1)) /
            (p.a (m + 1) * (phaseLowerF p ξ₁ (m + 1) - phaseUpperF p ξ₁ (m + 1))) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
      have hr2 : ((phaseUUpper p n₂ uD₂ (m + 1) - p.u (m + 1)) /
            (phaseLowerF p ξ₂ (m + 1) - phaseUpperF p ξ₂ (m + 1))) *
            (p.k (m + 1) * deriv stefanF (xStar / p.a (m + 1)) / p.a (m + 1)) =
          p.k (m + 1) * (phaseUUpper p n₂ uD₂ (m + 1) - p.u (m + 1)) *
            deriv stefanF (xStar / p.a (m + 1)) /
            (p.a (m + 1) * (phaseLowerF p ξ₂ (m + 1) - phaseUpperF p ξ₂ (m + 1))) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
      rw [hr1, hr2, hflux_eq]
    exact mul_right_cancel₀ (by positivity) hmul
  have hup_m1_eq : phaseUpperF p ξ₁ (m + 1) = phaseUpperF p ξ₂ (m + 1) := by
    simp only [phaseUpperF, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel,
      hm_lt_n₁, hm_lt_n₂, hξ₁_m, hξ₂_m]
  have hform_m1_eq : ∀ t : ℝ,
      dirichletPhaseFormula p n₁ ξ₁ uD₁ (m + 1) t =
        dirichletPhaseFormula p n₂ ξ₂ uD₂ (m + 1) t := by
    intro t
    rw [dirichletPhaseFormula_eq_unified p ξ₁ uD₁ hm_lt_n₁ t,
      dirichletPhaseFormula_eq_unified p ξ₂ uD₂ hm_lt_n₂ t,
      hslopes_eq, hup_m1_eq]
  let b₁ : ℝ := if h : m + 1 < n₁ then ξ₁ ⟨m + 1, h⟩ else 0
  let b₂ : ℝ := if h : m + 1 < n₂ then ξ₂ ⟨m + 1, h⟩ else 0
  have hb₁ : b₁ < xStar := by
    dsimp only [b₁]
    by_cases h : m + 1 < n₁
    · simp only [h, ↓reduceDIte, ← hξ₁_m]
      exact hξ₁.1 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
    · simp only [h, ↓reduceDIte]; exact hxStar_pos
  have hb₂ : b₂ < xStar := by
    dsimp only [b₂]
    by_cases h : m + 1 < n₂
    · simp only [h, ↓reduceDIte, ← hξ₂_m]
      exact hξ₂.1 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
    · simp only [h, ↓reduceDIte]; exact hxStar_pos
  let t₀ := (max 0 (max b₁ b₂) + xStar) / 2
  have hmax_lt : max 0 (max b₁ b₂) < xStar :=
    max_lt hxStar_pos (max_lt hb₁ hb₂)
  have ht₀_gt : max 0 (max b₁ b₂) < t₀ := by dsimp only [t₀]; linarith
  have ht₀_lt : t₀ < xStar := by dsimp only [t₀]; linarith
  have ht₀_pos : 0 < t₀ := (le_max_left 0 _).trans_lt ht₀_gt
  have hsol_t₀ : ∀ (n : ℕ) (uD : ℝ) (ξ : Fin n → ℝ) (hξ : ξ ∈ stefanCone n)
      (hm_n : m < n) (hξm : ξ ⟨m, hm_n⟩ = xStar)
      (hlo_t₀ : ∀ h : m + 1 < n, ξ ⟨m + 1, h⟩ ≤ t₀),
      selfSimilarTemp p n ξ uD t₀ = dirichletPhaseFormula p n ξ uD (m + 1) t₀ := by
    intro n uD ξ hξ hm_n hξm hlo_t₀
    by_cases h : m + 1 < n
    · exact selfSimilarTemp_eq_phase p hξ.1 uD h (hlo_t₀ h) fun _ ↦ by
        simp only [Nat.add_sub_cancel, hξm]; exact ht₀_lt
    · have hn_eq : n = m + 1 := Nat.le_antisymm (Nat.not_lt.mp h) hm_n
      subst hn_eq
      exact selfSimilarTemp_phaseN p hξ.1 uD t₀ fun _ ↦ by
        simp only [Nat.add_sub_cancel, hξm]; exact ht₀_lt
  have hsol₁_t₀ : dirichletSolution p uD₁ t₀ = dirichletPhaseFormula p n₁ ξ₁ uD₁ (m + 1) t₀ := by
    rw [dirichletSolution_def]
    refine hsol_t₀ n₁ uD₁ ξ₁ hξ₁ hm_lt_n₁ hξ₁_m fun h ↦ ?_
    have h1 : b₁ < t₀ := (le_max_left b₁ b₂).trans_lt ((le_max_right 0 _).trans_lt ht₀_gt)
    dsimp only [b₁] at h1; rw [dite_eq_left h] at h1; exact h1.le
  have hsol₂_t₀ : dirichletSolution p uD₂ t₀ = dirichletPhaseFormula p n₂ ξ₂ uD₂ (m + 1) t₀ := by
    rw [dirichletSolution_def]
    refine hsol_t₀ n₂ uD₂ ξ₂ hξ₂ hm_lt_n₂ hξ₂_m fun h ↦ ?_
    have h2 : b₂ < t₀ := (le_max_right b₁ b₂).trans_lt ((le_max_right 0 _).trans_lt ht₀_gt)
    dsimp only [b₂] at h2; rw [dite_eq_left h] at h2; exact h2.le
  have heq_t₀ : dirichletSolution p uD₁ t₀ = dirichletSolution p uD₂ t₀ := by
    rw [hsol₁_t₀, hsol₂_t₀, hform_m1_eq t₀]
  exact not_lt_of_ge heq_t₀.le (hlt_left t₀ ⟨ht₀_pos, ht₀_lt⟩)

/-- The self-similar Dirichlet solution `dirichletSolution p uD x` is strictly increasing with
respect to the boundary temperature `uD > p.u 0` at every `x > 0`. -/
theorem dirichletSolution_strictMono (p : StefanParams) {uD₁ uD₂ : ℝ}
    (hu₂ : p.u 0 < uD₂) (hu₁₂ : uD₂ < uD₁) {x : ℝ} (hx : 0 < x) :
    dirichletSolution p uD₂ x < dirichletSolution p uD₁ x := by
  by_contra hle
  push Not at hle
  have hu₁ : p.u 0 < uD₁ := hu₂.trans hu₁₂
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) x | dirichletSolution p uD₁ t ≤ dirichletSolution p uD₂ t}
  have hS_ne : S.Nonempty := ⟨x, ⟨hx.le, le_rfl⟩, hle⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le (continuous_dirichletSolution p uD₁)
      (continuous_dirichletSolution p uD₂))
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed fun _ h ↦ h.1
  let xStar := sInf S
  have hxStar_mem : xStar ∈ S := hS_comp.sInf_mem hS_ne
  have hxStar_pos : 0 < xStar := by
    rcases eq_or_lt_of_le hxStar_mem.1.1 with h0 | hpos
    · have h0_mem : (0 : ℝ) ∈ S := h0 ▸ hxStar_mem
      have hle0 := h0_mem.2
      rw [dirichletSolution_zero, dirichletSolution_zero] at hle0
      linarith
    · exact hpos
  have hlt_left : ∀ t ∈ Set.Ioo (0 : ℝ) xStar,
      dirichletSolution p uD₂ t < dirichletSolution p uD₁ t := by
    intro t ht
    by_contra hle_t
    push Not at hle_t
    have ht_mem : t ∈ S := ⟨⟨ht.1.le, ht.2.le.trans hxStar_mem.1.2⟩, hle_t⟩
    exact not_lt_of_ge (csInf_le hS_comp.bddBelow ht_mem) ht.2
  let uStar := dirichletSolution p uD₁ xStar
  have huStar_gt : p.u 0 < uStar := u_zero_lt_dirichletSolution p hu₁ xStar
  have huStar_eq : uStar = dirichletSolution p uD₂ xStar := by
    refine le_antisymm hxStar_mem.2 ?_
    have hlim₁ : Tendsto (dirichletSolution p uD₁) (𝓝[<] xStar)
        (𝓝 (dirichletSolution p uD₁ xStar)) :=
      (continuous_dirichletSolution p uD₁).continuousWithinAt
    have hlim₂ : Tendsto (dirichletSolution p uD₂) (𝓝[<] xStar)
        (𝓝 (dirichletSolution p uD₂ xStar)) :=
      (continuous_dirichletSolution p uD₂).continuousWithinAt
    refine le_of_tendsto_of_tendsto hlim₂ hlim₁ ?_
    filter_upwards [Ioo_mem_nhdsLT hxStar_pos] with t ht
    exact (hlt_left t ht).le
  have huStar_lt_uD₂ : uStar < uD₂ := by
    calc uStar = dirichletSolution p uD₂ xStar := huStar_eq
      _ < dirichletSolution p uD₂ 0 := dirichletSolution_strictAnti p hu₂ hxStar_pos
      _ = uD₂ := dirichletSolution_zero p uD₂
  have huStar_lt_uD₁ : uStar < uD₁ := huStar_lt_uD₂.trans hu₁₂
  let k₀ := p.dirichletType uStar
  have hk₀_lo : p.u k₀ < uStar := p.u_dirichletType_lt huStar_gt
  have hk₀_hi : uStar ≤ p.u (k₀ + 1) := p.le_u_dirichletType_succ uStar
  have hex_k : ∃ k : ℕ, p.u k ≤ uStar ∧ uStar < p.u (k + 1) := by
    rcases lt_or_eq_of_le hk₀_hi with hlt | heq
    · exact ⟨k₀, hk₀_lo.le, hlt⟩
    · exact ⟨k₀ + 1, heq.ge, heq ▸ p.u_lt_succ (k₀ + 1)⟩
  obtain ⟨k, hlo, hhi⟩ := hex_k
  rcases eq_or_lt_of_le hlo with heq | hlt
  · have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk_zero : k = 0 := by omega
      rw [hk_zero] at heq
      linarith
    exact dirichletSolution_strictMono_of_eq_u p hu₂ hu₁₂ hxStar_pos hlt_left huStar_eq
      k hk_pos heq.symm
  · let p' := p.insertPhase k uStar hlt hhi
    have hsol₁ : dirichletSolution p' uD₁ = dirichletSolution p uD₁ :=
      dirichletSolution_insertPhase p hlt hhi hu₁ huStar_lt_uD₁
    have hsol₂ : dirichletSolution p' uD₂ = dirichletSolution p uD₂ :=
      dirichletSolution_insertPhase p hlt hhi hu₂ huStar_lt_uD₂
    have hu₂' : p'.u 0 < uD₂ := by
      dsimp only [p']; rw [p.insertPhase_u_le (Nat.zero_le k)]; exact hu₂
    have hlt_left' : ∀ t ∈ Set.Ioo (0 : ℝ) xStar,
        dirichletSolution p' uD₂ t < dirichletSolution p' uD₁ t := by
      intro t ht; rw [hsol₁, hsol₂]; exact hlt_left t ht
    have hxStar_eq' : dirichletSolution p' uD₁ xStar = dirichletSolution p' uD₂ xStar := by
      rw [hsol₁, hsol₂]; exact huStar_eq
    have huStar_eq' : dirichletSolution p' uD₁ xStar = p'.u (k + 1) := by
      rw [hsol₁]; dsimp only [p']; rw [p.insertPhase_u_mid]
    exact dirichletSolution_strictMono_of_eq_u p' hu₂' hu₁₂ hxStar_pos hlt_left' hxStar_eq'
      (k + 1) (Nat.succ_pos k) huStar_eq'

end Papers.arxiv_2608_10732

end
