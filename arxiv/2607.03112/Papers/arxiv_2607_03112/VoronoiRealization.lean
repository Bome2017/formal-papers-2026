module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthijs Ebbens, Jie Lu, Alexander
   Munteanu, "Dimension Reduction for Curves: Simplified and Generalized", arXiv:2607.03112,
   https://arxiv.org/abs/2607.03112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03112.VoronoiTraversals
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Data.Finset.Card

/-!
# Homeomorphism Realization of Discrete Traversals and Distance Equivalence (Section 4.2, Part 2)

This module proves the sharp converse characterization of Proposition 4.1
(`\label{prop:discretetraversal}`, `main.tex:423-446`) and its consequence for discrete Fréchet
and discrete DTW distances:

- `exists_homeo_inducedTraversal_eq_iff`: a discrete traversal `T` equals `inducedTraversal s t h`
  for some orientable homeomorphism `h` if and only if `T.card ≤ m' + m'' - 2` (equivalently, `T`
  contains at least one diagonal step).
- `discreteFrechet_induced_eq` and `discreteDTW_induced_eq`: minimizing any non-negative discrete
  Fréchet (`max`) or discrete `q`-DTW (`sum`) cost over homeomorphism-induced traversals `{T_h}`
  yields the exact same optimum as minimizing over all discrete traversals `T`.

## Main results

* `Papers.arxiv_2607_03112.exists_homeo_inducedTraversal_eq_iff`
* `Papers.arxiv_2607_03112.discreteFrechet_induced_eq`
* `Papers.arxiv_2607_03112.discreteDTW_induced_eq`
-/

public section

open Finset Set

namespace Papers.arxiv_2607_03112

private lemma step_cases {m' m'' : ℕ} {p q : Fin m' × Fin m''} (h : IsTraversalStep p q) :
    (q.1.1 = p.1.1 + 1 ∧ q.2 = p.2) ∨
    (q.1 = p.1 ∧ q.2.1 = p.2.1 + 1) ∨
    (q.1.1 = p.1.1 + 1 ∧ q.2.1 = p.2.1 + 1) := by
  obtain ⟨hne, h1l, h1u, h2l, h2u⟩ := isTraversalStep_iff.1 h
  have h1 : q.1.1 = p.1.1 ∨ q.1.1 = p.1.1 + 1 := by omega
  have h2 : q.2.1 = p.2.1 ∨ q.2.1 = p.2.1 + 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact (hne (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))).elim
  · exact Or.inr (Or.inl ⟨Fin.ext h1, h2⟩)
  · exact Or.inl ⟨h1, Fin.ext h2⟩
  · exact Or.inr (Or.inr ⟨h1, h2⟩)

private lemma strictMono_fin_of_step {n : ℕ} {f : Fin n → unitInterval}
    (hstep : ∀ (r : ℕ) (hr : r + 1 < n),
      (f ⟨r, Nat.lt_of_succ_lt hr⟩ : ℝ) < (f ⟨r + 1, hr⟩ : ℝ)) :
    StrictMono f := by
  intro a b hab
  change (f a : ℝ) < (f b : ℝ)
  have hlt : a.1 < b.1 := hab
  have haux : ∀ (d : ℕ) (hb : a.1 + d + 1 < n),
      (f a : ℝ) < (f ⟨a.1 + d + 1, hb⟩ : ℝ) := by
    intro d
    induction d with
    | zero =>
      intro hb
      exact hstep a.1 hb
    | succ d ih =>
      intro hb
      exact lt_trans (ih (Nat.lt_of_succ_lt hb)) (hstep (a.1 + d + 1) hb)
  have hfin : (⟨a.1 + (b.1 - a.1 - 1) + 1, by omega⟩ : Fin n) = b := by
    ext; dsimp only; omega
  have hres := haux (b.1 - a.1 - 1) (by omega)
  rwa [hfin] at hres

/-- **Sharp Repair of Proposition 4.1, Part 2**:
For any `m', m'' ≥ 2`, strictly increasing endpoint-fixing knots `s, t`, and any discrete traversal
`T` (`IsTraversalSet`), there exists an orientable homeomorphism `h` with
`inducedTraversal s t h = T` **if and only if** `T.card ≤ m' + m'' - 2` (equivalently, `T`
contains at least one diagonal step). -/
theorem exists_homeo_inducedTraversal_eq_iff {m' m'' : ℕ} (hm' : 2 ≤ m') (hm'' : 2 ≤ m'')
    {s : Fin m' → unitInterval} {t : Fin m'' → unitInterval}
    (hs : StrictMono s) (ht : StrictMono t)
    (hs0 : s ⟨0, by omega⟩ = 0) (hs1 : s ⟨m' - 1, by omega⟩ = 1)
    (ht0 : t ⟨0, by omega⟩ = 0) (ht1 : t ⟨m'' - 1, by omega⟩ = 1)
    {T : Finset (Fin m' × Fin m'')}
    (hT : IsTraversalSet (by omega : 0 < m') (by omega : 0 < m'') T) :
    (∃ h : OrientableIntervalHomeo, inducedTraversal s t h = T) ↔ T.card ≤ m' + m'' - 2 := by
  classical
  constructor
  · rintro ⟨h, rfl⟩
    exact card_inducedTraversal_le hm' hm'' hs ht hs0 hs1 ht0 ht1 h
  · intro hcard
    -- Obtain the unique traversal sequence `L` realizing `T`.
    obtain ⟨L, hL, hLT⟩ :=
      (isTraversalSet_iff_exists_seq (by omega : 0 < m') (by omega : 0 < m'') T).1 hT
    have hlen_le : L.length ≤ m' + m'' - 2 := by
      have hc := List.toFinset_card_of_nodup hL.nodup
      rw [hLT] at hc
      omega
    obtain ⟨k₀, hk₀, hdiag1, hdiag2⟩ := hL.length_le_iff_exists_diag.1 hlen_le
    have ⟨hne, hfirst, hlast, hstep⟩ := isTraversalSeq_iff.1 hL
    have hL2 : 2 ≤ L.length := by omega
    -- Bounds on coordinates in the left half `r ≤ k₀` and right half `k₀ < r`.
    have hleft_lt : ∀ (r : Fin L.length), r.1 ≤ k₀ →
        (L[r.1]'r.2).1.1 + 1 < m' ∧ (L[r.1]'r.2).2.1 + 1 < m'' := by
      intro r hr
      have hcoord := hL.coord_le_of_le hr (Nat.lt_of_succ_lt hk₀)
      have h1 : (L[r.1]'r.2).1.1 ≤ (L[k₀]'(Nat.lt_of_succ_lt hk₀)).1.1 := hcoord.1
      have h2 : (L[r.1]'r.2).2.1 ≤ (L[k₀]'(Nat.lt_of_succ_lt hk₀)).2.1 := hcoord.2
      have h3 := (L[k₀ + 1]'hk₀).1.2
      have h4 := (L[k₀ + 1]'hk₀).2.2
      omega
    have hright_pos : ∀ (r : Fin L.length), k₀ < r.1 →
        0 < (L[r.1]'r.2).1.1 ∧ 0 < (L[r.1]'r.2).2.1 := by
      intro r hr
      have hcoord := hL.coord_le_of_le (Nat.succ_le_of_lt hr) r.2
      have h1 : (L[k₀ + 1]'hk₀).1.1 ≤ (L[r.1]'r.2).1.1 := hcoord.1
      have h2 : (L[k₀ + 1]'hk₀).2.1 ≤ (L[r.1]'r.2).2.1 := hcoord.2
      omega
    -- Closed-form knots `x, y : Fin L.length → unitInterval` split at `k₀ → k₀ + 1`.
    let xR (r : Fin L.length) : ℝ :=
      let p := L[r.1]'r.2
      if hr : r.1 ≤ k₀ then
        if _ : 0 < r.1 ∧ (L[r.1 - 1]'(by omega)).1 = p.1 then
          (s p.1 : ℝ) + ((p.2.1 + 1 : ℝ) / ((m'' : ℝ) + 1)) *
            (knotMid s p.1.1 (hleft_lt r hr).1 - (s p.1 : ℝ))
        else
          (s p.1 : ℝ)
      else
        if _ : ∃ hr1 : r.1 + 1 < L.length, (L[r.1 + 1]'hr1).1 = p.1 then
          have hhi : p.1.1 - 1 + 1 < m' := by
            have := (hright_pos r (Nat.lt_of_not_ge hr)).1; have := p.1.2; omega
          knotMid s (p.1.1 - 1) hhi +
            ((p.2.1 + 1 : ℝ) / ((m'' : ℝ) + 1)) *
            ((s p.1 : ℝ) - knotMid s (p.1.1 - 1) hhi)
        else
          (s p.1 : ℝ)
    let yR (r : Fin L.length) : ℝ :=
      let p := L[r.1]'r.2
      if hr : r.1 ≤ k₀ then
        if _ : 0 < r.1 ∧ (L[r.1 - 1]'(by omega)).2 = p.2 then
          (t p.2 : ℝ) + ((p.1.1 + 1 : ℝ) / ((m' : ℝ) + 1)) *
            (knotMid t p.2.1 (hleft_lt r hr).2 - (t p.2 : ℝ))
        else
          (t p.2 : ℝ)
      else
        if _ : ∃ hr1 : r.1 + 1 < L.length, (L[r.1 + 1]'hr1).2 = p.2 then
          have hhi : p.2.1 - 1 + 1 < m'' := by
            have := (hright_pos r (Nat.lt_of_not_ge hr)).2; have := p.2.2; omega
          knotMid t (p.2.1 - 1) hhi +
            ((p.1.1 + 1 : ℝ) / ((m' : ℝ) + 1)) *
            ((t p.2 : ℝ) - knotMid t (p.2.1 - 1) hhi)
        else
          (t p.2 : ℝ)
    -- Every `xR r` lies in `curveVoronoiCell s (L[r].1)` and in the half-cell dictated by `r ≤ k₀`.
    have hx_bounds : ∀ r : Fin L.length,
        (xR r ∈ Set.Icc (0 : ℝ) 1) ∧
        (xR r ∈ curveVoronoiCell s (L[r.1]'r.2).1) ∧
        (∀ hr : r.1 ≤ k₀,
          (s (L[r.1]'r.2).1 : ℝ) ≤ xR r ∧ xR r < knotMid s (L[r.1]'r.2).1.1 (hleft_lt r hr).1) ∧
        (∀ hr : k₀ < r.1,
          knotMid s ((L[r.1]'r.2).1.1 - 1)
            (by have := (hright_pos r hr).1; have := (L[r.1]'r.2).1.2; omega) < xR r ∧
          xR r ≤ (s (L[r.1]'r.2).1 : ℝ)) := by
      intro r
      set p := L[r.1]'r.2
      have hfrac_pos : (0 : ℝ) < ((p.2.1 + 1 : ℝ) / ((m'' : ℝ) + 1)) := by positivity
      have hfrac_lt1 : ((p.2.1 + 1 : ℝ) / ((m'' : ℝ) + 1)) < 1 := by
        rw [div_lt_one (by positivity)]
        have : (p.2.1 : ℝ) < (m'' : ℝ) := Nat.cast_lt.2 p.2.2
        linarith
      by_cases hr : r.1 ≤ k₀
      · have hhi_s : p.1.1 + 1 < m' := (hleft_lt r hr).1
        have hmid_gt : (s p.1 : ℝ) < knotMid s p.1.1 hhi_s := lt_knotMid hs hhi_s
        have hx_int : (s p.1 : ℝ) ≤ xR r ∧ xR r < knotMid s p.1.1 hhi_s := by
          dsimp only [xR]; simp only [hr, ↓reduceDIte]
          split_ifs
          · constructor <;> nlinarith
          · exact ⟨le_rfl, hmid_gt⟩
        have hx_Icc : xR r ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans (s p.1).2.1 hx_int.1,
            le_trans hx_int.2.le (knotMid_mem_Icc s hhi_s).2⟩
        have hx_vor : xR r ∈ curveVoronoiCell s p.1 := by
          rw [mem_curveVoronoiCell_iff_mid hs hx_Icc]
          refine ⟨fun h0 => ?_, fun _ => hx_int.2.le⟩
          have hprev_eq : (⟨p.1.1 - 1 + 1, by omega⟩ : Fin m') = p.1 := by
            ext; dsimp only; omega
          have hlt_prev : knotMid s (p.1.1 - 1) (by omega) < (s p.1 : ℝ) := by
            simpa [hprev_eq] using knotMid_lt hs (i := p.1.1 - 1) (by omega)
          linarith
        exact ⟨hx_Icc, hx_vor, fun _ => hx_int, fun hgt => by omega⟩
      · have hr' : k₀ < r.1 := Nat.lt_of_not_ge hr
        have hpos_s : 0 < p.1.1 := (hright_pos r hr').1
        have hhi_p : p.1.1 - 1 + 1 < m' := by have := p.1.2; omega
        have hprev_eq : (⟨p.1.1 - 1 + 1, hhi_p⟩ : Fin m') = p.1 := by
          ext; dsimp only; omega
        have hmid_lt : knotMid s (p.1.1 - 1) hhi_p < (s p.1 : ℝ) := by
          simpa [hprev_eq] using knotMid_lt hs hhi_p
        have hx_int : knotMid s (p.1.1 - 1) hhi_p < xR r ∧ xR r ≤ (s p.1 : ℝ) := by
          dsimp only [xR]; simp only [hr, ↓reduceDIte]
          split_ifs
          · constructor <;> nlinarith
          · exact ⟨hmid_lt, le_rfl⟩
        have hx_Icc : xR r ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans (knotMid_mem_Icc s hhi_p).1 hx_int.1.le,
            le_trans hx_int.2 (s p.1).2.2⟩
        have hx_vor : xR r ∈ curveVoronoiCell s p.1 := by
          rw [mem_curveVoronoiCell_iff_mid hs hx_Icc]
          refine ⟨fun _ => hx_int.1, fun h1 => ?_⟩
          have hlt_nxt : (s p.1 : ℝ) < knotMid s p.1.1 h1 := lt_knotMid hs h1
          linarith
        exact ⟨hx_Icc, hx_vor, fun hle => by omega, fun _ => hx_int⟩
    -- Symmetrically for `yR r`.
    have hy_bounds : ∀ r : Fin L.length,
        (yR r ∈ Set.Icc (0 : ℝ) 1) ∧
        (yR r ∈ curveVoronoiCell t (L[r.1]'r.2).2) ∧
        (∀ hr : r.1 ≤ k₀,
          (t (L[r.1]'r.2).2 : ℝ) ≤ yR r ∧ yR r < knotMid t (L[r.1]'r.2).2.1 (hleft_lt r hr).2) ∧
        (∀ hr : k₀ < r.1,
          knotMid t ((L[r.1]'r.2).2.1 - 1)
            (by have := (hright_pos r hr).2; have := (L[r.1]'r.2).2.2; omega) < yR r ∧
          yR r ≤ (t (L[r.1]'r.2).2 : ℝ)) := by
      intro r
      set p := L[r.1]'r.2
      have hfrac_pos : (0 : ℝ) < ((p.1.1 + 1 : ℝ) / ((m' : ℝ) + 1)) := by positivity
      have hfrac_lt1 : ((p.1.1 + 1 : ℝ) / ((m' : ℝ) + 1)) < 1 := by
        rw [div_lt_one (by positivity)]
        have : (p.1.1 : ℝ) < (m' : ℝ) := Nat.cast_lt.2 p.1.2
        linarith
      by_cases hr : r.1 ≤ k₀
      · have hhi_t : p.2.1 + 1 < m'' := (hleft_lt r hr).2
        have hmid_gt : (t p.2 : ℝ) < knotMid t p.2.1 hhi_t := lt_knotMid ht hhi_t
        have hy_int : (t p.2 : ℝ) ≤ yR r ∧ yR r < knotMid t p.2.1 hhi_t := by
          dsimp only [yR]; simp only [hr, ↓reduceDIte]
          split_ifs
          · constructor <;> nlinarith
          · exact ⟨le_rfl, hmid_gt⟩
        have hy_Icc : yR r ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans (t p.2).2.1 hy_int.1,
            le_trans hy_int.2.le (knotMid_mem_Icc t hhi_t).2⟩
        have hy_vor : yR r ∈ curveVoronoiCell t p.2 := by
          rw [mem_curveVoronoiCell_iff_mid ht hy_Icc]
          refine ⟨fun h0 => ?_, fun _ => hy_int.2.le⟩
          have hprev_eq : (⟨p.2.1 - 1 + 1, by omega⟩ : Fin m'') = p.2 := by
            ext; dsimp only; omega
          have hlt_prev : knotMid t (p.2.1 - 1) (by omega) < (t p.2 : ℝ) := by
            simpa [hprev_eq] using knotMid_lt ht (i := p.2.1 - 1) (by omega)
          linarith
        exact ⟨hy_Icc, hy_vor, fun _ => hy_int, fun hgt => by omega⟩
      · have hr' : k₀ < r.1 := Nat.lt_of_not_ge hr
        have hpos_t : 0 < p.2.1 := (hright_pos r hr').2
        have hhi_p : p.2.1 - 1 + 1 < m'' := by have := p.2.2; omega
        have hprev_eq : (⟨p.2.1 - 1 + 1, hhi_p⟩ : Fin m'') = p.2 := by
          ext; dsimp only; omega
        have hmid_lt : knotMid t (p.2.1 - 1) hhi_p < (t p.2 : ℝ) := by
          simpa [hprev_eq] using knotMid_lt ht hhi_p
        have hy_int : knotMid t (p.2.1 - 1) hhi_p < yR r ∧ yR r ≤ (t p.2 : ℝ) := by
          dsimp only [yR]; simp only [hr, ↓reduceDIte]
          split_ifs
          · constructor <;> nlinarith
          · exact ⟨hmid_lt, le_rfl⟩
        have hy_Icc : yR r ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans (knotMid_mem_Icc t hhi_p).1 hy_int.1.le,
            le_trans hy_int.2 (t p.2).2.2⟩
        have hy_vor : yR r ∈ curveVoronoiCell t p.2 := by
          rw [mem_curveVoronoiCell_iff_mid ht hy_Icc]
          refine ⟨fun _ => hy_int.1, fun h1 => ?_⟩
          have hlt_nxt : (t p.2 : ℝ) < knotMid t p.2.1 h1 := lt_knotMid ht h1
          linarith
        exact ⟨hy_Icc, hy_vor, fun hle => by omega, fun _ => hy_int⟩
    -- Build `x, y : Fin L.length → unitInterval`.
    let x : Fin L.length → unitInterval := fun r => ⟨xR r, (hx_bounds r).1⟩
    let y : Fin L.length → unitInterval := fun r => ⟨yR r, (hy_bounds r).1⟩
    -- Prove `StrictMono x` by checking adjacent steps `r → r + 1`.
    have hx_step : ∀ (r : ℕ) (hr : r + 1 < L.length),
        xR ⟨r, Nat.lt_of_succ_lt hr⟩ < xR ⟨r + 1, hr⟩ := by
      intro r hr
      let r0 : Fin L.length := ⟨r, Nat.lt_of_succ_lt hr⟩
      let r1 : Fin L.length := ⟨r + 1, hr⟩
      have hst := step_cases (hstep r hr)
      by_cases hle1 : r + 1 ≤ k₀
      · have hle0 : r ≤ k₀ := by omega
        rcases hst with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
        · have hlo := ((hx_bounds r0).2.2.1 hle0).2
          have hhi := ((hx_bounds r1).2.2.1 hle1).1
          have hpeq : (⟨(L[r]'(Nat.lt_of_succ_lt hr)).1.1 + 1, (hleft_lt r0 hle0).1⟩ : Fin m') =
              (L[r + 1]'hr).1 := Fin.ext h1.symm
          have hmid_lt : knotMid s (L[r]'(Nat.lt_of_succ_lt hr)).1.1 (hleft_lt r0 hle0).1 <
              (s (L[r + 1]'hr).1 : ℝ) := by
            simpa [r0, hpeq] using knotMid_lt hs (hleft_lt r0 hle0).1
          linarith
        · have hmid_gt : (s (L[r]'(Nat.lt_of_succ_lt hr)).1 : ℝ) <
              knotMid s (L[r]'(Nat.lt_of_succ_lt hr)).1.1 (hleft_lt r0 hle0).1 :=
            lt_knotMid hs (hleft_lt r0 hle0).1
          have hcond1 : 0 < r + 1 ∧ (L[(r + 1) - 1]'(by omega)).1 = (L[r + 1]'hr).1 :=
            ⟨Nat.succ_pos r, h1.symm⟩
          have hx1_eq : xR r1 = (s (L[r]'(Nat.lt_of_succ_lt hr)).1 : ℝ) +
              (((L[r]'(Nat.lt_of_succ_lt hr)).2.1 + 1 + 1 : ℝ) / ((m'' : ℝ) + 1)) *
                (knotMid s (L[r]'(Nat.lt_of_succ_lt hr)).1.1 (hleft_lt r0 hle0).1 -
                  (s (L[r]'(Nat.lt_of_succ_lt hr)).1 : ℝ)) := by
            dsimp only [xR, r1]
            rw [dite_eq_left_of_eq_true (eq_true hle1), dite_eq_left_of_eq_true (eq_true hcond1)]
            have heq1 : (L[r + 1]'hr).1 = (L[r]'(Nat.lt_of_succ_lt hr)).1 := h1
            have heq2 : ((L[r + 1]'hr).2.1 : ℝ) = ((L[r]'(Nat.lt_of_succ_lt hr)).2.1 : ℝ) + 1 := by
              exact_mod_cast h2
            have hmc : knotMid s (L[r + 1]'hr).1.1 (hleft_lt r1 hle1).1 =
                knotMid s (L[r]'(Nat.lt_of_succ_lt hr)).1.1 (hleft_lt r0 hle0).1 :=
              knotMid_congr s _ _ (congrArg Fin.val heq1)
            rw [hmc, heq1, heq2]
          rw [hx1_eq]
          dsimp only [xR, r0]
          simp only [hle0, ↓reduceDIte]
          split_ifs
          · have hfrac : (((L[r]'(Nat.lt_of_succ_lt hr)).2.1 + 1 : ℝ) / ((m'' : ℝ) + 1)) <
                (((L[r]'(Nat.lt_of_succ_lt hr)).2.1 + 1 + 1 : ℝ) / ((m'' : ℝ) + 1)) :=
              div_lt_div_of_pos_right (by linarith) (by positivity)
            nlinarith
          · have hfrac : (0 : ℝ) <
                (((L[r]'(Nat.lt_of_succ_lt hr)).2.1 + 1 + 1 : ℝ) / ((m'' : ℝ) + 1)) := by
              positivity
            nlinarith
        · have hlo := ((hx_bounds r0).2.2.1 hle0).2
          have hhi := ((hx_bounds r1).2.2.1 hle1).1
          have hpeq : (⟨(L[r]'(Nat.lt_of_succ_lt hr)).1.1 + 1, (hleft_lt r0 hle0).1⟩ : Fin m') =
              (L[r + 1]'hr).1 := Fin.ext h1.symm
          have hmid_lt : knotMid s (L[r]'(Nat.lt_of_succ_lt hr)).1.1 (hleft_lt r0 hle0).1 <
              (s (L[r + 1]'hr).1 : ℝ) := by
            simpa [r0, hpeq] using knotMid_lt hs (hleft_lt r0 hle0).1
          linarith
      · by_cases heq0 : r = k₀
        · subst heq0
          have hlo := ((hx_bounds r0).2.2.1 le_rfl).2
          have hhi := ((hx_bounds r1).2.2.2 (Nat.lt_succ_self r)).1
          have hmid_eq : knotMid s (L[r]'(Nat.lt_of_succ_lt hr)).1.1 (hleft_lt r0 le_rfl).1 =
              knotMid s ((L[r + 1]'hr).1.1 - 1)
                (by have := (hright_pos r1 (Nat.lt_succ_self r)).1;
                    have := (L[r + 1]'hr).1.2; omega) :=
            knotMid_congr s _ _ (by omega)
          linarith
        · have hgt0 : k₀ < r := by omega
          have hgt1 : k₀ < r + 1 := by omega
          have hnot0 : ¬ r ≤ k₀ := by omega
          have hnot1 : ¬ r + 1 ≤ k₀ := by omega
          rcases hst with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
          · have hlo := ((hx_bounds r0).2.2.2 hgt0).2
            have hhi := ((hx_bounds r1).2.2.2 hgt1).1
            have hhi_i : (L[r]'(Nat.lt_of_succ_lt hr)).1.1 + 1 < m' := by
              have := (L[r + 1]'hr).1.2; omega
            have hmc : knotMid s ((L[r + 1]'hr).1.1 - 1)
                (by have := (hright_pos r1 hgt1).1; have := (L[r + 1]'hr).1.2; omega) =
                knotMid s (L[r]'(Nat.lt_of_succ_lt hr)).1.1 hhi_i :=
              knotMid_congr s _ _ (by omega)
            have hmid_gt : (s (L[r]'(Nat.lt_of_succ_lt hr)).1 : ℝ) <
                knotMid s (L[r]'(Nat.lt_of_succ_lt hr)).1.1 hhi_i :=
              lt_knotMid hs hhi_i
            linarith
          · have hpos_i : 0 < (L[r]'(Nat.lt_of_succ_lt hr)).1.1 := (hright_pos r0 hgt0).1
            have hhi_p : (L[r]'(Nat.lt_of_succ_lt hr)).1.1 - 1 + 1 < m' := by
              have := (L[r]'(Nat.lt_of_succ_lt hr)).1.2; omega
            have hprev_eq : (⟨(L[r]'(Nat.lt_of_succ_lt hr)).1.1 - 1 + 1, hhi_p⟩ : Fin m') =
                (L[r]'(Nat.lt_of_succ_lt hr)).1 := by ext; dsimp only; omega
            have hmid_lt : knotMid s ((L[r]'(Nat.lt_of_succ_lt hr)).1.1 - 1) hhi_p <
                (s (L[r]'(Nat.lt_of_succ_lt hr)).1 : ℝ) := by
              simpa [hprev_eq] using knotMid_lt hs hhi_p
            have hcond0 : ∃ hr1 : r + 1 < L.length,
                (L[r + 1]'hr1).1 = (L[r]'(Nat.lt_of_succ_lt hr)).1 := ⟨hr, h1⟩
            have hx0_eq : xR r0 =
                knotMid s ((L[r]'(Nat.lt_of_succ_lt hr)).1.1 - 1) hhi_p +
                (((L[r]'(Nat.lt_of_succ_lt hr)).2.1 + 1 : ℝ) / ((m'' : ℝ) + 1)) *
                  ((s (L[r]'(Nat.lt_of_succ_lt hr)).1 : ℝ) -
                    knotMid s ((L[r]'(Nat.lt_of_succ_lt hr)).1.1 - 1) hhi_p) := by
              dsimp only [xR, r0]
              simp only [hnot0, hcond0, ↓reduceDIte]
            rw [hx0_eq]
            dsimp only [xR, r1]
            simp only [hnot1, ↓reduceDIte]
            split_ifs
            · have heq1 : (L[r + 1]'hr).1 = (L[r]'(Nat.lt_of_succ_lt hr)).1 := h1
              have heq2 : ((L[r + 1]'hr).2.1 : ℝ) =
                  ((L[r]'(Nat.lt_of_succ_lt hr)).2.1 : ℝ) + 1 := by exact_mod_cast h2
              simp only [heq1, heq2]
              have hfrac : (((L[r]'(Nat.lt_of_succ_lt hr)).2.1 + 1 : ℝ) / ((m'' : ℝ) + 1)) <
                  (((L[r]'(Nat.lt_of_succ_lt hr)).2.1 + 1 + 1 : ℝ) / ((m'' : ℝ) + 1)) :=
                div_lt_div_of_pos_right (by linarith) (by positivity)
              nlinarith
            · have heq1 : (L[r + 1]'hr).1 = (L[r]'(Nat.lt_of_succ_lt hr)).1 := h1
              rw [heq1]
              have hfrac_lt1 :
                  (((L[r]'(Nat.lt_of_succ_lt hr)).2.1 + 1 : ℝ) / ((m'' : ℝ) + 1)) < 1 := by
                rw [div_lt_one (by positivity)]
                have : ((L[r]'(Nat.lt_of_succ_lt hr)).2.1 : ℝ) < (m'' : ℝ) :=
                  Nat.cast_lt.2 (L[r]'(Nat.lt_of_succ_lt hr)).2.2
                linarith
              nlinarith
          · have hlo := ((hx_bounds r0).2.2.2 hgt0).2
            have hhi := ((hx_bounds r1).2.2.2 hgt1).1
            have hhi_i : (L[r]'(Nat.lt_of_succ_lt hr)).1.1 + 1 < m' := by
              have := (L[r + 1]'hr).1.2; omega
            have hmc : knotMid s ((L[r + 1]'hr).1.1 - 1)
                (by have := (hright_pos r1 hgt1).1; have := (L[r + 1]'hr).1.2; omega) =
                knotMid s (L[r]'(Nat.lt_of_succ_lt hr)).1.1 hhi_i :=
              knotMid_congr s _ _ (by omega)
            have hmid_gt : (s (L[r]'(Nat.lt_of_succ_lt hr)).1 : ℝ) <
                knotMid s (L[r]'(Nat.lt_of_succ_lt hr)).1.1 hhi_i :=
              lt_knotMid hs hhi_i
            linarith
    -- Symmetrically prove `yR r < yR (r + 1)`.
    have hy_step : ∀ (r : ℕ) (hr : r + 1 < L.length),
        yR ⟨r, Nat.lt_of_succ_lt hr⟩ < yR ⟨r + 1, hr⟩ := by
      intro r hr
      let r0 : Fin L.length := ⟨r, Nat.lt_of_succ_lt hr⟩
      let r1 : Fin L.length := ⟨r + 1, hr⟩
      have hst := step_cases (hstep r hr)
      by_cases hle1 : r + 1 ≤ k₀
      · have hle0 : r ≤ k₀ := by omega
        rcases hst with ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · have hmid_gt : (t (L[r]'(Nat.lt_of_succ_lt hr)).2 : ℝ) <
              knotMid t (L[r]'(Nat.lt_of_succ_lt hr)).2.1 (hleft_lt r0 hle0).2 :=
            lt_knotMid ht (hleft_lt r0 hle0).2
          have hcond1 : 0 < r + 1 ∧ (L[(r + 1) - 1]'(by omega)).2 = (L[r + 1]'hr).2 :=
            ⟨Nat.succ_pos r, h2.symm⟩
          have hy1_eq : yR r1 = (t (L[r]'(Nat.lt_of_succ_lt hr)).2 : ℝ) +
              (((L[r]'(Nat.lt_of_succ_lt hr)).1.1 + 1 + 1 : ℝ) / ((m' : ℝ) + 1)) *
                (knotMid t (L[r]'(Nat.lt_of_succ_lt hr)).2.1 (hleft_lt r0 hle0).2 -
                  (t (L[r]'(Nat.lt_of_succ_lt hr)).2 : ℝ)) := by
            dsimp only [yR, r1]
            rw [dite_eq_left_of_eq_true (eq_true hle1), dite_eq_left_of_eq_true (eq_true hcond1)]
            have heq2 : (L[r + 1]'hr).2 = (L[r]'(Nat.lt_of_succ_lt hr)).2 := h2
            have heq1 : ((L[r + 1]'hr).1.1 : ℝ) = ((L[r]'(Nat.lt_of_succ_lt hr)).1.1 : ℝ) + 1 := by
              exact_mod_cast h1
            have hmc : knotMid t (L[r + 1]'hr).2.1 (hleft_lt r1 hle1).2 =
                knotMid t (L[r]'(Nat.lt_of_succ_lt hr)).2.1 (hleft_lt r0 hle0).2 :=
              knotMid_congr t _ _ (congrArg Fin.val heq2)
            rw [hmc, heq2, heq1]
          rw [hy1_eq]
          dsimp only [yR, r0]
          simp only [hle0, ↓reduceDIte]
          split_ifs
          · have hfrac : (((L[r]'(Nat.lt_of_succ_lt hr)).1.1 + 1 : ℝ) / ((m' : ℝ) + 1)) <
                (((L[r]'(Nat.lt_of_succ_lt hr)).1.1 + 1 + 1 : ℝ) / ((m' : ℝ) + 1)) :=
              div_lt_div_of_pos_right (by linarith) (by positivity)
            nlinarith
          · have hfrac : (0 : ℝ) <
                (((L[r]'(Nat.lt_of_succ_lt hr)).1.1 + 1 + 1 : ℝ) / ((m' : ℝ) + 1)) := by
              positivity
            nlinarith
        · have hlo := ((hy_bounds r0).2.2.1 hle0).2
          have hhi := ((hy_bounds r1).2.2.1 hle1).1
          have hpeq : (⟨(L[r]'(Nat.lt_of_succ_lt hr)).2.1 + 1, (hleft_lt r0 hle0).2⟩ : Fin m'') =
              (L[r + 1]'hr).2 := Fin.ext h2.symm
          have hmid_lt : knotMid t (L[r]'(Nat.lt_of_succ_lt hr)).2.1 (hleft_lt r0 hle0).2 <
              (t (L[r + 1]'hr).2 : ℝ) := by
            simpa [r0, hpeq] using knotMid_lt ht (hleft_lt r0 hle0).2
          linarith
        · have hlo := ((hy_bounds r0).2.2.1 hle0).2
          have hhi := ((hy_bounds r1).2.2.1 hle1).1
          have hpeq : (⟨(L[r]'(Nat.lt_of_succ_lt hr)).2.1 + 1, (hleft_lt r0 hle0).2⟩ : Fin m'') =
              (L[r + 1]'hr).2 := Fin.ext h2.symm
          have hmid_lt : knotMid t (L[r]'(Nat.lt_of_succ_lt hr)).2.1 (hleft_lt r0 hle0).2 <
              (t (L[r + 1]'hr).2 : ℝ) := by
            simpa [r0, hpeq] using knotMid_lt ht (hleft_lt r0 hle0).2
          linarith
      · by_cases heq0 : r = k₀
        · subst heq0
          have hlo := ((hy_bounds r0).2.2.1 le_rfl).2
          have hhi := ((hy_bounds r1).2.2.2 (Nat.lt_succ_self r)).1
          have hmid_eq : knotMid t (L[r]'(Nat.lt_of_succ_lt hr)).2.1 (hleft_lt r0 le_rfl).2 =
              knotMid t ((L[r + 1]'hr).2.1 - 1)
                (by have := (hright_pos r1 (Nat.lt_succ_self r)).2;
                    have := (L[r + 1]'hr).2.2; omega) :=
            knotMid_congr t _ _ (by omega)
          linarith
        · have hgt0 : k₀ < r := by omega
          have hgt1 : k₀ < r + 1 := by omega
          have hnot0 : ¬ r ≤ k₀ := by omega
          have hnot1 : ¬ r + 1 ≤ k₀ := by omega
          rcases hst with ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
          · have hpos_j : 0 < (L[r]'(Nat.lt_of_succ_lt hr)).2.1 := (hright_pos r0 hgt0).2
            have hhi_p : (L[r]'(Nat.lt_of_succ_lt hr)).2.1 - 1 + 1 < m'' := by
              have := (L[r]'(Nat.lt_of_succ_lt hr)).2.2; omega
            have hprev_eq : (⟨(L[r]'(Nat.lt_of_succ_lt hr)).2.1 - 1 + 1, hhi_p⟩ : Fin m'') =
                (L[r]'(Nat.lt_of_succ_lt hr)).2 := by ext; dsimp only; omega
            have hmid_lt : knotMid t ((L[r]'(Nat.lt_of_succ_lt hr)).2.1 - 1) hhi_p <
                (t (L[r]'(Nat.lt_of_succ_lt hr)).2 : ℝ) := by
              simpa [hprev_eq] using knotMid_lt ht hhi_p
            have hcond0 : ∃ hr1 : r + 1 < L.length,
                (L[r + 1]'hr1).2 = (L[r]'(Nat.lt_of_succ_lt hr)).2 := ⟨hr, h2⟩
            have hy0_eq : yR r0 =
                knotMid t ((L[r]'(Nat.lt_of_succ_lt hr)).2.1 - 1) hhi_p +
                (((L[r]'(Nat.lt_of_succ_lt hr)).1.1 + 1 : ℝ) / ((m' : ℝ) + 1)) *
                  ((t (L[r]'(Nat.lt_of_succ_lt hr)).2 : ℝ) -
                    knotMid t ((L[r]'(Nat.lt_of_succ_lt hr)).2.1 - 1) hhi_p) := by
              dsimp only [yR, r0]
              simp only [hnot0, hcond0, ↓reduceDIte]
            rw [hy0_eq]
            dsimp only [yR, r1]
            simp only [hnot1, ↓reduceDIte]
            split_ifs
            · have heq2 : (L[r + 1]'hr).2 = (L[r]'(Nat.lt_of_succ_lt hr)).2 := h2
              have heq1 : ((L[r + 1]'hr).1.1 : ℝ) =
                  ((L[r]'(Nat.lt_of_succ_lt hr)).1.1 : ℝ) + 1 := by exact_mod_cast h1
              simp only [heq2, heq1]
              have hfrac : (((L[r]'(Nat.lt_of_succ_lt hr)).1.1 + 1 : ℝ) / ((m' : ℝ) + 1)) <
                  (((L[r]'(Nat.lt_of_succ_lt hr)).1.1 + 1 + 1 : ℝ) / ((m' : ℝ) + 1)) :=
                div_lt_div_of_pos_right (by linarith) (by positivity)
              nlinarith
            · have heq2 : (L[r + 1]'hr).2 = (L[r]'(Nat.lt_of_succ_lt hr)).2 := h2
              rw [heq2]
              have hfrac_lt1 :
                  (((L[r]'(Nat.lt_of_succ_lt hr)).1.1 + 1 : ℝ) / ((m' : ℝ) + 1)) < 1 := by
                rw [div_lt_one (by positivity)]
                have : ((L[r]'(Nat.lt_of_succ_lt hr)).1.1 : ℝ) < (m' : ℝ) :=
                  Nat.cast_lt.2 (L[r]'(Nat.lt_of_succ_lt hr)).1.2
                linarith
              nlinarith
          · have hlo := ((hy_bounds r0).2.2.2 hgt0).2
            have hhi := ((hy_bounds r1).2.2.2 hgt1).1
            have hhi_j : (L[r]'(Nat.lt_of_succ_lt hr)).2.1 + 1 < m'' := by
              have := (L[r + 1]'hr).2.2; omega
            have hmc : knotMid t ((L[r + 1]'hr).2.1 - 1)
                (by have := (hright_pos r1 hgt1).2; have := (L[r + 1]'hr).2.2; omega) =
                knotMid t (L[r]'(Nat.lt_of_succ_lt hr)).2.1 hhi_j :=
              knotMid_congr t _ _ (by omega)
            have hmid_gt : (t (L[r]'(Nat.lt_of_succ_lt hr)).2 : ℝ) <
                knotMid t (L[r]'(Nat.lt_of_succ_lt hr)).2.1 hhi_j :=
              lt_knotMid ht hhi_j
            linarith
          · have hlo := ((hy_bounds r0).2.2.2 hgt0).2
            have hhi := ((hy_bounds r1).2.2.2 hgt1).1
            have hhi_j : (L[r]'(Nat.lt_of_succ_lt hr)).2.1 + 1 < m'' := by
              have := (L[r + 1]'hr).2.2; omega
            have hmc : knotMid t ((L[r + 1]'hr).2.1 - 1)
                (by have := (hright_pos r1 hgt1).2; have := (L[r + 1]'hr).2.2; omega) =
                knotMid t (L[r]'(Nat.lt_of_succ_lt hr)).2.1 hhi_j :=
              knotMid_congr t _ _ (by omega)
            have hmid_gt : (t (L[r]'(Nat.lt_of_succ_lt hr)).2 : ℝ) <
                knotMid t (L[r]'(Nat.lt_of_succ_lt hr)).2.1 hhi_j :=
              lt_knotMid ht hhi_j
            linarith
    have hx_mono : StrictMono x := strictMono_fin_of_step hx_step
    have hy_mono : StrictMono y := strictMono_fin_of_step hy_step
    have hx0 : x ⟨0, by omega⟩ = 0 := by
      apply Subtype.ext
      change xR ⟨0, by omega⟩ = (0 : unitInterval)
      have h0le : 0 ≤ k₀ := Nat.zero_le k₀
      have hnot0 : ¬ (0 < 0 ∧ (L[0 - 1]'(by omega)).1 = (L[0]'hne).1) := by omega
      dsimp only [xR]
      rw [dite_eq_left_of_eq_true (eq_true h0le),
        dite_eq_right_of_eq_false (eq_false hnot0), hfirst]
      exact congrArg Subtype.val hs0
    have hy0 : y ⟨0, by omega⟩ = 0 := by
      apply Subtype.ext
      change yR ⟨0, by omega⟩ = (0 : unitInterval)
      have h0le : 0 ≤ k₀ := Nat.zero_le k₀
      have hnot0 : ¬ (0 < 0 ∧ (L[0 - 1]'(by omega)).2 = (L[0]'hne).2) := by omega
      dsimp only [yR]
      rw [dite_eq_left_of_eq_true (eq_true h0le),
        dite_eq_right_of_eq_false (eq_false hnot0), hfirst]
      exact congrArg Subtype.val ht0
    have hx1 : x ⟨L.length - 1, by omega⟩ = 1 := by
      apply Subtype.ext
      change xR ⟨L.length - 1, by omega⟩ = (1 : unitInterval)
      have hnotle : ¬ (L.length - 1 ≤ k₀) := by omega
      have hnotex : ¬ ∃ hr1 : L.length - 1 + 1 < L.length,
          (L[L.length - 1 + 1]'hr1).1 = (L[L.length - 1]'(by omega)).1 := by
        rintro ⟨hr1, _⟩; omega
      dsimp only [xR]
      rw [dite_eq_right_of_eq_false (eq_false hnotle),
        dite_eq_right_of_eq_false (eq_false hnotex), hlast]
      exact congrArg Subtype.val hs1
    have hy1 : y ⟨L.length - 1, by omega⟩ = 1 := by
      apply Subtype.ext
      change yR ⟨L.length - 1, by omega⟩ = (1 : unitInterval)
      have hnotle : ¬ (L.length - 1 ≤ k₀) := by omega
      have hnotex : ¬ ∃ hr1 : L.length - 1 + 1 < L.length,
          (L[L.length - 1 + 1]'hr1).2 = (L[L.length - 1]'(by omega)).2 := by
        rintro ⟨hr1, _⟩; omega
      dsimp only [yR]
      rw [dite_eq_right_of_eq_false (eq_false hnotle),
        dite_eq_right_of_eq_false (eq_false hnotex), hlast]
      exact congrArg Subtype.val ht1
    -- Construct the homeomorphism `h` interpolating `(x r, y r)`.
    let h := OrientableIntervalHomeo.ofKnots hL2 x y hx_mono hy_mono hx0 hx1 hy0 hy1
    have hh_apply : ∀ r : Fin L.length, h.toHomeomorph (x r) = y r :=
      OrientableIntervalHomeo.ofKnots_apply hL2 x y hx_mono hy_mono hx0 hx1 hy0 hy1
    refine ⟨h, ?_⟩
    -- Verify `inducedTraversal s t h = T`.
    ext ⟨i, j⟩
    rw [mem_inducedTraversal_iff, ← hLT, List.mem_toFinset]
    -- Every `s i'` equals `x r` for some `r` with `L[r].1 = i'`, and similarly for `t j'`.
    have hcover_i : ∀ i' : Fin m', ∃ r : Fin L.length, (L[r.1]'r.2).1 = i' ∧ x r = s i' := by
      intro i'
      have hexists : ∃ r : Fin L.length, (L[r.1]'r.2).1 = i' := by
        let S := (Finset.univ : Finset (Fin L.length)).filter fun r => (L[r.1]'r.2).1 ≤ i'
        have h0 : ⟨0, hne⟩ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          rw [hfirst]; exact Nat.zero_le _⟩
        set r := S.max' ⟨⟨0, hne⟩, h0⟩
        have hr_le : (L[r.1]'r.2).1 ≤ i' := (Finset.mem_filter.1 (Finset.max'_mem S _)).2
        rcases eq_or_lt_of_le hr_le with heq | hlt
        · exact ⟨r, heq⟩
        · exfalso
          have hr_ne : r.1 ≠ L.length - 1 := by
            intro hEq
            have : (L[r.1]'r.2).1 = (L[L.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).1 := by
              congr 2
            rw [this, hlast] at hlt
            have := i'.2
            change m' - 1 < i'.1 at hlt
            omega
          have hr1 : r.1 + 1 < L.length := by omega
          have hst := isTraversalStep_iff.1 (hstep r.1 hr1)
          have hle1 : (L[r.1 + 1]'hr1).1 ≤ i' := by
            change (L[r.1 + 1]'hr1).1.1 ≤ i'.1
            change (L[r.1]'r.2).1.1 < i'.1 at hlt
            omega
          have hmem1 : ⟨r.1 + 1, hr1⟩ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hle1⟩
          have hle_max := Finset.le_max' S _ hmem1
          change r.1 + 1 ≤ r.1 at hle_max
          omega
      let S := (Finset.univ : Finset (Fin L.length)).filter fun r => (L[r.1]'r.2).1 = i'
      have hSne : S.Nonempty := by
        obtain ⟨r, hr⟩ := hexists
        exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩⟩
      by_cases hi_left : i' ≤ (L[k₀]'(Nat.lt_of_succ_lt hk₀)).1
      · set r := S.min' hSne
        have hr_eq : (L[r.1]'r.2).1 = i' := (Finset.mem_filter.1 (Finset.min'_mem S hSne)).2
        have hr_le : r.1 ≤ k₀ := by
          by_contra hgt
          have hcoord := hL.coord_le_of_le (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)) r.2
          have h1 : (L[k₀ + 1]'hk₀).1.1 ≤ (L[r.1]'r.2).1.1 := hcoord.1
          rw [hr_eq] at h1
          have : i'.1 ≤ (L[k₀]'(Nat.lt_of_succ_lt hk₀)).1.1 := hi_left
          omega
        have hnotprev : ¬ (0 < r.1 ∧ (L[r.1 - 1]'(by omega)).1 = (L[r.1]'r.2).1) := by
          rintro ⟨hr0, hprev⟩
          have hpmem : (⟨r.1 - 1, by omega⟩ : Fin L.length) ∈ S :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hprev.trans hr_eq⟩
          have hmin := Finset.min'_le S _ hpmem
          change r.1 ≤ r.1 - 1 at hmin
          omega
        refine ⟨r, hr_eq, Subtype.ext ?_⟩
        change xR r = (s i' : ℝ)
        dsimp only [xR]
        rw [dite_eq_left_of_eq_true (eq_true hr_le),
          dite_eq_right_of_eq_false (eq_false hnotprev), hr_eq]
      · set r := S.max' hSne
        have hr_eq : (L[r.1]'r.2).1 = i' := (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
        have hr_gt : k₀ < r.1 := by
          by_contra hle
          have hcoord := hL.coord_le_of_le (Nat.le_of_not_lt hle) (Nat.lt_of_succ_lt hk₀)
          rw [hr_eq] at hcoord
          exact hi_left hcoord.1
        have hnotle : ¬ r.1 ≤ k₀ := by omega
        have hnotnext : ¬ ∃ hr1 : r.1 + 1 < L.length, (L[r.1 + 1]'hr1).1 = (L[r.1]'r.2).1 := by
          rintro ⟨hr1, hnext⟩
          have hnmem : (⟨r.1 + 1, hr1⟩ : Fin L.length) ∈ S :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hnext.trans hr_eq⟩
          have hmax := Finset.le_max' S _ hnmem
          change r.1 + 1 ≤ r.1 at hmax
          omega
        refine ⟨r, hr_eq, Subtype.ext ?_⟩
        change xR r = (s i' : ℝ)
        dsimp only [xR]
        rw [dite_eq_right_of_eq_false (eq_false hnotle),
          dite_eq_right_of_eq_false (eq_false hnotnext), hr_eq]
    have hcover_j : ∀ j' : Fin m'', ∃ r : Fin L.length, (L[r.1]'r.2).2 = j' ∧ y r = t j' := by
      intro j'
      have hexists : ∃ r : Fin L.length, (L[r.1]'r.2).2 = j' := by
        let S := (Finset.univ : Finset (Fin L.length)).filter fun r => (L[r.1]'r.2).2 ≤ j'
        have h0 : ⟨0, hne⟩ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          rw [hfirst]; exact Nat.zero_le _⟩
        set r := S.max' ⟨⟨0, hne⟩, h0⟩
        have hr_le : (L[r.1]'r.2).2 ≤ j' := (Finset.mem_filter.1 (Finset.max'_mem S _)).2
        rcases eq_or_lt_of_le hr_le with heq | hlt
        · exact ⟨r, heq⟩
        · exfalso
          have hr_ne : r.1 ≠ L.length - 1 := by
            intro hEq
            have : (L[r.1]'r.2).2 = (L[L.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2 := by
              congr 2
            rw [this, hlast] at hlt
            have := j'.2
            change m'' - 1 < j'.1 at hlt
            omega
          have hr1 : r.1 + 1 < L.length := by omega
          have hst := isTraversalStep_iff.1 (hstep r.1 hr1)
          have hle1 : (L[r.1 + 1]'hr1).2 ≤ j' := by
            change (L[r.1 + 1]'hr1).2.1 ≤ j'.1
            change (L[r.1]'r.2).2.1 < j'.1 at hlt
            omega
          have hmem1 : ⟨r.1 + 1, hr1⟩ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hle1⟩
          have hle_max := Finset.le_max' S _ hmem1
          change r.1 + 1 ≤ r.1 at hle_max
          omega
      let S := (Finset.univ : Finset (Fin L.length)).filter fun r => (L[r.1]'r.2).2 = j'
      have hSne : S.Nonempty := by
        obtain ⟨r, hr⟩ := hexists
        exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩⟩
      by_cases hj_left : j' ≤ (L[k₀]'(Nat.lt_of_succ_lt hk₀)).2
      · set r := S.min' hSne
        have hr_eq : (L[r.1]'r.2).2 = j' := (Finset.mem_filter.1 (Finset.min'_mem S hSne)).2
        have hr_le : r.1 ≤ k₀ := by
          by_contra hgt
          have hcoord := hL.coord_le_of_le (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)) r.2
          have h2 : (L[k₀ + 1]'hk₀).2.1 ≤ (L[r.1]'r.2).2.1 := hcoord.2
          rw [hr_eq] at h2
          have : j'.1 ≤ (L[k₀]'(Nat.lt_of_succ_lt hk₀)).2.1 := hj_left
          omega
        have hnotprev : ¬ (0 < r.1 ∧ (L[r.1 - 1]'(by omega)).2 = (L[r.1]'r.2).2) := by
          rintro ⟨hr0, hprev⟩
          have hpmem : (⟨r.1 - 1, by omega⟩ : Fin L.length) ∈ S :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hprev.trans hr_eq⟩
          have hmin := Finset.min'_le S _ hpmem
          change r.1 ≤ r.1 - 1 at hmin
          omega
        refine ⟨r, hr_eq, Subtype.ext ?_⟩
        change yR r = (t j' : ℝ)
        dsimp only [yR]
        rw [dite_eq_left_of_eq_true (eq_true hr_le),
          dite_eq_right_of_eq_false (eq_false hnotprev), hr_eq]
      · set r := S.max' hSne
        have hr_eq : (L[r.1]'r.2).2 = j' := (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
        have hr_gt : k₀ < r.1 := by
          by_contra hle
          have hcoord := hL.coord_le_of_le (Nat.le_of_not_lt hle) (Nat.lt_of_succ_lt hk₀)
          rw [hr_eq] at hcoord
          exact hj_left hcoord.2
        have hnotle : ¬ r.1 ≤ k₀ := by omega
        have hnotnext : ¬ ∃ hr1 : r.1 + 1 < L.length, (L[r.1 + 1]'hr1).2 = (L[r.1]'r.2).2 := by
          rintro ⟨hr1, hnext⟩
          have hnmem : (⟨r.1 + 1, hr1⟩ : Fin L.length) ∈ S :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hnext.trans hr_eq⟩
          have hmax := Finset.le_max' S _ hnmem
          change r.1 + 1 ≤ r.1 at hmax
          omega
        refine ⟨r, hr_eq, Subtype.ext ?_⟩
        change yR r = (t j' : ℝ)
        dsimp only [yR]
        rw [dite_eq_right_of_eq_false (eq_false hnotle),
          dite_eq_right_of_eq_false (eq_false hnotnext), hr_eq]
    constructor
    · rintro (h1 | h2)
      · obtain ⟨r, hr1, hxr⟩ := hcover_i i
        rw [← hxr, hh_apply r] at h1
        have hyr := (hy_bounds r).2.1
        have hjeq : j = (L[r.1]'r.2).2 := by
          by_contra hne
          exact Set.disjoint_left.1 (pairwise_disjoint_curveVoronoiCell t hne) h1 hyr
        have hpeq : (i, j) = L[r.1]'r.2 := Prod.ext hr1.symm hjeq
        rw [hpeq]
        exact List.getElem_mem r.2
      · obtain ⟨r, hr2, hyr⟩ := hcover_j j
        have hsymm : h.toHomeomorph.symm (y r) = x r := by
          rw [← hh_apply r, Homeomorph.symm_apply_apply]
        rw [← hyr, hsymm] at h2
        have hxr := (hx_bounds r).2.1
        have hieq : i = (L[r.1]'r.2).1 := by
          by_contra hne
          exact Set.disjoint_left.1 (pairwise_disjoint_curveVoronoiCell s hne) h2 hxr
        have hpeq : (i, j) = L[r.1]'r.2 := Prod.ext hieq hr2.symm
        rw [hpeq]
        exact List.getElem_mem r.2
    · intro hmem
      obtain ⟨r, hr, hLr⟩ := List.getElem_of_mem hmem
      let rf : Fin L.length := ⟨r, hr⟩
      -- Every `r` has either `x rf = s (L[r].1)` or `y rf = t (L[r].2)`.
      have hor : x rf = s (L[r]'hr).1 ∨ y rf = t (L[r]'hr).2 := by
        by_cases hle : r ≤ k₀
        · by_cases hprev : 0 < r ∧ (L[r - 1]'(by omega)).1 = (L[r]'hr).1
          · right
            have hnot2 : ¬ (0 < r ∧ (L[r - 1]'(by omega)).2 = (L[r]'hr).2) := by
              rintro ⟨_, hprev2⟩
              have hst := (isTraversalStep_iff.1 (hstep (r - 1) (by omega))).1
              have heq : L[r - 1]'(by omega) = L[r]'hr := Prod.ext hprev.2 hprev2
              have heq' : L[r - 1]'(by omega) = L[r - 1 + 1]'(by omega) := by
                convert heq using 2; omega
              exact hst heq'
            apply Subtype.ext
            change yR rf = (t (L[r]'hr).2 : ℝ)
            dsimp only [yR, rf]
            simp only [hle, hnot2, ↓reduceDIte]
          · left
            apply Subtype.ext
            change xR rf = (s (L[r]'hr).1 : ℝ)
            dsimp only [xR, rf]
            simp only [hle, hprev, ↓reduceDIte]
        · by_cases hnext : ∃ hr1 : r + 1 < L.length, (L[r + 1]'hr1).1 = (L[r]'hr).1
          · right
            obtain ⟨hr1, hnext1⟩ := hnext
            have hnot2 : ¬ ∃ hr1' : r + 1 < L.length, (L[r + 1]'hr1').2 = (L[r]'hr).2 := by
              rintro ⟨_, hnext2⟩
              have hst := (isTraversalStep_iff.1 (hstep r hr1)).1
              exact hst (Prod.ext hnext1.symm hnext2.symm)
            apply Subtype.ext
            change yR rf = (t (L[r]'hr).2 : ℝ)
            dsimp only [yR, rf]
            simp only [hle, hnot2, ↓reduceDIte]
          · left
            apply Subtype.ext
            change xR rf = (s (L[r]'hr).1 : ℝ)
            dsimp only [xR, rf]
            simp only [hle, hnext, ↓reduceDIte]
      rcases hor with hx_eq | hy_eq
      · left
        have hi : i = (L[r]'hr).1 := congrArg Prod.fst hLr.symm
        have hj : j = (L[r]'hr).2 := congrArg Prod.snd hLr.symm
        rw [hi, hj, ← hx_eq, hh_apply rf]
        exact (hy_bounds rf).2.1
      · right
        have hi : i = (L[r]'hr).1 := congrArg Prod.fst hLr.symm
        have hj : j = (L[r]'hr).2 := congrArg Prod.snd hLr.symm
        have hsymm : h.toHomeomorph.symm (y rf) = x rf := by
          rw [← hh_apply rf, Homeomorph.symm_apply_apply]
        rw [hi, hj, ← hy_eq, hsymm]
        exact (hx_bounds rf).2.1

/-- **Exact equivalence of discrete Fréchet distance over `{T_h}` and over all traversals**:
for any vertex-pair cost `c`, minimizing `max_{(i,j) ∈ T} c i j` over homeomorphism-induced
traversals `T_h` gives the exact same value as minimizing over all discrete traversals `T`. -/
theorem discreteFrechet_induced_eq {m' m'' : ℕ} (hm' : 2 ≤ m') (hm'' : 2 ≤ m'')
    {s : Fin m' → unitInterval} {t : Fin m'' → unitInterval}
    (hs : StrictMono s) (ht : StrictMono t)
    (hs0 : s ⟨0, by omega⟩ = 0) (hs1 : s ⟨m' - 1, by omega⟩ = 1)
    (ht0 : t ⟨0, by omega⟩ = 0) (ht1 : t ⟨m'' - 1, by omega⟩ = 1)
    (c : Fin m' × Fin m'' → ℝ) :
    (⨅ (T : {T : Finset (Fin m' × Fin m'') //
        IsTraversalSet (by omega : 0 < m') (by omega : 0 < m'') T}),
      T.1.sup' ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), T.2.zero_mem⟩ c) =
    (⨅ h : OrientableIntervalHomeo,
      (inducedTraversal s t h).sup'
        ⟨(⟨0, by omega⟩, ⟨0, by omega⟩),
          (inducedTraversal_isTraversalSet hm' hm'' hs ht hs0 hs1 ht0 ht1 h).zero_mem⟩ c) := by
  let idH : OrientableIntervalHomeo := ⟨Homeomorph.refl _, rfl⟩
  have : Nonempty OrientableIntervalHomeo := ⟨idH⟩
  let Trav := {T : Finset (Fin m' × Fin m'') //
    IsTraversalSet (by omega : 0 < m') (by omega : 0 < m'') T}
  have : Nonempty Trav :=
    ⟨⟨inducedTraversal s t idH,
      inducedTraversal_isTraversalSet hm' hm'' hs ht hs0 hs1 ht0 ht1 idH⟩⟩
  have hBdd1 : BddBelow (Set.range fun T : Trav =>
      T.1.sup' ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), T.2.zero_mem⟩ c) := by
    refine ⟨c (⟨0, by omega⟩, ⟨0, by omega⟩), ?_⟩
    rintro _ ⟨T, rfl⟩
    exact Finset.le_sup' c T.2.zero_mem
  have hBdd2 : BddBelow (Set.range fun h : OrientableIntervalHomeo =>
      (inducedTraversal s t h).sup'
        ⟨(⟨0, by omega⟩, ⟨0, by omega⟩),
          (inducedTraversal_isTraversalSet hm' hm'' hs ht hs0 hs1 ht0 ht1 h).zero_mem⟩ c) := by
    refine ⟨c (⟨0, by omega⟩, ⟨0, by omega⟩), ?_⟩
    rintro _ ⟨h, rfl⟩
    exact Finset.le_sup' c
      (inducedTraversal_isTraversalSet hm' hm'' hs ht hs0 hs1 ht0 ht1 h).zero_mem
  apply le_antisymm
  · refine le_ciInf fun h => ?_
    exact ciInf_le hBdd1 ⟨inducedTraversal s t h,
      inducedTraversal_isTraversalSet hm' hm'' hs ht hs0 hs1 ht0 ht1 h⟩
  · refine le_ciInf fun T => ?_
    obtain ⟨T', hsub, hT', hcard⟩ := exists_sub_traversal_card_le hm' hm'' T.2
    obtain ⟨h, hh⟩ :=
      (exists_homeo_inducedTraversal_eq_iff hm' hm'' hs ht hs0 hs1 ht0 ht1 hT').2 hcard
    refine (ciInf_le hBdd2 h).trans ?_
    have hsup : (inducedTraversal s t h).sup'
        ⟨(⟨0, by omega⟩, ⟨0, by omega⟩),
          (inducedTraversal_isTraversalSet hm' hm'' hs ht hs0 hs1 ht0 ht1 h).zero_mem⟩ c ≤
        T.1.sup' ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), T.2.zero_mem⟩ c := by
      refine Finset.sup'_le _ _ fun p hp => ?_
      rw [hh] at hp
      exact Finset.le_sup' c (hsub hp)
    exact hsup

/-- **Exact equivalence of discrete `q`-DTW over `{T_h}` and over all discrete traversals**:
for any non-negative vertex-pair cost `c ≥ 0`, minimizing `∑_{(i,j) ∈ T} c i j` over
homeomorphism-induced traversals `T_h` gives the exact same value as minimizing over all discrete
traversals `T`. -/
theorem discreteDTW_induced_eq {m' m'' : ℕ} (hm' : 2 ≤ m') (hm'' : 2 ≤ m'')
    {s : Fin m' → unitInterval} {t : Fin m'' → unitInterval}
    (hs : StrictMono s) (ht : StrictMono t)
    (hs0 : s ⟨0, by omega⟩ = 0) (hs1 : s ⟨m' - 1, by omega⟩ = 1)
    (ht0 : t ⟨0, by omega⟩ = 0) (ht1 : t ⟨m'' - 1, by omega⟩ = 1)
    {c : Fin m' × Fin m'' → ℝ} (hc : ∀ p, 0 ≤ c p) :
    (⨅ (T : {T : Finset (Fin m' × Fin m'') //
        IsTraversalSet (by omega : 0 < m') (by omega : 0 < m'') T}),
      ∑ p ∈ T.1, c p) =
    (⨅ h : OrientableIntervalHomeo, ∑ p ∈ inducedTraversal s t h, c p) := by
  let idH : OrientableIntervalHomeo := ⟨Homeomorph.refl _, rfl⟩
  have : Nonempty OrientableIntervalHomeo := ⟨idH⟩
  let Trav := {T : Finset (Fin m' × Fin m'') //
    IsTraversalSet (by omega : 0 < m') (by omega : 0 < m'') T}
  have : Nonempty Trav :=
    ⟨⟨inducedTraversal s t idH,
      inducedTraversal_isTraversalSet hm' hm'' hs ht hs0 hs1 ht0 ht1 idH⟩⟩
  have hBdd1 : BddBelow (Set.range fun T : Trav => ∑ p ∈ T.1, c p) :=
    ⟨0, by rintro _ ⟨T, rfl⟩; exact Finset.sum_nonneg fun p _ => hc p⟩
  have hBdd2 : BddBelow (Set.range fun h : OrientableIntervalHomeo =>
      ∑ p ∈ inducedTraversal s t h, c p) :=
    ⟨0, by rintro _ ⟨h, rfl⟩; exact Finset.sum_nonneg fun p _ => hc p⟩
  apply le_antisymm
  · refine le_ciInf fun h => ?_
    exact ciInf_le hBdd1 ⟨inducedTraversal s t h,
      inducedTraversal_isTraversalSet hm' hm'' hs ht hs0 hs1 ht0 ht1 h⟩
  · refine le_ciInf fun T => ?_
    obtain ⟨T', hsub, hT', hcard⟩ := exists_sub_traversal_card_le hm' hm'' T.2
    obtain ⟨h, hh⟩ :=
      (exists_homeo_inducedTraversal_eq_iff hm' hm'' hs ht hs0 hs1 ht0 ht1 hT').2 hcard
    refine (ciInf_le hBdd2 h).trans ?_
    rw [hh]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hc p

end Papers.arxiv_2607_03112
