module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hirotaka Yoneda, Masataka Yoneda, "Online
   Coloring for Graphs of Large Odd Girth", arXiv:2604.27690, https://arxiv.org/abs/2604.27690.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27690.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries: First-Fit on Large Girth, Unknown-`n` Reduction, and Kierstead's Algorithm

This module formalizes the preliminary results of H. Yoneda and M. Yoneda,
*Online Coloring for Graphs of Large Odd Girth* (`arXiv:2604.27690`, Sections 1.4 and 2.2):

* Proposition `prop:girth-ff` (`main.tex:145-160`, Zaker 2007): First-Fit uses at most
  `k * ⌈n^(1/k)⌉` (hence `O(k * n^(1/k))`) colors on graphs of girth at least `2k + 1`.
* Lemma `lem:n-is-known` (`main.tex:198-200`, Kawarabayashi–Yoneda–Yoneda 2025): lifting a family
  of fixed-`n` deterministic online coloring algorithms using at most `f(n)` colors to a single
  unknown-`n` deterministic online coloring algorithm using at most `4 * f(n)` colors.
* Theorem `thm:kierstead` (`main.tex:202-218`, Kierstead 1998): a deterministic online coloring
  algorithm using `O(n^(1/2))` colors for graphs of odd girth at least `7`.

## Main results

* `prop_girth_ff_exact`, `prop_girth_ff`: Proposition `prop:girth-ff`.
* `lem_n_is_known`: Lemma `lem:n-is-known`.
* `kiersteadAlgKnown`, `thm_kierstead_known`, `thm_kierstead`: Theorem `thm:kierstead`.
-/

public section

namespace Papers.arxiv_2604_27690

open SimpleGraph

/-! ### 1. Proposition `prop:girth-ff` (First-Fit on Graphs of Large Girth) -/

private theorem isCycle_of_length_ge_three_of_nodup_tail {V : Type*} {G : SimpleGraph V} {u : V}
    {w : G.Walk u u} (hlen : 3 ≤ w.length) (hnodup : w.support.tail.Nodup) : w.IsCycle := by
  cases w with
  | nil => simp at hlen
  | @cons _ x _ h₁ q =>
    have hqpath : q.IsPath := Walk.IsPath.mk' (by simpa using hnodup)
    rw [Walk.cons_isCycle_iff]
    refine ⟨hqpath, fun hmem ↦ ?_⟩
    cases q with
    | nil => exact G.loopless.irrefl u h₁
    | @cons _ y _ h₂ q' =>
      cases q' with
      | nil =>
        simp only [Walk.length_cons, Walk.length_nil] at hlen
        omega
      | @cons _ z _ h₃ q'' =>
        rw [Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with heq | hmem'
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hux, _⟩ | ⟨huy, _⟩
          · exact G.ne_of_adj h₁ hux
          · have hnodup' : (Walk.cons h₃ q'').support.Nodup := by
              have h := hqpath.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at h
              exact h.2
            rw [Walk.support_cons, List.nodup_cons] at hnodup'
            exact hnodup'.1 (huy ▸ q''.end_mem_support)
        · have hx_in : x ∈ (Walk.cons h₃ q'').support :=
            Walk.snd_mem_support_of_mem_edges (Walk.cons h₃ q'') hmem'
          have h := hqpath.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at h
          exact h.1 hx_in

/-- Build a walk of length `m` along consecutive vertices `p a, p (a + 1), …, p (a + m)`. -/
private def walkOfSeq {V : Type*} {G : SimpleGraph V} {k : ℕ} (p : Fin (k + 1) → V)
    (hadj : ∀ j : ℕ, (hj : j < k) → G.Adj (p ⟨j, by omega⟩) (p ⟨j + 1, by omega⟩)) :
    ∀ (m a : ℕ) (hma : a + m ≤ k), G.Walk (p ⟨a, by omega⟩) (p ⟨a + m, by omega⟩)
  | 0, a, _ => Walk.nil
  | m + 1, a, hma =>
    (Walk.cons (hadj a (by omega)) (walkOfSeq p hadj m (a + 1) (by omega))).copy rfl
      (congrArg p (Fin.ext (by dsimp only; omega)))

private theorem walkOfSeq_length {V : Type*} {G : SimpleGraph V} {k : ℕ} (p : Fin (k + 1) → V)
    (hadj : ∀ j : ℕ, (hj : j < k) → G.Adj (p ⟨j, by omega⟩) (p ⟨j + 1, by omega⟩)) :
    ∀ (m a : ℕ) (hma : a + m ≤ k), (walkOfSeq p hadj m a hma).length = m
  | 0, _, _ => rfl
  | m + 1, a, hma => by
    simp only [walkOfSeq, Walk.length_copy, Walk.length_cons,
      walkOfSeq_length p hadj m (a + 1) (by omega)]

private theorem walkOfSeq_support_length {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (p : Fin (k + 1) → V)
    (hadj : ∀ j : ℕ, (hj : j < k) → G.Adj (p ⟨j, by omega⟩) (p ⟨j + 1, by omega⟩))
    (m a : ℕ) (hma : a + m ≤ k) :
    (walkOfSeq p hadj m a hma).support.length = m + 1 := by
  rw [Walk.length_support, walkOfSeq_length]

private theorem walkOfSeq_support_getElem {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (p : Fin (k + 1) → V)
    (hadj : ∀ j : ℕ, (hj : j < k) → G.Adj (p ⟨j, by omega⟩) (p ⟨j + 1, by omega⟩)) :
    ∀ (m a : ℕ) (hma : a + m ≤ k) (i : ℕ) (hi : i < (walkOfSeq p hadj m a hma).support.length),
      (walkOfSeq p hadj m a hma).support[i] = p ⟨a + i, by
        have := walkOfSeq_support_length p hadj m a hma; omega⟩
  | 0, a, hma, i, hi => by
    have hi0 : i = 0 := by simpa [walkOfSeq] using hi
    subst hi0
    simp [walkOfSeq]
  | m + 1, a, hma, 0, hi => by
    simp [walkOfSeq]
  | m + 1, a, hma, i + 1, hi => by
    have hsupp : (walkOfSeq p hadj (m + 1) a hma).support =
        p ⟨a, by omega⟩ :: (walkOfSeq p hadj m (a + 1) (by omega)).support := by
      simp [walkOfSeq]
    have hi' : i < (walkOfSeq p hadj m (a + 1) (by omega)).support.length := by
      have := walkOfSeq_support_length p hadj (m + 1) a hma
      have := walkOfSeq_support_length p hadj m (a + 1) (by omega)
      omega
    calc (walkOfSeq p hadj (m + 1) a hma).support[i + 1]
        = (p ⟨a, by omega⟩ :: (walkOfSeq p hadj m (a + 1) (by omega)).support)[i + 1]'(by
            simpa [hsupp] using hi) := by
          simp [hsupp]
      _ = (walkOfSeq p hadj m (a + 1) (by omega)).support[i]'hi' := rfl
      _ = p ⟨(a + 1) + i, by
            have := walkOfSeq_support_length p hadj m (a + 1) (by omega); omega⟩ :=
          walkOfSeq_support_getElem p hadj m (a + 1) (by omega) i hi'
      _ = p ⟨a + (i + 1), by
            have := walkOfSeq_support_length p hadj (m + 1) a hma; omega⟩ :=
          congrArg p (Fin.ext (by dsimp only; omega))

private theorem walkOfSeq_support_eq_ofFn {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (p : Fin (k + 1) → V)
    (hadj : ∀ j : ℕ, (hj : j < k) → G.Adj (p ⟨j, by omega⟩) (p ⟨j + 1, by omega⟩))
    (m a : ℕ) (hma : a + m ≤ k) :
    (walkOfSeq p hadj m a hma).support =
      List.ofFn (fun i : Fin (m + 1) ↦ p ⟨a + i.1, by omega⟩) := by
  apply List.ext_getElem
  · rw [walkOfSeq_support_length, List.length_ofFn]
  · intro i h₁ h₂
    rw [walkOfSeq_support_getElem, List.getElem_ofFn]

private theorem walkOfSeq_support_tail_eq_ofFn {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (p : Fin (k + 1) → V)
    (hadj : ∀ j : ℕ, (hj : j < k) → G.Adj (p ⟨j, by omega⟩) (p ⟨j + 1, by omega⟩))
    (m a : ℕ) (hma : a + m ≤ k) :
    (walkOfSeq p hadj m a hma).support.tail =
      List.ofFn (fun i : Fin m ↦ p ⟨a + 1 + i.1, by omega⟩) := by
  rw [walkOfSeq_support_eq_ofFn, List.ofFn_succ, List.tail_cons]
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_ofFn, Fin.val_succ]
    exact congrArg p (Fin.ext (by dsimp only; omega))

/-- Exact bound of Proposition `prop:girth-ff` (`main.tex:145-160`, Zaker 2007): on any `n`-vertex
graph of girth at least `2 * k + 1` (`k ≥ 1`), First-Fit uses at most `k * ⌈n^(1/k)⌉` colors. -/
theorem prop_girth_ff_exact {k n : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin n))
    (hg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ G.egirth) :
    firstFitAlg.numColors G ≤ k * Nat.ceil ((n : ℝ) ^ ((k : ℝ)⁻¹)) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  set d : ℕ := Nat.ceil ((n : ℝ) ^ ((k : ℝ)⁻¹))
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hpow_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ ((k : ℝ)⁻¹) :=
    Real.one_le_rpow hn_ge_one (inv_nonneg.mpr (le_of_lt hk_real_pos))
  have hd_pos : 1 ≤ d := by
    have : (1 : ℝ) ≤ (d : ℝ) := hpow_ge_one.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hn_le_dk : n ≤ d ^ k := by
    have h1 : (n : ℝ) = ((n : ℝ) ^ ((k : ℝ)⁻¹)) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (n : ℝ)),
        inv_mul_cancel₀ (ne_of_gt hk_real_pos), Real.rpow_one]
    have h2 : ((n : ℝ) ^ ((k : ℝ)⁻¹)) ^ k ≤ (d : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) k
    have h3 : (n : ℝ) ≤ ((d ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; linarith
    exact_mod_cast h3
  apply OnlineColoringAlg.numColors_le_of_forall_lt
  intro v₀
  by_contra hge
  push Not at hge
  have hstep : ∀ (u : Fin n) (i : ℕ) (r : Fin d),
      (i + 1) * d ≤ firstFitAlg.run G u →
      ∃ w : Fin n, G.Adj u w ∧ firstFitAlg.run G w = i * d + r.1 := by
    intro u i r hu
    have hlt : i * d + r.1 < firstFitAlg.run G u := by
      have : i * d + r.1 < i * d + d := Nat.add_lt_add_left r.2 _
      have : (i + 1) * d = i * d + d := by ring
      omega
    obtain ⟨w, _, hadj, hcol⟩ := firstFitAlg_exists_adj_of_lt G u hlt
    exact ⟨w, hadj.symm, hcol⟩
  let build (f : Fin k → Fin d) : ∀ j : ℕ, j ≤ k →
      { u : Fin n // (k - j) * d ≤ firstFitAlg.run G u ∧
        (∀ hpos : 0 < j, ∀ hj : j ≤ k,
          firstFitAlg.run G u = (k - j) * d + (f ⟨j - 1, by omega⟩).1) } :=
    Nat.rec
      (fun _ ↦ ⟨v₀, by simpa using hge, fun hpos _ ↦ absurd hpos (Nat.lt_irrefl 0)⟩)
      (fun j ih hjk ↦
        let prev := ih (Nat.le_of_succ_le hjk)
        have hprev_ge : ((k - (j + 1)) + 1) * d ≤ firstFitAlg.run G prev.1 := by
          have heq : k - (j + 1) + 1 = k - j := by omega
          rw [heq]; exact prev.2.1
        let r : Fin d := f ⟨j, by omega⟩
        let w := Classical.choose (hstep prev.1 (k - (j + 1)) r hprev_ge)
        have hw := Classical.choose_spec (hstep prev.1 (k - (j + 1)) r hprev_ge)
        ⟨w, by
          change (k - (j + 1)) * d ≤ firstFitAlg.run G w
          rw [hw.2]
          exact Nat.le_add_right _ _,
          fun _ _ ↦ by simpa [r] using hw.2⟩)
  let pathVert (f : Fin k → Fin d) (j : Fin (k + 1)) : Fin n :=
    (build f j.1 (Nat.lt_succ_iff.mp j.2)).1
  have hpath_zero : ∀ f, pathVert f ⟨0, Nat.zero_lt_succ k⟩ = v₀ := fun _ ↦ rfl
  have hpath_col : ∀ (f : Fin k → Fin d) (j : ℕ) (hpos : 0 < j) (hjk : j ≤ k),
      firstFitAlg.run G (pathVert f ⟨j, by omega⟩) =
        (k - j) * d + (f ⟨j - 1, by omega⟩).1 := fun f j hpos hjk ↦
    (build f j hjk).2.2 hpos hjk
  have hpath_adj : ∀ (f : Fin k → Fin d) (j : ℕ) (hj : j < k),
      G.Adj (pathVert f ⟨j, by omega⟩) (pathVert f ⟨j + 1, by omega⟩) := by
    intro f j hj
    have hprev_ge : ((k - (j + 1)) + 1) * d ≤ firstFitAlg.run G (build f j (le_of_lt hj)).1 := by
      have heq : k - (j + 1) + 1 = k - j := by omega
      rw [heq]; exact (build f j (le_of_lt hj)).2.1
    exact (Classical.choose_spec (hstep (build f j (le_of_lt hj)).1 (k - (j + 1))
      (f ⟨j, hj⟩) hprev_ge)).1
  -- Vertices at distinct depths have colors in disjoint blocks, hence are distinct.
  have hcross_layer : ∀ (f₁ f₂ : Fin k → Fin d) (a b : Fin (k + 1)),
      a.1 ≠ b.1 → pathVert f₁ a ≠ pathVert f₂ b := by
    intro f₁ f₂ a b hne heq
    have hcol_eq : firstFitAlg.run G (pathVert f₁ a) = firstFitAlg.run G (pathVert f₂ b) :=
      congrArg (firstFitAlg.run G) heq
    have hbound : ∀ (f : Fin k → Fin d) (x : Fin (k + 1)),
        (k - x.1) * d ≤ firstFitAlg.run G (pathVert f x) ∧
          (0 < x.1 → firstFitAlg.run G (pathVert f x) < (k - x.1 + 1) * d) := by
      intro f x
      refine ⟨(build f x.1 (Nat.lt_succ_iff.mp x.2)).2.1, fun hxpos ↦ ?_⟩
      have h1 := hpath_col f x.1 hxpos (Nat.lt_succ_iff.mp x.2)
      have hxeta : (⟨x.1, by omega⟩ : Fin (k + 1)) = x := Fin.eta x _
      rw [hxeta] at h1
      rw [h1]
      have hr : (f ⟨x.1 - 1, by omega⟩).1 < d := (f ⟨x.1 - 1, by omega⟩).2
      calc (k - x.1) * d + (f ⟨x.1 - 1, by omega⟩).1
          < (k - x.1) * d + d := Nat.add_lt_add_left hr _
        _ = (k - x.1 + 1) * d := by ring
    obtain ⟨ha_lo, ha_hi⟩ := hbound f₁ a
    obtain ⟨hb_lo, hb_hi⟩ := hbound f₂ b
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hb_pos : 0 < b.1 := by omega
      have h1 := hb_hi hb_pos
      have h2 : (k - b.1 + 1) * d ≤ (k - a.1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    · have ha_pos : 0 < a.1 := by omega
      have h1 := ha_hi ha_pos
      have h2 : (k - a.1 + 1) * d ≤ (k - b.1) * d := Nat.mul_le_mul_right d (by omega)
      omega
  -- Show the endpoint map `f ↦ pathVert f ⟨k, _⟩` is injective.
  have hinj : Function.Injective (fun f : Fin k → Fin d ↦ pathVert f ⟨k, Nat.lt_succ_self k⟩) := by
    intro f₁ f₂ hend
    by_contra hne_f
    have hex : ∃ j : Fin k, f₁ j ≠ f₂ j := by
      by_contra hall
      push Not at hall
      exact hne_f (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    have hne_v : pathVert f₁ ⟨j₀.1 + 1, by omega⟩ ≠ pathVert f₂ ⟨j₀.1 + 1, by omega⟩ := by
      intro heq
      have h1 := hpath_col f₁ (j₀.1 + 1) (by omega) (by omega)
      have h2 := hpath_col f₂ (j₀.1 + 1) (by omega) (by omega)
      have hceq := congrArg (firstFitAlg.run G) heq
      have hval : (f₁ j₀).1 = (f₂ j₀).1 := by
        have hf1 : (⟨j₀.1 + 1 - 1, by omega⟩ : Fin k) = j₀ := Fin.ext (by simp)
        rw [hf1] at h1 h2
        omega
      exact hj₀ (Fin.ext hval)
    have hlt_k : j₀.1 + 1 < k := by
      by_contra hge_k
      have heq_k : j₀.1 + 1 = k := by omega
      apply hne_v
      simpa [heq_k] using hend
    let Sleft : Finset ℕ := (Finset.range (j₀.1 + 1)).filter
      (fun a ↦ ∃ ha : a ≤ k, pathVert f₁ ⟨a, by omega⟩ = pathVert f₂ ⟨a, by omega⟩)
    have h0_in : 0 ∈ Sleft := by
      simp only [Sleft, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, Nat.zero_le k, rfl⟩
    let l := Sleft.max' ⟨0, h0_in⟩
    have hl_mem : l ∈ Sleft := Finset.max'_mem Sleft ⟨0, h0_in⟩
    have hl_le_j : l ≤ j₀.1 :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl_mem).1)
    have hl_eq : pathVert f₁ ⟨l, by omega⟩ = pathVert f₂ ⟨l, by omega⟩ :=
      (Finset.mem_filter.mp hl_mem).2.choose_spec
    let Sright : Finset ℕ := (Finset.range (k + 1)).filter
      (fun b ↦ j₀.1 + 1 < b ∧ ∃ hb : b ≤ k, pathVert f₁ ⟨b, by omega⟩ = pathVert f₂ ⟨b, by omega⟩)
    have hk_in : k ∈ Sright := by
      simp only [Sright, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_self k, hlt_k, le_rfl, hend⟩
    let r := Sright.min' ⟨k, hk_in⟩
    have hr_mem : r ∈ Sright := Finset.min'_mem Sright ⟨k, hk_in⟩
    have hr_gt : j₀.1 + 1 < r := (Finset.mem_filter.mp hr_mem).2.1
    have hr_le_k : r ≤ k := (Finset.mem_filter.mp hr_mem).2.2.choose
    have hr_eq : pathVert f₁ ⟨r, by omega⟩ = pathVert f₂ ⟨r, by omega⟩ :=
      (Finset.mem_filter.mp hr_mem).2.2.choose_spec
    have hmid_ne : ∀ (m : ℕ) (hlm : l < m) (hmr : m < r),
        pathVert f₁ ⟨m, by omega⟩ ≠ pathVert f₂ ⟨m, by omega⟩ := by
      intro m hlm hmr heqm
      by_cases hm_le : m ≤ j₀.1
      · have hm_in : m ∈ Sleft := by
          simp only [Sleft, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by omega, heqm⟩
        have := Finset.le_max' Sleft m hm_in
        omega
      · by_cases hm_eq : m = j₀.1 + 1
        · subst hm_eq; exact hne_v heqm
        · have hm_in : m ∈ Sright := by
            simp only [Sright, Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, by omega, by omega, heqm⟩
          have := Finset.min'_le Sright m hm_in
          omega
    -- Construct the simple cycle `w₁.append w₂.reverse` of length `2 * (r - l) ≤ 2 * k`.
    set m : ℕ := r - l
    have hlm_eq : l + m = r := by omega
    let w₁ := walkOfSeq (pathVert f₁) (hpath_adj f₁) m l (by omega)
    let w₂ := walkOfSeq (pathVert f₂) (hpath_adj f₂) m l (by omega)
    have hr_eq' : pathVert f₁ ⟨l + m, by omega⟩ = pathVert f₂ ⟨l + m, by omega⟩ := by
      simpa [hlm_eq] using hr_eq
    let w₂rev : G.Walk (pathVert f₁ ⟨l + m, by omega⟩) (pathVert f₁ ⟨l, by omega⟩) :=
      w₂.reverse.copy hr_eq'.symm hl_eq.symm
    let cyc : G.Walk (pathVert f₁ ⟨l, by omega⟩) (pathVert f₁ ⟨l, by omega⟩) :=
      w₁.append w₂rev
    have hcyc_len : cyc.length = 2 * m := by
      simp only [cyc, w₂rev, Walk.length_append, Walk.length_copy, Walk.length_reverse]
      rw [walkOfSeq_length, walkOfSeq_length]
      omega
    have hcyc_ge3 : 3 ≤ cyc.length := by omega
    have hcyc_le2k : cyc.length ≤ 2 * k := by omega
    have hsupp_cyc : cyc.support.tail = w₁.support.tail ++ w₂rev.support.tail := by
      rw [Walk.support_append]
      cases hw₁ : w₁.support with
      | nil => exact absurd hw₁ (Walk.support_ne_nil w₁)
      | cons a as => simp
    have hw₁_tail : w₁.support.tail =
        List.ofFn (fun i : Fin m ↦ pathVert f₁ ⟨l + 1 + i.1, by omega⟩) :=
      walkOfSeq_support_tail_eq_ofFn (pathVert f₁) (hpath_adj f₁) m l (by omega)
    have hw₂rev_tail : w₂rev.support.tail =
        (List.ofFn (fun i : Fin m ↦ pathVert f₂ ⟨l + i.1, by omega⟩)).reverse := by
      have h1 : w₂rev.support = w₂.support.reverse := by
        simp [w₂rev, Walk.support_copy, Walk.support_reverse]
      rw [h1, walkOfSeq_support_eq_ofFn, List.ofFn_succ', List.concat_eq_append,
        List.reverse_append, List.reverse_singleton, List.singleton_append, List.tail_cons]
      rfl
    have hnodup₁ : w₁.support.tail.Nodup := by
      rw [hw₁_tail, List.nodup_ofFn]
      intro i j heq
      by_contra hne
      exact hcross_layer f₁ f₁ ⟨l + 1 + i.1, by omega⟩ ⟨l + 1 + j.1, by omega⟩
        (by intro h; dsimp only at h; exact hne (Fin.ext (by omega))) heq
    have hnodup₂ : w₂rev.support.tail.Nodup := by
      rw [hw₂rev_tail, List.nodup_reverse, List.nodup_ofFn]
      intro i j heq
      by_contra hne
      exact hcross_layer f₂ f₂ ⟨l + i.1, by omega⟩ ⟨l + j.1, by omega⟩
        (by intro h; dsimp only at h; exact hne (Fin.ext (by omega))) heq
    have hdisj : ∀ a ∈ w₁.support.tail, ∀ b ∈ w₂rev.support.tail, a ≠ b := by
      intro a ha b hb heq
      rw [hw₁_tail, List.mem_ofFn] at ha
      rw [hw₂rev_tail, List.mem_reverse, List.mem_ofFn] at hb
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, rfl⟩ := hb
      by_cases hij : l + 1 + i.1 = l + j.1
      · have heq' : pathVert f₁ ⟨l + 1 + i.1, by omega⟩ =
            pathVert f₂ ⟨l + 1 + i.1, by omega⟩ := by
          simpa [hij] using heq
        exact hmid_ne (l + 1 + i.1) (by omega) (by omega) heq'
      · exact hcross_layer f₁ f₂ ⟨l + 1 + i.1, by omega⟩ ⟨l + j.1, by omega⟩ hij heq
    have hcyc_nodup : cyc.support.tail.Nodup := by
      rw [hsupp_cyc, List.nodup_append]
      exact ⟨hnodup₁, hnodup₂, hdisj⟩
    have hcyc_isCycle : cyc.IsCycle := isCycle_of_length_ge_three_of_nodup_tail hcyc_ge3 hcyc_nodup
    have hle_girth : G.egirth ≤ (cyc.length : ℕ∞) := hcyc_isCycle.egirth_le_length
    have hcontr : ((2 * k + 1 : ℕ) : ℕ∞) ≤ (cyc.length : ℕ∞) := hg.trans hle_girth
    have hnat : 2 * k + 1 ≤ cyc.length := ENat.natCast_le_natCast.mp hcontr
    omega
  let S0 : Finset (Fin n) := Finset.univ.filter (fun u ↦ firstFitAlg.run G u < d)
  have hmaps : ∀ f : Fin k → Fin d, pathVert f ⟨k, Nat.lt_succ_self k⟩ ∈ S0 := by
    intro f
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcol := hpath_col f k (by omega) le_rfl
    simp only [Nat.sub_self, zero_mul, zero_add] at hcol
    rw [hcol]
    exact (f ⟨k - 1, by omega⟩).2
  have hv0_notMem : v₀ ∉ S0 := by
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    calc d = 1 * d := by ring
      _ ≤ k * d := Nat.mul_le_mul_right d hk
      _ ≤ firstFitAlg.run G v₀ := hge
  have hcard_le : d ^ k ≤ S0.card := by
    have h1 : (Finset.univ.image (fun f : Fin k → Fin d ↦ pathVert f ⟨k, Nat.lt_succ_self k⟩)).card
        ≤ S0.card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hx
      exact hmaps f
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at h1
    simpa [Fintype.card_fun, Fintype.card_fin] using h1
  have hS0_lt : S0.card < n := by
    have hssub : S0 ⊂ (Finset.univ : Finset (Fin n)) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦
        hv0_notMem (h ▸ Finset.mem_univ v₀)⟩
    simpa using Finset.card_lt_card hssub
  omega

/-- Proposition `prop:girth-ff` (`main.tex:145-147`, Zaker 2007): for any `k ≥ 1` and graphs of
girth at least `2 * k + 1`, First-Fit produces a proper coloring using `O(k * n^(1/k))` colors
(explicitly at most `2 * k * n^(1/k)` colors). -/
theorem prop_girth_ff {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ((2 * k + 1 : ℕ) : ℕ∞) ≤ G.egirth →
      firstFitAlg.ValidOn G ∧
        (firstFitAlg.numColors G : ℝ) ≤ C * (k : ℝ) * (n : ℝ) ^ ((k : ℝ)⁻¹) := by
  refine ⟨2, by norm_num, fun n G hg ↦ ⟨firstFitAlg_valid G, ?_⟩⟩
  by_cases hn0 : n = 0
  · subst hn0
    have h1 : (0 : ℝ) ≤ (0 : ℝ) ^ ((k : ℝ)⁻¹) := Real.rpow_nonneg le_rfl _
    simp only [OnlineColoringAlg.numColors_zero, Nat.cast_zero]
    positivity
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_ge : (1 : ℝ) ≤ (n : ℝ) ^ ((k : ℝ)⁻¹) :=
    Real.one_le_rpow hn_pos (inv_nonneg.mpr (le_of_lt hk_pos))
  have hexact : (firstFitAlg.numColors G : ℝ) ≤
      (k : ℝ) * (Nat.ceil ((n : ℝ) ^ ((k : ℝ)⁻¹)) : ℝ) := by
    exact_mod_cast prop_girth_ff_exact hk G hg
  have hceil : (Nat.ceil ((n : ℝ) ^ ((k : ℝ)⁻¹)) : ℝ) ≤ 2 * (n : ℝ) ^ ((k : ℝ)⁻¹) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ ((k : ℝ)⁻¹))
    linarith
  nlinarith

/-! ### 2. Lemma `lem:n-is-known` (Unknown-`n` Reduction) -/

private theorem exists_le_two_pow (x : ℝ) : ∃ j : ℕ, x ≤ (2 : ℝ) ^ j := by
  refine ⟨Nat.ceil (max x 0), ?_⟩
  have h1 : x ≤ (Nat.ceil (max x 0) : ℝ) := (le_max_left x 0).trans (Nat.le_ceil _)
  have h2 : (Nat.ceil (max x 0) : ℝ) ≤ (2 : ℝ) ^ Nat.ceil (max x 0) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := Nat.ceil (max x 0))).le
  exact h1.trans h2

/-- Bucket index `b(t)` of 0-indexed arrival step `t`: the least `j` with `f (t + 1) ≤ 2^j`. -/
private noncomputable def phaseBucket (f : ℕ → ℝ) (t : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_le_two_pow (f (t + 1)))

private theorem phaseBucket_spec (f : ℕ → ℝ) (t : ℕ) :
    f (t + 1) ≤ (2 : ℝ) ^ (phaseBucket f t) := by
  classical
  exact Nat.find_spec (exists_le_two_pow (f (t + 1)))

private theorem phaseBucket_min {f : ℕ → ℝ} {t j : ℕ} (hj : j < phaseBucket f t) :
    (2 : ℝ) ^ j < f (t + 1) := by
  classical
  by_contra hle
  push Not at hle
  exact Nat.find_min (exists_le_two_pow (f (t + 1))) hj hle

private theorem phaseBucket_mono {f : ℕ → ℝ} (hf : Monotone f) : Monotone (phaseBucket f) := by
  classical
  intro a b hab
  apply Nat.find_min'
  exact (hf (Nat.add_le_add_right hab 1)).trans (phaseBucket_spec f b)

/-- Upper capacity `M_j = max { m | f m ≤ 2^j }` (or `0` if empty) for bucket `j`. -/
private noncomputable def phaseCap (f : ℕ → ℝ) (hf_unbdd : ∀ M : ℝ, ∃ n : ℕ, M < f n)
    (j : ℕ) : ℕ := by
  classical
  let N := Nat.find (hf_unbdd ((2 : ℝ) ^ j))
  let S := (Finset.range N).filter (fun m ↦ f m ≤ (2 : ℝ) ^ j)
  exact if h : S.Nonempty then S.max' h else 0

private theorem phaseCap_ge_and_le {f : ℕ → ℝ} (hf_mono : Monotone f)
    (hf_unbdd : ∀ M : ℝ, ∃ n : ℕ, M < f n) {j m : ℕ} (hm : f m ≤ (2 : ℝ) ^ j) :
    m ≤ phaseCap f hf_unbdd j ∧ f (phaseCap f hf_unbdd j) ≤ (2 : ℝ) ^ j := by
  classical
  let N := Nat.find (hf_unbdd ((2 : ℝ) ^ j))
  have hN : (2 : ℝ) ^ j < f N := Nat.find_spec (hf_unbdd ((2 : ℝ) ^ j))
  let S := (Finset.range N).filter (fun r ↦ f r ≤ (2 : ℝ) ^ j)
  have hm_lt : m < N := by
    by_contra hge
    push Not at hge
    have : (2 : ℝ) ^ j < f m := lt_of_lt_of_le hN (hf_mono hge)
    linarith
  have hm_in : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, hm⟩
  have hne : S.Nonempty := ⟨m, hm_in⟩
  have hcap : phaseCap f hf_unbdd j = S.max' hne := by
    dsimp only [phaseCap]
    split_ifs with h
    · rfl
    · exact absurd hne h
  rw [hcap]
  exact ⟨Finset.le_max' S m hm_in, (Finset.mem_filter.mp (Finset.max'_mem S hne)).2⟩

/-- Helper: color assigned by the bucket-doubling algorithm at step `t` on prefix graph `H`. -/
private noncomputable def doublingColor (f : ℕ → ℝ) (hf_unbdd : ∀ M : ℝ, ∃ n : ℕ, M < f n)
    (algFor : ℕ → OnlineColoringAlg) (t : ℕ) (H : SimpleGraph (Fin (t + 1))) : ℕ := by
  classical
  let j := phaseBucket f t
  let B : Finset (Fin (t + 1)) := Finset.univ.filter (fun s ↦ phaseBucket f s.1 = j)
  let e : Fin B.card ↪o Fin (t + 1) := B.orderEmbOfFin rfl
  have hlast_mem : Fin.last t ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hcard_pos : 0 < B.card := Finset.card_pos.mpr ⟨Fin.last t, hlast_mem⟩
  let H_sub : SimpleGraph (Fin B.card) := H.comap e.toEmbedding
  let c := (algFor (phaseCap f hf_unbdd j)).color (B.card - 1)
    (H_sub.comap (Fin.castLEEmb (by omega : B.card - 1 + 1 ≤ B.card)))
  exact Nat.pair j c

/-- Lemma `lem:n-is-known` (`main.tex:198-200`, Kawarabayashi–Yoneda–Yoneda 2025): given a
non-decreasing unbounded function `f : ℕ → ℝ≥0`, a hereditary graph class closed under adding
isolated vertices, and a family of fixed-`n` deterministic online coloring algorithms using at
most `f(n)` colors, there exists a single deterministic online coloring algorithm (not knowing `n`
in advance) using at most `4 * f(n)` colors. -/
theorem lem_n_is_known (C : GraphClass) (hHered : C.IsHereditary)
    (hPad : C.ClosedUnderIsolatedPad)
    (f : ℕ → ℝ) (hf_nonneg : ∀ n, 0 ≤ f n) (hf_mono : Monotone f)
    (hf_unbdd : ∀ M : ℝ, ∃ n : ℕ, M < f n)
    (algFor : ℕ → OnlineColoringAlg)
    (halg : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), C n G →
      (algFor n).ValidOn G ∧ ((algFor n).numColors G : ℝ) ≤ f n) :
    ∃ A : OnlineColoringAlg, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), C n G →
      A.ValidOn G ∧ (A.numColors G : ℝ) ≤ 4 * f n := by
  classical
  let A : OnlineColoringAlg := ⟨doublingColor f hf_unbdd algFor⟩
  refine ⟨A, fun n G hG ↦ ?_⟩
  let Vj (j : ℕ) : Finset (Fin n) := Finset.univ.filter (fun v ↦ phaseBucket f v.1 = j)
  have hcard_le_cap : ∀ j : ℕ, (Vj j).Nonempty → (Vj j).card ≤ phaseCap f hf_unbdd j := by
    intro j hne
    let vmax := (Vj j).max' hne
    have hvmax_b : phaseBucket f vmax.1 = j :=
      (Finset.mem_filter.mp (Finset.max'_mem (Vj j) hne)).2
    have hcap := (phaseCap_ge_and_le hf_mono hf_unbdd
      (hvmax_b ▸ phaseBucket_spec f vmax.1)).1
    have hsub : (Vj j).image Fin.val ⊆ Finset.range (vmax.1 + 1) := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' (Vj j) u hu))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hle
    exact hle.trans hcap
  have hrun_bucket : ∀ (j : ℕ) (r : Fin (Vj j).card),
      let ej := (Vj j).orderEmbOfFin rfl
      let Gj := G.comap ej.toEmbedding
      let M := phaseCap f hf_unbdd j
      ∃ (hm : (Vj j).card ≤ M),
        A.run G (ej r) = Nat.pair j ((algFor M).run (isolatedPad hm Gj) (Fin.castLE hm r)) := by
    intro j r
    let ej := (Vj j).orderEmbOfFin rfl
    let Gj := G.comap ej.toEmbedding
    let M := phaseCap f hf_unbdd j
    have hm : (Vj j).card ≤ M :=
      hcard_le_cap j ⟨ej r, Finset.orderEmbOfFin_mem (Vj j) rfl r⟩
    refine ⟨hm, ?_⟩
    set v : Fin n := ej r
    have hv_mem : v ∈ Vj j := Finset.orderEmbOfFin_mem (Vj j) rfl r
    have hv_b : phaseBucket f v.1 = j := (Finset.mem_filter.mp hv_mem).2
    let B : Finset (Fin (v.1 + 1)) :=
      Finset.univ.filter (fun s ↦ phaseBucket f s.1 = phaseBucket f v.1)
    let eB : Fin B.card ↪o Fin (v.1 + 1) := B.orderEmbOfFin rfl
    have hmem_B : ∀ s : Fin (v.1 + 1), s ∈ B ↔ phaseBucket f s.1 = j := by
      intro s
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hv_b]
    have hB_card : B.card = r.1 + 1 := by
      let g : Fin (r.1 + 1) → Fin (v.1 + 1) := fun a ↦
        ⟨(ej ⟨a.1, by omega⟩).1,
          Nat.lt_succ_of_le (ej.monotone (show (⟨a.1, by omega⟩ : Fin (Vj j).card) ≤ r from
            Nat.lt_succ_iff.mp a.2))⟩
      have hbij : B = Finset.univ.image g := by
        ext s
        rw [hmem_B, Finset.mem_image]
        constructor
        · intro hs
          let u : Fin n := ⟨s.1, lt_of_lt_of_le s.2 (Nat.succ_le_of_lt v.2)⟩
          have hu_mem : u ∈ (Vj j : Set (Fin n)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
          rw [← Finset.range_orderEmbOfFin (Vj j) rfl] at hu_mem
          obtain ⟨a, ha⟩ := hu_mem
          have har : a ≤ r := ej.le_iff_le.mp (ha.symm ▸ (Nat.lt_succ_iff.mp s.2 : u ≤ v))
          refine ⟨⟨a.1, Nat.lt_succ_of_le har⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext
          change (ej ⟨a.1, _⟩).1 = s.1
          have ha_eta : (⟨a.1, by omega⟩ : Fin (Vj j).card) = a := Fin.eta a _
          rw [ha_eta]
          exact congrArg Fin.val ha
        · rintro ⟨a, -, rfl⟩
          have hmem := Finset.orderEmbOfFin_mem (Vj j) rfl ⟨a.1, by omega⟩
          exact (Finset.mem_filter.mp hmem).2
      have hginj : Function.Injective g := by
        intro a₁ a₂ heq
        have h1 : (g a₁).1 = (g a₂).1 := congrArg Fin.val heq
        have hval : ej ⟨a₁.1, by omega⟩ = ej ⟨a₂.1, by omega⟩ := Fin.ext h1
        have hidx : (⟨a₁.1, by omega⟩ : Fin (Vj j).card) = ⟨a₂.1, by omega⟩ := ej.injective hval
        have h2 : a₁.1 = a₂.1 := congrArg (fun x : Fin (Vj j).card ↦ x.1) hidx
        exact Fin.ext h2
      rw [hbij, Finset.card_image_of_injective _ hginj]
      simp
    have heB_val : ∀ (a : Fin B.card), (eB a).1 = (ej ⟨a.1, by omega⟩).1 := by
      let f_emb : Fin B.card ↪o Fin (v.1 + 1) :=
        OrderEmbedding.ofStrictMono
          (fun a ↦ ⟨(ej ⟨a.1, by omega⟩).1,
            Nat.lt_succ_of_le (ej.monotone (Fin.mk_le_mk.mpr (by omega)))⟩)
          (fun a b hab ↦ ej.strictMono (Fin.mk_lt_mk.mpr hab))
      have hrange : Set.range f_emb = (B : Set (Fin (v.1 + 1))) := by
        ext s
        simp only [Set.mem_range, Finset.mem_coe]
        rw [hmem_B]
        constructor
        · rintro ⟨a, rfl⟩
          have hmem := Finset.orderEmbOfFin_mem (Vj j) rfl ⟨a.1, by omega⟩
          exact (Finset.mem_filter.mp hmem).2
        · intro hs
          let u : Fin n := ⟨s.1, lt_of_lt_of_le s.2 (Nat.succ_le_of_lt v.2)⟩
          have hu_mem : u ∈ (Vj j : Set (Fin n)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
          rw [← Finset.range_orderEmbOfFin (Vj j) rfl] at hu_mem
          obtain ⟨a, ha⟩ := hu_mem
          have har : a ≤ r := ej.le_iff_le.mp (ha.symm ▸ (Nat.lt_succ_iff.mp s.2 : u ≤ v))
          refine ⟨⟨a.1, by omega⟩, ?_⟩
          apply Fin.ext
          change (ej ⟨a.1, _⟩).1 = s.1
          have ha_eta : (⟨a.1, by omega⟩ : Fin (Vj j).card) = a := Fin.eta a _
          rw [ha_eta]
          exact congrArg Fin.val ha
      have heq_emb : eB = f_emb := by
        apply OrderEmbedding.eq_of_range_eq
        rw [Finset.range_orderEmbOfFin, hrange]
      intro a
      exact congrArg Fin.val (congrFun (congrArg DFunLike.coe heq_emb) a)
    rw [OnlineColoringAlg.run_isolatedPad, OnlineColoringAlg.run_apply, OnlineColoringAlg.run_apply]
    dsimp only [A, doublingColor]
    have hEqPair : ∀ (j₁ j₂ t₁ t₂ : ℕ) (hj : j₁ = j₂) (ht : t₁ = t₂)
        (H₁ : SimpleGraph (Fin (t₁ + 1))) (H₂ : SimpleGraph (Fin (t₂ + 1))),
        (∀ (x y : Fin (t₁ + 1)), H₁.Adj x y ↔ H₂.Adj ⟨x.1, by omega⟩ ⟨y.1, by omega⟩) →
        Nat.pair j₁ ((algFor (phaseCap f hf_unbdd j₁)).color t₁ H₁) =
          Nat.pair j₂ ((algFor (phaseCap f hf_unbdd j₂)).color t₂ H₂) := by
      intro j₁ j₂ t₁ t₂ hj ht H₁ H₂ hadj
      subst hj; subst ht
      congr 2
      ext x y
      exact hadj x y
    apply hEqPair (phaseBucket f v.1) j (B.card - 1) r.1 hv_b (by omega)
    intro x y
    simp only [comap_adj, Fin.castLEEmb_apply, prefixGraph_adj]
    have hx := heB_val ⟨x.1, by omega⟩
    have hy := heB_val ⟨y.1, by omega⟩
    have hx' : (⟨(eB ⟨x.1, by omega⟩).1,
        lt_of_lt_of_le (eB ⟨x.1, by omega⟩).2 (Nat.succ_le_of_lt v.2)⟩ : Fin n) =
        ej ⟨x.1, by omega⟩ := Fin.ext hx
    have hy' : (⟨(eB ⟨y.1, by omega⟩).1,
        lt_of_lt_of_le (eB ⟨y.1, by omega⟩).2 (Nat.succ_le_of_lt v.2)⟩ : Fin n) =
        ej ⟨y.1, by omega⟩ := Fin.ext hy
    change G.Adj ⟨(eB ⟨x.1, by omega⟩).1, _⟩ ⟨(eB ⟨y.1, by omega⟩).1, _⟩ ↔
      G.Adj (ej ⟨x.1, by omega⟩) (ej ⟨y.1, by omega⟩)
    rw [hx', hy']
  constructor
  · rw [OnlineColoringAlg.validOn_iff]
    intro u v huv
    by_cases hjb : phaseBucket f u.1 = phaseBucket f v.1
    · set j := phaseBucket f u.1
      have hu_mem : u ∈ (Vj j : Set (Fin n)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hv_mem : v ∈ (Vj j : Set (Fin n)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjb.symm⟩
      let ej := (Vj j).orderEmbOfFin rfl
      rw [← Finset.range_orderEmbOfFin (Vj j) rfl] at hu_mem hv_mem
      obtain ⟨ru, hru⟩ := hu_mem
      obtain ⟨rv, hrv⟩ := hv_mem
      obtain ⟨hm, hAu⟩ := hrun_bucket j ru
      obtain ⟨_, hAv⟩ := hrun_bucket j rv
      have hAu' : A.run G u = Nat.pair j ((algFor (phaseCap f hf_unbdd j)).run
          (isolatedPad hm (G.comap ej.toEmbedding)) (Fin.castLE hm ru)) := by
        simpa [hru] using hAu
      have hAv' : A.run G v = Nat.pair j ((algFor (phaseCap f hf_unbdd j)).run
          (isolatedPad hm (G.comap ej.toEmbedding)) (Fin.castLE hm rv)) := by
        simpa [hrv] using hAv
      rw [hAu', hAv']
      have hCpad : C (phaseCap f hf_unbdd j) (isolatedPad hm (G.comap ej.toEmbedding)) :=
        hPad.pad hm (hHered.comap ej.toEmbedding hG)
      have hval := (OnlineColoringAlg.validOn_iff _ _).mp (halg (phaseCap f hf_unbdd j) _ hCpad).1
      have hadj_pad : (isolatedPad hm (G.comap ej.toEmbedding)).Adj
          (Fin.castLE hm ru) (Fin.castLE hm rv) := by
        rw [isolatedPad_adj]
        refine ⟨ru.2, rv.2, ?_⟩
        rw [comap_adj]
        change G.Adj (ej ru) (ej rv)
        rw [hru, hrv]
        exact huv
      intro hpair
      exact hval _ _ hadj_pad (Nat.pair_eq_pair.mp hpair).2
    · have hu_mem : u ∈ (Vj (phaseBucket f u.1) : Set (Fin n)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hv_mem : v ∈ (Vj (phaseBucket f v.1) : Set (Fin n)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      rw [← Finset.range_orderEmbOfFin (Vj (phaseBucket f u.1)) rfl] at hu_mem
      rw [← Finset.range_orderEmbOfFin (Vj (phaseBucket f v.1)) rfl] at hv_mem
      obtain ⟨ru, hru⟩ := hu_mem
      obtain ⟨rv, hrv⟩ := hv_mem
      obtain ⟨_, hAu⟩ := hrun_bucket (phaseBucket f u.1) ru
      obtain ⟨_, hAv⟩ := hrun_bucket (phaseBucket f v.1) rv
      rw [← hru, ← hrv, hAu, hAv]
      intro hpair
      exact hjb (Nat.pair_eq_pair.mp hpair).1
  · by_cases hn0 : n = 0
    · subst hn0
      simp only [OnlineColoringAlg.numColors_zero, Nat.cast_zero]
      linarith [hf_nonneg 0]
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    set K := phaseBucket f (n - 1)
    have hbucket_real : ∀ j : ℕ, (((Vj j).image (A.run G)).card : ℝ) ≤ (2 : ℝ) ^ j := by
      intro j
      by_cases hne : (Vj j).Nonempty
      · set M := phaseCap f hf_unbdd j
        set ej := (Vj j).orderEmbOfFin rfl
        have hm : (Vj j).card ≤ M := hcard_le_cap j hne
        have hsub_img : (Vj j).image (A.run G) ⊆
            (Finset.univ.image ((algFor M).run (isolatedPad hm (G.comap ej.toEmbedding)))).image
              (Nat.pair j) := by
          intro c hc
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
          have hv' : v ∈ (Vj j : Set (Fin n)) := hv
          rw [← Finset.range_orderEmbOfFin (Vj j) rfl] at hv'
          obtain ⟨r, hr⟩ := hv'
          obtain ⟨_, hrun⟩ := hrun_bucket j r
          rw [← hr, hrun]
          exact Finset.mem_image_of_mem _
            (Finset.mem_image_of_mem _ (Finset.mem_univ (Fin.castLE hm r)))
        have hcard_nat : ((Vj j).image (A.run G)).card ≤
            (algFor M).numColors (isolatedPad hm (G.comap ej.toEmbedding)) := by
          rw [OnlineColoringAlg.numColors_eq]
          exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
        obtain ⟨v, hv⟩ := hne
        have hv_b : phaseBucket f v.1 = j := (Finset.mem_filter.mp hv).2
        have hcap_le := (phaseCap_ge_and_le hf_mono hf_unbdd
          (hv_b ▸ phaseBucket_spec f v.1)).2
        have hCpad := hPad.pad hm (hHered.comap ej.toEmbedding hG)
        have hbound := (halg M _ hCpad).2
        exact (Nat.cast_le.mpr hcard_nat).trans (hbound.trans hcap_le)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp only [Finset.image_empty, Finset.card_empty, Nat.cast_zero]
        positivity
    have hcover : Finset.univ.image (A.run G) ⊆
        (Finset.range (K + 1)).biUnion (fun j ↦ (Vj j).image (A.run G)) := by
      intro c hc
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hc
      refine Finset.mem_biUnion.mpr ⟨phaseBucket f v.1, ?_, ?_⟩
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (phaseBucket_mono hf_mono (by omega)))
      · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    have hsum_le : (A.numColors G : ℝ) ≤ ∑ j ∈ Finset.range (K + 1), (2 : ℝ) ^ j := by
      have hnat : A.numColors G ≤ ∑ j ∈ Finset.range (K + 1), ((Vj j).image (A.run G)).card := by
        rw [OnlineColoringAlg.numColors_eq]
        exact (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      calc (A.numColors G : ℝ)
          ≤ ((∑ j ∈ Finset.range (K + 1), ((Vj j).image (A.run G)).card : ℕ) : ℝ) :=
            Nat.cast_le.mpr hnat
        _ = ∑ j ∈ Finset.range (K + 1), (((Vj j).image (A.run G)).card : ℝ) := by push_cast; rfl
        _ ≤ ∑ j ∈ Finset.range (K + 1), (2 : ℝ) ^ j := Finset.sum_le_sum fun j _ ↦ hbucket_real j
    by_cases hK0 : K = 0
    · have h1 : (A.numColors G : ℝ) ≤ 1 := by simpa [hK0] using hsum_le
      have hfn_ge_one : (1 : ℝ) ≤ f n := by
        have hpos_c : (1 : ℝ) ≤ ((algFor n).numColors G : ℝ) := by
          exact_mod_cast (algFor n).one_le_numColors hn_pos G
        exact hpos_c.trans (halg n G hG).2
      linarith
    · have hK_pos : 1 ≤ K := Nat.pos_of_ne_zero hK0
      have hfn_gt : (2 : ℝ) ^ (K - 1) < f n := by
        have h := phaseBucket_min (f := f) (t := n - 1) (j := K - 1) (by omega)
        rwa [Nat.sub_add_cancel hn_pos] at h
      have hgeom : ∑ j ∈ Finset.range (K + 1), (2 : ℝ) ^ j = (2 : ℝ) ^ (K + 1) - 1 := by
        have h := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (K + 1)
        linarith
      have hpow_eq : (2 : ℝ) ^ (K + 1) = 4 * (2 : ℝ) ^ (K - 1) := by
        have hKeq : K + 1 = (K - 1) + 2 := by omega
        rw [hKeq, pow_add]
        ring
      linarith

/-! ### 3. Theorem `thm:kierstead` (Kierstead's `O(n^(1/2))`-Color Algorithm) -/

/-- State of Kierstead's algorithm (`main.tex:206-218`): First-Fit colors assigned to vertices in
`1..s`, and the list of good sets `X_1, …, X_r` (each a neighborhood `N(w_i)`). -/
@[ext]
structure KiersteadState where
  /-- Color assigned to each vertex processed so far. -/
  col : ℕ → ℕ
  /-- Current list of good sets `X_0, …, X_{r-1}`. -/
  goodSets : List (Finset ℕ)

/-- Single online step of Kierstead's algorithm with First-Fit palette size `s`
(`main.tex:211-215`). -/
noncomputable def kiersteadStep (s : ℕ) (t : ℕ) (st : KiersteadState) (adj : Fin t → Prop) :
    KiersteadState × ℕ := by
  classical
  let nbrs : Finset ℕ := (Finset.univ.filter adj).image Fin.val
  let nbrCols : Finset ℕ := nbrs.image st.col
  let cFF := mex nbrCols
  if cFF < s then
    exact (⟨Function.update st.col t cFF, st.goodSets⟩, cFF)
  else
    match st.goodSets.findIdx? (fun X ↦ (X ∩ nbrs).Nonempty) with
    | some idx =>
      let c := s + idx
      exact (⟨Function.update st.col t c, st.goodSets⟩, c)
    | none =>
      let r := st.goodSets.length
      let c := s + r
      exact (⟨Function.update st.col t c, st.goodSets ++ [nbrs]⟩, c)

/-- Kierstead's deterministic online coloring algorithm for known vertex count `n`
(`main.tex:206-218`). -/
noncomputable def kiersteadAlgKnown (n : ℕ) : OnlineColoringAlg :=
  OnlineColoringAlg.ofStateful ⟨fun _ ↦ 0, []⟩ (kiersteadStep (Nat.ceil (Real.sqrt (n : ℝ))))

private def finsetListUnion (L : List (Finset ℕ)) : Finset ℕ :=
  L.foldr (· ∪ ·) ∅

private theorem mem_finsetListUnion {L : List (Finset ℕ)} {x : ℕ} :
    x ∈ finsetListUnion L ↔ ∃ X ∈ L, x ∈ X := by
  induction L with
  | nil => simp [finsetListUnion]
  | cons Z zs ih =>
    simp only [finsetListUnion, List.foldr_cons, Finset.mem_union]
    rw [show zs.foldr (· ∪ ·) ∅ = finsetListUnion zs from rfl, ih]
    constructor
    · rintro (hxZ | ⟨Y, hY, hxY⟩)
      · exact ⟨Z, List.mem_cons_self, hxZ⟩
      · exact ⟨Y, List.mem_cons_of_mem Z hY, hxY⟩
    · rintro ⟨Y, hY, hxY⟩
      rcases List.mem_cons.mp hY with rfl | hY'
      · exact Or.inl hxY
      · exact Or.inr ⟨Y, hY', hxY⟩

private theorem length_mul_le_card_finsetListUnion {s : ℕ} {L : List (Finset ℕ)}
    (hpw : L.Pairwise Disjoint) (hsz : ∀ X ∈ L, s ≤ X.card) :
    L.length * s ≤ (finsetListUnion L).card := by
  induction L with
  | nil => simp [finsetListUnion]
  | cons X rest ih =>
    simp only [List.pairwise_cons] at hpw
    have hdisj : Disjoint X (finsetListUnion rest) := by
      rw [Finset.disjoint_left]
      intro a ha hmem
      obtain ⟨Y, hY, haY⟩ := mem_finsetListUnion.mp hmem
      exact Finset.disjoint_left.mp (hpw.1 Y hY) ha haY
    have hcard : (finsetListUnion (X :: rest)).card = X.card + (finsetListUnion rest).card :=
      Finset.card_union_of_disjoint hdisj
    have hX := hsz X List.mem_cons_self
    have hrest := ih hpw.2 (fun Y hY ↦ hsz Y (List.mem_cons_of_mem X hY))
    simp only [List.length_cons]
    rw [hcard]
    nlinarith

private structure KiersteadInv (s : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (hk : k ≤ n) :
    Prop where
  col_eq : ∀ u : Fin n, u.1 < k →
    (OnlineColoringAlg.stateAt ⟨fun _ ↦ 0, []⟩ (kiersteadStep s) G k hk).col u.1 =
      (OnlineColoringAlg.ofStateful ⟨fun _ ↦ 0, []⟩ (kiersteadStep s)).run G u
  sets_sub : ∀ X ∈ (OnlineColoringAlg.stateAt ⟨fun _ ↦ 0, []⟩ (kiersteadStep s) G k hk).goodSets,
    ∀ x ∈ X, x < k
  sets_size : ∀ X ∈ (OnlineColoringAlg.stateAt ⟨fun _ ↦ 0, []⟩ (kiersteadStep s) G k hk).goodSets,
    s ≤ X.card
  sets_disjoint :
    (OnlineColoringAlg.stateAt ⟨fun _ ↦ 0, []⟩ (kiersteadStep s) G k hk).goodSets.Pairwise
      Disjoint
  sets_witness :
    ∀ X ∈ (OnlineColoringAlg.stateAt ⟨fun _ ↦ 0, []⟩ (kiersteadStep s) G k hk).goodSets,
      ∃ w : Fin n, w.1 < k ∧ ∀ x ∈ X, ∃ hx : x < n, G.Adj ⟨x, hx⟩ w
  color_of_ge : ∀ (u : Fin n), u.1 < k →
    s ≤ (OnlineColoringAlg.ofStateful ⟨fun _ ↦ 0, []⟩ (kiersteadStep s)).run G u →
    ∃ idx, ∃ hidx : idx <
      (OnlineColoringAlg.stateAt ⟨fun _ ↦ 0, []⟩ (kiersteadStep s) G k hk).goodSets.length,
      (OnlineColoringAlg.ofStateful ⟨fun _ ↦ 0, []⟩ (kiersteadStep s)).run G u = s + idx ∧
      ∃ x ∈ (OnlineColoringAlg.stateAt ⟨fun _ ↦ 0, []⟩ (kiersteadStep s) G k hk).goodSets[idx],
        ∃ hx : x < n, G.Adj u ⟨x, hx⟩
  color_lt_bound : ∀ (u : Fin n), u.1 < k →
    (OnlineColoringAlg.ofStateful ⟨fun _ ↦ 0, []⟩ (kiersteadStep s)).run G u <
      s + (OnlineColoringAlg.stateAt ⟨fun _ ↦ 0, []⟩ (kiersteadStep s) G k hk).goodSets.length

private theorem kiersteadInv_holds {s n : ℕ} (hs : 1 ≤ s) (G : SimpleGraph (Fin n)) :
    ∀ (k : ℕ) (hk : k ≤ n), KiersteadInv s G k hk
  | 0, hk =>
    { col_eq := fun _ hu ↦ by omega
      sets_sub := fun _ hX ↦ by rw [OnlineColoringAlg.stateAt_zero] at hX; simp at hX
      sets_size := fun _ hX ↦ by rw [OnlineColoringAlg.stateAt_zero] at hX; simp at hX
      sets_disjoint := by rw [OnlineColoringAlg.stateAt_zero]; simp
      sets_witness := fun _ hX ↦ by rw [OnlineColoringAlg.stateAt_zero] at hX; simp at hX
      color_of_ge := fun _ hu ↦ by omega
      color_lt_bound := fun _ hu ↦ by omega }
  | k + 1, hk => by
    classical
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have ih := kiersteadInv_holds hs G k hk'
    set A := OnlineColoringAlg.ofStateful ⟨fun _ ↦ 0, []⟩ (kiersteadStep s)
    set st := OnlineColoringAlg.stateAt ⟨fun _ ↦ 0, []⟩ (kiersteadStep s) G k hk'
    set v : Fin n := ⟨k, hk⟩
    set adj : Fin k → Prop := fun j ↦ G.Adj ⟨j.1, lt_of_lt_of_le j.2 hk'⟩ v
    set nbrs : Finset ℕ := (Finset.univ.filter adj).image Fin.val
    set nbrCols : Finset ℕ := nbrs.image st.col
    set cFF := mex nbrCols
    have hstep_eq : OnlineColoringAlg.stateAt ⟨fun _ ↦ 0, []⟩ (kiersteadStep s) G (k + 1) hk =
        (kiersteadStep s k st adj).1 :=
      OnlineColoringAlg.stateAt_succ _ _ G k hk
    have hrun_v : A.run G v = (kiersteadStep s k st adj).2 :=
      OnlineColoringAlg.run_ofStateful ⟨fun _ ↦ 0, []⟩ (kiersteadStep s) G v
    have hnbrs_spec : ∀ x ∈ nbrs, ∃ hx : x < k, G.Adj ⟨x, lt_of_lt_of_le hx hk'⟩ v := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨j.2, (Finset.mem_filter.mp hj).2⟩
    by_cases hcFF : cFF < s
    · have hst_next : OnlineColoringAlg.stateAt ⟨fun _ ↦ 0, []⟩ (kiersteadStep s) G (k + 1) hk =
          ⟨Function.update st.col k cFF, st.goodSets⟩ := by
        rw [hstep_eq]; simp [kiersteadStep, nbrs, nbrCols, cFF, hcFF]
      have hv_col : A.run G v = cFF := by
        rw [hrun_v]; simp [kiersteadStep, nbrs, nbrCols, cFF, hcFF]
      refine
        { col_eq := fun u hu ↦ by
            rw [hst_next]
            by_cases huk : u.1 = k
            · have huv : u = v := Fin.ext huk; subst huv
              change Function.update st.col k cFF k = A.run G v
              simp [hv_col]
            · simp only [Function.update_of_ne huk]; exact ih.col_eq u (by omega)
          sets_sub := fun X hX x hx ↦ by
            rw [hst_next] at hX
            exact Nat.lt_succ_of_lt (ih.sets_sub X hX x hx)
          sets_size := fun X hX ↦ by
            rw [hst_next] at hX; exact ih.sets_size X hX
          sets_disjoint := by rw [hst_next]; exact ih.sets_disjoint
          sets_witness := fun X hX ↦ by
            rw [hst_next] at hX
            obtain ⟨w, hw, hadj⟩ := ih.sets_witness X hX
            exact ⟨w, Nat.lt_succ_of_lt hw, hadj⟩
          color_of_ge := fun u hu hge ↦ by
            rw [hst_next]
            by_cases huk : u.1 = k
            · have huv : u = v := Fin.ext huk; subst huv
              have : s ≤ A.run G v := hge
              omega
            · exact ih.color_of_ge u (by omega) hge
          color_lt_bound := fun u hu ↦ by
            rw [hst_next]
            by_cases huk : u.1 = k
            · have huv : u = v := Fin.ext huk; subst huv
              change A.run G v < s + st.goodSets.length
              omega
            · exact ih.color_lt_bound u (by omega) }
    · cases hfind : st.goodSets.findIdx? (fun X ↦ decide (X ∩ nbrs).Nonempty) with
      | some idx =>
        have hidx_lt : idx < st.goodSets.length :=
          (List.findIdx?_eq_some_iff_findIdx_eq.mp hfind).1
        have hidx_pred : (st.goodSets[idx] ∩ nbrs).Nonempty := by
          have h := List.findIdx?_eq_some_iff_getElem.mp hfind
          exact of_decide_eq_true h.2.1
        have hst_next : OnlineColoringAlg.stateAt ⟨fun _ ↦ 0, []⟩ (kiersteadStep s) G (k + 1) hk =
            ⟨Function.update st.col k (s + idx), st.goodSets⟩ := by
          rw [hstep_eq]
          simp [kiersteadStep, nbrs, nbrCols, cFF, hcFF, hfind]
        have hv_col : A.run G v = s + idx := by
          rw [hrun_v]
          simp [kiersteadStep, nbrs, nbrCols, cFF, hcFF, hfind]
        refine
          { col_eq := fun u hu ↦ by
              rw [hst_next]
              by_cases huk : u.1 = k
              · have huv : u = v := Fin.ext huk; subst huv
                change Function.update st.col k (s + idx) k = A.run G v
                simp [hv_col]
              · simp only [Function.update_of_ne huk]; exact ih.col_eq u (by omega)
            sets_sub := fun X hX x hx ↦ by
              rw [hst_next] at hX
              exact Nat.lt_succ_of_lt (ih.sets_sub X hX x hx)
            sets_size := fun X hX ↦ by
              rw [hst_next] at hX; exact ih.sets_size X hX
            sets_disjoint := by rw [hst_next]; exact ih.sets_disjoint
            sets_witness := fun X hX ↦ by
              rw [hst_next] at hX
              obtain ⟨w, hw, hadj⟩ := ih.sets_witness X hX
              exact ⟨w, Nat.lt_succ_of_lt hw, hadj⟩
            color_of_ge := fun u hu hge ↦ by
              rw [hst_next]
              by_cases huk : u.1 = k
              · have huv : u = v := Fin.ext huk; subst huv
                obtain ⟨x, hx⟩ := hidx_pred
                obtain ⟨hxX, hxnbr⟩ := Finset.mem_inter.mp hx
                obtain ⟨hxk, hadj⟩ := hnbrs_spec x hxnbr
                exact ⟨idx, hidx_lt, hv_col, x, hxX, lt_of_lt_of_le hxk hk', hadj.symm⟩
              · exact ih.color_of_ge u (by omega) hge
            color_lt_bound := fun u hu ↦ by
              rw [hst_next]
              by_cases huk : u.1 = k
              · have huv : u = v := Fin.ext huk; subst huv
                change A.run G v < s + st.goodSets.length
                omega
              · exact ih.color_lt_bound u (by omega) }
      | none =>
        have hst_next : OnlineColoringAlg.stateAt ⟨fun _ ↦ 0, []⟩ (kiersteadStep s) G (k + 1) hk =
            ⟨Function.update st.col k (s + st.goodSets.length), st.goodSets ++ [nbrs]⟩ := by
          rw [hstep_eq]
          simp [kiersteadStep, nbrs, nbrCols, cFF, hcFF, hfind]
        have hv_col : A.run G v = s + st.goodSets.length := by
          rw [hrun_v]
          simp [kiersteadStep, nbrs, nbrCols, cFF, hcFF, hfind]
        have hnbrs_card : s ≤ nbrs.card := by
          have hs_le_cFF : s ≤ cFF := Nat.le_of_not_lt hcFF
          exact (hs_le_cFF.trans (mex_le_card nbrCols)).trans Finset.card_image_le
        have hnbrs_disj : ∀ X ∈ st.goodSets, Disjoint X nbrs := by
          intro X hX
          have hfalse : decide (X ∩ nbrs).Nonempty = false :=
            List.findIdx?_eq_none_iff.mp hfind X hX
          have hempty : X ∩ nbrs = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp (of_decide_eq_false hfalse)
          exact Finset.disjoint_iff_inter_eq_empty.mpr hempty
        refine
          { col_eq := fun u hu ↦ by
              rw [hst_next]
              by_cases huk : u.1 = k
              · have huv : u = v := Fin.ext huk; subst huv
                change Function.update st.col k (s + st.goodSets.length) k = A.run G v
                simp [hv_col]
              · simp only [Function.update_of_ne huk]; exact ih.col_eq u (by omega)
            sets_sub := fun X hX x hx ↦ by
              rw [hst_next] at hX
              simp only [List.mem_append, List.mem_singleton] at hX
              rcases hX with hXold | rfl
              · exact Nat.lt_succ_of_lt (ih.sets_sub X hXold x hx)
              · exact Nat.lt_succ_of_lt (hnbrs_spec x hx).1
            sets_size := fun X hX ↦ by
              rw [hst_next] at hX
              simp only [List.mem_append, List.mem_singleton] at hX
              rcases hX with hXold | rfl
              · exact ih.sets_size X hXold
              · exact hnbrs_card
            sets_disjoint := by
              rw [hst_next, List.pairwise_append]
              exact ⟨ih.sets_disjoint, List.pairwise_singleton _ _, fun X hX Y hY ↦ by
                simp only [List.mem_singleton] at hY; subst hY; exact hnbrs_disj X hX⟩
            sets_witness := fun X hX ↦ by
              rw [hst_next] at hX
              simp only [List.mem_append, List.mem_singleton] at hX
              rcases hX with hXold | rfl
              · obtain ⟨w, hw, hadj⟩ := ih.sets_witness X hXold
                exact ⟨w, Nat.lt_succ_of_lt hw, hadj⟩
              · exact ⟨v, Nat.lt_succ_self k, fun x hx ↦
                  let ⟨hxk, hadj⟩ := hnbrs_spec x hx
                  ⟨lt_of_lt_of_le hxk hk', hadj⟩⟩
            color_of_ge := fun u hu hge ↦ by
              rw [hst_next]
              by_cases huk : u.1 = k
              · have huv : u = v := Fin.ext huk; subst huv
                have hne : nbrs.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hs hnbrs_card)
                obtain ⟨x, hx⟩ := hne
                obtain ⟨hxk, hadj⟩ := hnbrs_spec x hx
                refine ⟨st.goodSets.length, by simp, hv_col, x, ?_,
                  lt_of_lt_of_le hxk hk', hadj.symm⟩
                simp [hx]
              · obtain ⟨idx, hidx, hcol, x, hx, hxn, hadj⟩ := ih.color_of_ge u (by omega) hge
                have hidx' : idx < st.goodSets.length := hidx
                refine ⟨idx, by simp; omega, hcol, x, ?_, hxn, hadj⟩
                simpa [List.getElem_append_left hidx'] using hx
            color_lt_bound := fun u hu ↦ by
              rw [hst_next]
              simp only [List.length_append, List.length_singleton]
              by_cases huk : u.1 = k
              · have huv : u = v := Fin.ext huk; subst huv
                change A.run G v < s + (st.goodSets.length + 1)
                omega
              · have hlt' : A.run G u < s + st.goodSets.length := ih.color_lt_bound u (by omega)
                change A.run G u < s + (st.goodSets.length + 1)
                omega }

/-- Fixed-`n` correctness and bound of Kierstead's algorithm (`main.tex:206-218`): for every
`n`-vertex graph with odd girth at least `7`, `kiersteadAlgKnown n` produces a proper coloring
using at most `2 * ⌈√n⌉` colors. -/
theorem thm_kierstead_known (n : ℕ) (G : SimpleGraph (Fin n)) (hg : (7 : ℕ∞) ≤ G.eoddGirth) :
    (kiersteadAlgKnown n).ValidOn G ∧
      (kiersteadAlgKnown n).numColors G ≤ 2 * Nat.ceil (Real.sqrt (n : ℝ)) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨OnlineColoringAlg.validOn_zero _ G, by simp⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  set s : ℕ := Nat.ceil (Real.sqrt (n : ℝ))
  have hs_pos : 1 ≤ s := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      linarith
    have : (1 : ℝ) ≤ (s : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hinv := kiersteadInv_holds hs_pos G n le_rfl
  set st := OnlineColoringAlg.stateAt ⟨fun _ ↦ 0, []⟩ (kiersteadStep s) G n le_rfl
  constructor
  · rw [OnlineColoringAlg.validOn_iff]
    intro u v huv
    change (OnlineColoringAlg.ofStateful ⟨fun _ ↦ 0, []⟩ (kiersteadStep s)).run G u ≠
      (OnlineColoringAlg.ofStateful ⟨fun _ ↦ 0, []⟩ (kiersteadStep s)).run G v
    set A := OnlineColoringAlg.ofStateful ⟨fun _ ↦ 0, []⟩ (kiersteadStep s)
    by_cases hu_lt : A.run G u < s
    · by_cases hv_lt : A.run G v < s
      · wlog hlt : u.1 < v.1 generalizing u v
        · have hne : u.1 ≠ v.1 := fun h ↦ G.ne_of_adj huv (Fin.ext h)
          exact (this v u huv.symm hv_lt hu_lt (by omega)).symm
        intro heq
        have hinv_v := kiersteadInv_holds hs_pos G v.1 (le_of_lt v.2)
        have hrun_v : A.run G v =
            (kiersteadStep s v.1
              (OnlineColoringAlg.stateAt ⟨fun _ ↦ 0, []⟩ (kiersteadStep s) G v.1 (le_of_lt v.2))
              (fun j ↦ G.Adj ⟨j.1, lt_trans j.2 v.2⟩ v)).2 :=
          OnlineColoringAlg.run_ofStateful ⟨fun _ ↦ 0, []⟩ (kiersteadStep s) G v
        set stv := OnlineColoringAlg.stateAt ⟨fun _ ↦ 0, []⟩ (kiersteadStep s) G v.1 (le_of_lt v.2)
        set nbrs : Finset ℕ := (Finset.univ.filter
          (fun j : Fin v.1 ↦ G.Adj ⟨j.1, lt_trans j.2 v.2⟩ v)).image Fin.val
        have hmem_nbrs : u.1 ∈ nbrs := by
          refine Finset.mem_image.mpr ⟨⟨u.1, hlt⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact huv
        have hmem_cols : A.run G u ∈ nbrs.image stv.col := by
          refine Finset.mem_image.mpr ⟨u.1, hmem_nbrs, ?_⟩
          exact hinv_v.col_eq u hlt
        dsimp only [kiersteadStep] at hrun_v
        split_ifs at hrun_v with hcFF
        · rw [heq, hrun_v] at hmem_cols
          exact mex_notMem _ hmem_cols
        · cases hfind : stv.goodSets.findIdx? _ with
          | some idx => rw [hfind] at hrun_v; dsimp only at hrun_v; omega
          | none => rw [hfind] at hrun_v; dsimp only at hrun_v; omega
      · omega
    · by_cases hv_lt : A.run G v < s
      · omega
      · intro heq
        have hu_ge : s ≤ A.run G u := Nat.le_of_not_lt hu_lt
        have hv_ge : s ≤ A.run G v := Nat.le_of_not_lt hv_lt
        obtain ⟨iu, hiu, hcu, xu, hxu, hxun, hadju⟩ := hinv.color_of_ge u u.2 hu_ge
        obtain ⟨iv, hiv, hcv, xv, hxv, hxvn, hadjv⟩ := hinv.color_of_ge v v.2 hv_ge
        have hcu' : A.run G u = s + iu := hcu
        have hcv' : A.run G v = s + iv := hcv
        have hidx_eq : iu = iv := by omega
        subst hidx_eq
        obtain ⟨w, _, hw⟩ := hinv.sets_witness st.goodSets[iu] (List.getElem_mem hiu)
        obtain ⟨_, hxu_w⟩ := hw xu hxu
        obtain ⟨_, hxv_w⟩ := hw xv hxv
        have hX_diam : evenDiam G (G.neighborSet w) ≤ ((2 : ℕ) : ℕ∞) :=
          evenDiam_neighborSet_le_two G w
        exact not_adj_of_evenDiam_le hX_diam hg hxu_w.symm hxv_w.symm hadju hadjv huv
  · have hr_le_s : st.goodSets.length ≤ s := by
      have hsum_card : st.goodSets.length * s ≤ (finsetListUnion st.goodSets).card :=
        length_mul_le_card_finsetListUnion hinv.sets_disjoint hinv.sets_size
      have hunion_sub : finsetListUnion st.goodSets ⊆ Finset.range n := by
        intro x hx
        obtain ⟨X, hX, hxX⟩ := mem_finsetListUnion.mp hx
        exact Finset.mem_range.mpr (hinv.sets_sub X hX x hxX)
      have hcard_le_n : (finsetListUnion st.goodSets).card ≤ n := by
        simpa using Finset.card_le_card hunion_sub
      have hn_le_ss : n ≤ s * s := by
        have h1 : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          (Real.mul_self_sqrt (by positivity)).symm
        have h2 : Real.sqrt (n : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
        have h3 : (n : ℝ) ≤ (s : ℝ) * (s : ℝ) := by nlinarith [Real.sqrt_nonneg (n : ℝ)]
        exact_mod_cast h3
      have hprod : st.goodSets.length * s ≤ s * s := hsum_card.trans (hcard_le_n.trans hn_le_ss)
      exact Nat.le_of_mul_le_mul_right hprod (by omega)
    apply OnlineColoringAlg.numColors_le_of_forall_lt
    intro u
    have hlt : (kiersteadAlgKnown n).run G u < s + st.goodSets.length :=
      hinv.color_lt_bound u u.2
    omega

/-- Theorem `thm:kierstead` (`main.tex:202-204`, Kierstead 1998): for graphs of odd girth at least
`7`, there exists a deterministic online coloring algorithm (not knowing `n` in advance) that uses
`O(n^(1/2))` colors (explicitly at most `16 * n^(1/2)` colors). -/
theorem thm_kierstead :
    ∃ (A : OnlineColoringAlg) (C : ℝ), 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (7 : ℕ∞) ≤ G.eoddGirth →
        A.ValidOn G ∧ (A.numColors G : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2) := by
  let f : ℕ → ℝ := fun n ↦ 2 * (Nat.ceil (Real.sqrt (n : ℝ)) : ℝ)
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n ↦ by positivity
  have hf_mono : Monotone f := by
    intro a b hab
    dsimp only [f]
    have h1 : Real.sqrt (a : ℝ) ≤ Real.sqrt (b : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr hab)
    have h2 : Nat.ceil (Real.sqrt (a : ℝ)) ≤ Nat.ceil (Real.sqrt (b : ℝ)) :=
      Nat.ceil_mono h1
    have h3 : (Nat.ceil (Real.sqrt (a : ℝ)) : ℝ) ≤ (Nat.ceil (Real.sqrt (b : ℝ)) : ℝ) :=
      Nat.cast_le.mpr h2
    linarith
  have hf_unbdd : ∀ M : ℝ, ∃ n : ℕ, M < f n := by
    intro M
    let m : ℕ := Nat.ceil (max M 0) + 1
    refine ⟨m * m, ?_⟩
    dsimp only [f]
    have hsq : Real.sqrt ((m * m : ℕ) : ℝ) = (m : ℝ) := by
      rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg m)]
    rw [hsq, Nat.ceil_natCast]
    have hm_gt : M < (m : ℝ) := by
      have : M ≤ (Nat.ceil (max M 0) : ℝ) := (le_max_left M 0).trans (Nat.le_ceil _)
      push_cast [m]
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    linarith
  obtain ⟨A, hA⟩ := lem_n_is_known (oddGirthClass 7) (oddGirthClass_isHereditary 7)
    (oddGirthClass_closedUnderIsolatedPad 7) f hf_nonneg hf_mono hf_unbdd kiersteadAlgKnown
    (fun n G hG ↦ by
      rw [oddGirthClass_iff] at hG
      obtain ⟨hv, hc⟩ := thm_kierstead_known n G hG
      refine ⟨hv, ?_⟩
      dsimp only [f]
      have hcast : ((kiersteadAlgKnown n).numColors G : ℝ) ≤
          ((2 * Nat.ceil (Real.sqrt (n : ℝ)) : ℕ) : ℝ) := Nat.cast_le.mpr hc
      push_cast at hcast
      exact hcast)
  refine ⟨A, 16, by norm_num, fun n G hG ↦ ?_⟩
  obtain ⟨hv, hc⟩ := hA n G ((oddGirthClass_iff 7 n G).mpr hG)
  refine ⟨hv, ?_⟩
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hsqrt_eq : (n : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (n : ℝ) := (Real.sqrt_eq_rpow (n : ℝ)).symm
  rw [hsqrt_eq]
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hceil : (Nat.ceil (Real.sqrt (n : ℝ)) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have := Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ))
    linarith
  dsimp only [f] at hc
  linarith

end Papers.arxiv_2604_27690
