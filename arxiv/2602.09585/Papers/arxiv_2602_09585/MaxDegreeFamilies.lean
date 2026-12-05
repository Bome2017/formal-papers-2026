module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryan Sanghi, Anubhav Dhar, Sudeshna Kolay,
   "On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs",
   arXiv:2602.09585 (v1), https://arxiv.org/abs/2602.09585v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09585.Defs
public import Papers.arxiv_2602_09585.ConcreteGraphs
public import Papers.arxiv_2602_09585.MaxDegreeTools
public import Papers.arxiv_2602_09585.MaxDegreeBounds
public import Papers.arxiv_2602_09585.MaxDegreeLocalBounds

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Degree Growth Constants for `H_s`, `G_4'`, `G_4''`, `ℋ_4`, and `L_n`

This module computes the exact degree growth constants and asymptotic formulas for the witness
graphs `H_s`, `G_4'`, `G_4''`, the graph family `ℋ_4`, and the infinite family `L_n` from
Section 3.2 of Aryan Sanghi, Anubhav Dhar, and Sudeshna Kolay,
*"On Euler Paths and the Maximum Degree Growth of Iterated Higher Order Line Graphs"*
(`arXiv:2602.09585v1`), under standard Lean axioms.

## Main declarations

- **Concrete witness graphs**: `hsGraph_dgc`, `g4PrimeGraph_dgc`, `g4DoublePrimeGraph_dgc`.
- **The family `ℋ_4`**: `claim_h4_delta_triangle3`.
- **Infinite family `L_n`**: `isProlific_lnGraph`, `lnGraph_dgc`, `theorem_infcases`.

## Source correspondence

- `Maximum_degree.tex`: Claim 1 in `\label{G4M}` (lines 373–388), cases (a)–(e) and `H_s` in
  Claim 2 (lines 399–451), and `\label{infcases}` (lines 488–508).

## Formalization Notes

- `Source_Files/Maximum_degree.tex:327-329` (`\label{def:H_4}` in `arXiv:2602.09585v1`): the
  boundary adjustments omitting `IsProlific G` and `G.maxDegree ≤ 3` are carried by `IsInH4Prime`
  in `ConcreteGraphs.lean` (counterexample `counterexample_h4_literal` in
  `MaxDegreeClassification.lean`).
-/

public section

namespace Papers.arxiv_2602_09585

open SimpleGraph

/-! ### 0. Shared Helper Lemmas -/

section Helpers
private lemma two_zpow_ne_zero : (2 : ℚ) ≠ 0 := by norm_num
private lemma sym2_fin_ne {n : ℕ} {a b c d : Fin n} (hs : s(a, b) = s(c, d))
    (h : ¬ ((a.1 = c.1 ∧ b.1 = d.1) ∨ (a.1 = d.1 ∧ b.1 = c.1))) : False :=
  h (by rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
private lemma one_le_deg_of_adj {W : Type*} {H : SimpleGraph W} [Fintype W] [DecidableRel H.Adj]
    {u v : W} (huv : H.Adj u v) : 1 ≤ H.degree u :=
  (card_neighborFinset_eq_degree H u).symm ▸
    Finset.card_pos.mpr ⟨v, (mem_neighborFinset H u v).mpr huv⟩
private lemma degree_congr {W : Type*} {H : SimpleGraph W} {x y : W}
    [Fintype (H.neighborSet x)] [Fintype (H.neighborSet y)] (h : x = y) :
    H.degree x = H.degree y := by subst h; convert rfl
private lemma exists_eq_mk_left_of_mem {U : Type*} {e : Sym2 U} {w : U} (hw : w ∈ e) :
    ∃ y : U, e = s(w, y) := by
  induction e using Sym2.ind with | _ a b =>
    exact (Sym2.mem_iff.mp hw).elim (fun h ↦ h ▸ ⟨b, rfl⟩) (fun h ↦ h ▸ ⟨a, Sym2.eq_swap⟩)
private lemma edgeSet_ne_of_val {W : Type*} {G : SimpleGraph W} {e₁ e₂ : G.edgeSet}
    (h : (e₁ : Sym2 W) ≠ (e₂ : Sym2 W)) : e₁ ≠ e₂ := fun heq ↦ h (congrArg Subtype.val heq)
private lemma sym2_mk_ne {W : Type*} {a b c d : W}
    (h1 : a ≠ c ∨ b ≠ d) (h2 : a ≠ d ∨ b ≠ c) : s(a, b) ≠ s(c, d) := fun h ↦ by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact h1.elim (· rfl) (· rfl) | exact h2.elim (· rfl) (· rfl)
private lemma lineGraph_adj_of {W : Type*} {G : SimpleGraph W} (e₁ e₂ : G.edgeSet)
    (hne : (e₁ : Sym2 W) ≠ (e₂ : Sym2 W)) (v : W) (h1 : v ∈ (e₁ : Sym2 W))
    (h2 : v ∈ (e₂ : Sym2 W)) : G.lineGraph.Adj e₁ e₂ :=
  lineGraph_adj_iff_exists.mpr ⟨edgeSet_ne_of_val hne, v, h1, h2⟩
private lemma lineGraph_adj_left {W : Type*} {G : SimpleGraph W} {u a b : W}
    (hab : a ≠ b) (hua : G.Adj u a) (hub : G.Adj u b) :
    G.lineGraph.Adj ⟨s(u, a), hua⟩ ⟨s(u, b), hub⟩ :=
  lineGraph_adj_of _ _ (sym2_mk_ne (.inr hab) (.inl hub.ne)) u
    (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
private lemma degree_lineGraph_edgeSet {W : Type*} {G : SimpleGraph W} [Fintype W]
    [DecidableEq W] [DecidableRel G.Adj] {e : G.edgeSet} {a b : W}
    (he : (e : Sym2 W) = s(a, b)) : G.lineGraph.degree e = G.degree a + G.degree b - 2 := by
  have hab : G.Adj a b := by have h := e.2; rwa [he, SimpleGraph.mem_edgeSet] at h
  rw [show e = ⟨s(a, b), hab⟩ from Subtype.ext he, degree_lineGraph_edge hab]
private lemma fin_deg_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (S : Finset (Fin n)) (k : ℕ) (h1 : ∀ w, G.Adj v w ↔ w ∈ S) (h2 : S.card = k) :
    G.degree v = k := by
  rw [← card_neighborFinset_eq_degree, ← h2]; congr 1; ext w; rw [mem_neighborFinset, h1 w]
private lemma finDeg_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) {k : ℕ} (h : (Finset.univ.filter (G.Adj v)).card = k) : G.degree v = k := by
  rw [← card_neighborFinset_eq_degree, ← h]; congr 1; ext w; simp

private lemma lineGraph_path_iso_of_steps {W : Type*} {G : SimpleGraph W} [Fintype W]
    [DecidableEq W] [DecidableRel G.Adj] {l : ℕ} (e : Fin l → G.edgeSet)
    (hdelta : ∀ x, IsDeltaVertex G.lineGraph x ↔ ∃ i, x = e i)
    (hstep : ∀ i j : Fin l, i.1 + 1 = j.1 → G.lineGraph.Adj (e i) (e j))
    (hdisj : ∀ i j : Fin l, i.1 + 1 < j.1 →
      ∀ v : W, ¬ (v ∈ (e i : Sym2 W) ∧ v ∈ (e j : Sym2 W))) :
    Nonempty (G.lineGraph.induce {x | IsDeltaVertex G.lineGraph x} ≃g pathGraph l) := by
  classical
  have mem_s (x : Sym2 W) : ∃ a, a ∈ x := by
    induction x using Sym2.ind with | _ a _ => exact ⟨a, Sym2.mem_mk_left _ _⟩
  have he_inj : Function.Injective e := fun i j hij ↦ by_contra fun hne ↦ by
    have hne' := Fin.val_ne_of_ne hne
    rcases (by omega : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 ∨ i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) with
      h | h | h | h
    · exact G.lineGraph.loopless.irrefl _ (hij ▸ hstep i j h)
    · exact G.lineGraph.loopless.irrefl _ (hij ▸ hstep j i h)
    · obtain ⟨a, ha⟩ := mem_s (e i : Sym2 W); exact hdisj i j h a ⟨ha, hij ▸ ha⟩
    · obtain ⟨a, ha⟩ := mem_s (e i : Sym2 W); exact hdisj j i h a ⟨hij ▸ ha, ha⟩
  refine ⟨Iso.symm ⟨Equiv.ofBijective (fun i ↦ ⟨e i, (hdelta _).mpr ⟨i, rfl⟩⟩)
    ⟨fun _ _ h ↦ he_inj (congrArg Subtype.val h),
     fun ⟨x, hx⟩ ↦ let ⟨i, hi⟩ := (hdelta x).mp hx; ⟨i, Subtype.ext hi.symm⟩⟩,
    fun {i j} ↦ ⟨fun hadj ↦ pathGraph_adj.mpr (by
      have hij : i ≠ j := fun h ↦ by subst h; exact G.lineGraph.loopless.irrefl _ hadj
      by_contra hnot; obtain ⟨_, v, h1, h2⟩ := lineGraph_adj_iff_exists.mp hadj
      rcases (by have := Fin.val_ne_of_ne hij; omega : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) with h | h
      · exact hdisj i j h v ⟨h1, h2⟩
      · exact hdisj j i h v ⟨h2, h1⟩),
    fun h ↦ (pathGraph_adj.mp h).elim (hstep i j) fun h' ↦ (hstep j i h').symm⟩⟩⟩

private lemma three_le_dpe_lineGraph {W : Type*} {G : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] (hmaxL : G.lineGraph.maxDegree = 3) {u₁ u₂ u₃ v₁ v₂ v₃ : G.edgeSet}
    (hu1 : G.lineGraph.degree u₁ = 3) (hu2 : G.lineGraph.degree u₂ = 3)
    (hu3 : G.lineGraph.degree u₃ = 3) (hv1 : G.lineGraph.degree v₁ = 2)
    (hv2 : G.lineGraph.degree v₂ = 2) (hv3 : G.lineGraph.degree v₃ = 2)
    (h1 : G.lineGraph.Adj u₁ v₁) (h2 : G.lineGraph.Adj u₂ v₂) (h3 : G.lineGraph.Adj u₃ v₃)
    (hs12 : u₁ ≠ u₂ ∨ v₁ ≠ v₂) (hs13 : u₁ ≠ u₃ ∨ v₁ ≠ v₃) (hs23 : u₂ ≠ u₃ ∨ v₂ ≠ v₃) :
    3 ≤ deltaToPredEdgeCount G.lineGraph := by
  let DPE := {e : G.lineGraph.edgeSet // ∃ u v : G.edgeSet, (e : Sym2 G.edgeSet) = s(u, v) ∧
    IsDeltaVertex G.lineGraph u ∧ IsDeltaPredVertex G.lineGraph v}
  let mk1 u v h (hu : G.lineGraph.degree u = 3) (hv : G.lineGraph.degree v = 2) : DPE :=
    ⟨⟨s(u, v), h⟩, ⟨u, v, rfl, by rw [isDeltaVertex_def, hmaxL, hu],
      by rw [isDeltaPredVertex_def, hmaxL, hv]⟩⟩
  let mkD : Fin 3 → DPE
    | 0 => mk1 u₁ v₁ h1 hu1 hv1 | 1 => mk1 u₂ v₂ h2 hu2 hv2 | 2 => mk1 u₃ v₃ h3 hu3 hv3
  have ne_s {a b c d : G.edgeSet} (ha : G.lineGraph.degree a = 3) (hd : G.lineGraph.degree d = 2)
      (hn : a ≠ c ∨ b ≠ d) (h : s(a, b) = s(c, d)) : False :=
    (Sym2.eq_iff.mp h).elim (fun ⟨rfl, rfl⟩ ↦ hn.elim (· rfl) (· rfl)) fun ⟨rfl, rfl⟩ ↦ by omega
  rw [deltaToPredEdgeCount_def]
  refine (Nat.card_fin 3).symm.trans_le (Nat.card_le_card_of_injective mkD fun i j hij ↦ ?_)
  have hv := congrArg (fun x : DPE ↦ (x.1 : Sym2 G.edgeSet)) hij
  fin_cases i <;> fin_cases j <;> simp only [mkD, mk1] at hv <;>
    (first
      | rfl
      | exact (ne_s hu1 hv2 hs12 hv).elim | exact (ne_s hu1 hv2 hs12 hv.symm).elim
      | exact (ne_s hu1 hv3 hs13 hv).elim | exact (ne_s hu1 hv3 hs13 hv.symm).elim
      | exact (ne_s hu2 hv3 hs23 hv).elim | exact (ne_s hu2 hv3 hs23 hv.symm).elim)

private lemma dgc_of_lineGraph_delta_path {W : Type*} {G : SimpleGraph W} [Fintype W]
    [DecidableEq W] [DecidableRel G.Adj] (hprof : IsProlific G)
    (hmaxL : G.lineGraph.maxDegree = 3) {l : ℕ} (hl : 3 ≤ l)
    (hpath : Nonempty (G.lineGraph.induce {e | IsDeltaVertex G.lineGraph e} ≃g pathGraph l))
    (hedges : 3 ≤ deltaToPredEdgeCount G.lineGraph) :
    HasDeltaTriangle (iterLineGraph G (l + 1)) ∧ (iterLineGraph G (l + 1)).maxDegree = 2 ^ l + 1 ∧
      (∀ k : ℕ, k ≥ l + 1 → ((iterLineGraph G k).maxDegree : ℚ) =
        (8 - 1 / (2 : ℚ) ^ (l - 3)) * (2 : ℚ) ^ ((k : ℤ) - 4) + 2) ∧
      dgc G = 8 - 1 / (2 : ℚ) ^ (l - 3) := by
  obtain ⟨_, _, htri_L, hmax_L⟩ := lemma_long_delta_path (by omega : 1 ≤ l) hpath hedges
  have hiso := iterLineGraphLineGraphIso G l
  have htri := (iso_hasDeltaTriangle_iff hiso).mpr htri_L
  have hmax : (iterLineGraph G (l + 1)).maxDegree = 2 ^ l + 1 := by
    rw [hiso.maxDegree_eq, hmax_L, hmaxL]; simp
  have hk_eq : ∀ k : ℕ, k ≥ l + 1 → ((iterLineGraph G k).maxDegree : ℚ) =
      (8 - 1 / (2 : ℚ) ^ (l - 3)) * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := fun k hk ↦ by
    have hdf := observation_direct_formula htri hk
    rw [hmax, show (((2 ^ l + 1 : ℕ) : ℤ) - 2) = (2 : ℤ) ^ l - 1 by push_cast; ring] at hdf
    have hle := congrArg (Int.cast (R := ℚ)) hdf; push_cast at hle
    have hne : (2 : ℚ) ^ (l - 3) ≠ 0 := pow_ne_zero _ two_zpow_ne_zero
    have hpow1 : (2 : ℚ) ^ l = 8 * (2 : ℚ) ^ (l - 3) := by
      rw [show l = 3 + (l - 3) by omega, pow_add]; norm_num
    have hpow2 : (2 : ℚ) ^ (k - (l + 1)) = (2 : ℚ) ^ ((k : ℤ) - 4) / (2 : ℚ) ^ (l - 3) := by
      rw [eq_div_iff hne, mul_comm, ← zpow_natCast 2 (l - 3), ← zpow_natCast 2 (k - (l + 1)),
        ← zpow_add₀ two_zpow_ne_zero]; congr 1; omega
    rw [hle, hpow1, hpow2]; field_simp [hne]
  exact ⟨htri, hmax, hk_eq, dgc_eq_of_eventually (isProlific_iff.mp hprof).1
    ((isProlific_iff_connected_and_not_path_cycle_claw.mp hprof).2.1) hk_eq⟩
end Helpers

/-! ### 1. Degree Growth Constants for `H_s`, `G_4'`, and `G_4''` -/

section ConcreteWitnesses
private lemma lgAdjEdge {m : ℕ} {G : SimpleGraph (Fin m)} (a b : G.edgeSet) (v : Fin m)
    (hne : (a : Sym2 (Fin m)) ≠ b) (h1 : v ∈ (a : Sym2 (Fin m))) (h2 : v ∈ (b : Sym2 (Fin m))) :
    G.lineGraph.Adj a b := lineGraph_adj_of a b hne v h1 h2
private lemma fin_lg_deg {m : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {v : Fin m → ℕ} (hdeg : ∀ x, G.degree x = v x) (e : G.edgeSet) (a b : Fin m)
    (he : (e : Sym2 (Fin m)) = s(a, b)) : G.lineGraph.degree e = v a + v b - 2 := by
  classical
  rw [degree_lineGraph_edgeSet he, hdeg a, hdeg b]
private lemma hsGraph_deg (v : Fin 6) : hsGraph.degree v = ![3, 2, 3, 2, 1, 1] v := by
  fin_cases v <;> exact finDeg_eq _ _ (by decide)

/-- Exact degree growth constant `dgc hsGraph = 8` and asymptotic formula for `k ≥ 1`. -/
theorem hsGraph_dgc :
    dgc hsGraph = 8 ∧ ∀ k : ℕ, k ≥ 1 →
      ((iterLineGraph hsGraph k).maxDegree : ℚ) = 8 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := by
  classical
  let e01 : hsGraph.edgeSet := ⟨s(0, 1), by simp⟩; let e12 : hsGraph.edgeSet := ⟨s(1, 2), by simp⟩
  let e23 : hsGraph.edgeSet := ⟨s(2, 3), by simp⟩; let e30 : hsGraph.edgeSet := ⟨s(3, 0), by simp⟩
  have he_deg : ∀ e : hsGraph.edgeSet, hsGraph.lineGraph.degree e =
      if e = e01 ∨ e = e12 ∨ e = e23 ∨ e = e30 then 3 else 2 := fun ⟨f, hf⟩ ↦ by
    induction f using Sym2.ind with | _ a b =>
      have hab : hsGraph.Adj a b := by rwa [SimpleGraph.mem_edgeSet] at hf
      rw [degree_lineGraph_edgeSet rfl]
      rcases hsGraph_adj.mp hab with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
        simp [e01, e12, e23, e30, hsGraph_deg, Subtype.ext_iff]
  have hd01 : hsGraph.lineGraph.degree e01 = 3 := by simp [he_deg]
  have hmaxL : hsGraph.lineGraph.maxDegree = 3 := le_antisymm
    (hsGraph.lineGraph.maxDegree_le_of_forall_degree_le 3 fun e ↦ by
      rw [he_deg]; split_ifs <;> omega) (hd01 ▸ hsGraph.lineGraph.degree_le_maxDegree e01)
  have ha01 := lgAdjEdge e01 e12 1 (by dsimp [e01, e12]; decide) (by simp [e01]) (by simp [e12])
  have ha12 := lgAdjEdge e12 e23 2 (by dsimp [e12, e23]; decide) (by simp [e12]) (by simp [e23])
  have ha23 := lgAdjEdge e23 e30 3 (by dsimp [e23, e30]; decide) (by simp [e23]) (by simp [e30])
  have ha30 := lgAdjEdge e30 e01 0 (by dsimp [e30, e01]; decide) (by simp [e30]) (by simp [e01])
  let w : hsGraph.lineGraph.Walk e01 e01 := .cons ha01 (.cons ha12 (.cons ha23 (.cons ha30 .nil)))
  have hcyc_L : HasDeltaCycle hsGraph.lineGraph := by
    rw [hasDeltaCycle_def]; refine ⟨e01, w, ?_, fun v hv ↦ ?_⟩
    · simp only [w, Walk.cons_isCycle_iff, Walk.cons_isPath_iff, Walk.IsPath.nil, true_and,
        Walk.support_cons, Walk.support_nil, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or, Sym2.eq_iff]
      have h02 : e01 ≠ e23 := edgeSet_ne_of_val (by dsimp [e01, e23]; decide)
      have h13 : e12 ≠ e30 := edgeSet_ne_of_val (by dsimp [e12, e30]; decide)
      exact ⟨⟨⟨ha30.ne, ha23.ne, h02.symm⟩, ha12.ne, h13, ha01.ne.symm⟩,
        ⟨fun h ↦ ha01.ne h.1, fun h ↦ h02 h.1⟩, ⟨fun h ↦ h02 h.1, fun h ↦ ha30.ne.symm h.1⟩,
        ⟨fun h ↦ ha30.ne.symm h.1, h13⟩⟩
    · simp only [w, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp [hmaxL, he_deg]
  have hk_eq : ∀ k : ℕ, k ≥ 1 → ((iterLineGraph hsGraph k).maxDegree : ℚ) =
      8 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := fun k hk ↦ by
    have hf := observation_mdgp_formula (isMDGPIndexBound_of_hasDeltaCycle
      ((iso_hasDeltaCycle_iff (iterLineGraphSuccIso hsGraph 0)).mpr hcyc_L)) hk
    rw [(iterLineGraphSuccIso hsGraph 0).maxDegree_eq,
      (iterLineGraphZeroIso hsGraph).lineGraph.maxDegree_eq, hmaxL] at hf
    have hle := congrArg (Int.cast (R := ℚ)) (by norm_num at hf; exact hf); push_cast at hle
    have hpow : (8 : ℚ) * (2 : ℚ) ^ ((k : ℤ) - 4) = (2 : ℚ) ^ (k - 1) := by
      rw [← zpow_natCast 2 (k - 1), Int.ofNat_sub hk,
        show (8 : ℚ) = (2 : ℚ) ^ (3 : ℤ) by norm_num, ← zpow_add₀ two_zpow_ne_zero]; congr 1; omega
    linarith
  exact ⟨dgc_eq_of_eventually (isProlific_iff.mp isProlific_hsGraph).1
    ((isProlific_iff_connected_and_not_path_cycle_claw.mp isProlific_hsGraph).2.1) hk_eq, hk_eq⟩

private lemma g4PrimeGraph_deg (v : Fin 8) :
    g4PrimeGraph.degree v = ![2, 3, 3, 2, 1, 1, 1, 1] v := by
  fin_cases v <;> exact finDeg_eq _ _ (by decide)

/-- Exact degree growth constant `dgc g4PrimeGraph = 7`, `Δ`-triangle at `L^4`, and asymptotic
formula for `k ≥ 4`. -/
theorem g4PrimeGraph_dgc :
    dgc g4PrimeGraph = 7 ∧ HasDeltaTriangle (iterLineGraph g4PrimeGraph 4) ∧
      (iterLineGraph g4PrimeGraph 4).maxDegree = 9 ∧
      ∀ k : ℕ, k ≥ 4 → ((iterLineGraph g4PrimeGraph k).maxDegree : ℚ) =
        7 * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := by
  classical
  let G := g4PrimeGraph
  let e0 : G.edgeSet := ⟨s(1, 3), by simp [G]⟩; let e1 : G.edgeSet := ⟨s(0, 1), by simp [G]⟩
  let e2 : G.edgeSet := ⟨s(0, 2), by simp [G]⟩; let e14 : G.edgeSet := ⟨s(1, 4), by simp [G]⟩
  let e25 : G.edgeSet := ⟨s(2, 5), by simp [G]⟩
  have he_deg : ∀ e : G.edgeSet, G.lineGraph.degree e ≤ 3 ∧
      (G.lineGraph.degree e = 3 ↔ e = e0 ∨ e = e1 ∨ e = e2) := fun ⟨f, hf⟩ ↦ by
    induction f using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := by rwa [mem_edgeSet] at hf
      rw [degree_lineGraph_edgeSet rfl]
      rcases g4PrimeGraph_adj.mp hab with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [G, e0, e1, e2, g4PrimeGraph_deg, Subtype.ext_iff]
  have hd0 : G.lineGraph.degree e0 = 3 := (he_deg e0).2.mpr (.inl rfl)
  have hmaxL : G.lineGraph.maxDegree = 3 := le_antisymm
    (G.lineGraph.maxDegree_le_of_forall_degree_le 3 fun e ↦ (he_deg e).1)
    (hd0 ▸ G.lineGraph.degree_le_maxDegree e0)
  let seq : Fin 3 → G.edgeSet := fun | 0 => e0 | 1 => e1 | 2 => e2
  have hd14 : G.lineGraph.degree e14 = 2 := by rw [fin_lg_deg g4PrimeGraph_deg e14 1 4 rfl]; decide
  obtain ⟨htri4, hmax4, hk_eq, hdgc⟩ := dgc_of_lineGraph_delta_path isProlific_g4PrimeGraph hmaxL
    le_rfl (lineGraph_path_iso_of_steps seq
    (fun e ↦ by rw [isDeltaVertex_def, hmaxL, (he_deg e).2]; exact ⟨fun h ↦ by
      rcases h with h | h | h <;> first | exact ⟨0, h⟩ | exact ⟨1, h⟩ | exact ⟨2, h⟩,
      fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all [seq]⟩)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only [seq] at * <;> try omega
      · exact lgAdjEdge e0 e1 1 (by dsimp [e0, e1]; decide) (by simp [e0]) (by simp [e1])
      · exact lgAdjEdge e1 e2 0 (by dsimp [e1, e2]; decide) (by simp [e1]) (by simp [e2]))
    (fun i j hij v ↦ by
      fin_cases i <;> fin_cases j <;> simp only [seq] at * <;> try omega
      revert v; dsimp [e0, e2]; decide))
    (three_le_dpe_lineGraph hmaxL hd0 ((he_deg e1).2.mpr (.inr (.inl rfl)))
      ((he_deg e2).2.mpr (.inr (.inr rfl))) hd14 hd14
      (by rw [fin_lg_deg g4PrimeGraph_deg e25 2 5 rfl]; decide)
      (lgAdjEdge e0 e14 1 (by dsimp [e0, e14]; decide) (by simp [e0]) (by simp [e14]))
      (lgAdjEdge e1 e14 1 (by dsimp [e1, e14]; decide) (by simp [e1]) (by simp [e14]))
      (lgAdjEdge e2 e25 2 (by dsimp [e2, e25]; decide) (by simp [e2]) (by simp [e25]))
      (.inl (edgeSet_ne_of_val (by dsimp [e0, e1]; decide)))
      (.inl (edgeSet_ne_of_val (by dsimp [e0, e2]; decide)))
      (.inl (edgeSet_ne_of_val (by dsimp [e1, e2]; decide))))
  norm_num at hmax4 hk_eq hdgc; exact ⟨hdgc, htri4, hmax4, hk_eq⟩

private lemma g4DoublePrimeGraph_deg (v : Fin 7) :
    g4DoublePrimeGraph.degree v = ![2, 3, 3, 2, 1, 2, 1] v := by
  fin_cases v <;> exact finDeg_eq _ _ (by decide)

/-- Exact degree growth constant `dgc g4DoublePrimeGraph = 15 / 2`, `Δ`-triangle at `L^5`, and
asymptotic formula for `k ≥ 5`. -/
theorem g4DoublePrimeGraph_dgc :
    dgc g4DoublePrimeGraph = 15 / 2 ∧ HasDeltaTriangle (iterLineGraph g4DoublePrimeGraph 5) ∧
      (iterLineGraph g4DoublePrimeGraph 5).maxDegree = 17 ∧
      ∀ k : ℕ, k ≥ 5 → ((iterLineGraph g4DoublePrimeGraph k).maxDegree : ℚ) =
        (15 / 2) * (2 : ℚ) ^ ((k : ℤ) - 4) + 2 := by
  classical
  let G := g4DoublePrimeGraph
  let e0 : G.edgeSet := ⟨s(1, 3), by simp [G]⟩; let e1 : G.edgeSet := ⟨s(0, 1), by simp [G]⟩
  let e2 : G.edgeSet := ⟨s(0, 2), by simp [G]⟩; let e3 : G.edgeSet := ⟨s(2, 5), by simp [G]⟩
  let e14 : G.edgeSet := ⟨s(1, 4), by simp [G]⟩; let e35 : G.edgeSet := ⟨s(3, 5), by simp [G]⟩
  let e26 : G.edgeSet := ⟨s(2, 6), by simp [G]⟩
  have he_deg : ∀ e : G.edgeSet, G.lineGraph.degree e ≤ 3 ∧
      (G.lineGraph.degree e = 3 ↔ e = e0 ∨ e = e1 ∨ e = e2 ∨ e = e3) := fun ⟨f, hf⟩ ↦ by
    induction f using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := by rwa [mem_edgeSet] at hf
      rw [degree_lineGraph_edgeSet rfl]
      rcases g4DoublePrimeGraph_adj.mp hab with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [G, e0, e1, e2, e3, g4DoublePrimeGraph_deg, Subtype.ext_iff]
  have hd0 : G.lineGraph.degree e0 = 3 := (he_deg e0).2.mpr (.inl rfl)
  have hmaxL : G.lineGraph.maxDegree = 3 := le_antisymm
    (G.lineGraph.maxDegree_le_of_forall_degree_le 3 fun e ↦ (he_deg e).1)
    (hd0 ▸ G.lineGraph.degree_le_maxDegree e0)
  let seq : Fin 4 → G.edgeSet := fun | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3
  obtain ⟨htri5, hmax5, hk_eq, hdgc⟩ := dgc_of_lineGraph_delta_path isProlific_g4DoublePrimeGraph
    hmaxL (by omega : 3 ≤ 4) (lineGraph_path_iso_of_steps seq
    (fun e ↦ by rw [isDeltaVertex_def, hmaxL, (he_deg e).2]; exact ⟨fun h ↦ by
      rcases h with h | h | h | h <;>
        first | exact ⟨0, h⟩ | exact ⟨1, h⟩ | exact ⟨2, h⟩ | exact ⟨3, h⟩,
      fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all [seq]⟩)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only [seq] at * <;> try omega
      · exact lgAdjEdge e0 e1 1 (by dsimp [e0, e1]; decide) (by simp [e0]) (by simp [e1])
      · exact lgAdjEdge e1 e2 0 (by dsimp [e1, e2]; decide) (by simp [e1]) (by simp [e2])
      · exact lgAdjEdge e2 e3 2 (by dsimp [e2, e3]; decide) (by simp [e2]) (by simp [e3]))
    (fun i j hij v ↦ by
      fin_cases i <;> fin_cases j <;> simp only [seq] at * <;> try omega
      · revert v; dsimp [e0, e2]; decide
      · revert v; dsimp [e0, e3]; decide
      · revert v; dsimp [e1, e3]; decide))
    (three_le_dpe_lineGraph hmaxL hd0 hd0 ((he_deg e2).2.mpr (.inr (.inr (.inl rfl))))
      (by rw [fin_lg_deg g4DoublePrimeGraph_deg e14 1 4 rfl]; decide)
      (by rw [fin_lg_deg g4DoublePrimeGraph_deg e35 3 5 rfl]; decide)
      (by rw [fin_lg_deg g4DoublePrimeGraph_deg e26 2 6 rfl]; decide)
      (lgAdjEdge e0 e14 1 (by dsimp [e0, e14]; decide) (by simp [e0]) (by simp [e14]))
      (lgAdjEdge e0 e35 3 (by dsimp [e0, e35]; decide) (by simp [e0]) (by simp [e35]))
      (lgAdjEdge e2 e26 2 (by dsimp [e2, e26]; decide) (by simp [e2]) (by simp [e26]))
      (.inr (edgeSet_ne_of_val (by dsimp [e14, e35]; decide)))
      (.inl (edgeSet_ne_of_val (by dsimp [e0, e2]; decide)))
      (.inl (edgeSet_ne_of_val (by dsimp [e0, e2]; decide))))
  norm_num at hmax5 hk_eq hdgc; exact ⟨hdgc, htri5, hmax5, hk_eq⟩
end ConcreteWitnesses

/-! ### 2. The `ℋ_4` Family (`G4M` Claim 1) -/

section FamilyH4
private lemma dist_le_two_of_adj_adj {V : Type*} {H : SimpleGraph V} {x a y : V}
    (hxa : H.Adj x a) (hay : H.Adj a y) : H.dist x y ≤ 2 := H.dist_le (.cons hxa (.cons hay .nil))

private lemma lineGraph_max5_tri_of_star3 {U : Type*} {L : SimpleGraph U} [Fintype U]
    [DecidableEq U] [DecidableRel L.Adj] (hle4 : ∀ z : U, L.degree z ≤ 4)
    (hno4 : ∀ z z' : U, L.Adj z z' → L.degree z = 4 → L.degree z' = 4 → False)
    {z p q r : U} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hzp : L.Adj z p) (hzq : L.Adj z q) (hzr : L.Adj z r) (hdz : L.degree z = 4)
    (hdp : L.degree p = 3) (hdq : L.degree q = 3) (hdr : L.degree r = 3) :
    L.lineGraph.maxDegree = 5 ∧ HasDeltaTriangle L.lineGraph := by
  have hdeg_le : ∀ α : L.edgeSet, L.lineGraph.degree α ≤ 5 := fun ⟨f, hf⟩ ↦ by
    induction f using Sym2.ind with | _ a b =>
      have hab : L.Adj a b := by rwa [mem_edgeSet] at hf
      rw [degree_lineGraph_edgeSet rfl]; have := hle4 a; have := hle4 b
      have : ¬ (L.degree a = 4 ∧ L.degree b = 4) := fun ⟨h1, h2⟩ ↦ hno4 a b hab h1 h2; omega
  let α : L.edgeSet := ⟨s(z, p), hzp⟩; let β : L.edgeSet := ⟨s(z, q), hzq⟩
  let γ : L.edgeSet := ⟨s(z, r), hzr⟩
  have hdα : L.lineGraph.degree α = 5 := (degree_lineGraph_edge hzp).trans (by rw [hdz, hdp])
  have hdβ : L.lineGraph.degree β = 5 := (degree_lineGraph_edge hzq).trans (by rw [hdz, hdq])
  have hdγ : L.lineGraph.degree γ = 5 := (degree_lineGraph_edge hzr).trans (by rw [hdz, hdr])
  have hmax5 : L.lineGraph.maxDegree = 5 := le_antisymm
    (L.lineGraph.maxDegree_le_of_forall_degree_le 5 hdeg_le)
    (hdα ▸ L.lineGraph.degree_le_maxDegree α)
  exact ⟨hmax5, hasDeltaTriangle_iff_exists_triple.mpr ⟨α, β, γ, lineGraph_adj_left hpq hzp hzq,
    lineGraph_adj_left hqr hzq hzr, lineGraph_adj_left hpr.symm hzr hzp,
    hdα.trans hmax5.symm, hdβ.trans hmax5.symm, hdγ.trans hmax5.symm⟩⟩

private def PathCore {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    {n : ℕ} (v : Fin n → V) : Prop :=
  Function.Injective v ∧
    (∀ i j : Fin n, H.Adj (v i) (v j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∧
    (∀ x : V, x ∉ Set.range v → H.degree x = 1 ∧ ∃ i : Fin n, H.Adj x (v i))

section LocalH4
variable {V : Type*} {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]

private lemma edgeFinset_le_three_of_star (hmax : H.maxDegree ≤ 3) (c : V)
    (hcov : ∀ a b : V, H.Adj a b → a = c ∨ b = c) : H.edgeFinset.card ≤ 3 := by
  classical
  have hsub : H.edgeFinset ⊆ (H.neighborFinset c).image (fun y ↦ s(c, y)) := fun e he ↦ by
    induction e using Sym2.ind with | _ a b =>
      have hab : H.Adj a b := mem_edgeFinset.mp he
      rcases hcov a b hab with rfl | rfl
      · exact Finset.mem_image.mpr ⟨b, (mem_neighborFinset H _ _).mpr hab, rfl⟩
      · exact Finset.mem_image.mpr ⟨a, (mem_neighborFinset H _ _).mpr hab.symm, Sym2.eq_swap⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
    (card_neighborFinset_eq_degree H c ▸ (H.degree_le_maxDegree c).trans hmax))

private lemma local_h4_L1_bounds [DecidableEq V] (hmax3 : H.maxDegree = 3)
    (hdist : ∀ x y : V, x ≠ y → H.degree x = 3 → H.degree y = 3 → 3 ≤ H.dist x y) :
    (∀ e : H.edgeSet, H.lineGraph.degree e ≤ 3) ∧
      ∀ {a b : V} (hab : H.Adj a b), H.lineGraph.degree ⟨s(a, b), hab⟩ = 3 →
        (H.degree a = 3 ∧ H.degree b = 2) ∨ (H.degree a = 2 ∧ H.degree b = 3) := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun {a b} hab hd ↦ ?_⟩
  · induction f using Sym2.ind with | _ a b =>
      have hab : H.Adj a b := by rwa [mem_edgeSet] at hf
      rw [degree_lineGraph_edgeSet rfl]; have := H.degree_le_maxDegree a
      have := H.degree_le_maxDegree b
      have : ¬ (H.degree a = 3 ∧ H.degree b = 3) := fun ⟨ha, hb⟩ ↦ by
        have := hdist a b hab.ne ha hb; have := dist_eq_one_iff_adj.mpr hab; omega
      omega
  · rw [degree_lineGraph_edge hab] at hd; have := H.degree_le_maxDegree a
    have := H.degree_le_maxDegree b; have := one_le_deg_of_adj hab
    have := one_le_deg_of_adj hab.symm; omega

private lemma local_h4_L1_step_deg3 [DecidableEq V] (hmax3 : H.maxDegree = 3)
    (hdist : ∀ x y : V, x ≠ y → H.degree x = 3 → H.degree y = 3 → 3 ≤ H.dist x y)
    {e e' : H.edgeSet} {x a : V} (he : (e : Sym2 V) = s(x, a)) (hxa : H.Adj x a)
    (hdx : H.degree x = 3) (hda : H.degree a = 2) (hadj : H.lineGraph.Adj e e')
    (hde' : H.lineGraph.degree e' = 3) :
    ∃ y : V, y ≠ a ∧ H.Adj x y ∧ H.degree y = 2 ∧ (e' : Sym2 V) = s(x, y) := by
  obtain ⟨_, hL1_eq3⟩ := local_h4_L1_bounds hmax3 hdist
  obtain ⟨hne, v, hve, hve'⟩ := lineGraph_adj_iff_exists.mp hadj
  rw [he, Sym2.mem_iff] at hve; obtain ⟨y, hy⟩ := exists_eq_mk_left_of_mem hve'
  have hvy : H.Adj v y := (mem_edgeSet _).mp (hy ▸ e'.2)
  rw [show e' = ⟨s(v, y), hvy⟩ from Subtype.ext hy] at hde'
  rcases hve with rfl | rfl
  · rcases hL1_eq3 hvy hde' with ⟨_, hdy⟩ | ⟨_, _⟩
    · exact ⟨y, fun hya ↦ hne (Subtype.ext (by rw [he, hy, hya])), hvy, hdy, hy⟩
    · omega
  · rcases hL1_eq3 hvy hde' with ⟨_, _⟩ | ⟨_, hdy⟩
    · omega
    · have hyx : y ≠ x := fun h ↦ hne (Subtype.ext (by rw [he, hy, h, Sym2.eq_swap]))
      have := hdist x y hyx.symm hdx hdy; have := dist_le_two_of_adj_adj hxa hvy; omega

private lemma local_h4_L2_bounds [DecidableEq V] (hmax3 : H.maxDegree = 3)
    (hdist : ∀ x y : V, x ≠ y → H.degree x = 3 → H.degree y = 3 → 3 ≤ H.dist x y)
    (hdeg3_nbr : ∀ x y₁ y₂ y₃ : V, H.degree x = 3 →
      H.Adj x y₁ → H.Adj x y₂ → H.Adj x y₃ → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      2 ≤ H.degree y₁ → 2 ≤ H.degree y₂ → 2 ≤ H.degree y₃ → False) :
    (∀ z : H.lineGraph.edgeSet, H.lineGraph.lineGraph.degree z ≤ 4) ∧
      ∀ z z' : H.lineGraph.edgeSet, H.lineGraph.lineGraph.Adj z z' →
        H.lineGraph.lineGraph.degree z = 4 → H.lineGraph.lineGraph.degree z' = 4 → False := by
  obtain ⟨hdeg_L1_le, hdeg_L1_eq3⟩ := local_h4_L1_bounds hmax3 hdist
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun z z' hzz' hdz hdz' ↦ ?_⟩
  · induction f using Sym2.ind with | _ a b =>
      rw [degree_lineGraph_edgeSet rfl]; have := hdeg_L1_le a; have := hdeg_L1_le b; omega
  · obtain ⟨hne, e, hez, hez'⟩ := lineGraph_adj_iff_exists.mp hzz'
    obtain ⟨e₁, hz_eq⟩ := exists_eq_mk_left_of_mem hez
    obtain ⟨e₂, hz'_eq⟩ := exists_eq_mk_left_of_mem hez'
    have hee1 : H.lineGraph.Adj e e₁ := (mem_edgeSet _).mp (hz_eq ▸ z.2)
    have hee2 : H.lineGraph.Adj e e₂ := (mem_edgeSet _).mp (hz'_eq ▸ z'.2)
    have he12 : e₁ ≠ e₂ := fun h ↦ hne (Subtype.ext (by rw [hz_eq, hz'_eq, h]))
    rw [degree_lineGraph_edgeSet hz_eq] at hdz; rw [degree_lineGraph_edgeSet hz'_eq] at hdz'
    have := hdeg_L1_le e; have := hdeg_L1_le e₁; have := hdeg_L1_le e₂
    have ⟨hde, hde1, hde2⟩ : H.lineGraph.degree e = 3 ∧
        H.lineGraph.degree e₁ = 3 ∧ H.lineGraph.degree e₂ = 3 := by omega
    have hstep {a b : V} (hab : H.Adj a b) (he_s : (e : Sym2 V) = s(a, b))
        (hda : H.degree a = 3) (hdb : H.degree b = 2) : False := by
      obtain ⟨y₁, hy1a, hxy1, _, he1s⟩ :=
        local_h4_L1_step_deg3 hmax3 hdist he_s hab hda hdb hee1 hde1
      obtain ⟨y₂, hy2a, hxy2, _, he2s⟩ :=
        local_h4_L1_step_deg3 hmax3 hdist he_s hab hda hdb hee2 hde2
      exact hdeg3_nbr a b y₁ y₂ hda hab hxy1 hxy2 hy1a.symm hy2a.symm
        (fun h ↦ he12 (Subtype.ext (by rw [he1s, he2s, h]))) (by omega) (by omega) (by omega)
    rcases e with ⟨f, hf⟩; induction f using Sym2.ind with | _ a b =>
      have hab : H.Adj a b := by rwa [mem_edgeSet] at hf
      rcases hdeg_L1_eq3 hab hde with ⟨hda, hdb⟩ | ⟨hda, hdb⟩
      · exact hstep hab rfl hda hdb
      · exact hstep hab.symm Sym2.eq_swap hdb hda

private lemma dgc_six_of_local_h4 [DecidableEq V] (hprof : IsProlific H) (hmax3 : H.maxDegree = 3)
    (hdist : ∀ x y : V, x ≠ y → H.degree x = 3 → H.degree y = 3 → 3 ≤ H.dist x y)
    (hdeg3_nbr : ∀ x y₁ y₂ y₃ : V, H.degree x = 3 →
      H.Adj x y₁ → H.Adj x y₂ → H.Adj x y₃ → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      2 ≤ H.degree y₁ → 2 ≤ H.degree y₂ → 2 ≤ H.degree y₃ → False)
    (u u₁ u₂ w other : V) (h12 : u₁ ≠ u₂) (h1w : u₁ ≠ w) (h2w : u₂ ≠ w)
    (hu1 : H.Adj u u₁) (hu2 : H.Adj u u₂) (huw : H.Adj u w)
    (hdu : H.degree u = 3) (hdu1 : H.degree u₁ = 2) (hdu2 : H.degree u₂ = 2)
    (hdw : H.degree w = 1) (hu1o : H.Adj u₁ other) (hou : other ≠ u) (hdo : H.degree other = 2) :
    (iterLineGraph H 3).maxDegree = 5 ∧ HasDeltaTriangle (iterLineGraph H 3) ∧ dgc H = 6 := by
  obtain ⟨hle4, hno4⟩ := local_h4_L2_bounds hmax3 hdist hdeg3_nbr
  let e₁ : H.edgeSet := ⟨s(u, u₁), hu1⟩; let e₂ : H.edgeSet := ⟨s(u, u₂), hu2⟩
  let ew : H.edgeSet := ⟨s(u, w), huw⟩; let eo : H.edgeSet := ⟨s(u₁, other), hu1o⟩
  have h_e12 : e₁ ≠ e₂ := edgeSet_ne_of_val (sym2_mk_ne (.inr h12) (.inl hu2.ne))
  have h_e1w : e₁ ≠ ew := edgeSet_ne_of_val (sym2_mk_ne (.inr h1w) (.inl huw.ne))
  have h_e1o : e₁ ≠ eo := edgeSet_ne_of_val (sym2_mk_ne (.inl hu1.ne) (.inl hou.symm))
  have h_e2w : e₂ ≠ ew := edgeSet_ne_of_val (sym2_mk_ne (.inr h2w) (.inl huw.ne))
  have h_e2o : e₂ ≠ eo := edgeSet_ne_of_val (sym2_mk_ne (.inl hu1.ne) (.inr h12.symm))
  have h_ewo : ew ≠ eo := edgeSet_ne_of_val (sym2_mk_ne (.inl hu1.ne) (.inr h1w.symm))
  have hadj_12 := lineGraph_adj_left h12 hu1 hu2; have hadj_1w := lineGraph_adj_left h1w hu1 huw
  have hadj_2w := lineGraph_adj_left h2w hu2 huw
  have hadj_1o : H.lineGraph.Adj e₁ eo :=
    lineGraph_adj_iff_exists.mpr ⟨h_e1o, u₁, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
  let L2 := H.lineGraph.lineGraph
  have hde1 : H.lineGraph.degree e₁ = 3 := (degree_lineGraph_edge hu1).trans (by omega)
  have hde2 : H.lineGraph.degree e₂ = 3 := (degree_lineGraph_edge hu2).trans (by omega)
  have hdew : H.lineGraph.degree ew = 2 := (degree_lineGraph_edge huw).trans (by omega)
  have hdeo : H.lineGraph.degree eo = 2 := (degree_lineGraph_edge hu1o).trans (by omega)
  obtain ⟨hmax_L3, htri_L3⟩ := lineGraph_max5_tri_of_star3 hle4 hno4
    (edgeSet_ne_of_val (sym2_mk_ne (.inl h_e12) (.inl h_e1w)))
    (edgeSet_ne_of_val (sym2_mk_ne (.inr h_ewo) (.inl h_e1o)))
    (edgeSet_ne_of_val (sym2_mk_ne (.inl h_e12.symm) (.inl h_e2o)))
    (lineGraph_adj_left h_e2w hadj_12 hadj_1w)
    (lineGraph_adj_iff_exists.mpr ⟨edgeSet_ne_of_val (sym2_mk_ne (.inl h_e12) (.inl h_e1w)),
      e₂, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩)
    (lineGraph_adj_left h_e2o hadj_12 hadj_1o)
    ((degree_lineGraph_edge hadj_12).trans (by rw [hde1, hde2]))
    ((degree_lineGraph_edge hadj_1w).trans (by rw [hde1, hdew]))
    ((degree_lineGraph_edge hadj_2w).trans (by rw [hde2, hdew]))
    ((degree_lineGraph_edge hadj_1o).trans (by rw [hde1, hdeo]))
  let iso3 : iterLineGraph H 3 ≃g L2.lineGraph := Iso.refl
  have hmax3_eq : (iterLineGraph H 3).maxDegree = 5 := by rw [iso3.maxDegree_eq, hmax_L3]
  have htri3 : HasDeltaTriangle (iterLineGraph H 3) := (iso_hasDeltaTriangle_iff iso3).mpr htri_L3
  exact ⟨hmax3_eq, htri3, (dgc_six_of_tri3_max5 (isProlific_iff.mp hprof).1
    ((isProlific_iff_connected_and_not_path_cycle_claw.mp hprof).2.1) htri3 hmax3_eq).1⟩

private lemma deg1_unique_adj_fin {n : ℕ} {v : Fin n → V} (hv_inj : Function.Injective v)
    {w : V} (hdw : H.degree w = 1) {k x : Fin n} (hkw : H.Adj (v k) w)
    (hxw : H.Adj (v x) w) : x.1 = k.1 := by
  obtain ⟨_, -, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hdw
  exact congrArg Fin.val (hv_inj ((hu _ hxw.symm).trans (hu _ hkw.symm).symm))

private lemma path_reverse_core {n : ℕ} (hn : 2 ≤ n) (v : Fin n → V) (hc : PathCore H v) :
    let v' : Fin n → V := fun i ↦ v ⟨n - 1 - i.1, by omega⟩
    PathCore H v' ∧ H.degree (v' ⟨0, by omega⟩) = H.degree (v ⟨n - 1, by omega⟩) ∧
      H.degree (v' ⟨n - 1, by omega⟩) = H.degree (v ⟨0, by omega⟩) := by
  obtain ⟨hv_inj, hv_adj, hv_pend⟩ := hc; dsimp only
  have hinv (i : Fin n) : (⟨n - 1 - (⟨n - 1 - i.1, by omega⟩ : Fin n).1, by omega⟩ : Fin n) = i :=
    Fin.ext (by dsimp; omega)
  refine ⟨⟨fun i j h ↦ Fin.ext (by have := Fin.val_eq_of_eq (hv_inj h); dsimp at this; omega),
    fun i j ↦ by rw [hv_adj]; dsimp only; omega, fun x hx ↦ ?_⟩,
    degree_congr (congrArg v (Fin.ext (Nat.sub_zero _))),
    degree_congr (congrArg v (Fin.ext (Nat.sub_self _)))⟩
  obtain ⟨hd, i, hi⟩ := hv_pend x fun ⟨i, hi⟩ ↦
    hx ⟨⟨n - 1 - i.1, by omega⟩, by dsimp only; rw [hinv i]; exact hi⟩
  exact ⟨hd, ⟨n - 1 - i.1, by omega⟩, by dsimp only; rw [hinv i]; exact hi⟩

private lemma path_extend_left {n : ℕ} (hn : 2 ≤ n) (v : Fin n → V) (hc : PathCore H v) :
    ∃ (m : ℕ) (_ : n ≤ m) (v' : Fin m → V), PathCore H v' ∧
      H.degree (v' ⟨0, by omega⟩) = 1 ∧
      H.degree (v' ⟨m - 1, by omega⟩) = H.degree (v ⟨n - 1, by omega⟩) := by
  classical
  have ⟨hv_inj, hv_adj, hv_pend⟩ := hc
  have ha01 : H.Adj (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) := (hv_adj _ _).mpr (.inl rfl)
  by_cases hdeg1 : H.degree (v ⟨0, by omega⟩) = 1
  · exact ⟨n, le_rfl, v, hc, hdeg1, rfl⟩
  · have := one_le_deg_of_adj ha01
    have hpos : 0 < (H.neighborFinset (v ⟨0, by omega⟩) \ {v ⟨1, by omega⟩}).card := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
        ((mem_neighborFinset H _ _).mpr ha01)), Finset.card_singleton,
        card_neighborFinset_eq_degree]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hw
    obtain ⟨haw, hw_ne1⟩ := hw
    have hw_not : w ∉ Set.range v := fun ⟨j, hj⟩ ↦ by
      rw [← hj, hv_adj] at haw; dsimp only at haw
      exact hw_ne1 (hj.symm.trans (congrArg v (Fin.ext (by dsimp; omega))))
    obtain ⟨hdw, _⟩ := hv_pend w hw_not
    let v' : Fin (n + 1) → V := fun i ↦ if hi : i.1 = 0 then w else v ⟨i.1 - 1, by omega⟩
    have hv'n : v' ⟨n, by omega⟩ = v ⟨n - 1, by omega⟩ :=
      dite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega)
    have hstep (i : Fin n) : v' ⟨i.1 + 1, by omega⟩ = v i :=
      dite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega)
    refine ⟨n + 1, by omega, v', ⟨fun i j hij ↦ ?_, fun i j ↦ ?_, fun x hx ↦ ?_⟩,
      (degree_congr (by simp only [v', ↓reduceDIte] : v' ⟨0, by omega⟩ = w)).trans hdw,
      (degree_congr (congrArg v' (Fin.ext rfl))).trans (degree_congr hv'n)⟩
    · by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;>
        simp only [v', hi, hj, ↓reduceDIte] at hij <;> first
        | exact Fin.ext (hi.trans hj.symm)
        | exact (hw_not ⟨_, hij.symm⟩).elim | exact (hw_not ⟨_, hij⟩).elim
        | exact Fin.ext (by have := Fin.val_eq_of_eq (hv_inj hij); dsimp at this; omega)
    · by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;> simp only [v', hi, hj, ↓reduceDIte]
      · exact ⟨fun h ↦ (H.loopless.irrefl _ h).elim, fun h ↦ by omega⟩
      · exact ⟨fun h ↦ by have := deg1_unique_adj_fin hv_inj hdw haw h.symm; dsimp at this; omega,
          fun _ ↦ (congrArg (H.Adj w) (congrArg v (Fin.ext (by dsimp; omega)))).mpr haw.symm⟩
      · exact ⟨fun h ↦ by have := deg1_unique_adj_fin hv_inj hdw haw h; dsimp at this; omega,
          fun _ ↦ (congrArg (fun z ↦ H.Adj z w)
            (congrArg v (Fin.ext (by dsimp; omega)))).mpr haw⟩
      · rw [hv_adj]; dsimp only; omega
    · obtain ⟨hd, i, hi⟩ := hv_pend x fun ⟨i, hi⟩ ↦ hx ⟨⟨i.1 + 1, by omega⟩, (hstep i).trans hi⟩
      exact ⟨hd, ⟨i.1 + 1, by omega⟩, by rw [hstep i]; exact hi⟩

private lemma path_internal_two_le_deg [DecidableEq V] {n : ℕ} (v : Fin n → V)
    (hv_inj : Function.Injective v)
    (hv_adj : ∀ i j : Fin n, H.Adj (v i) (v j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    {k : Fin n} (hk1 : 1 ≤ k.1) (hk2 : k.1 ≤ n - 2) :
    ({v ⟨k.1 - 1, by omega⟩, v ⟨k.1 + 1, by omega⟩} : Finset V) ⊆ H.neighborFinset (v k) ∧
      v ⟨k.1 - 1, by omega⟩ ≠ v ⟨k.1 + 1, by omega⟩ ∧ 2 ≤ H.degree (v k) := by
  have hne := hv_inj.ne (Fin.ne_of_val_ne (by dsimp; omega) :
    (⟨k.1 - 1, by omega⟩ : Fin n) ≠ ⟨k.1 + 1, by omega⟩)
  have hsub : ({v ⟨k.1 - 1, by omega⟩, v ⟨k.1 + 1, by omega⟩} : Finset V) ⊆
      H.neighborFinset (v k) := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact (mem_neighborFinset H _ _).mpr ((hv_adj _ _).mpr (.inr (by dsimp; omega)))
    · rw [Finset.mem_singleton.mp hz']
      exact (mem_neighborFinset H _ _).mpr ((hv_adj _ _).mpr (.inl rfl))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hne, card_neighborFinset_eq_degree] at hc; exact ⟨hsub, hne, hc⟩

private lemma path_pendant_source {n : ℕ} (hn : 2 ≤ n) (v : Fin n → V) (hc : PathCore H v)
    (hd0 : H.degree (v ⟨0, by omega⟩) = 1) (hdn : H.degree (v ⟨n - 1, by omega⟩) = 1)
    (hmax : H.maxDegree = 3) {x : V} (hx : x ∉ Set.range v) :
    ∃ i : Fin n, 1 ≤ i.1 ∧ i.1 ≤ n - 2 ∧ H.degree (v i) = 3 ∧ H.Adj x (v i) := by
  classical
  obtain ⟨hv_inj, hv_adj, hv_pend⟩ := hc; obtain ⟨_, i, hxi⟩ := hv_pend x hx
  have hnot_end (k y : Fin n) (hdk : H.degree (v k) = 1) (hky : H.Adj (v k) (v y)) : i ≠ k := by
    rintro rfl; obtain ⟨_, -, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hdk
    exact hx ⟨y, (hu _ hky).trans (hu _ hxi.symm).symm⟩
  have h1 : 1 ≤ i.1 := by_contra fun h ↦ hnot_end ⟨0, by omega⟩ ⟨1, by omega⟩ hd0
    ((hv_adj _ _).mpr (.inl rfl)) (Fin.ext (by dsimp; omega))
  have h2 : i.1 ≤ n - 2 := by_contra fun h ↦ by
    have := i.2
    exact hnot_end ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ hdn
      ((hv_adj _ _).mpr (.inr (by dsimp; omega))) (Fin.ext (by dsimp; omega))
  obtain ⟨hsub2, hne2, _⟩ := path_internal_two_le_deg v hv_inj hv_adj h1 h2
  have hmem : x ∉ ({v ⟨i.1 - 1, by omega⟩, v ⟨i.1 + 1, by omega⟩} : Finset V) := fun h ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> exact hx ⟨_, h.symm⟩
  have hc := Finset.card_le_card (Finset.insert_subset_iff.mpr
    ⟨(mem_neighborFinset H _ _).mpr hxi.symm, hsub2⟩)
  rw [Finset.card_insert_of_notMem hmem, Finset.card_pair hne2, card_neighborFinset_eq_degree] at hc
  have := (H.degree_le_maxDegree (v i)).trans hmax.le; exact ⟨i, h1, h2, by omega, hxi⟩

private lemma path_internal_unique_pendant {n : ℕ} (v : Fin n → V) (hc : PathCore H v)
    {k : Fin n} (hk1 : 1 ≤ k.1) (hk2 : k.1 ≤ n - 2) (hdk : H.degree (v k) = 3) :
    ∃ w : V, w ∉ Set.range v ∧ H.degree w = 1 ∧ H.Adj (v k) w ∧
      ∀ y : V, y ∉ Set.range v → H.Adj (v k) y → y = w := by
  classical
  obtain ⟨hv_inj, hv_adj, hv_pend⟩ := hc
  obtain ⟨hS_sub, hne_pn, _⟩ := path_internal_two_le_deg v hv_inj hv_adj hk1 hk2
  have hcard1 :
      (H.neighborFinset (v k) \ {v ⟨k.1 - 1, by omega⟩, v ⟨k.1 + 1, by omega⟩}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hS_sub, Finset.card_pair hne_pn,
      card_neighborFinset_eq_degree, hdk]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard1
  have hw_mem := hw_eq ▸ Finset.mem_singleton_self w
  rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
    at hw_mem
  obtain ⟨hkw, hnw1, hnw2⟩ := hw_mem
  have hw_not : w ∉ Set.range v := fun ⟨j, hj⟩ ↦ by
    rw [← hj, hv_adj] at hkw; rcases (by omega : j.1 = k.1 - 1 ∨ j.1 = k.1 + 1) with h | h <;>
      [exact hnw1 (hj.symm.trans (congrArg v (Fin.ext h)));
       exact hnw2 (hj.symm.trans (congrArg v (Fin.ext h)))]
  exact ⟨w, hw_not, (hv_pend w hw_not).1, hkw, fun y hy_not hy_adj ↦
    Finset.mem_singleton.mp <| hw_eq ▸ Finset.mem_sdiff.mpr
      ⟨(mem_neighborFinset H _ _).mpr hy_adj, fun hmem ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> exact hy_not ⟨_, rfl⟩⟩⟩

private lemma path_unique_deg3_iso {n : ℕ} (hn : 2 ≤ n) (v : Fin n → V) (hc : PathCore H v)
    (hd0 : H.degree (v ⟨0, by omega⟩) = 1) (hdn : H.degree (v ⟨n - 1, by omega⟩) = 1)
    (hmax : H.maxDegree = 3) (k : Fin n) (hk1 : 1 ≤ k.1) (hk2 : k.1 ≤ n - 2)
    (hdk : H.degree (v k) = 3) (huniq : ∀ j : Fin n, H.degree (v j) = 3 → j = k) :
    ∃ eqv : Fin (n + 1) ≃ V, ∀ a b : Fin (n + 1), H.Adj (eqv a) (eqv b) ↔
      (a.1 < n ∧ b.1 < n ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)) ∨
      (a.1 = k.1 ∧ b.1 = n) ∨ (b.1 = k.1 ∧ a.1 = n) := by
  classical
  have ⟨hv_inj, hv_adj, _⟩ := hc
  obtain ⟨w, hw_not, hdw, hkw, hw_uniq⟩ := path_internal_unique_pendant v hc hk1 hk2 hdk
  let f : Fin (n + 1) → V := fun i ↦ if hi : i.1 < n then v ⟨i.1, hi⟩ else w
  refine ⟨Equiv.ofBijective f ⟨fun i j hij ↦ by
    by_cases hi : i.1 < n <;> by_cases hj : j.1 < n <;>
      simp only [f, hi, hj, ↓reduceDIte] at hij <;> first
      | exact Fin.ext (Fin.mk.inj (hv_inj hij)) | exact (hw_not ⟨_, hij⟩).elim
      | exact (hw_not ⟨_, hij.symm⟩).elim | exact Fin.ext (by omega),
    fun x ↦ by
      by_cases hx : x ∈ Set.range v
      · obtain ⟨i, rfl⟩ := hx; exact ⟨⟨i.1, by omega⟩, by simp only [f, i.2, ↓reduceDIte]⟩
      · obtain ⟨i, _, _, hdi, hxi⟩ := path_pendant_source hn v hc hd0 hdn hmax hx
        obtain rfl : i = k := huniq i hdi
        exact ⟨⟨n, by omega⟩, by
          simp only [f, lt_irrefl n, ↓reduceDIte]; exact (hw_uniq x hx hxi.symm).symm⟩⟩,
    fun a b ↦ ⟨fun hadj ↦ ?_, ?_⟩⟩
  · change H.Adj (f a) (f b) at hadj
    by_cases ha : a.1 < n <;> by_cases hb : b.1 < n <;>
      simp only [f, ha, hb, ↓reduceDIte] at hadj <;> first
      | exact .inl ⟨ha, hb, (hv_adj _ _).mp hadj⟩
      | exact .inr (.inl ⟨deg1_unique_adj_fin hv_inj hdw hkw hadj, by omega⟩)
      | exact .inr (.inr ⟨deg1_unique_adj_fin hv_inj hdw hkw hadj.symm, by omega⟩)
      | exact (H.loopless.irrefl _ hadj).elim
  · change _ → H.Adj (f a) (f b); rintro (⟨ha, hb, h⟩ | ⟨hak, hbn⟩ | ⟨hbk, han⟩)
    · simp only [f, ha, hb, ↓reduceDIte, hv_adj]; exact h
    · have ha : a.1 < n := by omega
      simp only [f, ha, show ¬ b.1 < n by omega, ↓reduceDIte]
      rwa [show (⟨a.1, ha⟩ : Fin n) = k from Fin.ext hak]
    · have hb : b.1 < n := by omega
      simp only [f, show ¬ a.1 < n by omega, hb, ↓reduceDIte]
      rw [show (⟨b.1, hb⟩ : Fin n) = k from Fin.ext hbk]; exact hkw.symm

private lemma path_two_deg3_iso {n : ℕ} (hn : 6 ≤ n) (v : Fin n → V) (hc : PathCore H v)
    (hd0 : H.degree (v ⟨0, by omega⟩) = 1) (hdn : H.degree (v ⟨n - 1, by omega⟩) = 1)
    (hmax : H.maxDegree = 3) (hd1 : H.degree (v ⟨1, by omega⟩) = 3)
    (hdn2 : H.degree (v ⟨n - 2, by omega⟩) = 3)
    (honly : ∀ j : Fin n, H.degree (v j) = 3 → j.1 = 1 ∨ j.1 = n - 2) :
    Nonempty (H ≃g g22Graph (n + 2)) := by
  classical
  have ⟨hv_inj, hv_adj, _⟩ := hc
  obtain ⟨w₁, hw1_not, hdw1, h1w1, hw1_uniq⟩ :=
    path_internal_unique_pendant v hc (k := ⟨1, by omega⟩) (by dsimp; omega) (by dsimp; omega) hd1
  obtain ⟨w₂, hw2_not, hdw2, h2w2, hw2_uniq⟩ := path_internal_unique_pendant v hc
    (k := ⟨n - 2, by omega⟩) (by dsimp; omega) (by dsimp; omega) hdn2
  have hw12 : w₁ ≠ w₂ := fun heq ↦ by
    subst heq; have := deg1_unique_adj_fin hv_inj hdw1 h1w1 h2w2; dsimp at this; omega
  let f : Fin (n + 2) → V :=
    fun i ↦ if hi : i.1 < n then v ⟨i.1, hi⟩ else if i.1 = n then w₁ else w₂
  have hfa {x : Fin (n + 2)} (hx : x.1 < n) : f x = v ⟨x.1, hx⟩ := by simp [f, hx]
  have hfn {x : Fin (n + 2)} (h : x.1 = n) : f x = w₁ := by simp [f, h]
  have hfn1 {x : Fin (n + 2)} (h1 : ¬ x.1 < n) (h2 : x.1 ≠ n) : f x = w₂ := by simp [f, h1, h2]
  have hw1_not_w2 : ¬ H.Adj w₁ w₂ := fun hadj ↦ by
    obtain ⟨_, -, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hdw1
    exact hw2_not ⟨⟨1, by omega⟩, ((hu _ hadj).trans (hu _ h1w1.symm).symm).symm⟩
  have hns : n + 2 - 2 = n ∧ n + 2 - 4 = n - 2 ∧ n + 2 - 1 = n + 1 := by omega
  refine ⟨Iso.symm ⟨Equiv.ofBijective f ⟨fun i j hij ↦ by
    by_cases hi : i.1 < n <;> by_cases hj : j.1 < n <;>
      simp only [f, hi, hj, ↓reduceDIte] at hij <;> first
      | exact Fin.ext (Fin.mk.inj (hv_inj hij))
      | (split_ifs at hij; exact (hw1_not ⟨_, hij⟩).elim; exact (hw2_not ⟨_, hij⟩).elim)
      | (split_ifs at hij <;>
          first | exact (hw1_not ⟨_, hij.symm⟩).elim | exact (hw2_not ⟨_, hij.symm⟩).elim)
      | exact Fin.ext (by split_ifs at hij with hin hjn <;>
          first | omega | exact (hw12 hij).elim | exact (hw12 hij.symm).elim),
    fun x ↦ by
      by_cases hx : x ∈ Set.range v
      · obtain ⟨i, rfl⟩ := hx; exact ⟨⟨i.1, by omega⟩, hfa i.2⟩
      · obtain ⟨i, _, _, hdi, hxi⟩ := path_pendant_source (by omega) v hc hd0 hdn hmax hx
        rcases honly i hdi with hi1 | hi2
        · have hi1' : i = ⟨1, by omega⟩ := Fin.ext hi1
          exact ⟨⟨n, by omega⟩, (hfn rfl).trans (hw1_uniq x hx (hi1' ▸ hxi.symm)).symm⟩
        · have hi2' : i = ⟨n - 2, by omega⟩ := Fin.ext hi2
          exact ⟨⟨n + 1, by omega⟩, (hfn1 (by dsimp; omega) (by dsimp; omega)).trans
            (hw2_uniq x hx (hi2' ▸ hxi.symm)).symm⟩⟩,
    fun {a b} ↦ ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩⟩⟩
  · change H.Adj (f a) (f b) at hadj
    have hcross (x y : Fin (n + 2)) (hx : x.1 < n) (hy : ¬ y.1 < n)
        (hxy : H.Adj (f x) (f y)) : (g22Graph (n + 2)).Adj x y := by
      rw [g22Graph_adj, hns.1, hns.2.1, hns.2.2]
      by_cases hyn : y.1 = n
      · rw [hfa hx, hfn hyn] at hxy
        exact ⟨by omega, .inr (.inl ⟨deg1_unique_adj_fin hv_inj hdw1 h1w1 hxy, hyn⟩)⟩
      · rw [hfa hx, hfn1 hy hyn] at hxy
        exact ⟨by omega, .inr (.inr (.inr (.inl ⟨deg1_unique_adj_fin hv_inj hdw2 h2w2 hxy,
          by omega⟩)))⟩
    by_cases ha : a.1 < n <;> by_cases hb : b.1 < n
    · rw [hfa ha, hfa hb, hv_adj] at hadj; rw [g22Graph_adj, hns.1]
      exact ⟨by omega, .inl ⟨ha, hb, hadj⟩⟩
    · exact hcross a b ha hb hadj
    · exact ((g22Graph (n + 2)).adj_comm _ _).mp (hcross b a hb ha hadj.symm)
    · exfalso; by_cases han : a.1 = n <;> by_cases hbn : b.1 = n
      · rw [hfn han, hfn hbn] at hadj; exact H.loopless.irrefl _ hadj
      · rw [hfn han, hfn1 hb hbn] at hadj; exact hw1_not_w2 hadj
      · rw [hfn1 ha han, hfn hbn] at hadj; exact hw1_not_w2 hadj.symm
      · rw [hfn1 ha han, hfn1 hb hbn] at hadj; exact H.loopless.irrefl _ hadj
  · change H.Adj (f a) (f b); rw [g22Graph_adj, hns.1, hns.2.1, hns.2.2] at hadj
    rcases hadj with ⟨_, ⟨ha, hb, h⟩ | ⟨ha1, hbn⟩ | ⟨hb1, han⟩ | ⟨ha2, hbn⟩ | ⟨hb2, han⟩⟩
    · rw [hfa ha, hfa hb, hv_adj]; exact h
    · rw [hfa (by omega), hfn hbn]
      exact (congrArg (H.Adj · w₁) (congrArg v (Fin.ext ha1))).mpr h1w1
    · rw [hfn han, hfa (by omega)]
      exact (congrArg (H.Adj w₁) (congrArg v (Fin.ext hb1))).mpr h1w1.symm
    · rw [hfa (by omega), hfn1 (x := b) (by omega) (by omega)]
      exact (congrArg (H.Adj · w₂) (congrArg v (Fin.ext ha2))).mpr h2w2
    · rw [hfn1 (x := a) (by omega) (by omega), hfa (by omega)]
      exact (congrArg (H.Adj w₂) (congrArg v (Fin.ext hb2))).mpr h2w2.symm

private lemma isInG1_of_path_four (v : Fin 4 → V) (hc : PathCore H v)
    (hd0 : H.degree (v 0) = 1) (hd3 : H.degree (v 3) = 1) (hmax : H.maxDegree = 3)
    (k : Fin 4) (hk : k.1 = 1 ∨ k.1 = 2) (hdk : H.degree (v k) = 3)
    (huniq : ∀ j : Fin 4, H.degree (v j) = 3 → j = k) : IsInG1 H := by
  obtain ⟨eqv, heqv⟩ :=
    path_unique_deg3_iso (by omega) v hc hd0 hd3 hmax k (by omega) (by omega) hdk huniq
  rcases hk with h | h <;>
    [let p : Fin 5 ≃ Fin 5 := ⟨![2, 0, 1, 4, 3], ![1, 2, 0, 4, 3], by decide, by decide⟩;
     let p : Fin 5 ≃ Fin 5 := ⟨![4, 1, 0, 2, 3], ![2, 1, 3, 4, 0], by decide, by decide⟩] <;>
  · refine ⟨Iso.symm ⟨p.symm.trans eqv, fun {a b} ↦ ?_⟩⟩
    change H.Adj (eqv (p.symm a)) (eqv (p.symm b)) ↔ g1Graph.Adj a b
    rw [heqv, h]; fin_cases a <;> fin_cases b <;> decide

private lemma isInG3_of_path_five (v : Fin 5 → V) (hc : PathCore H v)
    (hd0 : H.degree (v 0) = 1) (hd4 : H.degree (v 4) = 1) (hmax : H.maxDegree = 3)
    (hd2 : H.degree (v 2) = 3) (huniq : ∀ j : Fin 5, H.degree (v j) = 3 → j = 2) : IsInG3 H := by
  obtain ⟨eqv, heqv⟩ :=
    path_unique_deg3_iso (by omega) v hc hd0 hd4 hmax 2 (by decide) (by decide) hd2 huniq
  refine ⟨Iso.symm ⟨eqv, fun {a b} ↦ ?_⟩⟩; rw [heqv]; fin_cases a <;> fin_cases b <;> decide

private lemma isInG2_of_path_endpoint {n : ℕ} (hn : 5 ≤ n) (v : Fin n → V) (hc : PathCore H v)
    (hd0 : H.degree (v ⟨0, by omega⟩) = 1) (hdn : H.degree (v ⟨n - 1, by omega⟩) = 1)
    (hmax : H.maxDegree = 3) (k : Fin n) (hk : k.1 = 1 ∨ k.1 = n - 2)
    (hdk : H.degree (v k) = 3) (honly : ∀ j : Fin n, H.degree (v j) = 3 → j = k) : IsInG2 H := by
  have mkG2 (v' : Fin n → V) (hc' : PathCore H v') (hd0' : H.degree (v' ⟨0, by omega⟩) = 1)
      (hdn' : H.degree (v' ⟨n - 1, by omega⟩) = 1) (hd1 : H.degree (v' ⟨1, by omega⟩) = 3)
      (hu : ∀ j : Fin n, H.degree (v' j) = 3 → j = ⟨1, by omega⟩) : IsInG2 H := by
    obtain ⟨eqv, heqv⟩ := path_unique_deg3_iso (by omega) v' hc' hd0' hdn' hmax ⟨1, by omega⟩
      (by dsimp; omega) (by dsimp; omega) hd1 hu
    refine .inl ⟨n + 1, by omega, ⟨Iso.symm ⟨eqv, fun {a b} ↦ ?_⟩⟩⟩
    rw [heqv, g21Graph_adj, show n + 1 - 1 = n by omega]
    simp only [show 6 ≤ n + 1 by omega, true_and]
  rcases hk with h1 | h2
  · have hk1 : k = ⟨1, by omega⟩ := Fin.ext h1
    exact mkG2 v hc hd0 hdn (hk1 ▸ hdk) fun j hj ↦ hk1 ▸ honly j hj
  · obtain ⟨rvc, h30', h3n'⟩ := path_reverse_core (by omega) v hc
    refine mkG2 _ rvc (h30'.trans hdn) (h3n'.trans hd0)
      ((degree_congr (congrArg v (Fin.ext (by dsimp; omega)))).trans hdk) fun j hj ↦ ?_
    have := j.2; have := congrArg Fin.val (honly ⟨n - 1 - j.1, by omega⟩ hj)
    dsimp only at this; exact Fin.ext (by dsimp; omega)
end LocalH4

/-- **`ℋ_4` Claim (`G4M` Claim 1, `Maximum_degree.tex:373-388`)**: for every graph `H ∈ ℋ_4`,
`Δ(L^3(H)) = 5`, `L^3(H)` has a `Δ`-triangle, and `dgc H = 6`. -/
theorem claim_h4_delta_triangle3 {V : Type*} {H : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel H.Adj] (hH : IsInH4 H) :
    (iterLineGraph H 3).maxDegree = 5 ∧ HasDeltaTriangle (iterLineGraph H 3) ∧ dgc H = 6 := by
  classical
  rcases hH with ⟨⟨hprof, hmax_le, ⟨S, hcore, hpendant⟩, hdist⟩, hnotG1, hnotG2, hnotG3⟩
  have hmax3 : H.maxDegree = 3 := le_antisymm hmax_le (isProlific_iff.mp hprof).2.1
  have hS (z : V) (hz : 2 ≤ H.degree z) : z ∈ S := by
    by_contra h; have := (hpendant z h).1; omega
  have hdeg3_S {x y₁ y₂ y₃ : V} (hx : x ∈ S) (hy1 : y₁ ∈ S) (hy2 : y₂ ∈ S) (hy3 : y₃ ∈ S)
      (h1 : H.Adj x y₁) (h2 : H.Adj x y₂) (h3 : H.Adj x y₃)
      (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃) : False := by
    have hdeg_ind : (H.induce S).degree ⟨x, hx⟩ ≤ 2 := by
      rcases hcore with ⟨m, hm, ⟨iso⟩⟩ | ⟨m, hm, ⟨iso⟩⟩
      · exact (isPathGraph_iff_isTree_and_degree_le_two.mp ⟨m, hm, ⟨iso⟩⟩).2 ⟨x, hx⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
        rw [← iso.degree_eq, cycleGraph_degree_three_le]
    have hc := Finset.card_le_card (show ({⟨y₁, hy1⟩, ⟨y₂, hy2⟩, ⟨y₃, hy3⟩} : Finset ↥S) ⊆
        (H.induce S).neighborFinset ⟨x, hx⟩ from fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rw [mem_neighborFinset]
      rcases hz with rfl | rfl | rfl <;> first | exact h1 | exact h2 | exact h3)
    rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, h12, h13]),
      Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, h23]), Finset.card_singleton,
      card_neighborFinset_eq_degree] at hc; omega
  have hdeg3_nbr (x y₁ y₂ y₃ : V) (hdx : H.degree x = 3) (h1 : H.Adj x y₁) (h2 : H.Adj x y₂)
      (h3 : H.Adj x y₃) (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃)
      (hd1 : 2 ≤ H.degree y₁) (hd2 : 2 ≤ H.degree y₂) (hd3 : 2 ≤ H.degree y₃) : False :=
    hdeg3_S (hS x (by omega)) (hS y₁ hd1) (hS y₂ hd2) (hS y₃ hd3) h1 h2 h3 h12 h13 h23
  have : Nonempty V := (isProlific_iff.mp hprof).1.nonempty
  obtain ⟨u₀, hu₀⟩ := H.exists_maximal_degree_vertex
  have hdu₀ : H.degree u₀ = 3 := hu₀.symm ▸ hmax3
  rcases hcore with ⟨n₀, hn₀, ⟨iso⟩⟩ | ⟨m, hm, ⟨iso⟩⟩
  · let v₀ : Fin n₀ → V := fun i ↦ (iso.symm i).1
    have hv0_range : Set.range v₀ = S := Set.ext fun x ↦ ⟨fun ⟨i, hi⟩ ↦ hi ▸ (iso.symm i).2,
      fun hx ↦ ⟨iso ⟨x, hx⟩, congrArg Subtype.val (iso.symm_apply_apply ⟨x, hx⟩)⟩⟩
    have hc0 : PathCore H v₀ := ⟨fun i j hij ↦ iso.symm.injective (Subtype.ext hij),
      fun i j ↦ by simpa [pathGraph_adj, v₀] using iso.symm.map_rel_iff (a := i) (b := j),
      fun x hx ↦ by
        rw [hv0_range] at hx; obtain ⟨hd, u, huS, hxu⟩ := hpendant x hx
        obtain ⟨i, rfl⟩ := hv0_range.symm ▸ huS; exact ⟨hd, i, hxu⟩⟩
    have hnot_star (c : V) (hc : ∀ x : V, x ≠ c → H.degree x = 1 ∧ H.Adj x c) : False := by
      have hcov (a b : V) (hab : H.Adj a b) : a = c ∨ b = c := by
        by_contra hnot; push Not at hnot; obtain ⟨ha1, hac⟩ := hc a hnot.1
        obtain ⟨_, -, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp ha1
        exact hnot.2 ((hu b hab).trans (hu c hac).symm)
      have := edgeFinset_le_three_of_star hmax3.le c hcov
      have := (isProlific_iff.mp hprof).2.2; omega
    have hn0_ge2 : 2 ≤ n₀ := by
      by_contra hlt2; obtain rfl : n₀ = 1 := by omega
      refine hnot_star (v₀ 0) fun x hxv ↦ ?_
      have hx : x ∉ Set.range v₀ := fun ⟨i, hi⟩ ↦
        hxv (hi.symm.trans (congrArg v₀ (Fin.eq_zero i)))
      obtain ⟨hx1, i, hxi⟩ := hc0.2.2 x hx; exact ⟨hx1, Fin.eq_zero i ▸ hxi⟩
    obtain ⟨n₁, _, v₁, hc1, hd1_0, _⟩ := path_extend_left hn0_ge2 v₀ hc0
    obtain ⟨rvc1, _, hrv1_end⟩ := path_reverse_core (by omega) v₁ hc1
    obtain ⟨n, hn2, v₂, hc2, hd2_0, hd2_n⟩ :=
      path_extend_left (by omega : 2 ≤ n₁) (fun i ↦ v₁ ⟨n₁ - 1 - i.1, by omega⟩) rvc1
    have ⟨hv2_inj, hv2_adj, hv2_pend⟩ := hc2
    have hd2_n' : H.degree (v₂ ⟨n - 1, by omega⟩) = 1 := hd2_n.trans (hrv1_end.trans hd1_0)
    obtain ⟨i₀, hi0_eq⟩ : u₀ ∈ Set.range v₂ := by
      by_contra h; have := (hv2_pend u₀ h).1; omega
    have hi0_deg : H.degree (v₂ i₀) = 3 := hi0_eq ▸ hdu₀
    have hj_int (j : Fin n) (hj : H.degree (v₂ j) = 3) : 1 ≤ j.1 ∧ j.1 ≤ n - 2 := by
      have := j.2; by_contra h; rcases (by omega : j.1 = 0 ∨ j.1 = n - 1) with h0 | h0
      · rw [show j = ⟨0, by omega⟩ from Fin.ext h0] at hj; omega
      · rw [show j = ⟨n - 1, by omega⟩ from Fin.ext h0] at hj; omega
    have hi0_int := hj_int i₀ hi0_deg
    have hnot_deg3_d2 {a b : Fin n} (hab : a ≠ b) (h2 : H.dist (v₂ a) (v₂ b) ≤ 2)
        (ha3 : H.degree (v₂ a) = 3) (hb3 : H.degree (v₂ b) = 3) : False := by
      have := hdist (v₂ a) (v₂ b) (hv2_inj.ne hab) ha3 hb3; omega
    have hdist1 {a b : Fin n} (h : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) :
        H.dist (v₂ a) (v₂ b) ≤ 2 :=
      (dist_eq_one_iff_adj.mpr ((hv2_adj _ _).mpr h)).le.trans (by omega)
    have hn_ne3 : n ≠ 3 := by
      rintro rfl; refine hnot_star (v₂ 1) fun x hxv ↦ ?_
      by_cases hx : x ∈ Set.range v₂
      · obtain ⟨j, rfl⟩ := hx; fin_cases j <;> first
          | exact ⟨hd2_0, (hv2_adj 0 1).mpr (.inl rfl)⟩ | exact (hxv rfl).elim
          | exact ⟨hd2_n', (hv2_adj 2 1).mpr (.inr rfl)⟩
      · obtain ⟨i, _, _, _, hxi⟩ := path_pendant_source (by omega) v₂ hc2 hd2_0 hd2_n' hmax3 hx
        rw [show i = 1 from Fin.ext (by omega)] at hxi; exact ⟨(hv2_pend x hx).1, hxi⟩
    have hn_ne4 : n ≠ 4 := by
      rintro rfl; rcases hi0_int with ⟨_, _⟩
      refine hnotG1 (isInG1_of_path_four v₂ hc2 hd2_0 hd2_n' hmax3 i₀ (by omega) hi0_deg
        fun j hj ↦ Fin.ext (by_contra fun hij ↦ ?_))
      have := hj_int j hj; exact hnot_deg3_d2 (Fin.ne_of_val_ne hij)
        (hdist1 (by have := j.2; omega)) hj hi0_deg
    have hn_ne5 : n ≠ 5 := by
      rintro rfl; rcases hi0_int with ⟨_, _⟩
      by_cases hd2_eq3 : H.degree (v₂ 2) = 3
      · refine hnotG3 (isInG3_of_path_five v₂ hc2 hd2_0 hd2_n' hmax3 hd2_eq3
          fun j hj ↦ Fin.ext (by_contra fun hj2 ↦ ?_))
        have := hj_int j hj; exact hnot_deg3_d2 (Fin.ne_of_val_ne hj2)
          (hdist1 (by have := j.2; dsimp; omega)) hj hd2_eq3
      · have hne2 (j : Fin 5) (hj : H.degree (v₂ j) = 3) : j.1 ≠ 2 := fun h ↦
          hd2_eq3 ((Fin.ext h : j = 2) ▸ hj)
        have := hne2 i₀ hi0_deg
        refine hnotG2 (isInG2_of_path_endpoint (by omega) v₂ hc2 hd2_0 hd2_n' hmax3 i₀
          (by omega) hi0_deg fun j hj ↦ Fin.ext (by_contra fun hij ↦ ?_))
        have := hj_int j hj; have := hne2 j hj
        exact hnot_deg3_d2 (Fin.ne_of_val_ne hij) (dist_le_two_of_adj_adj
          ((hv2_adj j 2).mpr (by have := j.2; dsimp; omega))
          ((hv2_adj 2 i₀).mpr (by dsimp; omega))) hj hi0_deg
    have hn_ge6 : 6 ≤ n := by omega
    by_cases hex_mid : ∃ i : Fin n, 2 ≤ i.1 ∧ i.1 ≤ n - 3 ∧ H.degree (v₂ i) = 3
    · obtain ⟨i, hi2, hi3, hdi⟩ := hex_mid
      have hint_deg2 {j : Fin n} (hj1 : 1 ≤ j.1) (hj2 : j.1 ≤ n - 2) (hji : j ≠ i)
          (hle2 : H.dist (v₂ i) (v₂ j) ≤ 2) : H.degree (v₂ j) = 2 := by
        obtain ⟨_, _, _⟩ := path_internal_two_le_deg v₂ hv2_inj hv2_adj hj1 hj2
        have := (H.degree_le_maxDegree (v₂ j)).trans hmax3.le
        have : H.degree (v₂ j) ≠ 3 := fun hj3 ↦ hnot_deg3_d2 hji.symm hle2 hdi hj3; omega
      obtain ⟨w, hw_not, hdw, hwi, _⟩ :=
        path_internal_unique_pendant v₂ hc2 (by omega) (by omega) hdi
      let a := if 3 ≤ i.1 then i.1 - 1 else i.1 + 1
      let b := if 3 ≤ i.1 then i.1 + 1 else i.1 - 1
      let c := if 3 ≤ i.1 then i.1 - 2 else i.1 + 2
      let j₁ : Fin n := ⟨a, by dsimp [a]; split_ifs <;> omega⟩
      let j₂ : Fin n := ⟨b, by dsimp [b]; split_ifs <;> omega⟩
      let jo : Fin n := ⟨c, by dsimp [c]; split_ifs <;> omega⟩
      have ha1 : H.Adj (v₂ i) (v₂ j₁) := (hv2_adj _ _).mpr (by dsimp [j₁, a]; split_ifs <;> omega)
      have ha2 : H.Adj (v₂ i) (v₂ j₂) := (hv2_adj _ _).mpr (by dsimp [j₂, b]; split_ifs <;> omega)
      have hao : H.Adj (v₂ j₁) (v₂ jo) :=
        (hv2_adj _ _).mpr (by dsimp [j₁, jo, a, c]; split_ifs <;> omega)
      exact dgc_six_of_local_h4 hprof hmax3 hdist hdeg3_nbr (v₂ i) (v₂ j₁) (v₂ j₂) w (v₂ jo)
        (hv2_inj.ne (Fin.ne_of_val_ne (by dsimp [j₁, j₂, a, b]; split_ifs <;> omega)))
        (fun h ↦ hw_not ⟨_, h⟩) (fun h ↦ hw_not ⟨_, h⟩) ha1 ha2 hwi hdi
        (hint_deg2 (by dsimp [j₁, a]; split_ifs <;> omega) (by dsimp [j₁, a]; split_ifs <;> omega)
          (fun h ↦ H.loopless.irrefl _ (h ▸ ha1)) ((H.dist_le (.cons ha1 .nil)).trans (by simp)))
        (hint_deg2 (by dsimp [j₂, b]; split_ifs <;> omega) (by dsimp [j₂, b]; split_ifs <;> omega)
          (fun h ↦ H.loopless.irrefl _ (h ▸ ha2)) ((H.dist_le (.cons ha2 .nil)).trans (by simp)))
        hdw hao (hv2_inj.ne (Fin.ne_of_val_ne (by dsimp [jo, c]; split_ifs <;> omega)))
        (hint_deg2 (by dsimp [jo, c]; split_ifs <;> omega) (by dsimp [jo, c]; split_ifs <;> omega)
          (Fin.ne_of_val_ne (by dsimp [jo, c]; split_ifs <;> omega))
          (dist_le_two_of_adj_adj ha1 hao))
    · push Not at hex_mid
      have honly (j : Fin n) (hj : H.degree (v₂ j) = 3) : j.1 = 1 ∨ j.1 = n - 2 := by
        have := hj_int j hj; by_contra h; exact hex_mid j (by omega) (by omega) hj
      exfalso
      by_cases hboth : H.degree (v₂ ⟨1, by omega⟩) = 3 ∧ H.degree (v₂ ⟨n - 2, by omega⟩) = 3
      · exact hnotG2 (.inr ⟨n + 2, by omega,
          path_two_deg3_iso hn_ge6 v₂ hc2 hd2_0 hd2_n' hmax3 hboth.1 hboth.2 honly⟩)
      · exact hnotG2 (isInG2_of_path_endpoint (by omega) v₂ hc2 hd2_0 hd2_n' hmax3 i₀
          (honly i₀ hi0_deg) hi0_deg fun j hj ↦ Fin.ext (by
            have eqd {x : Fin n} (hx : H.degree (v₂ x) = 3) {m : ℕ} {hm : m < n} (h : x.1 = m) :
                H.degree (v₂ ⟨m, hm⟩) = 3 :=
              (congrArg (fun z : Fin n ↦ H.degree (v₂ z)) (Fin.ext h.symm)).trans hx
            rcases honly i₀ hi0_deg with h1 | h1 <;> rcases honly j hj with h2 | h2
            · omega
            · exact absurd ⟨eqd hi0_deg h1, eqd hj h2⟩ hboth
            · exact absurd ⟨eqd hj h2, eqd hi0_deg h1⟩ hboth
            · omega))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hu0S : u₀ ∈ S := hS u₀ (by omega)
    let i := iso ⟨u₀, hu0S⟩
    let u₁ : V := (iso.symm (i + 1)).1; let u₂ : V := (iso.symm (i - 1)).1
    let other : V := (iso.symm (i + 1 + 1)).1
    have hadj_s (a : Fin (k + 3)) : (cycleGraph (k + 3)).Adj a (a + 1) := by
      rw [cycleGraph_adj]; right; simp
    have h_uu1 : H.Adj u₀ u₁ := (iso.map_rel_iff (a := ⟨u₀, hu0S⟩) (b := iso.symm (i + 1))).mp
      (by simpa [i] using hadj_s i)
    have h_uu2 : H.Adj u₀ u₂ := ((iso.map_rel_iff (a := iso.symm (i - 1)) (b := ⟨u₀, hu0S⟩)).mp
      (by simpa [i] using hadj_s (i - 1))).symm
    have h_u1o : H.Adj u₁ other := (iso.map_rel_iff (a := iso.symm (i + 1))
      (b := iso.symm (i + 1 + 1))).mp (by simpa using hadj_s (i + 1))
    have hstep2 : i + 1 + 1 ≠ i := fun h ↦ by
      have h2 : ((1 + 1 : Fin (k + 3)) : ℕ) = 0 := congrArg Fin.val
        (add_left_cancel (show i + (1 + 1) = i + 0 by simpa [add_assoc] using h))
      rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega)] at h2; omega
    have h12 : u₁ ≠ u₂ := fun h ↦ hstep2 <| by
      have := congrArg (· + 1) (iso.symm.injective (Subtype.ext h)); rwa [sub_add_cancel] at this
    have hou : other ≠ u₀ := fun h ↦ hstep2 (iso.symm.injective (Subtype.ext
      (h.trans (congrArg Subtype.val (iso.symm_apply_apply ⟨u₀, hu0S⟩).symm))))
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (H.neighborFinset u₀ \ {u₁, u₂}).card by
      rw [Finset.card_sdiff_of_subset (Finset.insert_subset_iff.mpr
        ⟨(mem_neighborFinset H _ _).mpr h_uu1,
         Finset.singleton_subset_iff.mpr ((mem_neighborFinset H _ _).mpr h_uu2)⟩),
        Finset.card_pair h12, card_neighborFinset_eq_degree, hdu₀]; omega)
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    obtain ⟨huw, hw1, hw2⟩ := hw
    have hw_not : w ∉ S := fun hwS ↦ hdeg3_S hu0S (iso.symm (i + 1)).2
      (iso.symm (i - 1)).2 hwS h_uu1 h_uu2 huw h12 (Ne.symm hw1) (Ne.symm hw2)
    have hdeg_cyc2 (j : Fin (k + 3)) (hd2 : H.dist u₀ (iso.symm j).1 ≤ 2)
        (hne : (iso.symm j).1 ≠ u₀) : H.degree (iso.symm j).1 = 2 := by
      have h2 := Finset.card_le_card (show ((H.induce S).neighborFinset (iso.symm j)).map
          ⟨Subtype.val, Subtype.val_injective⟩ ⊆ H.neighborFinset (iso.symm j).1 from
        fun z hz ↦ by
          obtain ⟨_, hy, rfl⟩ := Finset.mem_map.mp hz
          exact (mem_neighborFinset H _ _).mpr ((mem_neighborFinset (H.induce S) _ _).mp hy))
      rw [Finset.card_map, card_neighborFinset_eq_degree, ← iso.degree_eq (iso.symm j),
        cycleGraph_degree_three_le, card_neighborFinset_eq_degree] at h2
      have := (H.degree_le_maxDegree (iso.symm j).1).trans hmax3.le
      have : H.degree (iso.symm j).1 ≠ 3 := fun h ↦ by
        have := hdist u₀ (iso.symm j).1 hne.symm hdu₀ h; omega
      omega
    exact dgc_six_of_local_h4 hprof hmax3 hdist hdeg3_nbr u₀ u₁ u₂ w other
      h12 (Ne.symm hw1) (Ne.symm hw2) h_uu1 h_uu2 huw hdu₀
      (hdeg_cyc2 (i + 1) ((dist_eq_one_iff_adj.mpr h_uu1).le.trans (by omega)) h_uu1.ne.symm)
      (hdeg_cyc2 (i - 1) ((dist_eq_one_iff_adj.mpr h_uu2).le.trans (by omega)) h_uu2.ne.symm)
      (hpendant w hw_not).1 h_u1o hou
      (hdeg_cyc2 (i + 1 + 1) (dist_le_two_of_adj_adj h_uu1 h_u1o) hou)
end FamilyH4

/-! ### 3. The Infinite Family `L_n` (`infcases`) -/

section FamilyLn
private lemma lnGraph_degree_of_val {n : ℕ} (hn : 3 ≤ n) (u : Fin (3 * n + 1)) :
    (u.1 = 0 → (lnGraph n).degree u = 1) ∧ (u.1 = 2 * n → (lnGraph n).degree u = 1) ∧
    (1 ≤ u.1 → u.1 < 2 * n → u.1 % 2 = 1 → (lnGraph n).degree u = 3) ∧
    (1 ≤ u.1 → u.1 < 2 * n → u.1 % 2 = 0 → (lnGraph n).degree u = 2) ∧
    (2 * n + 1 ≤ u.1 → (lnGraph n).degree u = 1) := by
  have hdeg1 (y : ℕ) (hy : y < 3 * n + 1) (hfw : ∀ w, (lnGraph n).Adj u w → w.1 = y)
      (h : (lnGraph n).Adj u ⟨y, hy⟩) : (lnGraph n).degree u = 1 :=
    fin_deg_card _ u {⟨y, hy⟩} 1 (fun w ↦ ⟨fun hw ↦ Finset.mem_singleton.mpr (Fin.ext (hfw w hw)),
      fun hw ↦ Finset.mem_singleton.mp hw ▸ h⟩) (Finset.card_singleton _)
  refine ⟨fun h0 ↦ hdeg1 1 (by omega) (fun w hw ↦ by
      rcases (lnGraph_adj.mp hw).2 with ⟨_, _, _⟩ | ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega)
      (lnGraph_adj.mpr ⟨hn, .inl ⟨by omega, by dsimp; omega, .inl (by dsimp; omega)⟩⟩),
    fun h2n ↦ hdeg1 (2 * n - 1) (by omega) (fun w hw ↦ by
      rcases (lnGraph_adj.mp hw).2 with ⟨_, _, _⟩ | ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega)
      (lnGraph_adj.mpr ⟨hn, .inl ⟨by omega, by dsimp; omega, .inr (by dsimp; omega)⟩⟩),
    fun h1 hlt hmod ↦ ?_, fun h1 hlt hmod ↦ ?_, fun hhi ↦ hdeg1 (2 * (u.1 - (2 * n + 1)) + 1)
      (by omega) (fun w hw ↦ by
        rcases (lnGraph_adj.mp hw).2 with ⟨_, _, _⟩ | ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega)
      (lnGraph_adj.mpr ⟨hn, .inr ⟨u.1 - (2 * n + 1), by omega, .inr ⟨rfl, by omega⟩⟩⟩)⟩
  · refine fin_deg_card _ u {⟨u.1 - 1, by omega⟩, ⟨u.1 + 1, by omega⟩,
      ⟨2 * n + 1 + u.1 / 2, by omega⟩} 3 (fun w ↦ ?_) (by
        rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega),
          Finset.card_pair (Fin.ne_of_val_ne (by dsimp; omega))])
    simp only [lnGraph_adj, hn, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    exact ⟨fun h ↦ by rcases h with ⟨_, _, _⟩ | ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega,
      fun h ↦ by rcases h with h | h | h <;> first | exact .inl ⟨by omega, by omega, by omega⟩ |
        exact .inr ⟨u.1 / 2, by omega, .inl ⟨by omega, by omega⟩⟩⟩
  · refine fin_deg_card _ u {⟨u.1 - 1, by omega⟩, ⟨u.1 + 1, by omega⟩} 2 (fun w ↦ ?_)
      (Finset.card_pair (Fin.ne_of_val_ne (by dsimp; omega)))
    simp only [lnGraph_adj, hn, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    exact ⟨fun h ↦ by rcases h with ⟨_, _, _⟩ | ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega,
      fun h ↦ .inl (by rcases h with h | h <;> exact ⟨by omega, by omega, by omega⟩)⟩

/-- Every graph `lnGraph n` (`n ≥ 3`) is prolific (`lnGraph n ∈ 𝒢`). -/
theorem isProlific_lnGraph {n : ℕ} (hn : 3 ≤ n) : IsProlific (lnGraph n) := by
  refine ⟨lnGraph_connected hn, ((lnGraph_degree_of_val hn ⟨1, by omega⟩).2.2.1 (by simp)
      (by dsimp; omega) rfl).symm.trans_le ((lnGraph n).degree_le_maxDegree ⟨1, by omega⟩), ?_⟩
  let S4 : Finset (Sym2 (Fin (3 * n + 1))) :=
    {s(⟨0, by omega⟩, ⟨1, by omega⟩), s(⟨1, by omega⟩, ⟨2, by omega⟩),
     s(⟨2, by omega⟩, ⟨3, by omega⟩), s(⟨1, by omega⟩, ⟨2 * n + 1, by omega⟩)}
  have hcard : S4.card = 4 := by
    simp only [S4]; rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] <;> repeat' constructor
    all_goals exact fun h ↦ sym2_fin_ne h (by dsimp; omega)
  refine hcard ▸ Finset.card_le_card fun x hx ↦ ?_
  simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> rw [mem_edgeFinset, mem_edgeSet, lnGraph_adj] <;>
    first | exact ⟨hn, .inl ⟨by dsimp; omega, by dsimp; omega, .inl rfl⟩⟩ |
      exact ⟨hn, .inr ⟨0, by omega, .inl ⟨rfl, by simp⟩⟩⟩

/-- Exact degree growth constant `dgc (lnGraph n) = 8 - 1 / 2^(2 * n - 5)` and asymptotic
formula for `k ≥ 2 * n - 1` (`n ≥ 3`). -/
theorem lnGraph_dgc {n : ℕ} (hn : 3 ≤ n) :
    (∀ k : ℕ, k ≥ 2 * n - 1 → ((iterLineGraph (lnGraph n) k).maxDegree : ℚ) =
      (8 - 1 / (2 : ℚ) ^ (2 * n - 5)) * (2 : ℚ) ^ ((k : ℤ) - 4) + 2) ∧
      dgc (lnGraph n) = 8 - 1 / (2 : ℚ) ^ (2 * n - 5) := by
  classical
  let G := lnGraph n
  have hdeg_pair {a b : Fin (3 * n + 1)} (hab : G.Adj a b) : G.lineGraph.degree ⟨s(a, b), hab⟩ =
      if 1 ≤ a.1 ∧ 1 ≤ b.1 ∧ a.1 ≤ 2 * n - 1 ∧ b.1 ≤ 2 * n - 1 then 3 else 2 := by
    rw [degree_lineGraph_edge hab]
    have ha := lnGraph_degree_of_val hn a; have hb := lnGraph_degree_of_val hn b
    rcases (lnGraph_adj.mp hab).2 with ⟨_, _, _⟩ | ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩
    · by_cases hmid : 1 ≤ a.1 ∧ 1 ≤ b.1 ∧ a.1 ≤ 2 * n - 1 ∧ b.1 ≤ 2 * n - 1
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hmid).elim]
        rcases Nat.mod_two_eq_zero_or_one a.1 with ham | ham <;> [
          rw [ha.2.2.2.1 (by omega) (by omega) ham, hb.2.2.1 (by omega) (by omega) (by omega)];
          rw [ha.2.2.1 (by omega) (by omega) ham, hb.2.2.2.1 (by omega) (by omega) (by omega)]]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hmid h).elim]
        rcases (by omega : a.1 = 0 ∨ b.1 = 0 ∨ a.1 = 2 * n ∨ b.1 = 2 * n) with h | h | h | h <;>
          first | rw [ha.1 h, hb.2.2.1 (by omega) (by omega) (by omega)] |
            rw [hb.1 h, ha.2.2.1 (by omega) (by omega) (by omega)] |
            rw [ha.2.1 h, hb.2.2.1 (by omega) (by omega) (by omega)] |
            rw [hb.2.1 h, ha.2.2.1 (by omega) (by omega) (by omega)]
    · rw [ite_eq_right_iff.mpr (by omega), ha.2.2.1 (by omega) (by omega) (by omega),
        hb.2.2.2.2 (by omega)]
    · rw [ite_eq_right_iff.mpr (by omega), hb.2.2.1 (by omega) (by omega) (by omega),
        ha.2.2.2.2 (by omega)]
  have hj1 (j : Fin (2 * n - 2)) : j.1 + 1 < 3 * n + 1 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right j.2 1) (by omega)
  have hj2 (j : Fin (2 * n - 2)) : j.1 + 2 < 3 * n + 1 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right j.2 2) (by omega)
  have hadj_mid (j : Fin (2 * n - 2)) : G.Adj ⟨j.1 + 1, hj1 j⟩ ⟨j.1 + 2, hj2 j⟩ :=
    lnGraph_adj.mpr ⟨hn, .inl ⟨by dsimp; omega, by dsimp; omega, .inl rfl⟩⟩
  let toE : Fin (2 * n - 2) → G.edgeSet := fun j ↦
    ⟨s(⟨j.1 + 1, hj1 j⟩, ⟨j.1 + 2, hj2 j⟩), hadj_mid j⟩
  have hdeg_toE (j : Fin (2 * n - 2)) : G.lineGraph.degree (toE j) = 3 :=
    (hdeg_pair (hadj_mid j)).trans (ite_eq_left_iff.mpr fun h ↦ (h (by dsimp; omega)).elim)
  have hmaxL : G.lineGraph.maxDegree = 3 := le_antisymm
    (G.lineGraph.maxDegree_le_of_forall_degree_le 3 fun ⟨f, hf⟩ ↦ by
      induction f using Sym2.ind with | _ a b =>
        have hab : G.Adj a b := by rwa [mem_edgeSet] at hf
        rw [show (⟨s(a, b), hf⟩ : G.edgeSet) = ⟨s(a, b), hab⟩ from rfl, hdeg_pair hab]
        split_ifs <;> omega)
    ((hdeg_toE ⟨0, by omega⟩).symm.trans_le (G.lineGraph.degree_le_maxDegree (toE ⟨0, by omega⟩)))
  have hpath := lineGraph_path_iso_of_steps toE
    (fun ⟨f, hf⟩ ↦ by
      rw [isDeltaVertex_def, hmaxL]; induction f using Sym2.ind with | _ a b =>
        have hab : G.Adj a b := by rwa [mem_edgeSet] at hf
        refine ⟨fun hd ↦ ?_, fun ⟨j, hj⟩ ↦ by
          rw [show (⟨s(a, b), hf⟩ : G.edgeSet) = toE j from hj, hdeg_toE j]⟩
        rw [show (⟨s(a, b), hf⟩ : G.edgeSet) = ⟨s(a, b), hab⟩ from rfl, hdeg_pair hab] at hd
        split_ifs at hd with h
        · rcases (lnGraph_adj.mp hab).2 with ⟨_, _, h1 | h1⟩ | ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩
          · refine ⟨⟨a.1 - 1, by omega⟩, Subtype.ext ?_⟩
            dsimp only [toE]; congr 1 <;> ext <;> dsimp <;> omega
          · refine ⟨⟨b.1 - 1, by omega⟩, Subtype.ext ?_⟩
            dsimp only [toE]; rw [Sym2.eq_swap]; congr 1 <;> ext <;> dsimp <;> omega
          all_goals omega
        · omega)
    (fun j₁ j₂ h ↦ lineGraph_adj_of (toE j₁) (toE j₂)
      (fun heq ↦ sym2_fin_ne heq (by dsimp [toE]; omega)) ⟨j₁.1 + 2, by omega⟩
      (Sym2.mem_mk_right _ _) (by rw [Sym2.mem_iff, Fin.ext_iff]; left; dsimp [toE]; omega))
    fun j₁ j₂ _ v ⟨h1, h2⟩ ↦ by simp only [toE, Sym2.mem_iff, Fin.ext_iff] at h1 h2; omega
  let e01 : G.edgeSet := ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩),
    lnGraph_adj.mpr ⟨hn, .inl ⟨by simp, by dsimp; omega, .inl (by simp)⟩⟩⟩
  let e1p : G.edgeSet := ⟨s(⟨1, by omega⟩, ⟨2 * n + 1, by omega⟩),
    lnGraph_adj.mpr ⟨hn, .inr ⟨0, by omega, .inl ⟨rfl, by simp⟩⟩⟩⟩
  let ehi : G.edgeSet := ⟨s(⟨2 * n - 1, by omega⟩, ⟨2 * n, by omega⟩),
    lnGraph_adj.mpr ⟨hn, .inl ⟨by dsimp; omega, by dsimp; omega, .inl (by dsimp; omega)⟩⟩⟩
  let d0 := toE ⟨0, by omega⟩; let dlast := toE ⟨2 * n - 3, by omega⟩
  have hd2 {x : G.edgeSet} {a b : Fin (3 * n + 1)} (hab : G.Adj a b) (hx : x = ⟨s(a, b), hab⟩)
      (h : ¬ (1 ≤ a.1 ∧ 1 ≤ b.1 ∧ a.1 ≤ 2 * n - 1 ∧ b.1 ≤ 2 * n - 1)) :
      G.lineGraph.degree x = 2 :=
    hx ▸ (hdeg_pair hab).trans (ite_eq_right_iff.mpr fun h' ↦ (h h').elim)
  obtain ⟨_, _, hk_eq, hdgc⟩ := dgc_of_lineGraph_delta_path (isProlific_lnGraph hn) hmaxL
    (by omega : 3 ≤ 2 * n - 2) hpath (three_le_dpe_lineGraph hmaxL (hdeg_toE ⟨0, by omega⟩)
      (hdeg_toE ⟨0, by omega⟩) (hdeg_toE ⟨2 * n - 3, by omega⟩) (hd2 e01.2 rfl (by dsimp; omega))
      (hd2 e1p.2 rfl (by dsimp; omega)) (hd2 ehi.2 rfl (by dsimp; omega))
      (lineGraph_adj_of d0 e01 (fun h ↦ sym2_fin_ne h (by dsimp [d0, e01, toE]; omega))
        ⟨1, by omega⟩ (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _))
      (lineGraph_adj_of d0 e1p (fun h ↦ sym2_fin_ne h (by dsimp [d0, e1p, toE]; omega))
        ⟨1, by omega⟩ (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))
      (lineGraph_adj_of dlast ehi (fun h ↦ sym2_fin_ne h (by dsimp [dlast, ehi, toE]; omega))
        ⟨2 * n - 1, by omega⟩ (by simp only [dlast, toE, Sym2.mem_iff, Fin.ext_iff]; right; omega)
        (Sym2.mem_mk_left _ _))
      (.inr fun h ↦ sym2_fin_ne (congrArg Subtype.val h) (by dsimp [e01, e1p]; omega))
      (.inl fun h ↦ sym2_fin_ne (congrArg Subtype.val h) (by dsimp [d0, dlast, toE]; omega))
      (.inl fun h ↦ sym2_fin_ne (congrArg Subtype.val h) (by dsimp [d0, dlast, toE]; omega)))
  rw [show 2 * n - 2 + 1 = 2 * n - 1 by omega] at hk_eq
  rw [show 2 * n - 2 - 3 = 2 * n - 5 by omega] at hk_eq hdgc; exact ⟨hk_eq, hdgc⟩

/-- **`infcases` (`Maximum_degree.tex:488-508`)**: infinitely many values of `dgc G` for
prolific graphs `G` lie strictly between `7` and `8`. -/
theorem theorem_infcases :
    Set.Infinite {q : ℚ | 7 < q ∧ q < 8 ∧
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W)
        (_ : DecidableRel G.Adj), IsProlific G ∧ dgc G = q} := by
  let f : ℕ → ℚ := fun n ↦ 8 - 1 / (2 : ℚ) ^ (2 * (n + 3) - 5)
  refine Set.infinite_of_injective_forall_mem (f := f) (fun n₁ n₂ h ↦ ?_) fun n ↦ ?_
  · have hdiv : 1 / (2 : ℚ) ^ (2 * (n₁ + 3) - 5) = 1 / (2 : ℚ) ^ (2 * (n₂ + 3) - 5) := by
      dsimp [f] at h; linarith
    have := (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective
      (by simpa using congrArg Inv.inv hdiv); omega
  · let m := n + 3; have hm : 3 ≤ m := by omega
    have hpow : (2 : ℚ) ≤ (2 : ℚ) ^ (2 * m - 5) :=
      (pow_one _).symm.trans_le (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega))
    have : 1 / (2 : ℚ) ^ (2 * m - 5) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have : (0 : ℚ) < 1 / (2 : ℚ) ^ (2 * m - 5) := by positivity
    exact ⟨by dsimp [f]; linarith, by dsimp [f]; linarith, Fin (3 * m + 1), inferInstance,
      inferInstance, lnGraph m, inferInstance, isProlific_lnGraph hm, (lnGraph_dgc hm).2⟩
end FamilyLn

end Papers.arxiv_2602_09585
