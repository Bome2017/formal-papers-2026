module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari and Arash Beikmohammadi,
   "Bounds for the Vertex Chromatic Number of Connected Triangle-Free Graphs",
   arXiv:2609.07014 (2026-09-07), https://arxiv.org/abs/2609.07014.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2609_07014.Preliminaries

import Mathlib.Tactic.Positivity

/-!
# Chromatic Number Bounds for Connected Triangle-Free Graphs (`arXiv:2609.07014`)

Formalization of the main chromatic number upper bound for connected triangle-free graphs
$G \not\cong C_5$, its affirmative resolution of
$\chi(G) \le \lceil m / (2\sqrt{n}) \rceil + 1$, sharpness witnesses ($C_5$, the Grötzsch graph,
and odd cycles $C_\ell$ for $7 \le \ell \le 21$), and the constant-optimality counterexample
showing $\sqrt{5.5}$ cannot be replaced by any $c \ge \sqrt{6}$.

## Main declarations

- `Papers.arxiv_2609_07014.chromaticNumber_le_ceil_div_sqrt_eleven_halves_add_one`: every finite
  connected triangle-free simple graph $G \not\cong C_5$ satisfies
  $\chi(G) \le \lceil m / \sqrt{5.5 n} \rceil + 1$.
- `Papers.arxiv_2609_07014.chromaticNumber_le_ceil_div_two_mul_sqrt_add_one`: every finite
  connected triangle-free simple graph satisfies $\chi(G) \le \lceil m / (2 \sqrt{n}) \rceil + 1$.
- `Papers.arxiv_2609_07014.connected_cycleGraph_of_one_le`,
  `Papers.arxiv_2609_07014.cliqueFree_three_cycleGraph_of_four_le`,
  `Papers.arxiv_2609_07014.isEmpty_cycleGraph_iso_of_ne`,
  `Papers.arxiv_2609_07014.card_edgeFinset_cycleGraph_of_three_le`: connectivity,
  triangle-freeness, non-isomorphism, and edge count for cycle graphs.
- `Papers.arxiv_2609_07014.cycleGraph_five_eq_corollary_bound`: equality in the $2\sqrt{n}$
  bound for $C_5$.
- `Papers.arxiv_2609_07014.isEmpty_mycielskian_cycleGraph_five_iso_cycleGraph_five`,
  `Papers.arxiv_2609_07014.grotzschGraph_eq_triangleFree_main_bound`: non-isomorphism to $C_5$
  and equality in the $\sqrt{5.5n}$ bound for the Grötzsch graph `(cycleGraph 5).mycielskian`.
- `Papers.arxiv_2609_07014.cycleGraph_odd_eq_triangleFree_main_bound`: equality in the
  $\sqrt{5.5n}$ bound for every odd cycle $C_\ell$ with $7 \le \ell \le 21$.
- `Papers.arxiv_2609_07014.cycleGraphFiveWithPendant`,
  `Papers.arxiv_2609_07014.cycleGraphFiveWithPendant_def`,
  `Papers.arxiv_2609_07014.instDecidableRelCycleGraphFiveWithPendantAdj`,
  `Papers.arxiv_2609_07014.card_edgeFinset_cycleGraphFiveWithPendant`,
  `Papers.arxiv_2609_07014.connected_cycleGraphFiveWithPendant`,
  `Papers.arxiv_2609_07014.cliqueFree_three_cycleGraphFiveWithPendant`,
  `Papers.arxiv_2609_07014.isEmpty_cycleGraphFiveWithPendant_iso_cycleGraph_five`,
  `Papers.arxiv_2609_07014.chromaticNumber_cycleGraphFiveWithPendant`,
  `Papers.arxiv_2609_07014.ceil_div_mul_sqrt_add_one_cycleGraphFiveWithPendant_eq_two`,
  `Papers.arxiv_2609_07014.not_chromaticNumber_le_ceil_div_mul_sqrt_of_sqrt_six_le`: $C_5$ with
  a pendant vertex ($n = m = 6$, $\chi = 3$), witnessing that $\sqrt{5.5}$ cannot be improved to
  any $c \ge \sqrt{6}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.07014`):
- Section 1,  (lines 65–68) and Section 4,
   (lines 191–195):
  `Papers.arxiv_2609_07014.chromaticNumber_le_ceil_div_two_mul_sqrt_add_one`.
- Section 4,  (lines 146–187):
  `Papers.arxiv_2609_07014.chromaticNumber_le_ceil_div_sqrt_eleven_halves_add_one`.
- Section 4,  (lines 199–205) and
  (lines 207–225): `Papers.arxiv_2609_07014.cycleGraph_five_eq_corollary_bound`,
  `Papers.arxiv_2609_07014.grotzschGraph_eq_triangleFree_main_bound`,
  `Papers.arxiv_2609_07014.cycleGraph_odd_eq_triangleFree_main_bound`.
- Section 4,  (lines 229–231):
  `Papers.arxiv_2609_07014.cycleGraphFiveWithPendant`,
  `Papers.arxiv_2609_07014.isEmpty_cycleGraphFiveWithPendant_iso_cycleGraph_five`,
  `Papers.arxiv_2609_07014.not_chromaticNumber_le_ceil_div_mul_sqrt_of_sqrt_six_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07014

open SimpleGraph

/-! ### 1. Cycle Graph and Isomorphism Helpers -/

section Helpers

private lemma card_edgeFinset_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.edgeFinset.card = H.edgeFinset.card := by
  have hsum_deg : ∑ v : V, G.degree v = ∑ w : W, H.degree w :=
    Fintype.sum_equiv e.toEquiv (fun v ↦ G.degree v) (fun w ↦ H.degree w)
      fun v ↦ (e.degree_eq v).symm
  have hG := G.sum_degrees_eq_twice_card_edges
  have hH := H.sum_degrees_eq_twice_card_edges
  omega

/-- Every cycle graph `cycleGraph l` on `l ≥ 1` vertices is connected. -/
theorem connected_cycleGraph_of_one_le {l : ℕ} (hl : 1 ≤ l) : (cycleGraph l).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  exact connected_cycleGraph_add_one

/-- Every cycle graph `cycleGraph l` on `l ≥ 4` vertices is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_three_cycleGraph_of_four_le {l : ℕ} (hl : 4 ≤ l) :
    (cycleGraph l).CliqueFree 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 4 := ⟨l - 4, by omega⟩
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
  have hbc_ne : b ≠ c := hbc.ne
  have hmem_b : b ∈ ({a - 1, a + 1} : Set (Fin (m + 4))) := by
    rw [← cycleGraph_neighborSet]
    exact hab
  have hmem_c : c ∈ ({a - 1, a + 1} : Set (Fin (m + 4))) := by
    rw [← cycleGraph_neighborSet]
    exact hac
  have hbc_adj : (cycleGraph (m + 4)).Adj (a - 1) (a + 1) := by
    rcases hmem_b with rfl | rfl <;> rcases hmem_c with rfl | rfl
    · exact absurd rfl hbc_ne
    · exact hbc
    · exact hbc.symm
    · exact absurd rfl hbc_ne
  rw [cycleGraph_adj] at hbc_adj
  rcases hbc_adj with h | h
  · have hadd : a - 1 = 1 + (a + 1) := eq_add_of_sub_eq h
    have h111 : (1 : Fin (m + 4)) + 1 + 1 = 3 := by
      rw [Fin.ext_iff, Fin.val_add, Fin.val_add, Fin.val_one' (m + 4)]
      simp [Nat.mod_eq_of_lt (by omega : 2 < m + 4), Nat.mod_eq_of_lt (by omega : 3 < m + 4)]
    have ha3 : a + 0 = a + (3 : Fin (m + 4)) := by
      calc a + 0 = (a - 1) + 1 := by abel
        _ = (1 + (a + 1)) + 1 := by rw [hadd]
        _ = a + (1 + 1 + 1) := by abel
        _ = a + 3 := by rw [h111]
    have h3zero : (3 : Fin (m + 4)) = 0 := (add_left_cancel ha3).symm
    have h3val : (3 : Fin (m + 4)).val = 0 := congrArg Fin.val h3zero
    change 3 % (m + 4) = 0 at h3val
    rw [Nat.mod_eq_of_lt (by omega)] at h3val
    omega
  · have hadd : a + 1 = 1 + (a - 1) := eq_add_of_sub_eq h
    have ha1 : a + (1 : Fin (m + 4)) = a + 0 := by
      calc a + 1 = 1 + (a - 1) := hadd
        _ = a + 0 := by abel
    have h1zero : (1 : Fin (m + 4)) = 0 := add_left_cancel ha1
    have h1val : (1 : Fin (m + 4)).val = 0 := congrArg Fin.val h1zero
    change 1 % (m + 4) = 0 at h1val
    rw [Nat.mod_eq_of_lt (by omega)] at h1val
    omega

/-- Cycle graphs of distinct orders are non-isomorphic. -/
theorem isEmpty_cycleGraph_iso_of_ne {l m : ℕ} (hne : l ≠ m) :
    IsEmpty (cycleGraph l ≃g cycleGraph m) :=
  ⟨fun e ↦ hne (by simpa [Fintype.card_fin] using Fintype.card_congr e.toEquiv)⟩

/-- Every cycle graph `cycleGraph l` on `l ≥ 3` vertices has `l` edges. -/
theorem card_edgeFinset_cycleGraph_of_three_le {l : ℕ} (hl : 3 ≤ l) :
    (cycleGraph l).edgeFinset.card = l := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 3 := ⟨l - 3, by omega⟩
  have hdeg : ∀ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 :=
    fun v ↦ cycleGraph_degree_three_le (n := m) (v := v)
  have hsum := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

private def cycleGraphIsoOfEq {a b : ℕ} (hab : a = b) : cycleGraph a ≃g cycleGraph b := by
  subst hab
  exact Iso.refl

private lemma ceil_eq_of_lt_le {x : ℝ} {n : ℕ} (h1 : (n : ℝ) - 1 < x) (h2 : x ≤ (n : ℝ)) :
    Nat.ceil x = n := by
  refine le_antisymm (Nat.ceil_le.mpr h2) ?_
  by_contra hlt
  have hle : Nat.ceil x ≤ n - 1 := by omega
  have hx := Nat.ceil_le.mp hle
  rcases n with _ | m
  · simp at hx
    linarith
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hx h1
    linarith

private lemma two_dvd_mul_pred (k : ℕ) : 2 ∣ k * (k - 1) := by
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t * (t + t - 1), by ring⟩
  · refine ⟨(2 * t + 1) * t, ?_⟩
    simp only [Nat.add_sub_cancel]
    ring

end Helpers

/-! ### 2. Main Bounds for Connected Triangle-Free Graphs -/

section MainBounds

private lemma triangleFree_main_case_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hne : IsEmpty (G ≃g cycleGraph 5))
    {H : G.Subgraph} [Fintype H.verts] (hH : H.coe.IsChromaticCritical 3)
    (hf_le : minTriangleFreeOrder 3 ≤ Fintype.card H.verts)
    (hbd : 2 * Fintype.card V ≤ 2 * G.edgeFinset.card)
    (hm_le : (G.edgeFinset.card : ℝ) ≤ Real.sqrt ((5.5 : ℝ) * Fintype.card V)) : False := by
  classical
  have hr_sq : Real.sqrt ((5.5 : ℝ) * Fintype.card V) *
      Real.sqrt ((5.5 : ℝ) * Fintype.card V) = (5.5 : ℝ) * (Fintype.card V : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hn_le_m : (Fintype.card V : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
    exact_mod_cast (by omega : Fintype.card V ≤ G.edgeFinset.card)
  have hn_sq : (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ≤
      Real.sqrt ((5.5 : ℝ) * Fintype.card V) * Real.sqrt ((5.5 : ℝ) * Fintype.card V) :=
    mul_self_le_mul_self (Nat.cast_nonneg _) (by linarith)
  have hn_lt6 : (Fintype.card V : ℝ) < 6 := by nlinarith
  have hn_le5 : Fintype.card V ≤ 5 := by
    have hn_lt6_nat : Fintype.card V < 6 := by exact_mod_cast hn_lt6
    omega
  have hH_ge5 : 5 ≤ Fintype.card H.verts := minTriangleFreeOrder_three_eq_five ▸ hf_le
  have hH_le_n : Fintype.card H.verts ≤ Fintype.card V :=
    Fintype.card_subtype_le (· ∈ H.verts)
  have hn5 : Fintype.card V = 5 := by omega
  have hH5 : Fintype.card H.verts = 5 := by omega
  have hm_sq : (G.edgeFinset.card : ℝ) * (G.edgeFinset.card : ℝ) ≤
      Real.sqrt ((5.5 : ℝ) * Fintype.card V) * Real.sqrt ((5.5 : ℝ) * Fintype.card V) :=
    mul_self_le_mul_self (Nat.cast_nonneg _) hm_le
  have hm_lt6 : (G.edgeFinset.card : ℝ) < 6 := by
    have hn_eq5 : (Fintype.card V : ℝ) = 5 := by exact_mod_cast hn5
    nlinarith
  have hm_le5 : G.edgeFinset.card ≤ 5 := by
    have hm_lt6_nat : G.edgeFinset.card < 6 := by exact_mod_cast hm_lt6
    omega
  have hm5 : G.edgeFinset.card = 5 := by omega
  obtain ⟨nH, _, _, ⟨eH⟩⟩ := isOddCycle_iff.mp hH.isOddCycle_of_three
  have hnH : nH = 5 := by
    have hc := Fintype.card_congr eH.toEquiv
    simpa [Fintype.card_fin, hH5] using hc.symm
  let eH5 : H.coe ≃g cycleGraph 5 := eH.trans (cycleGraphIsoOfEq hnH)
  let E_H : Finset (Sym2 V) :=
    H.coe.edgeFinset.map (Function.Embedding.subtype (· ∈ H.verts)).sym2Map
  have hE_card : E_H.card = 5 := by
    rw [Finset.card_map, card_edgeFinset_congr eH5,
      card_edgeFinset_cycleGraph_of_three_le (by decide)]
  have hE_sub : E_H ⊆ G.edgeFinset := by
    intro e he
    rw [Finset.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    induction e' using Sym2.ind with
    | _ a b =>
      rw [mem_edgeFinset] at he' ⊢
      exact H.adj_sub he'
  have hE_eq : E_H = G.edgeFinset := Finset.eq_of_subset_of_card_le hE_sub (by omega)
  have hbij : Function.Bijective (Subtype.val : H.verts → V) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨Subtype.val_injective, (Fintype.card_congr (Equiv.refl _)).trans (hH5.trans hn5.symm)⟩
  let eHG : H.coe ≃g G :=
    { toEquiv := Equiv.ofBijective Subtype.val hbij
      map_rel_iff' := by
        intro x y
        refine ⟨fun hadj ↦ ?_, fun hadj ↦ H.adj_sub hadj⟩
        have hs : s(x.1, y.1) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
        rw [← hE_eq, Finset.mem_map] at hs
        obtain ⟨e', he', heq⟩ := hs
        induction e' using Sym2.ind with
        | _ a b =>
          rw [mem_edgeFinset] at he'
          change s(a.1, b.1) = s(x.1, y.1) at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hax, hby⟩ | ⟨hay, hbx⟩
          · rw [← Subtype.val_injective hax, ← Subtype.val_injective hby]
            exact he'
          · rw [← Subtype.val_injective hay, ← Subtype.val_injective hbx]
            exact he'.symm }
  exact hne.false (eHG.symm.trans eH5)

/-- Every finite connected triangle-free simple graph `G` not isomorphic to `C₅` satisfies
`\chi(G) \le \lceil m / \sqrt{5.5 n} \rceil + 1`. -/
theorem chromaticNumber_le_ceil_div_sqrt_eleven_halves_add_one
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (htf : G.CliqueFree 3) (hne : IsEmpty (G ≃g cycleGraph 5)) :
    G.chromaticNumber ≤
      (Nat.ceil ((G.edgeFinset.card : ℝ) / Real.sqrt ((5.5 : ℝ) * Fintype.card V)) + 1 : ℕ) := by
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  by_cases hn1 : Fintype.card V = 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hc1 : G.Colorable 1 :=
      ⟨Coloring.mk (fun _ ↦ 0) fun {u v} huv ↦ absurd (Subsingleton.elim u v) huv.ne⟩
    exact hc1.chromaticNumber_le.trans (ENat.natCast_le_natCast.mpr (Nat.le_add_left 1 _))
  · have hn2 : 2 ≤ Fintype.card V := by omega
    by_contra hle
    have hne_top : G.chromaticNumber ≠ ⊤ :=
      (G.chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne
    obtain ⟨k, hk_eq⟩ := ENat.ne_top_iff_exists.mp hne_top
    have hk_eq' : G.chromaticNumber = k := hk_eq.symm
    rw [hk_eq', Nat.cast_le, not_le] at hle
    have hk_ge :
        Nat.ceil ((G.edgeFinset.card : ℝ) / Real.sqrt ((5.5 : ℝ) * Fintype.card V)) + 2 ≤ k :=
      by omega
    have hm_pos : 1 ≤ G.edgeFinset.card := by
      obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
      obtain ⟨w⟩ := hconn u v
      cases w with
      | nil => exact absurd rfl huv
      | cons hadj _ => exact Finset.card_pos.mpr ⟨s(u, _), G.mem_edgeFinset.mpr hadj⟩
    set r : ℝ := Real.sqrt ((5.5 : ℝ) * Fintype.card V)
    have hn_real_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn_pos
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r * r = (5.5 : ℝ) * (Fintype.card V : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hdiv_pos : 0 < (G.edgeFinset.card : ℝ) / r :=
      div_pos (Nat.cast_pos.mpr hm_pos) hr_pos
    have hceil_pos : 1 ≤ Nat.ceil ((G.edgeFinset.card : ℝ) / r) := Nat.ceil_pos.mpr hdiv_pos
    have hk3 : 3 ≤ k := by omega
    have hceil_le : Nat.ceil ((G.edgeFinset.card : ℝ) / r) ≤ k - 2 := by omega
    have hdiv_le : (G.edgeFinset.card : ℝ) / r ≤ ((k - 2 : ℕ) : ℝ) :=
      Nat.ceil_le.mp hceil_le
    have hk2_real : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ k)]
      norm_num
    rw [hk2_real] at hdiv_le
    have hm_le : (G.edgeFinset.card : ℝ) ≤ ((k : ℝ) - 2) * r := (div_le_iff₀ hr_pos).mp hdiv_le
    have hamgm : 4 * (G.edgeFinset.card : ℝ) ≤
        4 * (Fintype.card V : ℝ) + (5.5 : ℝ) * ((k : ℝ) - 2) ^ 2 := by
      have hsq : 0 ≤ (2 * r - (5.5 : ℝ) * ((k : ℝ) - 2)) ^ 2 := sq_nonneg _
      have hid : (5.5 : ℝ) * (4 * (Fintype.card V : ℝ) + (5.5 : ℝ) * ((k : ℝ) - 2) ^ 2 -
          4 * ((k : ℝ) - 2) * r) = (2 * r - (5.5 : ℝ) * ((k : ℝ) - 2)) ^ 2 := by
        nlinarith [hr_sq]
      nlinarith
    classical
    obtain ⟨H, hH⟩ := exists_subgraph_isChromaticCritical_of_chromaticNumber_eq hk_eq'
    have hH_cf : H.coe.CliqueFree 3 := htf.comap H.coe_isContained
    have hf_le : minTriangleFreeOrder k ≤ Fintype.card H.verts :=
      minTriangleFreeOrder_le_card hH_cf hH.chromaticNumber_eq.ge
    have hbd := two_mul_card_edgeFinset_ge_of_connected_of_isChromaticCritical hconn hk3 hH
    rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl | rfl | rfl | hk6
    · norm_num at hm_le
      exact triangleFree_main_case_three hne hH hf_le (by simpa using hbd) hm_le
    · have hbd_real : 4 * (Fintype.card V : ℝ) + 2 * (Fintype.card H.verts : ℝ) ≤
          4 * (G.edgeFinset.card : ℝ) := by exact_mod_cast (by omega :
        4 * Fintype.card V + 2 * Fintype.card H.verts ≤ 4 * G.edgeFinset.card)
      norm_num at hamgm
      have hH_le11_real : (Fintype.card H.verts : ℝ) ≤ 11 := by linarith
      have hH_lt12 : Fintype.card H.verts < 12 := by exact_mod_cast (by linarith :
        (Fintype.card H.verts : ℝ) < 12)
      have hH_ge11 : 11 ≤ Fintype.card H.verts := minTriangleFreeOrder_four_eq_eleven ▸ hf_le
      have hH11 : Fintype.card H.verts = 11 := by omega
      rw [hH11] at hbd
      have hm_ge_n6 : Fintype.card V + 6 ≤ G.edgeFinset.card := by omega
      have hm_ge_real : (Fintype.card V : ℝ) + 6 ≤ (G.edgeFinset.card : ℝ) := by
        exact_mod_cast hm_ge_n6
      norm_num at hm_le
      have hsq : ((Fintype.card V : ℝ) + 6) * ((Fintype.card V : ℝ) + 6) ≤ (2 * r) * (2 * r) :=
        mul_self_le_mul_self (by positivity) (by linarith)
      nlinarith [sq_nonneg ((Fintype.card V : ℝ) - 5)]
    · have hbd_real : 4 * (Fintype.card V : ℝ) + 4 * (Fintype.card H.verts : ℝ) ≤
          4 * (G.edgeFinset.card : ℝ) := by exact_mod_cast (by omega :
        4 * Fintype.card V + 4 * Fintype.card H.verts ≤ 4 * G.edgeFinset.card)
      norm_num at hamgm
      have hH_lt13 : (Fintype.card H.verts : ℝ) < 13 := by linarith
      have hH_lt13_nat : Fintype.card H.verts < 13 := by exact_mod_cast hH_lt13
      have hH_ge15 : 15 ≤ Fintype.card H.verts :=
        fifteen_le_minTriangleFreeOrder_five.trans hf_le
      omega
    · have hquad := (minTriangleFreeOrder_quadratic_nat hk3).trans hf_le
      have hdiv2 : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
        Nat.mul_div_cancel' (two_dvd_mul_pred k)
      have hH_nat : k * (k - 1) + 4 ≤ 2 * Fintype.card H.verts := by omega
      have hH_real : (k : ℝ) * ((k : ℝ) - 1) + 4 ≤ 2 * (Fintype.card H.verts : ℝ) := by
        have hsub1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k)]
          norm_num
        rw [← hsub1]
        exact_mod_cast hH_nat
      have hbd_real : 4 * (Fintype.card V : ℝ) +
          2 * ((k : ℝ) - 3) * (Fintype.card H.verts : ℝ) ≤ 4 * (G.edgeFinset.card : ℝ) := by
        have hsub3 : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by
          rw [Nat.cast_sub hk3]
          norm_num
        rw [← hsub3]
        exact_mod_cast (by
          have hmul : 2 * ((k - 3) * Fintype.card H.verts) =
              2 * (k - 3) * Fintype.card H.verts :=
            (Nat.mul_assoc 2 (k - 3) (Fintype.card H.verts)).symm
          linarith :
            4 * Fintype.card V + 2 * (k - 3) * Fintype.card H.verts ≤ 4 * G.edgeFinset.card)
      obtain ⟨t, rfl⟩ : ∃ t, k = t + 6 := ⟨k - 6, by omega⟩
      have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      have hk_cast : ((t + 6 : ℕ) : ℝ) = (t : ℝ) + 6 := by push_cast; ring
      rw [hk_cast] at hH_real hbd_real hamgm
      have hcomb : 2 * ((t : ℝ) + 6 - 3) * (((t : ℝ) + 6) * ((t : ℝ) + 6 - 1) + 4) ≤
          11 * ((t : ℝ) + 6 - 2) ^ 2 := by nlinarith
      have hpoly : 2 * ((t : ℝ) + 6 - 3) * (((t : ℝ) + 6) * ((t : ℝ) + 6 - 1) + 4) -
          11 * ((t : ℝ) + 6 - 2) ^ 2 =
          2 * (t : ℝ) ^ 3 + 17 * (t : ℝ) ^ 2 + 46 * (t : ℝ) + 28 := by ring
      nlinarith [sq_nonneg (t : ℝ), mul_nonneg ht_nonneg (sq_nonneg (t : ℝ))]

/-- Every finite connected triangle-free simple graph `G` satisfies
`\chi(G) \le \lceil m / (2 \sqrt{n}) \rceil + 1`. -/
theorem chromaticNumber_le_ceil_div_two_mul_sqrt_add_one
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (htf : G.CliqueFree 3) :
    G.chromaticNumber ≤
      (Nat.ceil ((G.edgeFinset.card : ℝ) / (2 * Real.sqrt (Fintype.card V : ℝ))) + 1 : ℕ) := by
  by_cases hiso : Nonempty (G ≃g cycleGraph 5)
  · obtain ⟨e⟩ := hiso
    have hchi : G.chromaticNumber = 3 :=
      (chromaticNumber_congr e).trans (chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide))
    have hcard : Fintype.card V = 5 := by
      simpa [Fintype.card_fin] using Fintype.card_congr e.toEquiv
    have hedge : G.edgeFinset.card = 5 :=
      (card_edgeFinset_congr e).trans (card_edgeFinset_cycleGraph_of_three_le (by decide))
    rw [hchi, hcard, hedge]
    have hs5_pos : 0 < Real.sqrt (5 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hs5_sq : Real.sqrt (5 : ℝ) * Real.sqrt (5 : ℝ) = 5 := Real.mul_self_sqrt (by norm_num)
    have hlt : 2 * Real.sqrt (5 : ℝ) < 5 := by nlinarith
    have h1_lt : (1 : ℝ) < (5 : ℝ) / (2 * Real.sqrt (5 : ℝ)) :=
      (one_lt_div (by positivity)).mpr hlt
    have hceil2 : 2 ≤ Nat.ceil ((5 : ℝ) / (2 * Real.sqrt (5 : ℝ))) := by
      by_contra hlt2
      have hle1 : Nat.ceil ((5 : ℝ) / (2 * Real.sqrt (5 : ℝ))) ≤ 1 := by omega
      have hx1 : (5 : ℝ) / (2 * Real.sqrt (5 : ℝ)) ≤ 1 := by
        simpa using Nat.ceil_le.mp hle1
      linarith
    exact_mod_cast (by omega : 3 ≤ Nat.ceil ((5 : ℝ) / (2 * Real.sqrt (5 : ℝ))) + 1)
  · have hne : IsEmpty (G ≃g cycleGraph 5) := not_nonempty_iff.mp hiso
    have h4 := chromaticNumber_le_ceil_div_sqrt_eleven_halves_add_one hconn htf hne
    refine h4.trans (ENat.natCast_le_natCast.mpr (Nat.add_le_add_right (Nat.ceil_mono ?_) 1))
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hconn.nonempty)
    have hs_pos : 0 < Real.sqrt (Fintype.card V : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hle_sqrt : 2 * Real.sqrt (Fintype.card V : ℝ) ≤
        Real.sqrt ((5.5 : ℝ) * Fintype.card V) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hsq : Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) =
          (Fintype.card V : ℝ) := Real.mul_self_sqrt hn_pos.le
      nlinarith
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hle_sqrt

end MainBounds

/-! ### 3. Sharpness Witnesses (`C₅`, Grötzsch Graph, and Odd Cycles `C_ℓ`) -/

section Sharpness

/-- Equality holds in the `2 \sqrt{n}` chromatic bound for `cycleGraph 5`. -/
theorem cycleGraph_five_eq_corollary_bound :
    (cycleGraph 5).chromaticNumber =
      (Nat.ceil (((cycleGraph 5).edgeFinset.card : ℝ) /
        (2 * Real.sqrt (Fintype.card (Fin 5) : ℝ))) + 1 : ℕ) := by
  have hchi : (cycleGraph 5).chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)
  have hedge : (cycleGraph 5).edgeFinset.card = 5 :=
    card_edgeFinset_cycleGraph_of_three_le (by decide)
  rw [hchi, hedge, Fintype.card_fin]
  simp only [Nat.cast_ofNat]
  have hs5_pos : 0 < Real.sqrt (5 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : Real.sqrt (5 : ℝ) * Real.sqrt (5 : ℝ) = 5 := Real.mul_self_sqrt (by norm_num)
  have h1_lt : (1 : ℝ) < (5 : ℝ) / (2 * Real.sqrt (5 : ℝ)) :=
    (one_lt_div (by positivity)).mpr (by nlinarith)
  have h_le2 : (5 : ℝ) / (2 * Real.sqrt (5 : ℝ)) ≤ 2 :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hceil : Nat.ceil ((5 : ℝ) / (2 * Real.sqrt (5 : ℝ))) = 2 :=
    ceil_eq_of_lt_le (by linarith) h_le2
  rw [hceil]
  norm_num

/-- The Grötzsch graph `(cycleGraph 5).mycielskian` (order `11`) is not isomorphic to `C₅`. -/
theorem isEmpty_mycielskian_cycleGraph_five_iso_cycleGraph_five :
    IsEmpty ((cycleGraph 5).mycielskian ≃g cycleGraph 5) :=
  ⟨fun e ↦ by
    have hcard := Fintype.card_congr e.toEquiv
    have h11 : Fintype.card (Fin 5 ⊕ Fin 5 ⊕ Unit) = 11 := by decide
    rw [h11, Fintype.card_fin] at hcard
    omega⟩

/-- Equality holds in the `\sqrt{5.5 n}` chromatic bound for the Grötzsch graph
`(cycleGraph 5).mycielskian` (both sides equal `4`). -/
theorem grotzschGraph_eq_triangleFree_main_bound :
    (cycleGraph 5).mycielskian.chromaticNumber =
      (Nat.ceil (((cycleGraph 5).mycielskian.edgeFinset.card : ℝ) /
        Real.sqrt ((5.5 : ℝ) * Fintype.card (Fin 5 ⊕ Fin 5 ⊕ Unit))) + 1 : ℕ) := by
  have h11 : Fintype.card (Fin 5 ⊕ Fin 5 ⊕ Unit) = 11 := by decide
  rw [chromaticNumber_mycielskian_cycleGraph_five, card_edgeFinset_mycielskian_cycleGraph_five,
    h11]
  simp only [Nat.cast_ofNat]
  have hr_pos : 0 < Real.sqrt ((5.5 : ℝ) * (11 : ℝ)) := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : Real.sqrt ((5.5 : ℝ) * (11 : ℝ)) * Real.sqrt ((5.5 : ℝ) * (11 : ℝ)) = 60.5 := by
    rw [Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h2_lt : (2 : ℝ) < (20 : ℝ) / Real.sqrt ((5.5 : ℝ) * (11 : ℝ)) :=
    (lt_div_iff₀ hr_pos).mpr (by nlinarith)
  have h_le3 : (20 : ℝ) / Real.sqrt ((5.5 : ℝ) * (11 : ℝ)) ≤ 3 :=
    (div_le_iff₀ hr_pos).mpr (by nlinarith)
  have hceil : Nat.ceil ((20 : ℝ) / Real.sqrt ((5.5 : ℝ) * (11 : ℝ))) = 3 :=
    ceil_eq_of_lt_le (by linarith) h_le3
  rw [hceil]
  norm_num

/-- Equality holds in the `\sqrt{5.5 n}` chromatic bound for every odd cycle `cycleGraph l` with
`7 \le l \le 21` (both sides equal `3`). -/
theorem cycleGraph_odd_eq_triangleFree_main_bound {l : ℕ} (hl7 : 7 ≤ l) (hl21 : l ≤ 21)
    (hlodd : Odd l) :
    (cycleGraph l).chromaticNumber =
      (Nat.ceil (((cycleGraph l).edgeFinset.card : ℝ) /
        Real.sqrt ((5.5 : ℝ) * Fintype.card (Fin l))) + 1 : ℕ) := by
  rw [chromaticNumber_cycleGraph_of_odd l (by omega) hlodd,
    card_edgeFinset_cycleGraph_of_three_le (by omega), Fintype.card_fin]
  have hl_real7 : (7 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl7
  have hl_real21 : (l : ℝ) ≤ (21 : ℝ) := by exact_mod_cast hl21
  have hr_pos : 0 < Real.sqrt ((5.5 : ℝ) * (l : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : Real.sqrt ((5.5 : ℝ) * (l : ℝ)) * Real.sqrt ((5.5 : ℝ) * (l : ℝ)) =
      (5.5 : ℝ) * (l : ℝ) := Real.mul_self_sqrt (by positivity)
  have h1_lt : (1 : ℝ) < (l : ℝ) / Real.sqrt ((5.5 : ℝ) * (l : ℝ)) :=
    (lt_div_iff₀ hr_pos).mpr (by nlinarith)
  have h_le2 : (l : ℝ) / Real.sqrt ((5.5 : ℝ) * (l : ℝ)) ≤ 2 :=
    (div_le_iff₀ hr_pos).mpr (by nlinarith)
  have hceil : Nat.ceil ((l : ℝ) / Real.sqrt ((5.5 : ℝ) * (l : ℝ))) = 2 :=
    ceil_eq_of_lt_le (by linarith) h_le2
  rw [hceil]
  norm_num

end Sharpness

/-! ### 4. Optimality of `\sqrt{5.5}` (`C₅` with a Pendant Vertex) -/

section ConstantOptimality

/-- The `5`-cycle `cycleGraph 5` with one pendant vertex `.inr ()` attached to `.inl 0`. -/
def cycleGraphFiveWithPendant : SimpleGraph (Fin 5 ⊕ Unit) where
  Adj
    | .inl u, .inl v => (cycleGraph 5).Adj u v
    | .inl u, .inr _ => u = 0
    | .inr _, .inl v => v = 0
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (u | _) (v | _) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (u | _) h
    · exact (cycleGraph 5).loopless.irrefl u h
    · exact h⟩

/-- Definitional expansion of `cycleGraphFiveWithPendant` adjacency. -/
theorem cycleGraphFiveWithPendant_def :
    cycleGraphFiveWithPendant.Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => (cycleGraph 5).Adj u v
      | .inl u, .inr _ => u = 0
      | .inr _, .inl v => v = 0
      | .inr _, .inr _ => False := by
  rfl

section PendantAdj

/-- Adjacency in `cycleGraphFiveWithPendant` between two `C₅` vertices. -/
@[simp, grind =]
theorem cycleGraphFiveWithPendant_adj_inl_inl {u v : Fin 5} :
    cycleGraphFiveWithPendant.Adj (.inl u) (.inl v) ↔ (cycleGraph 5).Adj u v := by
  rfl

/-- Adjacency in `cycleGraphFiveWithPendant` from a `C₅` vertex to the pendant. -/
@[simp, grind =]
theorem cycleGraphFiveWithPendant_adj_inl_inr {u : Fin 5} {a : Unit} :
    cycleGraphFiveWithPendant.Adj (.inl u) (.inr a) ↔ u = 0 := by
  rfl

/-- Adjacency in `cycleGraphFiveWithPendant` from the pendant to a `C₅` vertex. -/
@[simp, grind =]
theorem cycleGraphFiveWithPendant_adj_inr_inl {a : Unit} {v : Fin 5} :
    cycleGraphFiveWithPendant.Adj (.inr a) (.inl v) ↔ v = 0 := by
  rfl

/-- The pendant vertex is not adjacent to itself in `cycleGraphFiveWithPendant`. -/
@[grind =]
theorem cycleGraphFiveWithPendant_adj_inr_inr {a b : Unit} :
    cycleGraphFiveWithPendant.Adj (.inr a) (.inr b) ↔ False := by
  rfl

end PendantAdj

/-- Decidable adjacency instance for `cycleGraphFiveWithPendant`. -/
instance instDecidableRelCycleGraphFiveWithPendantAdj :
    DecidableRel cycleGraphFiveWithPendant.Adj
  | .inl u, .inl v => decidable_of_iff ((cycleGraph 5).Adj u v)
      cycleGraphFiveWithPendant_adj_inl_inl.symm
  | .inl u, .inr _ => decidable_of_iff (u = 0) cycleGraphFiveWithPendant_adj_inl_inr.symm
  | .inr _, .inl v => decidable_of_iff (v = 0) cycleGraphFiveWithPendant_adj_inr_inl.symm
  | .inr _, .inr _ => decidable_of_iff False cycleGraphFiveWithPendant_adj_inr_inr.symm

private lemma card_cycleGraphFiveWithPendant_verts : Fintype.card (Fin 5 ⊕ Unit) = 6 := by
  simp

private lemma degree_cycleGraphFiveWithPendant_inl_zero :
    cycleGraphFiveWithPendant.degree (.inl 0) = 3 := by
  let e : cycleGraphFiveWithPendant.neighborSet (.inl 0) ≃
      (cycleGraph 5).neighborSet 0 ⊕ Unit :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl v => .inl ⟨v, (mem_neighborSet _ _ _).mpr
            (cycleGraphFiveWithPendant_adj_inl_inl.mp ((mem_neighborSet _ _ _).mp hx))⟩
        | .inr a => .inr a
      invFun := fun
        | .inl ⟨v, hv⟩ => ⟨.inl v, (mem_neighborSet _ _ _).mpr
            (cycleGraphFiveWithPendant_adj_inl_inl.mpr ((mem_neighborSet _ _ _).mp hv))⟩
        | .inr a => ⟨.inr a, (mem_neighborSet _ _ _).mpr
            (cycleGraphFiveWithPendant_adj_inl_inr.mpr rfl)⟩
      left_inv := by rintro ⟨v | a, hx⟩ <;> rfl
      right_inv := by rintro (⟨v, hv⟩ | a) <;> rfl }
  rw [← card_neighborSet_eq_degree, Fintype.card_congr e, Fintype.card_sum,
    card_neighborSet_eq_degree, cycleGraph_degree_three_le (n := 2) (v := 0), Fintype.card_unit]

private lemma degree_cycleGraphFiveWithPendant_inl_of_ne_zero {u : Fin 5} (hu : u ≠ 0) :
    cycleGraphFiveWithPendant.degree (.inl u) = 2 := by
  let e : cycleGraphFiveWithPendant.neighborSet (.inl u) ≃ (cycleGraph 5).neighborSet u :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl v => ⟨v, (mem_neighborSet _ _ _).mpr
            (cycleGraphFiveWithPendant_adj_inl_inl.mp ((mem_neighborSet _ _ _).mp hx))⟩
        | .inr _ => False.elim (hu (cycleGraphFiveWithPendant_adj_inl_inr.mp
            ((mem_neighborSet _ _ _).mp hx)))
      invFun := fun ⟨v, hv⟩ ↦ ⟨.inl v, (mem_neighborSet _ _ _).mpr
        (cycleGraphFiveWithPendant_adj_inl_inl.mpr ((mem_neighborSet _ _ _).mp hv))⟩
      left_inv := by
        rintro ⟨v | a, hx⟩
        · rfl
        · exact False.elim (hu (cycleGraphFiveWithPendant_adj_inl_inr.mp
            ((mem_neighborSet _ _ _).mp hx)))
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← card_neighborSet_eq_degree, Fintype.card_congr e, card_neighborSet_eq_degree,
    cycleGraph_degree_three_le (n := 2) (v := u)]

private lemma degree_cycleGraphFiveWithPendant_inr (a : Unit) :
    cycleGraphFiveWithPendant.degree (.inr a) = 1 := by
  let e : cycleGraphFiveWithPendant.neighborSet (.inr a) ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨.inl 0, (mem_neighborSet _ _ _).mpr
        (cycleGraphFiveWithPendant_adj_inr_inl.mpr rfl)⟩
      left_inv := by
        rintro ⟨v | b, hx⟩
        · have hv : v = 0 := cycleGraphFiveWithPendant_adj_inr_inl.mp
            ((mem_neighborSet _ _ _).mp hx)
          subst hv
          rfl
        · exact False.elim (cycleGraphFiveWithPendant_adj_inr_inr.mp
            ((mem_neighborSet _ _ _).mp hx))
      right_inv := fun _ ↦ rfl }
  rw [← card_neighborSet_eq_degree, Fintype.card_congr e, Fintype.card_unit]

/-- `cycleGraphFiveWithPendant` has `6` edges. -/
theorem card_edgeFinset_cycleGraphFiveWithPendant :
    cycleGraphFiveWithPendant.edgeFinset.card = 6 := by
  have hinl : ∑ u : Fin 5, cycleGraphFiveWithPendant.degree (.inl u) = 11 := by
    rw [Fin.sum_univ_five, degree_cycleGraphFiveWithPendant_inl_zero,
      degree_cycleGraphFiveWithPendant_inl_of_ne_zero (by decide),
      degree_cycleGraphFiveWithPendant_inl_of_ne_zero (by decide),
      degree_cycleGraphFiveWithPendant_inl_of_ne_zero (by decide),
      degree_cycleGraphFiveWithPendant_inl_of_ne_zero (by decide)]
  have hinr : ∑ a : Unit, cycleGraphFiveWithPendant.degree (.inr a) = 1 := by
    simp [degree_cycleGraphFiveWithPendant_inr]
  have hsum : ∑ x : Fin 5 ⊕ Unit, cycleGraphFiveWithPendant.degree x = 12 := by
    rw [Fintype.sum_sum_type, hinl, hinr]
  have hhand := cycleGraphFiveWithPendant.sum_degrees_eq_twice_card_edges
  omega

/-- `cycleGraphFiveWithPendant` is connected. -/
theorem connected_cycleGraphFiveWithPendant : cycleGraphFiveWithPendant.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl 0, ?_⟩
  let f : cycleGraph 5 →g cycleGraphFiveWithPendant :=
    ⟨Sum.inl, fun h ↦ cycleGraphFiveWithPendant_adj_inl_inl.mpr h⟩
  rintro (u | a)
  · obtain ⟨w⟩ := (connected_cycleGraph_of_one_le (by decide : 1 ≤ 5)) 0 u
    exact (w.map f).reachable
  · exact Adj.reachable (cycleGraphFiveWithPendant_adj_inl_inr.mpr rfl)

/-- `cycleGraphFiveWithPendant` is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_three_cycleGraphFiveWithPendant : cycleGraphFiveWithPendant.CliqueFree 3 := by
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := is3Clique_iff.mp hs
  have hxy_ne : x ≠ y := hxy.ne
  have hxz_ne : x ≠ z := hxz.ne
  have hyz_ne : y ≠ z := hyz.ne
  rcases x with u | _ <;> rcases y with v | _ <;> rcases z with w | _
  · exact cliqueFree_three_cycleGraph_of_four_le (by decide : 4 ≤ 5) {u, v, w}
      (is3Clique_triple_iff.mpr ⟨cycleGraphFiveWithPendant_adj_inl_inl.mp hxy,
        cycleGraphFiveWithPendant_adj_inl_inl.mp hxz,
        cycleGraphFiveWithPendant_adj_inl_inl.mp hyz⟩)
  · have hu : u = 0 := cycleGraphFiveWithPendant_adj_inl_inr.mp hxz
    have hv : v = 0 := cycleGraphFiveWithPendant_adj_inl_inr.mp hyz
    exact hxy_ne (congrArg Sum.inl (hu.trans hv.symm))
  · have hu : u = 0 := cycleGraphFiveWithPendant_adj_inl_inr.mp hxy
    have hw : w = 0 := cycleGraphFiveWithPendant_adj_inl_inr.mp hyz.symm
    exact hxz_ne (congrArg Sum.inl (hu.trans hw.symm))
  · exact cycleGraphFiveWithPendant_adj_inr_inr.mp hyz
  · have hv : v = 0 := cycleGraphFiveWithPendant_adj_inl_inr.mp hxy.symm
    have hw : w = 0 := cycleGraphFiveWithPendant_adj_inl_inr.mp hxz.symm
    exact hyz_ne (congrArg Sum.inl (hv.trans hw.symm))
  · exact cycleGraphFiveWithPendant_adj_inr_inr.mp hxz
  · exact cycleGraphFiveWithPendant_adj_inr_inr.mp hxy
  · exact cycleGraphFiveWithPendant_adj_inr_inr.mp hxy

/-- `cycleGraphFiveWithPendant` (order `6`) is not isomorphic to `C₅` (order `5`). -/
theorem isEmpty_cycleGraphFiveWithPendant_iso_cycleGraph_five :
    IsEmpty (cycleGraphFiveWithPendant ≃g cycleGraph 5) :=
  ⟨fun e ↦ by
    have hcard := Fintype.card_congr e.toEquiv
    rw [card_cycleGraphFiveWithPendant_verts, Fintype.card_fin] at hcard
    omega⟩

/-- `cycleGraphFiveWithPendant` has chromatic number `3`. -/
theorem chromaticNumber_cycleGraphFiveWithPendant :
    cycleGraphFiveWithPendant.chromaticNumber = 3 := by
  have hle : cycleGraphFiveWithPendant.chromaticNumber ≤ 3 := by
    refine Colorable.chromaticNumber_le ⟨Coloring.mk (fun
      | .inl u => ![0, 1, 2, 1, 2] u
      | .inr _ => 1) ?_⟩
    have hc5 : ∀ u v : Fin 5, (cycleGraph 5).Adj u v →
        (![0, 1, 2, 1, 2] : Fin 5 → Fin 3) u ≠ ![0, 1, 2, 1, 2] v := by decide
    rintro (u | _) (v | _) huv
    · exact hc5 u v (cycleGraphFiveWithPendant_adj_inl_inl.mp huv)
    · have hu : u = 0 := cycleGraphFiveWithPendant_adj_inl_inr.mp huv
      subst hu
      dsimp only
      decide
    · have hv : v = 0 := cycleGraphFiveWithPendant_adj_inr_inl.mp huv
      subst hv
      dsimp only
      decide
    · exact False.elim (cycleGraphFiveWithPendant_adj_inr_inr.mp huv)
  have hge : (3 : ℕ∞) ≤ cycleGraphFiveWithPendant.chromaticNumber := by
    let f : cycleGraph 5 →g cycleGraphFiveWithPendant :=
      ⟨Sum.inl, fun h ↦ cycleGraphFiveWithPendant_adj_inl_inl.mpr h⟩
    have hc5 : (cycleGraph 5).chromaticNumber = 3 :=
      chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)
    exact hc5 ▸ chromaticNumber_mono_of_hom f
  exact le_antisymm hle hge

/-- For `cycleGraphFiveWithPendant` and any `c \ge \sqrt{6}`, the ceiling bound
`\lceil m / (c \sqrt{n}) \rceil + 1` equals `2`. -/
theorem ceil_div_mul_sqrt_add_one_cycleGraphFiveWithPendant_eq_two
    {c : ℝ} (hc : Real.sqrt 6 ≤ c) :
    Nat.ceil ((cycleGraphFiveWithPendant.edgeFinset.card : ℝ) /
      (c * Real.sqrt (Fintype.card (Fin 5 ⊕ Unit) : ℝ))) + 1 = 2 := by
  rw [card_edgeFinset_cycleGraphFiveWithPendant, card_cycleGraphFiveWithPendant_verts]
  simp only [Nat.cast_ofNat]
  have hs6_pos : 0 < Real.sqrt (6 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hc_pos : 0 < c := hs6_pos.trans_le hc
  have hs6_sq : Real.sqrt (6 : ℝ) * Real.sqrt (6 : ℝ) = 6 := Real.mul_self_sqrt (by norm_num)
  have h6_le : (6 : ℝ) ≤ c * Real.sqrt (6 : ℝ) := by nlinarith
  have hdiv_pos : 0 < (6 : ℝ) / (c * Real.sqrt (6 : ℝ)) := by positivity
  have hdiv_le1 : (6 : ℝ) / (c * Real.sqrt (6 : ℝ)) ≤ 1 :=
    (div_le_one (by positivity)).mpr h6_le
  have hceil : Nat.ceil ((6 : ℝ) / (c * Real.sqrt (6 : ℝ))) = 1 :=
    ceil_eq_of_lt_le (by linarith) (by linarith)
  rw [hceil]

/-- The constant `\sqrt{5.5}` in the triangle-free chromatic bound cannot be replaced by any
`c \ge \sqrt{6}`, as witnessed by `cycleGraphFiveWithPendant`. -/
theorem not_chromaticNumber_le_ceil_div_mul_sqrt_of_sqrt_six_le
    {c : ℝ} (hc : Real.sqrt 6 ≤ c) :
    ¬ (cycleGraphFiveWithPendant.chromaticNumber ≤
      (Nat.ceil ((cycleGraphFiveWithPendant.edgeFinset.card : ℝ) /
        (c * Real.sqrt (Fintype.card (Fin 5 ⊕ Unit) : ℝ))) + 1 : ℕ)) := by
  rw [chromaticNumber_cycleGraphFiveWithPendant,
    ceil_div_mul_sqrt_add_one_cycleGraphFiveWithPendant_eq_two hc]
  decide

end ConstantOptimality

end Papers.arxiv_2609_07014
