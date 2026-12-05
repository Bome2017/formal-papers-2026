module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Arun Jambulapati,
   Thatchaphol Saranurak, "Expander Decomposition with Almost Optimal Overhead",
   arXiv:2602.15015, https://arxiv.org/abs/2602.15015. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15015.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heavy-Component Sweep Cut (Section 4 and Lemma 3.6)

This module formalizes **Section 4** (Heavy-Component Case, **Lemma 4.1**) and **Lemma 3.6** of
Nikhil Bansal, Arun Jambulapati, and Thatchaphol Saranurak,
*Expander Decomposition with Almost Optimal Overhead* (`arXiv:2602.15015`).

Given a finite graph `G = (V, E)` with nonnegative edge lengths `ℓ` summing to at most `1`, a
node-weighting `A : V → ℝ≥0` with `|A| > 0`, a dual certificate
`∑_{\{u, v\}} D_A(u, v) dist_ℓ(u, v) ≥ B`, and a heavy low-diameter set `K ⊆ V` (`A(K) ≥ |A| / 3`,
`diam_ℓ(K) ≤ D_diam` with `B - D_diam * |A| / 2 ≥ 1 / (4 φ)`), sweeping over the distance-to-`K`
level sets `S' = {v | π(v) ≤ t}` (or taking the connected component of `K` when `G` disconnects
positive weight from `K`) yields a cut `S' ⊇ K` with `0 < A(S') < |A|` and
`|δ_G(S')| ≤ 12 φ min(A(S'), A(V \ S'))`.

This single theorem covers both the exact-LP dual (`B = 1 / φ`) with `diam_ℓ(K) ≤ 1 / (4 φ |A|)`
(**Lemma 4.1**) and `diam_ℓ(B(x, Δ₀)) ≤ 2 Δ₀ = 1 / (2 φ |A|)` (**Lemma 3.6**), as well as the
`2`-approximate MWU dual (`B = 1 / (2 φ)`) used by the polynomial-time algorithm.

## Main results

- `Papers.arxiv_2602_15015.heavy_component_sweep_cut_level`: explicit sweep-cut level-set
  guarantee (used both for exact analysis and deterministic polynomial-time sweep selection).
- `Papers.arxiv_2602_15015.heavy_component_sweep_cut_gen`: general heavy-component sweep cut
  under `B - D_diam * |A| / 2 ≥ 1 / (4 φ)`.
- `Papers.arxiv_2602_15015.heavy_component_sweep_cut`: **Lemma 4.1** (Section 4 of
  `arXiv:2602.15015`).
- `Papers.arxiv_2602_15015.heavy_cut_lemma`: **Lemma 3.6** for a heavy
  ball `B(x, 1 / (4 φ |A|))` with `A(B(x, Δ₀)) ≥ |A| / 2`.
-/

public section

namespace Papers.arxiv_2602_15015

open Finset

section HeavyCut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices whose potential `π` is at least `t`. -/
private noncomputable def levelAbove (π : V → ℝ) (t : ℝ) : Finset V := by
  classical
  exact Finset.univ.filter fun v => t ≤ π v

omit [DecidableEq V] in
private lemma mem_levelAbove_iff {π : V → ℝ} {t : ℝ} {v : V} :
    v ∈ levelAbove π t ↔ t ≤ π v := by
  classical
  simp [levelAbove]

private lemma cutSize_eq_card_crossing_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    cutSize G S =
      #(G.edgeFinset.filter fun e =>
        Sym2.lift ⟨fun a b => decide ((a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S)),
          fun _ _ => by simp [or_comm]⟩ e = true) := by
  rw [cutSize_eq_card_interedges]
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    rw [SimpleGraph.mem_interedges_iff, Finset.mem_compl] at hp
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨hp.2.2, by simp [hp.1, hp.2.1]⟩
  · intro p hp q hq heq
    rw [SimpleGraph.mem_interedges_iff, Finset.mem_compl] at hp hq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hp.1) hq.2.1
  · intro e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      rcases he with ⟨hadj, hab⟩
      simp only [Sym2.lift_mk, decide_eq_true_eq] at hab
      rcases hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · refine ⟨(a, b), ?_, rfl⟩
        rw [SimpleGraph.mem_interedges_iff, Finset.mem_compl]
        exact ⟨ha, hb, hadj⟩
      · refine ⟨(b, a), ?_, Sym2.eq_swap⟩
        rw [SimpleGraph.mem_interedges_iff, Finset.mem_compl]
        exact ⟨hb, ha, hadj.symm⟩

/-- Pairwise telescoping identity for level-set cuts over the sorted distinct values of `π`. -/
private lemma sweep_cut_telescoping_pair (π : V → ℝ) (u v : V) :
    let ts : List ℝ := (Finset.univ.image π).sort (· ≤ ·)
    ∑ j : Fin (ts.length - 1),
      (if (u ∈ levelAbove π (ts[j.1 + 1]'(by omega)) ∧ v ∉ levelAbove π (ts[j.1 + 1]'(by omega))) ∨
          (v ∈ levelAbove π (ts[j.1 + 1]'(by omega)) ∧ u ∉ levelAbove π (ts[j.1 + 1]'(by omega)))
       then ts[j.1 + 1]'(by omega) - ts[j.1]'(by omega) else 0) = |π u - π v| := by
  classical
  intro ts
  have hmem_ts : ∀ x, x ∈ ts ↔ x ∈ Finset.univ.image π := fun x => Finset.mem_sort (· ≤ ·)
  have hts_sorted : ts.Pairwise (· < ·) := by
    have hp := Finset.pairwise_sort (Finset.univ.image π) (· ≤ ·)
    have hnd : ts.Pairwise (· ≠ ·) := (Finset.univ.image π).sort_nodup (· ≤ ·)
    rw [List.pairwise_iff_getElem] at hp hnd ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hp i j hi hj hij) (hnd i j hi hj hij)
  have hts_mono : ∀ {a b : ℕ} (ha : a < ts.length) (hb : b < ts.length),
      ts[a]'ha ≤ ts[b]'hb ↔ a ≤ b := by
    intro a b ha hb
    constructor
    · intro hle
      by_contra hgt
      have hlt : ts[b]'hb < ts[a]'ha :=
        List.pairwise_iff_getElem.mp hts_sorted b a hb ha (by omega)
      linarith
    · intro hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hts_sorted a b ha hb hlt).le
  have hts_lt_iff : ∀ {a b : ℕ} (ha : a < ts.length) (hb : b < ts.length),
      ts[a]'ha < ts[b]'hb ↔ a < b := by
    intro a b ha hb
    constructor
    · intro hlt
      by_contra hge
      have hle : ts[b]'hb ≤ ts[a]'ha := (hts_mono hb ha).mpr (by omega)
      linarith
    · intro hab
      exact List.pairwise_iff_getElem.mp hts_sorted a b ha hb hab
  -- Reduce to the ordered case `π a ≤ π b`.
  have hordered : ∀ a b : V, π a ≤ π b →
      ∑ j : Fin (ts.length - 1),
        (if (a ∈ levelAbove π (ts[j.1 + 1]'(by omega)) ∧
              b ∉ levelAbove π (ts[j.1 + 1]'(by omega))) ∨
            (b ∈ levelAbove π (ts[j.1 + 1]'(by omega)) ∧
              a ∉ levelAbove π (ts[j.1 + 1]'(by omega)))
         then ts[j.1 + 1]'(by omega) - ts[j.1]'(by omega) else 0) = π b - π a := by
    intro a b hab
    have ha_mem : π a ∈ ts := (hmem_ts _).mpr (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
    have hb_mem : π b ∈ ts := (hmem_ts _).mpr (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩)
    obtain ⟨ia, hia, hia_eq⟩ := List.mem_iff_getElem.mp ha_mem
    obtain ⟨ib, hib, hib_eq⟩ := List.mem_iff_getElem.mp hb_mem
    have hiab : ia ≤ ib := (hts_mono hia hib).mp (by rw [hia_eq, hib_eq]; exact hab)
    let f : ℕ → ℝ := fun k => if hk : k < ts.length then ts[k]'hk else 0
    have hEq :
        ∑ j : Fin (ts.length - 1),
          (if (a ∈ levelAbove π (ts[j.1 + 1]'(by omega)) ∧
                b ∉ levelAbove π (ts[j.1 + 1]'(by omega))) ∨
              (b ∈ levelAbove π (ts[j.1 + 1]'(by omega)) ∧
                a ∉ levelAbove π (ts[j.1 + 1]'(by omega)))
           then ts[j.1 + 1]'(by omega) - ts[j.1]'(by omega) else 0) =
        ∑ j ∈ Finset.Ico ia ib, (f (j + 1) - f j) := by
      have hrewrite :
          ∑ j : Fin (ts.length - 1),
            (if (a ∈ levelAbove π (ts[j.1 + 1]'(by omega)) ∧
                  b ∉ levelAbove π (ts[j.1 + 1]'(by omega))) ∨
                (b ∈ levelAbove π (ts[j.1 + 1]'(by omega)) ∧
                  a ∉ levelAbove π (ts[j.1 + 1]'(by omega)))
             then ts[j.1 + 1]'(by omega) - ts[j.1]'(by omega) else 0) =
          ∑ j ∈ Finset.range (ts.length - 1),
            if j ∈ Finset.Ico ia ib then f (j + 1) - f j else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro j _
        have hcond :
            ((a ∈ levelAbove π (ts[j.1 + 1]'(by omega)) ∧
                b ∉ levelAbove π (ts[j.1 + 1]'(by omega))) ∨
              (b ∈ levelAbove π (ts[j.1 + 1]'(by omega)) ∧
                a ∉ levelAbove π (ts[j.1 + 1]'(by omega)))) ↔
            j.1 ∈ Finset.Ico ia ib := by
          simp only [mem_levelAbove_iff, Finset.mem_Ico]
          rw [← hia_eq, ← hib_eq]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · have : ts[j.1 + 1]'(by omega) ≤ ts[ib]'hib :=
                h1.trans (by rw [hia_eq, hib_eq]; exact hab)
              exact absurd this h2
            · have hle1 : j.1 + 1 ≤ ib := (hts_mono (by omega) hib).mp h1
              have hlt2 : ia < j.1 + 1 := (hts_lt_iff hia (by omega)).mp (lt_of_not_ge h2)
              omega
          · rintro ⟨h1, h2⟩
            refine Or.inr ⟨(hts_mono (by omega) hib).mpr (by omega), ?_⟩
            intro hle
            have := (hts_mono (by omega) hia).mp hle
            omega
        by_cases h : j.1 ∈ Finset.Ico ia ib
        · have h' := hcond.mpr h
          simp only [h, h', ↓reduceIte, f, show j.1 + 1 < ts.length by omega,
            show j.1 < ts.length by omega, ↓reduceDIte]
        · have h' : ¬((a ∈ levelAbove π (ts[j.1 + 1]'(by omega)) ∧
                b ∉ levelAbove π (ts[j.1 + 1]'(by omega))) ∨
              (b ∈ levelAbove π (ts[j.1 + 1]'(by omega)) ∧
                a ∉ levelAbove π (ts[j.1 + 1]'(by omega)))) := fun hx => h (hcond.mp hx)
          simp only [h, h', ↓reduceIte]
      rw [hrewrite, Finset.sum_ite_mem]
      have hsub : Finset.Ico ia ib ⊆ Finset.range (ts.length - 1) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        rw [Finset.mem_range]
        omega
      rw [Finset.inter_eq_right.mpr hsub]
    rw [hEq, Finset.sum_Ico_sub f hiab]
    simp [f, hia, hib, hia_eq, hib_eq]
  rcases le_total (π u) (π v) with huv | hvu
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hordered u v huv
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
    have h := hordered v u hvu
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    simp only [or_comm]

/-- Edge-cut telescoping identity: summing `|δ_G(S_j)| * (t_{j+1} - t_j)` over level cuts equals
`∑_{e = \{a, b\} ∈ E(G)} |π(a) - π(b)|`. -/
private lemma sweep_cut_telescoping_edges (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → ℝ) :
    let ts : List ℝ := (Finset.univ.image π).sort (· ≤ ·)
    ∑ j : Fin (ts.length - 1),
      (cutSize G (levelAbove π (ts[j.1 + 1]'(by omega))) : ℝ) *
        (ts[j.1 + 1]'(by omega) - ts[j.1]'(by omega)) =
    ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun a b => |π a - π b|, fun _ _ => abs_sub_comm _ _⟩ e := by
  classical
  intro ts
  have hcut_sum : ∀ j : Fin (ts.length - 1),
      (cutSize G (levelAbove π (ts[j.1 + 1]'(by omega))) : ℝ) *
        (ts[j.1 + 1]'(by omega) - ts[j.1]'(by omega)) =
      ∑ e ∈ G.edgeFinset,
        if Sym2.lift ⟨fun a b =>
            (a ∈ levelAbove π (ts[j.1 + 1]'(by omega)) ∧
              b ∉ levelAbove π (ts[j.1 + 1]'(by omega))) ∨
            (b ∈ levelAbove π (ts[j.1 + 1]'(by omega)) ∧
              a ∉ levelAbove π (ts[j.1 + 1]'(by omega))),
          fun _ _ => propext or_comm⟩ e
        then ts[j.1 + 1]'(by omega) - ts[j.1]'(by omega) else 0 := by
    intro j
    rw [cutSize_eq_card_crossing_edges, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.lift_mk, decide_eq_true_eq]
      split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl fun j _ => hcut_sum j, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.lift_mk]
    rw [← sweep_cut_telescoping_pair π a b]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h :
        (a ∈ levelAbove π (ts[j.1 + 1]'(by omega)) ∧
          b ∉ levelAbove π (ts[j.1 + 1]'(by omega))) ∨
        (b ∈ levelAbove π (ts[j.1 + 1]'(by omega)) ∧
          a ∉ levelAbove π (ts[j.1 + 1]'(by omega))) <;>
      simp [ts, h]

/-- Demand-cut telescoping identity: summing `D(S_j, V \ S_j) * (t_{j+1} - t_j)` over level cuts
equals `∑_{\{u, v\}} D(u, v) * |π(u) - π(v)|`. -/
private lemma sweep_cut_telescoping_demand (D : Demand V) (π : V → ℝ) :
    let ts : List ℝ := (Finset.univ.image π).sort (· ≤ ·)
    ∑ j : Fin (ts.length - 1),
      D.cutDemand (levelAbove π (ts[j.1 + 1]'(by omega)))
        (levelAbove π (ts[j.1 + 1]'(by omega)))ᶜ *
        (ts[j.1 + 1]'(by omega) - ts[j.1]'(by omega)) =
    unorderedPairSum (fun u v => D.val u v * |π u - π v|) := by
  classical
  intro ts
  have hcutD : ∀ S : Finset V,
      D.cutDemand S Sᶜ =
        (∑ u : V, ∑ v : V,
          if (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) then D.val u v else 0) / 2 := by
    intro S
    have hsplit :
        (∑ u : V, ∑ v : V,
          if (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) then D.val u v else 0) =
        (∑ u : V, ∑ v : V, if u ∈ S ∧ v ∉ S then D.val u v else 0) +
        (∑ u : V, ∑ v : V, if v ∈ S ∧ u ∉ S then D.val u v else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
    have hterm1 :
        (∑ u : V, ∑ v : V, if u ∈ S ∧ v ∉ S then D.val u v else 0) = D.cutDemand S Sᶜ := by
      rw [Demand.cutDemand_eq_sum]
      calc ∑ u : V, ∑ v : V, (if u ∈ S ∧ v ∉ S then D.val u v else 0)
          = ∑ u : V, if u ∈ S then ∑ v : V, (if v ∈ Sᶜ then D.val u v else 0) else 0 := by
            apply Finset.sum_congr rfl
            intro u _
            by_cases hu : u ∈ S
            · simp [hu]
            · simp [hu]
        _ = ∑ u ∈ S, ∑ v ∈ Sᶜ, D.val u v := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
            apply Finset.sum_congr rfl
            intro u _
            rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hterm2 :
        (∑ u : V, ∑ v : V, if v ∈ S ∧ u ∉ S then D.val u v else 0) = D.cutDemand S Sᶜ := by
      rw [Finset.sum_comm]
      calc ∑ v : V, ∑ u : V, (if v ∈ S ∧ u ∉ S then D.val u v else 0)
          = ∑ v : V, ∑ u : V, (if v ∈ S ∧ u ∉ S then D.val v u else 0) := by
            apply Finset.sum_congr rfl
            intro v _
            apply Finset.sum_congr rfl
            intro u _
            rw [D.symm]
        _ = D.cutDemand S Sᶜ := hterm1
    rw [hsplit, hterm1, hterm2]
    ring
  rw [unorderedPairSum_eq_half_sum]
  have hterm_j : ∀ j : Fin (ts.length - 1),
      D.cutDemand (levelAbove π (ts[j.1 + 1]'(by omega)))
        (levelAbove π (ts[j.1 + 1]'(by omega)))ᶜ *
        (ts[j.1 + 1]'(by omega) - ts[j.1]'(by omega)) =
      (∑ u : V, ∑ v : V,
        D.val u v *
          (if (u ∈ levelAbove π (ts[j.1 + 1]'(by omega)) ∧
                v ∉ levelAbove π (ts[j.1 + 1]'(by omega))) ∨
              (v ∈ levelAbove π (ts[j.1 + 1]'(by omega)) ∧
                u ∉ levelAbove π (ts[j.1 + 1]'(by omega)))
           then ts[j.1 + 1]'(by omega) - ts[j.1]'(by omega) else 0)) / 2 := by
    intro j
    rw [hcutD, div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun j _ => hterm_j j, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.mul_sum]
  congr 1
  exact sweep_cut_telescoping_pair π u v

/-- **Explicit sweep-cut level-set theorem**: under the heavy-component hypotheses, either the
connected component `U = {v | dist_ℓ(v, K) < ∞}` already isolates `K` from positive weight with
zero cut size, or one of the distance-to-`K` level sets `S' = {v | π(v) ≤ t}` satisfies `K ⊆ S'`,
`0 < A(S') < |A|`, and `|δ_G(S')| ≤ 12 φ min(A(S'), A(V \ S'))`. -/
theorem heavy_component_sweep_cut_level (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : EdgeLength G) {A : V → ℝ} (hA : ∀ v, 0 ≤ A v) (hAtot : 0 < totalWeight A)
    {φ B D_diam : ℝ} (hφ : 0 < φ) (hℓ : ℓ.totalLength ≤ 1)
    (hdual : B ≤ unorderedPairSum (fun u v =>
      (productDemand A hA).val u v * weightedDistReal G ℓ u v))
    {K : Finset V} (hK_mass : totalWeight A / 3 ≤ nodeWeightSum A K)
    (hK_diam : strongDiam G ℓ K ≤ ENNReal.ofReal D_diam) (hD_nn : 0 ≤ D_diam)
    (hmargin : 1 / (4 * φ) ≤ B - D_diam * (totalWeight A / 2)) :
    let U : Finset V := Finset.univ.filter fun v => distToSet G ℓ K v ≠ ⊤
    let π : V → ℝ := fun v => if v ∈ U then (distToSet G ℓ K v).toReal else 0
    (K ⊆ U ∧ 0 < nodeWeightSum A U ∧ nodeWeightSum A U < totalWeight A ∧ cutSize G U = 0) ∨
    (∃ t ∈ Finset.univ.image π,
      let S' := Finset.univ.filter fun v => π v ≤ t
      K ⊆ S' ∧ 0 < nodeWeightSum A S' ∧ nodeWeightSum A S' < totalWeight A ∧
      (cutSize G S' : ℝ) ≤ 12 * φ * min (nodeWeightSum A S') (nodeWeightSum A S'ᶜ)) := by
  classical
  intro U π
  have hK_pos : 0 < nodeWeightSum A K := by linarith
  have hK_ne : K.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    subst hE
    rw [nodeWeightSum_eq_sum] at hK_pos
    simp at hK_pos
  have hK_sub_U : K ⊆ U := by
    intro v hv
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [distToSet_eq_zero_of_mem hv]
    exact ENNReal.zero_ne_top
  have hU_inv : ∀ a b : V, G.Adj a b → (a ∈ U ↔ b ∈ U) := by
    intro a b hadj
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ha htop
      apply ha
      have htri : distToSet G ℓ K a ≤ weightedDist G ℓ a b + distToSet G ℓ K b :=
        distToSet_triangle G ℓ K a b
      have htri' : distToSet G ℓ K b ≤ weightedDist G ℓ b a + distToSet G ℓ K a :=
        distToSet_triangle G ℓ K b a
      have hba_ne : weightedDist G ℓ b a ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (weightedDist_le_adj ℓ hadj.symm)
      rw [htop] at htri'
      exact absurd (lt_of_le_of_lt htri' (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hba_ne,
        lt_top_iff_ne_top.mpr ha⟩)) (lt_irrefl ⊤)
    · intro hb htop
      apply hb
      have htri' : distToSet G ℓ K a ≤ weightedDist G ℓ a b + distToSet G ℓ K b :=
        distToSet_triangle G ℓ K a b
      have hab_ne : weightedDist G ℓ a b ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (weightedDist_le_adj ℓ hadj)
      rw [htop] at htri'
      exact absurd (lt_of_le_of_lt htri' (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hab_ne,
        lt_top_iff_ne_top.mpr hb⟩)) (lt_irrefl ⊤)
  have hU_cut0 : cutSize G U = 0 := by
    rw [cutSize_eq_card_interedges, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ⟨a, b⟩ hab
    rw [SimpleGraph.mem_interedges_iff, Finset.mem_compl] at hab
    exact hab.2.1 ((hU_inv a b hab.2.2).mp hab.1)
  have hU_pos : 0 < nodeWeightSum A U :=
    lt_of_lt_of_le hK_pos (nodeWeightSum_mono hA hK_sub_U)
  by_cases hUc_pos : 0 < nodeWeightSum A Uᶜ
  · left
    have hlt : nodeWeightSum A U < totalWeight A := by
      have hadd := nodeWeightSum_add_compl A U
      linarith
    exact ⟨hK_sub_U, hU_pos, hlt, hU_cut0⟩
  · -- Case B: all positive-weight vertices lie in `U`.
    right
    have hUc_zero : nodeWeightSum A Uᶜ = 0 :=
      le_antisymm (not_lt.mp hUc_pos) (nodeWeightSum_nonneg hA Uᶜ)
    have hA_zero_outside : ∀ v, v ∉ U → A v = 0 := by
      intro v hv
      have hv' : v ∈ Uᶜ := Finset.mem_compl.mpr hv
      have hle : A v ≤ nodeWeightSum A Uᶜ := by
        rw [nodeWeightSum_eq_sum]
        exact Finset.single_le_sum (f := A) (fun w _ => hA w) hv'
      linarith [hA v]
    have hπ_nonneg : ∀ v, 0 ≤ π v := by
      intro v
      dsimp only [π]
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    have hπ_zero_K : ∀ v ∈ K, π v = 0 := by
      intro v hv
      dsimp only [π]
      simp only [hK_sub_U hv, ↓reduceIte, distToSet_eq_zero_of_mem hv, ENNReal.toReal_zero]
    -- Edge Lipschitz property: `|π(a) - π(b)| ≤ ℓ.len s(a, b)` for every edge `{a, b}`.
    have hπ_lip : ∀ a b : V, G.Adj a b → |π a - π b| ≤ ℓ.len s(a, b) := by
      intro a b hadj
      by_cases ha : a ∈ U
      · have hb : b ∈ U := (hU_inv a b hadj).mp ha
        have ha_ne : distToSet G ℓ K a ≠ ⊤ := (Finset.mem_filter.mp ha).2
        have hb_ne : distToSet G ℓ K b ≠ ⊤ := (Finset.mem_filter.mp hb).2
        have h1 : (distToSet G ℓ K a).toReal ≤ (distToSet G ℓ K b).toReal + ℓ.len s(a, b) := by
          have htri : distToSet G ℓ K a ≤ ENNReal.ofReal (ℓ.len s(a, b)) + distToSet G ℓ K b :=
            (distToSet_triangle G ℓ K a b).trans
              (add_le_add (weightedDist_le_adj ℓ hadj) le_rfl)
          have hne_rhs : ENNReal.ofReal (ℓ.len s(a, b)) + distToSet G ℓ K b ≠ ⊤ :=
            ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hb_ne⟩
          have hreal := ENNReal.toReal_mono hne_rhs htri
          rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hb_ne,
            ENNReal.toReal_ofReal (ℓ.nonneg _)] at hreal
          linarith
        have h2 : (distToSet G ℓ K b).toReal ≤ (distToSet G ℓ K a).toReal + ℓ.len s(a, b) := by
          have htri : distToSet G ℓ K b ≤ ENNReal.ofReal (ℓ.len s(a, b)) + distToSet G ℓ K a :=
            (distToSet_triangle G ℓ K b a).trans
              (add_le_add (by rw [Sym2.eq_swap]; exact weightedDist_le_adj ℓ hadj.symm) le_rfl)
          have hne_rhs : ENNReal.ofReal (ℓ.len s(a, b)) + distToSet G ℓ K a ≠ ⊤ :=
            ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ha_ne⟩
          have hreal := ENNReal.toReal_mono hne_rhs htri
          rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ha_ne,
            ENNReal.toReal_ofReal (ℓ.nonneg _)] at hreal
          linarith
        dsimp only [π]
        simp only [ha, hb, ↓reduceIte, abs_sub_le_iff]
        exact ⟨by linarith, by linarith⟩
      · have hb : b ∉ U := fun hb => ha ((hU_inv a b hadj).mpr hb)
        dsimp only [π]
        simp only [ha, hb, ↓reduceIte]
        simpa using ℓ.nonneg s(a, b)
    -- Numerator bound `≤ 1`.
    let ts : List ℝ := (Finset.univ.image π).sort (· ≤ ·)
    have hnum_le :
        ∑ j : Fin (ts.length - 1),
          (cutSize G (levelAbove π (ts[j.1 + 1]'(by omega))) : ℝ) *
            (ts[j.1 + 1]'(by omega) - ts[j.1]'(by omega)) ≤ 1 := by
      rw [sweep_cut_telescoping_edges G π]
      calc ∑ e ∈ G.edgeFinset,
              Sym2.lift ⟨fun a b => |π a - π b|, fun _ _ => abs_sub_comm _ _⟩ e
          ≤ ∑ e ∈ G.edgeFinset, ℓ.len e := by
            apply Finset.sum_le_sum
            intro e he
            induction e using Sym2.ind with
            | _ a b =>
              exact hπ_lip a b (G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he))
        _ = ℓ.totalLength := ℓ.totalLength_eq_sum.symm
        _ ≤ 1 := hℓ
    -- Triangle inequality for weighted distances on `U × U`.
    have hdist_le : ∀ u v : V, u ∈ U → v ∈ U →
        weightedDistReal G ℓ u v ≤ π u + D_diam + π v := by
      intro u v hu hv
      obtain ⟨wu, hwuK, hwu_eq⟩ := exists_mem_distToSet_eq ℓ hK_ne u
      obtain ⟨wv, hwvK, hwv_eq⟩ := exists_mem_distToSet_eq ℓ hK_ne v
      have hu_ne : distToSet G ℓ K u ≠ ⊤ := (Finset.mem_filter.mp hu).2
      have hv_ne : distToSet G ℓ K v ≠ ⊤ := (Finset.mem_filter.mp hv).2
      have htri : weightedDist G ℓ u v ≤
          distToSet G ℓ K u + ENNReal.ofReal D_diam + distToSet G ℓ K v := by
        calc weightedDist G ℓ u v
            ≤ weightedDist G ℓ u wu + weightedDist G ℓ wu v := weightedDist_triangle G ℓ u wu v
          _ ≤ weightedDist G ℓ u wu + (weightedDist G ℓ wu wv + weightedDist G ℓ wv v) :=
              add_le_add le_rfl (weightedDist_triangle G ℓ wu wv v)
          _ = weightedDist G ℓ u wu + weightedDist G ℓ wu wv + weightedDist G ℓ v wv := by
              rw [weightedDist_comm G ℓ wv v, add_assoc]
          _ ≤ distToSet G ℓ K u + ENNReal.ofReal D_diam + distToSet G ℓ K v := by
              rw [hwu_eq, hwv_eq]
              exact add_le_add (add_le_add le_rfl
                ((weightedDist_le_strongDiam hwuK hwvK).trans hK_diam)) le_rfl
      have hne_rhs : distToSet G ℓ K u + ENNReal.ofReal D_diam + distToSet G ℓ K v ≠ ⊤ :=
        ENNReal.add_ne_top.mpr
          ⟨ENNReal.add_ne_top.mpr ⟨hu_ne, ENNReal.ofReal_ne_top⟩, hv_ne⟩
      rw [weightedDistReal_eq_toReal]
      have hreal := ENNReal.toReal_mono hne_rhs htri
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hu_ne, ENNReal.ofReal_ne_top⟩) hv_ne,
        ENNReal.toReal_add hu_ne ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hD_nn] at hreal
      dsimp only [π]
      simp only [hu, hv, ↓reduceIte]
      exact hreal
    -- Lower bound `∑_u π(u) A(u) ≥ 1 / (4 φ)`.
    let D := productDemand A hA
    have hD_resp : D.Respects A := productDemand_respects hA
    have hsum_πA_ge : 1 / (4 * φ) ≤ ∑ u : V, π u * A u := by
      have h1 :
          unorderedPairSum (fun u v => D.val u v * weightedDistReal G ℓ u v) ≤
            unorderedPairSum (fun u v => D.val u v * (π u + D_diam + π v)) := by
        rw [unorderedPairSum_eq_half_sum, unorderedPairSum_eq_half_sum]
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply Finset.sum_le_sum; intro u _
        apply Finset.sum_le_sum; intro v _
        by_cases hu : u ∈ U
        · by_cases hv : v ∈ U
          · exact mul_le_mul_of_nonneg_left (hdist_le u v hu hv) (D.nonneg u v)
          · have hD0 : D.val u v = 0 := by
              by_cases huv : u = v
              · subst huv; exact D.diag_zero u
              · rw [productDemand_val_of_ne hA huv, hA_zero_outside v hv]; simp
            simp [hD0]
        · have hD0 : D.val u v = 0 := by
            by_cases huv : u = v
            · subst huv; exact D.diag_zero u
            · rw [productDemand_val_of_ne hA huv, hA_zero_outside u hu]; simp
          simp [hD0]
      have h2 :
          unorderedPairSum (fun u v => D.val u v * (π u + D_diam + π v)) =
            (∑ u : V, π u * ∑ v : V, D.val u v) + D_diam * unorderedPairSum D.val := by
        rw [unorderedPairSum_eq_half_sum, unorderedPairSum_eq_half_sum]
        have hexpand :
            (∑ u : V, ∑ v : V, D.val u v * (π u + D_diam + π v)) =
              (∑ u : V, ∑ v : V, D.val u v * π u) +
              (∑ u : V, ∑ v : V, D.val u v * π v) +
              D_diam * (∑ u : V, ∑ v : V, D.val u v) := by
          have hstep : ∀ u v : V,
              D.val u v * (π u + D_diam + π v) =
                (D.val u v * π u + D.val u v * π v) + D_diam * D.val u v := fun u v => by ring
          simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hsym :
            (∑ u : V, ∑ v : V, D.val u v * π v) = ∑ u : V, ∑ v : V, D.val u v * π u := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro v _
          rw [D.symm]
        have hfac :
            (∑ u : V, ∑ v : V, D.val u v * π u) = ∑ u : V, π u * ∑ v : V, D.val u v := by
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro v _; ring
        rw [hexpand, hsym, hfac]
        ring
      have h3 : ∑ u : V, π u * ∑ v : V, D.val u v ≤ ∑ u : V, π u * A u :=
        Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left ((Demand.respects_iff D A).mp hD_resp u) (hπ_nonneg u)
      have h4 : D_diam * unorderedPairSum D.val ≤ D_diam * (totalWeight A / 2) :=
        mul_le_mul_of_nonneg_left (Demand.unorderedPairSum_le_half_totalWeight hD_resp) hD_nn
      linarith
    -- Denominator bound `≥ 1 / (12 φ)`.
    have hden_ge :
        1 / (12 * φ) ≤
          ∑ j : Fin (ts.length - 1),
            D.cutDemand (levelAbove π (ts[j.1 + 1]'(by omega)))
              (levelAbove π (ts[j.1 + 1]'(by omega)))ᶜ *
              (ts[j.1 + 1]'(by omega) - ts[j.1]'(by omega)) := by
      rw [sweep_cut_telescoping_demand D π]
      have hlow :
          (nodeWeightSum A K / totalWeight A) * (∑ u : V, π u * A u) ≤
            unorderedPairSum (fun u v => D.val u v * |π u - π v|) := by
        rw [unorderedPairSum_eq_half_sum]
        have hpair :
            (∑ u ∈ Kᶜ, ∑ v ∈ K, D.val u v * |π u - π v|) +
            (∑ u ∈ K, ∑ v ∈ Kᶜ, D.val u v * |π u - π v|) ≤
            ∑ u : V, ∑ v : V, D.val u v * |π u - π v| := by
          have h1 :
              ∑ u ∈ Kᶜ, ∑ v ∈ K, D.val u v * |π u - π v| ≤
                ∑ u ∈ Kᶜ, ∑ v : V, D.val u v * |π u - π v| :=
            Finset.sum_le_sum fun u _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K) fun v _ _ =>
                mul_nonneg (D.nonneg u v) (abs_nonneg _)
          have h2 :
              ∑ u ∈ K, ∑ v ∈ Kᶜ, D.val u v * |π u - π v| ≤
                ∑ u ∈ K, ∑ v : V, D.val u v * |π u - π v| :=
            Finset.sum_le_sum fun u _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Kᶜ) fun v _ _ =>
                mul_nonneg (D.nonneg u v) (abs_nonneg _)
          have hpart :
              (∑ u ∈ Kᶜ, ∑ v : V, D.val u v * |π u - π v|) +
              (∑ u ∈ K, ∑ v : V, D.val u v * |π u - π v|) =
              ∑ u : V, ∑ v : V, D.val u v * |π u - π v| := by
            rw [add_comm, Finset.sum_add_sum_compl]
          linarith
        have hsym :
            (∑ u ∈ K, ∑ v ∈ Kᶜ, D.val u v * |π u - π v|) =
              ∑ u ∈ Kᶜ, ∑ v ∈ K, D.val u v * |π u - π v| := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro v _
          rw [D.symm, abs_sub_comm]
        have heval :
            (∑ u ∈ Kᶜ, ∑ v ∈ K, D.val u v * |π u - π v|) =
              (nodeWeightSum A K / totalWeight A) * (∑ u : V, π u * A u) := by
          have hinner : ∀ u ∈ Kᶜ,
              (∑ v ∈ K, D.val u v * |π u - π v|) =
                (nodeWeightSum A K / totalWeight A) * (π u * A u) := by
            intro u hu
            have hne : ∀ v ∈ K, u ≠ v := fun v hv huv =>
              Finset.mem_compl.mp hu (huv ▸ hv)
            calc ∑ v ∈ K, D.val u v * |π u - π v|
                = ∑ v ∈ K, (A u * A v / totalWeight A) * π u := by
                  apply Finset.sum_congr rfl
                  intro v hv
                  rw [productDemand_val_of_ne hA (hne v hv), hπ_zero_K v hv, sub_zero,
                    abs_of_nonneg (hπ_nonneg u)]
              _ = ((∑ v ∈ K, A v) / totalWeight A) * (π u * A u) := by
                  rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]
                  ring
              _ = (nodeWeightSum A K / totalWeight A) * (π u * A u) := by
                  rw [nodeWeightSum_eq_sum]
          rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
          congr 1
          rw [← Finset.sum_add_sum_compl K (fun u => π u * A u)]
          have hK0 : ∑ u ∈ K, π u * A u = 0 :=
            Finset.sum_eq_zero fun u hu => by simp [hπ_zero_K u hu]
          linarith
        linarith
      have hthird : (1 / 3 : ℝ) ≤ nodeWeightSum A K / totalWeight A := by
        rw [div_le_div_iff₀ (by norm_num) hAtot]
        linarith
      have hsum_nn : 0 ≤ ∑ u : V, π u * A u :=
        Finset.sum_nonneg fun u _ => mul_nonneg (hπ_nonneg u) (hA u)
      calc 1 / (12 * φ) = (1 / 3) * (1 / (4 * φ)) := by ring
        _ ≤ (1 / 3) * (∑ u : V, π u * A u) := by nlinarith
        _ ≤ (nodeWeightSum A K / totalWeight A) * (∑ u : V, π u * A u) :=
            mul_le_mul_of_nonneg_right hthird hsum_nn
        _ ≤ unorderedPairSum (fun u v => D.val u v * |π u - π v|) := hlow
    -- Averaging over indices `j` with `0 < D.cutDemand S_j S_jᶜ`.
    have hts_sorted : ts.Pairwise (· < ·) := by
      have hp := Finset.pairwise_sort (Finset.univ.image π) (· ≤ ·)
      have hnd : ts.Pairwise (· ≠ ·) := (Finset.univ.image π).sort_nodup (· ≤ ·)
      rw [List.pairwise_iff_getElem] at hp hnd ⊢
      intro i j hi hj hij
      exact lt_of_le_of_ne (hp i j hi hj hij) (hnd i j hi hj hij)
    have hgap_pos : ∀ j : Fin (ts.length - 1),
        0 < ts[j.1 + 1]'(by omega) - ts[j.1]'(by omega) := fun j =>
      sub_pos.mpr (List.pairwise_iff_getElem.mp hts_sorted j.1 (j.1 + 1) (by omega) (by omega)
        (by omega))
    have hex_j : ∃ j : Fin (ts.length - 1),
        0 < D.cutDemand (levelAbove π (ts[j.1 + 1]'(by omega)))
              (levelAbove π (ts[j.1 + 1]'(by omega)))ᶜ ∧
        (cutSize G (levelAbove π (ts[j.1 + 1]'(by omega))) : ℝ) ≤
          12 * φ * D.cutDemand (levelAbove π (ts[j.1 + 1]'(by omega)))
            (levelAbove π (ts[j.1 + 1]'(by omega)))ᶜ := by
      by_contra hall
      push Not at hall
      have hterm_ge : ∀ j : Fin (ts.length - 1),
          12 * φ * (D.cutDemand (levelAbove π (ts[j.1 + 1]'(by omega)))
              (levelAbove π (ts[j.1 + 1]'(by omega)))ᶜ *
              (ts[j.1 + 1]'(by omega) - ts[j.1]'(by omega))) ≤
            (cutSize G (levelAbove π (ts[j.1 + 1]'(by omega))) : ℝ) *
              (ts[j.1 + 1]'(by omega) - ts[j.1]'(by omega)) := by
        intro j
        by_cases hpos : 0 < D.cutDemand (levelAbove π (ts[j.1 + 1]'(by omega)))
            (levelAbove π (ts[j.1 + 1]'(by omega)))ᶜ
        · have hgt := hall j hpos
          have hg := hgap_pos j
          nlinarith
        · have h0 : D.cutDemand (levelAbove π (ts[j.1 + 1]'(by omega)))
              (levelAbove π (ts[j.1 + 1]'(by omega)))ᶜ = 0 :=
            le_antisymm (not_lt.mp hpos) (D.cutDemand_nonneg _ _)
          rw [h0]
          have hnn : 0 ≤ (cutSize G (levelAbove π (ts[j.1 + 1]'(by omega))) : ℝ) *
              (ts[j.1 + 1]'(by omega) - ts[j.1]'(by omega)) :=
            mul_nonneg (Nat.cast_nonneg _) (hgap_pos j).le
          linarith
      -- Actually one of those indices MUST have strictly positive demand, giving strict `<`!
      have hex_pos : ∃ j : Fin (ts.length - 1),
          0 < D.cutDemand (levelAbove π (ts[j.1 + 1]'(by omega)))
            (levelAbove π (ts[j.1 + 1]'(by omega)))ᶜ := by
        by_contra hnone
        push Not at hnone
        have hsum0 :
            ∑ j : Fin (ts.length - 1),
              D.cutDemand (levelAbove π (ts[j.1 + 1]'(by omega)))
                (levelAbove π (ts[j.1 + 1]'(by omega)))ᶜ *
                (ts[j.1 + 1]'(by omega) - ts[j.1]'(by omega)) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          have h0 : D.cutDemand (levelAbove π (ts[j.1 + 1]'(by omega)))
              (levelAbove π (ts[j.1 + 1]'(by omega)))ᶜ = 0 :=
            le_antisymm (hnone j) (D.cutDemand_nonneg _ _)
          simp [h0]
        have hpos_lhs : (0 : ℝ) < 1 / (12 * φ) := by positivity
        linarith
      obtain ⟨j₀, hj₀_pos⟩ := hex_pos
      have hstrict_j₀ :
          12 * φ * (D.cutDemand (levelAbove π (ts[j₀.1 + 1]'(by omega)))
              (levelAbove π (ts[j₀.1 + 1]'(by omega)))ᶜ *
              (ts[j₀.1 + 1]'(by omega) - ts[j₀.1]'(by omega))) <
            (cutSize G (levelAbove π (ts[j₀.1 + 1]'(by omega))) : ℝ) *
              (ts[j₀.1 + 1]'(by omega) - ts[j₀.1]'(by omega)) := by
        have hgt := hall j₀ hj₀_pos
        have hg := hgap_pos j₀
        nlinarith
      have hsum_lt :
          12 * φ * (∑ j : Fin (ts.length - 1),
            D.cutDemand (levelAbove π (ts[j.1 + 1]'(by omega)))
              (levelAbove π (ts[j.1 + 1]'(by omega)))ᶜ *
              (ts[j.1 + 1]'(by omega) - ts[j.1]'(by omega))) <
          ∑ j : Fin (ts.length - 1),
            (cutSize G (levelAbove π (ts[j.1 + 1]'(by omega))) : ℝ) *
              (ts[j.1 + 1]'(by omega) - ts[j.1]'(by omega)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_lt_sum (fun j _ => hterm_ge j) ⟨j₀, Finset.mem_univ j₀, hstrict_j₀⟩
      have hprod_ge : (1 : ℝ) ≤ 12 * φ * (1 / (12 * φ)) := by
        field_simp [hφ.ne']
        exact le_rfl
      have h12_ge : (1 : ℝ) ≤ 12 * φ * (∑ j : Fin (ts.length - 1),
            D.cutDemand (levelAbove π (ts[j.1 + 1]'(by omega)))
              (levelAbove π (ts[j.1 + 1]'(by omega)))ᶜ *
              (ts[j.1 + 1]'(by omega) - ts[j.1]'(by omega))) := by
        calc (1 : ℝ) ≤ 12 * φ * (1 / (12 * φ)) := hprod_ge
          _ ≤ _ := mul_le_mul_of_nonneg_left hden_ge (by positivity)
      linarith
    obtain ⟨j, hj_pos, hj_cut⟩ := hex_j
    -- Set `t = ts[j]`, and observe `{v | π v ≤ ts[j]} = (levelAbove π ts[j+1])ᶜ`.
    have ht_mem : ts[j.1]'(by omega) ∈ Finset.univ.image π :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hS'_eq : (Finset.univ.filter fun v => π v ≤ ts[j.1]'(by omega)) =
        (levelAbove π (ts[j.1 + 1]'(by omega)))ᶜ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, mem_levelAbove_iff,
        not_le]
      have hv_mem : π v ∈ ts :=
        (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
      obtain ⟨iv, hiv, hiv_eq⟩ := List.mem_iff_getElem.mp hv_mem
      have hts_mono : ∀ {a b : ℕ} (ha : a < ts.length) (hb : b < ts.length),
          ts[a]'ha ≤ ts[b]'hb ↔ a ≤ b := by
        intro a b ha hb
        constructor
        · intro hle
          by_contra hgt
          have hlt := List.pairwise_iff_getElem.mp hts_sorted b a hb ha (by omega)
          linarith
        · intro hab
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · exact (List.pairwise_iff_getElem.mp hts_sorted a b ha hb hlt).le
      have hts_lt : ∀ {a b : ℕ} (ha : a < ts.length) (hb : b < ts.length),
          ts[a]'ha < ts[b]'hb ↔ a < b := by
        intro a b ha hb
        constructor
        · intro hlt
          by_contra hge
          have hle := (hts_mono hb ha).mpr (by omega)
          linarith
        · intro hab
          exact List.pairwise_iff_getElem.mp hts_sorted a b ha hb hab
      rw [← hiv_eq, hts_mono hiv (by omega), hts_lt hiv (by omega)]
      omega
    refine ⟨ts[j.1]'(by omega), ht_mem, ?_, ?_, ?_, ?_⟩
    · -- `K ⊆ S'`: `ts[j] ≥ 0 = π(v)` for all `v ∈ K`.
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hπ_zero_K v hv]
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp ht_mem
      rw [← hw]
      exact hπ_nonneg w
    · -- `0 < A(S')` and `0 < A(S'ᶜ)` from `0 < D.cutDemand S_j S_jᶜ`.
      rw [hS'_eq]
      have hdisj : Disjoint (levelAbove π (ts[j.1 + 1]'(by omega)))
          (levelAbove π (ts[j.1 + 1]'(by omega)))ᶜ :=
        Finset.disjoint_left.mpr fun _ hx hxc => Finset.mem_compl.mp hxc hx
      have hprod := productDemand_cutDemand_of_disjoint hA hdisj
      rw [hprod] at hj_pos
      have hmul_pos :
          0 < nodeWeightSum A (levelAbove π (ts[j.1 + 1]'(by omega))) *
            nodeWeightSum A (levelAbove π (ts[j.1 + 1]'(by omega)))ᶜ :=
        (div_pos_iff_of_pos_right hAtot).mp hj_pos
      have hnn1 := nodeWeightSum_nonneg hA (levelAbove π (ts[j.1 + 1]'(by omega)))
      have hnn2 := nodeWeightSum_nonneg hA (levelAbove π (ts[j.1 + 1]'(by omega)))ᶜ
      by_contra hle
      have h0 : nodeWeightSum A (levelAbove π (ts[j.1 + 1]'(by omega)))ᶜ = 0 :=
        le_antisymm (not_lt.mp hle) hnn2
      rw [h0, mul_zero] at hmul_pos
      exact lt_irrefl 0 hmul_pos
    · rw [hS'_eq]
      have hdisj : Disjoint (levelAbove π (ts[j.1 + 1]'(by omega)))
          (levelAbove π (ts[j.1 + 1]'(by omega)))ᶜ :=
        Finset.disjoint_left.mpr fun _ hx hxc => Finset.mem_compl.mp hxc hx
      have hprod := productDemand_cutDemand_of_disjoint hA hdisj
      rw [hprod] at hj_pos
      have hmul_pos :
          0 < nodeWeightSum A (levelAbove π (ts[j.1 + 1]'(by omega))) *
            nodeWeightSum A (levelAbove π (ts[j.1 + 1]'(by omega)))ᶜ :=
        (div_pos_iff_of_pos_right hAtot).mp hj_pos
      have hnn1 := nodeWeightSum_nonneg hA (levelAbove π (ts[j.1 + 1]'(by omega)))
      have hpos1 : 0 < nodeWeightSum A (levelAbove π (ts[j.1 + 1]'(by omega))) := by
        by_contra hle
        have h0 : nodeWeightSum A (levelAbove π (ts[j.1 + 1]'(by omega))) = 0 :=
          le_antisymm (not_lt.mp hle) hnn1
        rw [h0, zero_mul] at hmul_pos
        exact lt_irrefl 0 hmul_pos
      have hadd := nodeWeightSum_add_compl A (levelAbove π (ts[j.1 + 1]'(by omega)))
      linarith
    · rw [hS'_eq, cutSize_compl, compl_compl, min_comm]
      have hle_min := Demand.cutDemand_le_min hD_resp (levelAbove π (ts[j.1 + 1]'(by omega)))
      exact hj_cut.trans (mul_le_mul_of_nonneg_left hle_min (by positivity))

/-- **General Heavy-Component Sweep Cut** (generalizing Lemma 4.1 of `arXiv:2602.15015` to any
dual objective `B` and diameter `D_diam` with `B - D_diam * |A| / 2 ≥ 1 / (4 φ)`). -/
theorem heavy_component_sweep_cut_gen (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : EdgeLength G) {A : V → ℝ} (hA : ∀ v, 0 ≤ A v) (hAtot : 0 < totalWeight A)
    {φ B D_diam : ℝ} (hφ : 0 < φ) (hℓ : ℓ.totalLength ≤ 1)
    (hdual : B ≤ unorderedPairSum (fun u v =>
      (productDemand A hA).val u v * weightedDistReal G ℓ u v))
    {K : Finset V} (hK_mass : totalWeight A / 3 ≤ nodeWeightSum A K)
    (hK_diam : strongDiam G ℓ K ≤ ENNReal.ofReal D_diam) (hD_nn : 0 ≤ D_diam)
    (hmargin : 1 / (4 * φ) ≤ B - D_diam * (totalWeight A / 2)) :
    ∃ S' : Finset V,
      K ⊆ S' ∧ 0 < nodeWeightSum A S' ∧ nodeWeightSum A S' < totalWeight A ∧
      (cutSize G S' : ℝ) ≤ 12 * φ * min (nodeWeightSum A S') (nodeWeightSum A S'ᶜ) := by
  rcases heavy_component_sweep_cut_level G ℓ hA hAtot hφ hℓ hdual hK_mass hK_diam hD_nn hmargin
    with ⟨hK, hpos, hlt, hcut0⟩ | ⟨t, _, hK, hpos, hlt, hcut⟩
  · refine ⟨Finset.univ.filter fun v => distToSet G ℓ K v ≠ ⊤, hK, hpos, hlt, ?_⟩
    rw [hcut0, Nat.cast_zero]
    have hmin_nn : 0 ≤ min (nodeWeightSum A (Finset.univ.filter fun v => distToSet G ℓ K v ≠ ⊤))
        (nodeWeightSum A (Finset.univ.filter fun v => distToSet G ℓ K v ≠ ⊤)ᶜ) :=
      le_min (nodeWeightSum_nonneg hA _) (nodeWeightSum_nonneg hA _)
    exact mul_nonneg (by positivity) hmin_nn
  · exact ⟨Finset.univ.filter fun v =>
      (if v ∈ Finset.univ.filter fun w => distToSet G ℓ K w ≠ ⊤
       then (distToSet G ℓ K v).toReal else 0) ≤ t, hK, hpos, hlt, hcut⟩

/-- **Lemma 4.1** (Section 4 of `arXiv:2602.15015`): if `∑_e ℓ_e ≤ 1`,
`∑_{\{u, v\}} D_A(u, v) dist_ℓ(u, v) ≥ 1 / φ`, `A(K) ≥ |A| / 3`, and
`diam_ℓ(K) ≤ 1 / (4 φ |A|)`, then sweep cut finds `S' ⊇ K` with `0 < A(S') < |A|` and
`|δ_G(S')| ≤ 12 φ min(A(S'), A(V \ S'))`. -/
theorem heavy_component_sweep_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : EdgeLength G) {A : V → ℝ} (hA : ∀ v, 0 ≤ A v) (hAtot : 0 < totalWeight A)
    {φ : ℝ} (hφ : 0 < φ) (hℓ : ℓ.totalLength ≤ 1)
    (hdual : 1 / φ ≤ unorderedPairSum (fun u v =>
      (productDemand A hA).val u v * weightedDistReal G ℓ u v))
    {K : Finset V} (hK_mass : totalWeight A / 3 ≤ nodeWeightSum A K)
    (hK_diam : strongDiam G ℓ K ≤ ENNReal.ofReal (1 / (4 * φ * totalWeight A))) :
    ∃ S' : Finset V,
      K ⊆ S' ∧ 0 < nodeWeightSum A S' ∧ nodeWeightSum A S' < totalWeight A ∧
      (cutSize G S' : ℝ) ≤ 12 * φ * min (nodeWeightSum A S') (nodeWeightSum A S'ᶜ) := by
  refine heavy_component_sweep_cut_gen G ℓ hA hAtot hφ hℓ hdual hK_mass hK_diam
    (by positivity) ?_
  have heq : 1 / (4 * φ * totalWeight A) * (totalWeight A / 2) = 1 / (8 * φ) := by
    field_simp [hφ.ne', hAtot.ne']
    ring
  rw [heq]
  have h1 : 1 / φ - 1 / (8 * φ) = 7 / (8 * φ) := by field_simp [hφ.ne']; ring
  have h2 : 1 / (4 * φ) = 2 / (8 * φ) := by field_simp [hφ.ne']; ring
  rw [h1, h2]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- **Lemma 3.6** of `arXiv:2602.15015`: if there is a vertex `x` whose
radius-`Δ₀ = 1 / (4 φ |A|)` ball satisfies `A(B(x, Δ₀)) ≥ |A| / 2`, and the dual objective is at
least `1 / (2 φ)` (covering both the exact LP dual `≥ 1 / φ` and the `2`-approximate MWU dual),
then there exists `S' ⊇ B(x, Δ₀)` with `0 < A(S') < |A|` and
`|δ_G(S')| ≤ 12 φ min(A(S'), A(V \ S'))`. -/
theorem heavy_cut_lemma (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : EdgeLength G) {A : V → ℝ} (hA : ∀ v, 0 ≤ A v) (hAtot : 0 < totalWeight A)
    {φ : ℝ} (hφ : 0 < φ) (hℓ : ℓ.totalLength ≤ 1)
    (hdual : 1 / (2 * φ) ≤ unorderedPairSum (fun u v =>
      (productDemand A hA).val u v * weightedDistReal G ℓ u v))
    (x : V) (hx : totalWeight A / 2 ≤ nodeWeightSum A (ball G ℓ x (1 / (4 * φ * totalWeight A)))) :
    ∃ S' : Finset V,
      ball G ℓ x (1 / (4 * φ * totalWeight A)) ⊆ S' ∧
      0 < nodeWeightSum A S' ∧ nodeWeightSum A S' < totalWeight A ∧
      (cutSize G S' : ℝ) ≤ 12 * φ * min (nodeWeightSum A S') (nodeWeightSum A S'ᶜ) := by
  have hmass : totalWeight A / 3 ≤ nodeWeightSum A (ball G ℓ x (1 / (4 * φ * totalWeight A))) := by
    linarith
  have hdiam : strongDiam G ℓ (ball G ℓ x (1 / (4 * φ * totalWeight A))) ≤
      ENNReal.ofReal (1 / (2 * φ * totalWeight A)) := by
    have h2 : 2 * (1 / (4 * φ * totalWeight A)) = 1 / (2 * φ * totalWeight A) := by
      field_simp [hφ.ne', hAtot.ne']
      ring
    rw [← h2]
    exact strongDiam_ball_le G ℓ x (by positivity)
  refine heavy_component_sweep_cut_gen G ℓ hA hAtot hφ hℓ hdual hmass hdiam (by positivity) ?_
  have heq : 1 / (2 * φ * totalWeight A) * (totalWeight A / 2) = 1 / (4 * φ) := by
    field_simp [hφ.ne', hAtot.ne']
    ring
  rw [heq]
  have hdiff : 1 / (2 * φ) - 1 / (4 * φ) = 1 / (4 * φ) := by
    field_simp [hφ.ne']
    ring
  linarith

end HeavyCut

end Papers.arxiv_2602_15015
