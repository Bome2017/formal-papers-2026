module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhe Wei, Zhenzhen Lou, Changxiang He, "Signless Laplacian spectral conditions: Forbidden 4-cycle
and star embeddings", arXiv:2601.17726 (v1), https://arxiv.org/abs/2601.17726. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_17726/README.md. -/

public import Papers.arxiv_2601_17726.ExtremalIsomorphism
public import Papers.arxiv_2601_17726.Preliminaries

import Papers.arxiv_2601_17726.ZhaiXueLou

/-!
# Main Signless Laplacian Turán Theorem for $\{C_4, K_{1, m-k}\}$

Completes the formalization of Wei, Lou, and He (`arXiv:2601.17726v1`) inside
`Papers.arxiv_2601_17726` by establishing:

1. **Existence of $Q$-maximal graphs** (`exists_qMaximal_of_nonempty`): whenever the class of
   isolated-free $\{C_4, K_{1, m-k}\}$-free finite graphs of size $m$ is nonempty, some graph on
   `Fin n` attains the maximum $Q$-index (`IsQMaximal`).
2. **Main extremal theorem** (`thm_2`): for $m \ge \max\{7k + 31, k^2 + 8(k + 1)\}$ and any
   isolated-free finite simple graph $G$ of size $m$ with $q(G) \ge q(S^+_{m, k+1})$, either $G$
   contains $C_4$, or $G$ contains $K_{1, m-k}$, or $G \cong S^+_{m, k+1}$.
3. **Section 1 deductions** (`thm_2_refines_thm_wang_guo`, `thm_zhai_ge_31_of_thm_2`): strict
   separation $q(S^+_{m, k+1}) < m - k + 1$ refining the Wang–Guo bound for $C_4$-free
   isolated-free graphs, and deduction of the $C_4$-free $m \ge 31$ case of Zhai–Xue–Lou's bound
   from `thm_2` at $k = 0$.
4. **Intended-domain non-vacuity witnesses** (`thm_2_witness_k0_m31`, `thm_2_witness_k1_m38`,
   `thm_2_witness_star_k0_m31`): concrete inhabitation of all hypotheses and conclusion branches on
   $S^+_{31, 1}$, $S^+_{38, 2}$, and $K_{1, 31}$.

## Main declarations

- `Papers.arxiv_2601_17726.exists_qMaximal_of_nonempty`
- `Papers.arxiv_2601_17726.thm_2`
- `Papers.arxiv_2601_17726.thm_2_refines_thm_wang_guo`
- `Papers.arxiv_2601_17726.thm_zhai_ge_31_of_thm_2`
- `Papers.arxiv_2601_17726.thm_2_witness_k0_m31`
- `Papers.arxiv_2601_17726.thm_2_witness_k1_m38`
- `Papers.arxiv_2601_17726.thm_2_witness_star_k0_m31`

## Source correspondence

Corresponds to Section 1 (`\label{se-1}`, `\label{thm-2}` and lines 135–137) and the synthesis of
Section 3 of
`The_Q-spectral_existation_of_C4-submittied-5.tex`
(`arXiv:2601.17726v1`).

## Formalization Notes

None (in Section 1 line 135, deducing `\label{thm:zhai}` from `\label{thm-2}` at $k = 0$ applies
in the range $m \ge 31$ for $C_4$-free isolated-free graphs, formalized as
`thm_zhai_ge_31_of_thm_2`; the full $m \ge 4$ theorem is proved unconditionally in `thm_zhai`).
-/

public section

namespace Papers.arxiv_2601_17726

open SimpleGraph

/-! ### 1. Existence of $Q$-Maximal Graphs and Main Theorem -/

section MainTheorem

private lemma free_of_hom_injective_aux {U V W : Type*} {F : SimpleGraph U} {H : SimpleGraph V}
    {G : SimpleGraph W} (f : H →g G) (hf : Function.Injective f) (hG : F.Free G) :
    F.Free H :=
  fun ⟨c⟩ ↦ hG ⟨f.comp c.toHom, hf.comp c.injective⟩

/-- If there exists at least one isolated-free $\{C_4, K_{1, m-k}\}$-free finite simple graph `G₀`
with `m` edges, then there exists `n : ℕ` and a graph `M : SimpleGraph (Fin n)` attaining the
maximum signless Laplacian spectral radius (`IsQMaximal`) over all such graphs. -/
theorem exists_qMaximal_of_nonempty {V : Type*} [Fintype V] {G₀ : SimpleGraph V}
    [DecidableRel G₀.Adj] {m k : ℕ} (hiso₀ : IsIsolatedFree G₀)
    (hcard₀ : G₀.edgeFinset.card = m) (hC4₀ : (cycleGraph 4).Free G₀)
    (hstar₀ : (starGraph (0 : Fin (m - k + 1))).Free G₀) :
    ∃ (n : ℕ) (M : SimpleGraph (Fin n)) (dM : DecidableRel M.Adj),
      @IsQMaximal (Fin n) _ M dM m k := by
  classical
  let α := Σ i : Fin (2 * m + 1), SimpleGraph (Fin i.val)
  let S : Finset α := Finset.univ.filter fun p ↦
    IsIsolatedFree p.2 ∧ p.2.edgeFinset.card = m ∧
      (cycleGraph 4).Free p.2 ∧ (starGraph (0 : Fin (m - k + 1))).Free p.2
  have hn₀_le : Fintype.card V ≤ 2 * m := hcard₀ ▸ hiso₀.card_le_two_mul_card_edgeFinset
  let i₀ : Fin (2 * m + 1) := ⟨Fintype.card V, Nat.lt_succ_of_le hn₀_le⟩
  let e₀ : V ≃ Fin i₀.val := Fintype.equivFin V
  let p₀ : α := ⟨i₀, G₀.comap e₀.symm⟩
  let iso₀ : p₀.2 ≃g G₀ := { toEquiv := e₀.symm, map_rel_iff' := Iff.rfl }
  have hdeg₀ : ∑ j : Fin p₀.1.val, p₀.2.degree j = ∑ v : V, G₀.degree v :=
    Fintype.sum_equiv iso₀.toEquiv _ _ fun j ↦ (iso₀.degree_eq j).symm
  have hm₀ : p₀.2.edgeFinset.card = m := by
    have h1 := p₀.2.sum_degrees_eq_twice_card_edges
    have h2 := G₀.sum_degrees_eq_twice_card_edges
    omega
  have hS_ne : S.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by convert (isIsolatedFree_iff_of_iso iso₀).mpr hiso₀, by convert hm₀,
    free_of_hom_injective_aux iso₀.toHom iso₀.injective hC4₀,
    free_of_hom_injective_aux iso₀.toHom iso₀.injective hstar₀⟩⟩
  obtain ⟨pMax, hpMax_mem, hpMax_le⟩ :=
    Finset.exists_max_image S (fun p : α ↦ p.2.signlessLapSpectralRadius) hS_ne
  obtain ⟨_, hM_iso, hM_card, hM_C4, hM_star⟩ := Finset.mem_filter.mp hpMax_mem
  refine ⟨pMax.1.val, pMax.2, Classical.decRel pMax.2.Adj,
    (isQMaximal_iff pMax.2 m k).mpr ⟨hM_iso, hM_card, hM_C4, hM_star, ?_⟩⟩
  intro n' H dH hisoH hcardH hC4H hstarH
  obtain rfl : dH = Classical.decRel H.Adj := Subsingleton.elim _ _
  have hn'_le : n' ≤ 2 * m := by
    simpa only [Fintype.card_fin, hcardH] using hisoH.card_le_two_mul_card_edgeFinset
  let pH : α := ⟨⟨n', Nat.lt_succ_of_le hn'_le⟩, H⟩
  exact hpMax_le pH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hisoH, hcardH, hC4H, hstarH⟩)

/-- **Wei–Lou–He (2026) signless Laplacian extremal theorem**: for integers `k`
and `m` satisfying `max (7 * k + 31) (k ^ 2 + 8 * (k + 1)) ≤ m` and any isolated-free finite simple
graph `G` with `m` edges such that
`(starPlusMatching m k).signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius`, `G` contains
`cycleGraph 4` or `starGraph (0 : Fin (m - k + 1))`, unless `G` is isomorphic to
`starPlusMatching m k` ($S^+_{m, k+1}$). -/
theorem thm_2 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m k : ℕ} (hm : max (7 * k + 31) (k ^ 2 + 8 * (k + 1)) ≤ m)
    (hcard : G.edgeFinset.card = m) (hiso : IsIsolatedFree G)
    (hq : (starPlusMatching m k).signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius) :
    ¬ (cycleGraph 4).Free G ∨ ¬ (starGraph (0 : Fin (m - k + 1))).Free G ∨
      Nonempty (G ≃g starPlusMatching m k) := by
  rcases Classical.em ((cycleGraph 4).Free G) with hC4 | hnotC4
  · rcases Classical.em ((starGraph (0 : Fin (m - k + 1))).Free G) with hstar | hnotStar
    · right; right
      obtain ⟨n, M, dM, hM_max⟩ := exists_qMaximal_of_nonempty hiso hcard hC4 hstar
      let instM : DecidableRel M.Adj := dM
      have hm1 : 7 * k + 31 ≤ m := le_of_max_le_left hm
      obtain ⟨hS_iso, hS_card, hS_C4, hS_star, hS_gt⟩ := remark_extremal_starPlusMatching hm1
      have hS_le_M :
          (starPlusMatching m k).signlessLapSpectralRadius ≤ M.signlessLapSpectralRadius :=
        hM_max.signlessLapSpectralRadius_le hS_iso hS_card hS_C4 hS_star
      obtain ⟨eM⟩ := hM_max.nonempty_iso_starPlusMatching hm (hS_gt.trans_le hS_le_M)
      have hG_le_M : G.signlessLapSpectralRadius ≤ M.signlessLapSpectralRadius :=
        hM_max.signlessLapSpectralRadius_le hiso hcard hC4 hstar
      have hq_eq : M.signlessLapSpectralRadius = G.signlessLapSpectralRadius :=
        le_antisymm (eM.signlessLapSpectralRadius_eq.trans_le hq) hG_le_M
      have hG_max : IsQMaximal G m k := (isQMaximal_iff G m k).mpr
        ⟨hiso, hcard, hC4, hstar, fun n' H _ hisoH hcardH hC4H hstarH ↦
          (((isQMaximal_iff M m k).mp hM_max).2.2.2.2 n' H hisoH hcardH hC4H hstarH).trans_eq
            hq_eq⟩
      exact hG_max.nonempty_iso_starPlusMatching hm (hS_gt.trans_le hq)
    · exact Or.inr (Or.inl hnotStar)
  · exact Or.inl hnotC4

end MainTheorem

/-! ### 2. Deductions Comparing `thm_2` with Wang–Guo and Zhai–Xue–Lou -/

section Deductions

private lemma starPlusMatching_signlessLapSpectralRadius_lt {m k : ℕ} (hm : 7 * k + 31 ≤ m) :
    (starPlusMatching m k).signlessLapSpectralRadius < (m : ℝ) - k + 1 := by
  have hup := lem_2_upper_bound hm
  have hmR : (7 : ℝ) * (k : ℝ) + 31 ≤ (m : ℝ) := by exact_mod_cast hm
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hden_pos : (0 : ℝ) < (m : ℝ) - k - 1 := by linarith
  have hdiv_lt : 2 * ((k : ℝ) + 1) / ((m : ℝ) - k - 1) < 1 :=
    (div_lt_one hden_pos).mpr (by linarith)
  linarith

private lemma signlessLapSpectralRadius_starGraph {m : ℕ} (hm : 1 ≤ m) :
    (starGraph (0 : Fin (m + 1))).signlessLapSpectralRadius = (m : ℝ) + 1 := by
  have hsr : (starGraph (0 : Fin (m + 1))).IsSemiRegularBipartiteWith {0} {0}ᶜ m 1 := by
    refine ⟨⟨0, rfl⟩, ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩, disjoint_compl_right,
      Set.union_compl_self _, fun u v huv ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · rw [starGraph_adj] at huv
      rcases huv.2 with rfl | rfl <;>
        [exact Or.inl ⟨rfl, huv.1.symm⟩; exact Or.inr ⟨huv.1, rfl⟩]
    · rw [Set.mem_singleton_iff.mp hv, degree_starGraph_center, Fintype.card_fin]; omega
    · exact degree_starGraph_of_ne_center hv
  simpa using hsr.signlessLapSpectralRadius_eq

private lemma iso_starGraph_of_not_free_of_card_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hm : 1 ≤ m)
    (hcard : G.edgeFinset.card = m) (hiso : IsIsolatedFree G)
    (hnotFree : ¬ (starGraph (0 : Fin (m + 1))).Free G) :
    Nonempty (G ≃g starGraph (0 : Fin (m + 1))) := by
  classical
  obtain ⟨u₀, hu₀_ge⟩ := (not_free_starGraph_iff_exists_le_degree hm).mp hnotFree
  have ⟨hE₀_sub, hE₀_card⟩ := starEdges_subset_and_card G u₀
  have hu₀_eq : G.degree u₀ = m :=
    le_antisymm (hE₀_card ▸ hcard ▸ Finset.card_le_card hE₀_sub) hu₀_ge
  exact iso_starGraph_of_degree_eq_card_edgeFinset hiso hcard hu₀_eq

/-- **Refinement of Wang–Guo for $C_4$-free isolated-free graphs**: for
`max (7 * k + 31) (k ^ 2 + 8 * (k + 1)) ≤ m`, the threshold of `thm_2` satisfies the strict
inequality `(starPlusMatching m k).signlessLapSpectralRadius < m - k + 1`, and every $C_4$-free
isolated-free finite graph `G` of size `m` with `m - k + 1 ≤ G.signlessLapSpectralRadius` contains
`starGraph (0 : Fin (m - k + 1))`. -/
theorem thm_2_refines_thm_wang_guo {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m k : ℕ} (hm : max (7 * k + 31) (k ^ 2 + 8 * (k + 1)) ≤ m)
    (hcard : G.edgeFinset.card = m) (hiso : IsIsolatedFree G) (hC4 : (cycleGraph 4).Free G)
    (hq : (m : ℝ) - k + 1 ≤ G.signlessLapSpectralRadius) :
    (starPlusMatching m k).signlessLapSpectralRadius < (m : ℝ) - k + 1 ∧
      ¬ (starGraph (0 : Fin (m - k + 1))).Free G := by
  have hlt : (starPlusMatching m k).signlessLapSpectralRadius < (m : ℝ) - k + 1 :=
    starPlusMatching_signlessLapSpectralRadius_lt (le_of_max_le_left hm)
  refine ⟨hlt, ?_⟩
  have hlt_G : (starPlusMatching m k).signlessLapSpectralRadius < G.signlessLapSpectralRadius :=
    hlt.trans_le hq
  rcases thm_2 hm hcard hiso hlt_G.le with hnotC4 | hnotStar | hisoG
  · exact (hnotC4 hC4).elim
  · exact hnotStar
  · obtain ⟨e⟩ := hisoG
    exact (hlt_G.ne' e.signlessLapSpectralRadius_eq).elim

/-- **Deduction of the $C_4$-free $m \ge 31$ case of Zhai–Xue–Lou from `thm_2` at $k = 0$**: for
`31 ≤ m` and any $C_4$-free isolated-free finite simple graph `G` of size `m`, `thm_2` (at `k = 0`)
and `lem_2_upper_bound` imply `G.signlessLapSpectralRadius ≤ m + 1`, and equality implies that `G`
is isomorphic to `starGraph (0 : Fin (m + 1))`. -/
theorem thm_zhai_ge_31_of_thm_2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hm : 31 ≤ m) (hcard : G.edgeFinset.card = m)
    (hiso : IsIsolatedFree G) (hC4 : (cycleGraph 4).Free G) :
    G.signlessLapSpectralRadius ≤ (m : ℝ) + 1 ∧
      (G.signlessLapSpectralRadius = (m : ℝ) + 1 →
        Nonempty (G ≃g starGraph (0 : Fin (m + 1)))) := by
  have hm0 : max (7 * 0 + 31) (0 ^ 2 + 8 * (0 + 1)) ≤ m := by omega
  have hiso_of_ge : (m : ℝ) + 1 ≤ G.signlessLapSpectralRadius →
      Nonempty (G ≃g starGraph (0 : Fin (m + 1))) := fun hge ↦ by
    have hq0 : (m : ℝ) - (0 : ℕ) + 1 ≤ G.signlessLapSpectralRadius := by simpa using hge
    have hnotFree : ¬ (starGraph (0 : Fin (m - 0 + 1))).Free G :=
      (thm_2_refines_thm_wang_guo (k := 0) hm0 hcard hiso hC4 hq0).2
    exact iso_starGraph_of_not_free_of_card_edgeFinset (by omega) hcard hiso hnotFree
  refine ⟨?_, fun heq ↦ hiso_of_ge heq.ge⟩
  by_contra! hgt
  obtain ⟨e⟩ := hiso_of_ge hgt.le
  have hstar_q := e.signlessLapSpectralRadius_eq.trans
    (signlessLapSpectralRadius_starGraph (m := m) (by omega))
  linarith

end Deductions

/-! ### 3. Concrete Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete intended-domain witness for `thm_2` at `(m, k) = (31, 0)` ($S^+_{31, 1}$): all
hypotheses of `thm_2` hold and `starPlusMatching 31 0` inhabits the extremal isomorphism branch
while avoiding both `cycleGraph 4` and `starGraph (0 : Fin 32)`. -/
theorem thm_2_witness_k0_m31 :
    max (7 * 0 + 31) (0 ^ 2 + 8 * (0 + 1)) ≤ 31 ∧
      (starPlusMatching 31 0).edgeFinset.card = 31 ∧
      IsIsolatedFree (starPlusMatching 31 0) ∧
      (starPlusMatching 31 0).signlessLapSpectralRadius ≤
        (starPlusMatching 31 0).signlessLapSpectralRadius ∧
      (cycleGraph 4).Free (starPlusMatching 31 0) ∧
      (starGraph (0 : Fin 32)).Free (starPlusMatching 31 0) ∧
      Nonempty (starPlusMatching 31 0 ≃g starPlusMatching 31 0) :=
  ⟨by omega,
    card_edgeFinset_starPlusMatching (by omega),
    isIsolatedFree_starPlusMatching 31 0,
    le_rfl,
    free_cycleGraph_four_starPlusMatching 31 0,
    free_starGraph_starPlusMatching (m := 31) (k := 0) (by omega),
    ⟨Iso.refl⟩⟩

/-- Concrete intended-domain witness for `thm_2` at `(m, k) = (38, 1)` ($S^+_{38, 2}$): all
hypotheses of `thm_2` hold with positive parameter `k = 1`, and `starPlusMatching 38 1` inhabits the
extremal isomorphism branch while avoiding both `cycleGraph 4` and `starGraph (0 : Fin 38)`. -/
theorem thm_2_witness_k1_m38 :
    max (7 * 1 + 31) (1 ^ 2 + 8 * (1 + 1)) ≤ 38 ∧
      (starPlusMatching 38 1).edgeFinset.card = 38 ∧
      IsIsolatedFree (starPlusMatching 38 1) ∧
      (starPlusMatching 38 1).signlessLapSpectralRadius ≤
        (starPlusMatching 38 1).signlessLapSpectralRadius ∧
      (cycleGraph 4).Free (starPlusMatching 38 1) ∧
      (starGraph (0 : Fin 38)).Free (starPlusMatching 38 1) ∧
      Nonempty (starPlusMatching 38 1 ≃g starPlusMatching 38 1) :=
  ⟨by omega,
    card_edgeFinset_starPlusMatching (by omega),
    isIsolatedFree_starPlusMatching 38 1,
    le_rfl,
    free_cycleGraph_four_starPlusMatching 38 1,
    free_starGraph_starPlusMatching (m := 38) (k := 1) (by omega),
    ⟨Iso.refl⟩⟩

/-- Concrete intended-domain witness for `thm_2` on the star `starGraph (0 : Fin 32)` ($K_{1, 31}$)
at `(m, k) = (31, 0)`: all hypotheses of `thm_2` hold with strict spectral inequality
`q(S^+_{31, 1}) < 32 = q(K_{1, 31})`, `K_{1, 31}` is $C_4$-free, and `K_{1, 31}` inhabits the
star-containment branch `¬ (starGraph (0 : Fin 32)).Free (starGraph (0 : Fin 32))`. -/
theorem thm_2_witness_star_k0_m31 :
    max (7 * 0 + 31) (0 ^ 2 + 8 * (0 + 1)) ≤ 31 ∧
      (starGraph (0 : Fin 32)).edgeFinset.card = 31 ∧
      IsIsolatedFree (starGraph (0 : Fin 32)) ∧
      (starPlusMatching 31 0).signlessLapSpectralRadius < 32 ∧
      (starGraph (0 : Fin 32)).signlessLapSpectralRadius = 32 ∧
      (starPlusMatching 31 0).signlessLapSpectralRadius ≤
        (starGraph (0 : Fin 32)).signlessLapSpectralRadius ∧
      (cycleGraph 4).Free (starGraph (0 : Fin 32)) ∧
      ¬ (starGraph (0 : Fin 32)).Free (starGraph (0 : Fin 32)) := by
  have hcard31 : (starGraph (0 : Fin 32)).edgeFinset.card = 31 := by
    have htree := (isTree_starGraph (0 : Fin 32)).card_edgeFinset
    rw [Fintype.card_fin] at htree
    omega
  have hiso31 : IsIsolatedFree (starGraph (0 : Fin 32)) := by
    rw [isIsolatedFree_iff]
    intro v
    by_cases hv : v = 0
    · subst hv
      exact ((starGraph (0 : Fin 32)).degree_pos_iff_exists_adj 0).mpr
        ⟨1, starGraph_adj.mpr ⟨by decide, Or.inl rfl⟩⟩
    · exact ((starGraph (0 : Fin 32)).degree_pos_iff_exists_adj v).mpr
        ⟨0, starGraph_adj.mpr ⟨hv, Or.inr rfl⟩⟩
  have hlt32 : (starPlusMatching 31 0).signlessLapSpectralRadius < 32 := by
    have h := starPlusMatching_signlessLapSpectralRadius_lt (m := 31) (k := 0) (by omega)
    norm_num at h
    exact h
  have heq32 : (starGraph (0 : Fin 32)).signlessLapSpectralRadius = 32 := by
    have h := signlessLapSpectralRadius_starGraph (m := 31) (by omega)
    norm_num at h
    exact h
  refine ⟨by omega, hcard31, hiso31, hlt32, heq32, hlt32.le.trans_eq heq32.symm, ?_, ?_⟩
  · exact isAcyclic_iff_free_cycleGraph.mp (isAcyclic_starGraph (0 : Fin 32)) 4 (by omega)
  · exact fun hfree ↦ hfree ⟨Hom.id, Function.injective_id⟩

end Witnesses

end Papers.arxiv_2601_17726
